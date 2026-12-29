/*
 * phxwake_fast.c — 第 132/133 轮单进程快速 GPU 拉起工具（Strix Point 880M，兼容 S4 唤醒 wake 与冷启动 boot，免改 kext/EFI）
 *
 * 硬件命令序列、寄存器偏移、参数与校验条件 1:1 严格遵循现役：
 *   - /Users/Shared/gpu/bringup5.sh (Strix Point: PSP 0x3000000 -> LOAD_TOC -> SETUP_TMR -> 17x LOAD_IP_FW -> AUTOLOAD -> SMU 0x3/0x2/0x16 -> regs_ready)
 *   - /Users/Shared/gpu/full.sh (wreg 0xDE0=1, 0xA802=0, 0xA803=0x01000000)
 *   - optimization97/mesboot/mesboot.c (gart -> mes_start -> db 0x1dfc/0x1dfd -> kiq_init_only -> sched_test -> compute+ADOPT -> gfx+ADOPT_GFX)
 *   - StrixArc/tools/phxctl/mesboot_vcn.inc (vcn release -> vcn up -> vcn ringtest 3 -> vcn adopt)
 *
 * 纯软件提速（零硬件时序/协议风险）：
 *   1) 单进程单连接 + setpriority(-20)，将 ~65 次串行 fork/exec 压缩为 1 次，避免被醒后 600 个解冻进程抢占；
 *   2) IORegistry API 直接读 PhxBringup 属性（<0.1 ms，替代 6 次 ioreg）；
 *   3) 精准清零 0x2500000..0x25fffff 中实际使用的全部 22 个 4 KiB 页（88 KiB）+ DUMMY_PG（4 KiB），砍掉 239,616 次无效清零 IOKit 调用；
 *      GART_PT 32,768 条 PTE 100% 完整保留；
 *   4) 紧步进轮询（500 us / 2 ms）替代固定 5–10 ms / 100 ms 睡眠，并跳过第 97 轮调试打印的 200 ms 空等。
 *
 * 返回码：
 *   0  : 成功
 *   10 : probe/wake/boot 时检测到 GPU 仍在线（GRBM_STATUS != 0x00000000），无需重建
 *   11 : wake 时未检测到 NMXAccel 加速器，无需重建
 *   12 : 权限不足或 GRBM_STATUS 不可读（绝不将读失败误判为 0）
 *   13 : boot 时检测到 NMXAccel 已在运行（拒绝在活机桌面重复拉起）
 *   其他非 0 : 失败，由调用方 phxwake.sh / phxboot.sh 自动回退至原版 full.sh 路径
 */
#include <IOKit/IOKitLib.h>
#include <CoreFoundation/CoreFoundation.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <stddef.h>
#include <unistd.h>
#include <time.h>
#include <sys/resource.h>

#include "rdna3_chip.h"
#include "mes_v11_api_def.h"
#include "csb_gfx11.h"

#define UC_TYPE                0x4E34384Eu
#define SEL_HELLO              0
#define SEL_READREGS           2
#define SEL_DBG_SMU            100
#define SEL_DBG_PSP_RING       101
#define SEL_DBG_VRAM_READ      102
#define SEL_DBG_FW_STAGE       104
#define SEL_DBG_PSP_LOADIPFW   105
#define SEL_DBG_PSP_CTL        106
#define SEL_DBG_PSP_RAW        107
#define SEL_DBG_WRITE_REG      108
#define SEL_DBG_VRAM_WRITE     109
#define SEL_DBG_DOORBELL       110
#define SEL_DBG_ADOPTQ         112

#define VRAM_MC_FALLBACK 0x8000000000ull
#define GART_VA   0x7FFF00000000ull
#define GART_PT   0x2400000ull
#define GART_N    32768u
#define SEG0(o)   (0x1260u + (o))
#define SEG1(o)   (0xA000u + (o))

#define KIQ_RING  0x2500000ull
#define KIQ_WB    0x2501000ull
#define KIQ_MQD   0x2502000ull
#define KIQ_EOP   0x2503000ull
#define SCH_RING  0x2510000ull
#define SCH_WB    0x2511000ull
#define SCH_MQD   0x2512000ull
#define SCH_EOP   0x2513000ull
#define TESTBUF   0x2520000ull
#define CMP_RING  0x2540000ull
#define CMP_WB    0x2541000ull
#define CMP_MQD   0x2542000ull
#define CMP_EOP   0x2543000ull
#define CMP_FENCE 0x2550000ull
#define GFX_RING  0x2570000ull
#define GFX_RDW   2048u
#define GFX_WB    0x2574000ull
#define GFX_MQD   0x2575000ull
#define GFX_CSB   0x2576000ull
#define GFX_FENCE 0x2580000ull
#define GFX_DB    0x116u
#define MES_RES1  0x2590000ull
#define DUMMY_PG  0x2800000ull

#define MC(off)   (active_fb_mc() + (off))
#define VA(off)   MC(off)

static io_connect_t conn;
static const struct rdna3_chip *chip;
static uint32_t hdp_flush_dword;
static uint64_t fb_pa;
static uint64_t kext_fb_mc;
static uint64_t kext_fb_size;
static uint64_t kext_fb_phys;
static uint64_t kext_tmr_off;
static uint64_t kext_tmr_size;
static uint64_t kext_build;
static char kext_chip[64];
static char lnx_words[256];
static int lnx_loaded;
static uint32_t sch_wptr;
static uint64_t sch_seq;

static const char *strixarc_home_dir(void)
{
    const char *env_home = getenv("STRIXARC_HOME");
    if (env_home && env_home[0] == '/')
        return env_home;
    return "/Users/Shared/gpu";
}

static uint64_t active_fb_mc(void)
{
    return kext_fb_mc ? kext_fb_mc : VRAM_MC_FALLBACK;
}

static double mono_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static bool read_ioreg_u64(io_service_t svc, CFStringRef key, uint64_t *out)
{
    CFTypeRef prop = IORegistryEntryCreateCFProperty(svc, key, kCFAllocatorDefault, 0);
    if (!prop)
        return false;
    bool ok = false;
    if (CFGetTypeID(prop) == CFNumberGetTypeID()) {
        int64_t val = 0;
        if (CFNumberGetValue((CFNumberRef)prop, kCFNumberSInt64Type, &val)) {
            *out = (uint64_t)val;
            ok = true;
        }
    }
    CFRelease(prop);
    return ok;
}

static bool read_ioreg_str(io_service_t svc, CFStringRef key, char *buf, size_t cap)
{
    CFTypeRef prop = IORegistryEntryCreateCFProperty(svc, key, kCFAllocatorDefault, 0);
    if (!prop)
        return false;
    bool ok = false;
    if (CFGetTypeID(prop) == CFStringGetTypeID())
        ok = CFStringGetCString((CFStringRef)prop, buf, (CFIndex)cap, kCFStringEncodingUTF8);
    CFRelease(prop);
    return ok;
}

static uint16_t pci_device_id(io_service_t svc)
{
    uint16_t id = 0;
    CFTypeRef prop = IORegistryEntrySearchCFProperty(
        svc, kIOServicePlane, CFSTR("device-id"), kCFAllocatorDefault,
        kIORegistryIterateRecursively | kIORegistryIterateParents);
    if (prop && CFGetTypeID(prop) == CFDataGetTypeID() && CFDataGetLength((CFDataRef)prop) >= 2) {
        const UInt8 *bytes = CFDataGetBytePtr((CFDataRef)prop);
        id = (uint16_t)(bytes[0] | (bytes[1] << 8));
    }
    if (prop)
        CFRelease(prop);
    return id;
}

static bool has_nmxaccel(void)
{
    io_service_t accel = IOServiceGetMatchingService(kIOMainPortDefault, IOServiceMatching("NMXAccel"));
    if (!accel)
        return false;
    IOObjectRelease(accel);
    return true;
}

static int open_kext(void)
{
    io_service_t svc = IOServiceGetMatchingService(kIOMainPortDefault, IOServiceMatching("PhxBringup"));
    if (!svc) {
        fprintf(stderr, "phxwake_fast: PhxBringup service not found\n");
        return -1;
    }
    read_ioreg_str(svc, CFSTR("phx-chip"), kext_chip, sizeof(kext_chip));
    read_ioreg_u64(svc, CFSTR("phx-build"), &kext_build);
    read_ioreg_u64(svc, CFSTR("phx-fb-mc-base"), &kext_fb_mc);
    read_ioreg_u64(svc, CFSTR("phx-fb-size"), &kext_fb_size);
    read_ioreg_u64(svc, CFSTR("phx-fb-phys"), &kext_fb_phys);
    read_ioreg_u64(svc, CFSTR("phx-vram-tmr-off"), &kext_tmr_off);
    read_ioreg_u64(svc, CFSTR("phx-vram-tmr-size"), &kext_tmr_size);
    uint64_t hdp = 0;
    if (read_ioreg_u64(svc, CFSTR("phx-hdp-flush-dword"), &hdp))
        hdp_flush_dword = (uint32_t)hdp;

    uint16_t devid = pci_device_id(svc);
    if (!strcmp(kext_chip, "strix-point"))
        chip = &rdna3_chip_strix_point;
    else if (!strcmp(kext_chip, "krackan"))
        chip = &rdna3_chip_krackan;
    else
        chip = rdna3_chip_for_pci(devid);

    kern_return_t kr = IOServiceOpen(svc, mach_task_self(), UC_TYPE, &conn);
    IOObjectRelease(svc);
    if (kr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: IOServiceOpen failed 0x%08x\n", kr);
        return -1;
    }
    uint64_t hin[2] = {1, 0}, hout[4] = {0};
    uint32_t hn = 4;
    kr = IOConnectCallScalarMethod(conn, SEL_HELLO, hin, 2, hout, &hn);
    if (kr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: SEL_HELLO failed 0x%08x\n", kr);
        return -1;
    }
    if (!chip) {
        fprintf(stderr, "phxwake_fast: unknown GPU device-id 0x%04x\n", devid);
        return -1;
    }
    return 0;
}

static uint32_t xl(uint32_t reg)
{
    uint32_t mapped = 0;
    if (!rdna3_gcvm_translate(chip, reg, &mapped)) {
        fprintf(stderr, "phxwake_fast: untranslatable GCVM reg 0x%x\n", reg);
        exit(2);
    }
    return mapped;
}

static kern_return_t rd_abs_kr(uint32_t reg, uint32_t *out)
{
    uint64_t in[3] = {reg, 1, 0xFFFFFFFFull};
    uint32_t val = 0;
    size_t sz = 4;
    kern_return_t kr = IOConnectCallMethod(conn, SEL_READREGS, in, 3, NULL, 0, NULL, NULL, &val, &sz);
    if (kr == KERN_SUCCESS && sz == 4 && out)
        *out = val;
    return kr;
}

static uint32_t rd_abs(uint32_t reg)
{
    uint32_t val = 0;
    (void)rd_abs_kr(reg, &val);
    return val;
}

static uint32_t wr_abs(uint32_t reg, uint32_t val)
{
    uint64_t in[2] = {reg, val}, out[1] = {0};
    uint32_t n = 1;
    IOConnectCallScalarMethod(conn, SEL_DBG_WRITE_REG, in, 2, out, &n);
    return (uint32_t)out[0];
}

static uint32_t rd(uint32_t reg) { return rd_abs(xl(reg)); }
static uint32_t wr(uint32_t reg, uint32_t val) { return wr_abs(xl(reg), val); }

static kern_return_t db(uint64_t byteOff, uint64_t val)
{
    uint64_t in[3] = {byteOff, val & 0xffffffffu, val >> 32};
    return IOConnectCallScalarMethod(conn, SEL_DBG_DOORBELL, in, 3, NULL, NULL);
}

static void vw(uint64_t off, uint32_t val)
{
    uint64_t in[2] = {off, val};
    IOConnectCallScalarMethod(conn, SEL_DBG_VRAM_WRITE, in, 2, NULL, NULL);
}

static uint32_t vr(uint64_t off)
{
    uint64_t in[2] = {off, 4};
    uint32_t buf[4] = {0};
    size_t sz = sizeof(buf);
    IOConnectCallMethod(conn, SEL_DBG_VRAM_READ, in, 2, NULL, 0, NULL, NULL, buf, &sz);
    return buf[0];
}

static int vram_read_words(uint32_t off, uint32_t count, uint32_t *buf)
{
    uint64_t in[2] = {off, count};
    size_t sz = count * 4u;
    kern_return_t kr = IOConnectCallMethod(conn, SEL_DBG_VRAM_READ, in, 2, NULL, 0, NULL, NULL, buf, &sz);
    return kr == KERN_SUCCESS ? 0 : (int)kr;
}

static int smu_call(uint32_t msg, uint32_t arg, uint32_t *resp, uint32_t *after)
{
    uint64_t in[2] = {msg, arg}, out[2] = {0, 0};
    uint32_t n = 2;
    kern_return_t kr = IOConnectCallScalarMethod(conn, SEL_DBG_SMU, in, 2, out, &n);
    if (resp)
        *resp = (uint32_t)out[0];
    if (after)
        *after = (uint32_t)out[1];
    return (int)kr;
}

static int stage_file(const char *filepath, uint32_t foff, uint32_t size, uint32_t bufoff, uint32_t *staged_out)
{
    FILE *fp = fopen(filepath, "rb");
    if (!fp) {
        perror(filepath);
        return -1;
    }
    if (fseek(fp, (long)foff, SEEK_SET) != 0) {
        perror("fseek");
        fclose(fp);
        return -1;
    }
    uint8_t buf[4096];
    uint32_t staged = 0;
    while (staged < size) {
        uint32_t chunk = (size - staged > 4096u) ? 4096u : (size - staged);
        size_t got = fread(buf, 1, chunk, fp);
        if (got == 0)
            break;
        uint64_t in[1] = {bufoff + staged};
        kern_return_t kr = IOConnectCallMethod(conn, SEL_DBG_FW_STAGE, in, 1, buf, got, NULL, NULL, NULL, NULL);
        if (kr != KERN_SUCCESS) {
            fprintf(stderr, "phxwake_fast: stage %s @0x%x failed kr=0x%08x\n", filepath, bufoff + staged, kr);
            fclose(fp);
            return -1;
        }
        staged += (uint32_t)got;
    }
    fclose(fp);
    if (staged != size) {
        fprintf(stderr, "phxwake_fast: short read %s (%u/%u)\n", filepath, staged, size);
        return -1;
    }
    if (staged_out)
        *staged_out = staged;
    return 0;
}

static bool fw_slot_for_type(uint32_t fwtype, uint32_t *slot_off, uint32_t *slot_cap)
{
    switch (fwtype) {
    case 2:  *slot_off = 0x000000; *slot_cap = 0x100000; return true;
    case 1:  *slot_off = 0x100000; *slot_cap = 0x100000; return true;
    case 4:  *slot_off = 0x200000; *slot_cap = 0x100000; return true;
    case 8:  *slot_off = 0x300000; *slot_cap = 0x080000; return true;
    case 71: *slot_off = 0x380000; *slot_cap = 0x040000; return true;
    case 72: *slot_off = 0x3C0000; *slot_cap = 0x040000; return true;
    case 33: *slot_off = 0x400000; *slot_cap = 0x040000; return true;
    case 34: *slot_off = 0x440000; *slot_cap = 0x040000; return true;
    case 81: *slot_off = 0x480000; *slot_cap = 0x040000; return true;
    case 82: *slot_off = 0x4C0000; *slot_cap = 0x040000; return true;
    case 68: *slot_off = 0x500000; *slot_cap = 0x100000; return true;
    case 69: *slot_off = 0x600000; *slot_cap = 0x100000; return true;
    case 20: *slot_off = 0x700000; *slot_cap = 0x020000; return true;
    case 21: *slot_off = 0x720000; *slot_cap = 0x0E0000; return true;
    case 26: *slot_off = 0x800000; *slot_cap = 0x040000; return true;
    case 48: *slot_off = 0x840000; *slot_cap = 0x040000; return true;
    case 25: *slot_off = 0x880000; *slot_cap = 0x080000; return true;
    default: return false;
    }
}

static int lnx_on(const char *word)
{
    if (!lnx_loaded) {
        lnx_loaded = 1;
        char switch_path[1024];
        snprintf(switch_path, sizeof(switch_path), "%s/phxboot-lnxcp", strixarc_home_dir());
        FILE *fp = fopen(switch_path, "r");
        if (fp) {
            size_t n = fread(lnx_words + 1, 1, sizeof(lnx_words) - 3, fp);
            fclose(fp);
            lnx_words[0] = ' ';
            lnx_words[n + 1] = ' ';
            lnx_words[n + 2] = 0;
            for (char *ptr = lnx_words; *ptr; ptr++) {
                if (*ptr == '\n' || *ptr == '\t' || *ptr == ',')
                    *ptr = ' ';
            }
        }
    }
    char key[40];
    snprintf(key, sizeof(key), " %s ", word);
    return strstr(lnx_words, key) != NULL;
}

static void grbm_select(uint32_t me, uint32_t pipe, uint32_t queue, uint32_t vmid)
{
    wr(SEG1(0x900), pipe | (me << 2) | (vmid << 4) | (queue << 8));
}

static void vzero(uint64_t off, uint64_t bytes)
{
    for (uint64_t idx = 0; idx < bytes; idx += 4)
        vw(off + idx, 0);
}

static int step_psp_and_smu(const char *gpu_dir)
{
    if (!rdna3_name_is_gc115(kext_chip) || !rdna3_is_gc115(chip)) {
        fprintf(stderr, "phxwake_fast: unsupported chip '%s'\n", kext_chip);
        return -1;
    }
    uint32_t psp_ring = (kext_build >= 37) ? 0x3000000u : 0x1100000u;
    uint32_t psp_resp = psp_ring + 0x4000u + 864u;

    uint64_t pin[2] = {2, 0}, pout[4] = {0};
    uint32_t pn = 4;
    (void)IOConnectCallScalarMethod(conn, SEL_DBG_PSP_RING, pin, 2, pout, &pn);

    pin[0] = 1;
    pin[1] = psp_ring;
    pn = 4;
    kern_return_t kr = IOConnectCallScalarMethod(conn, SEL_DBG_PSP_RING, pin, 2, pout, &pn);
    if (kr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: psp create 0x%x failed kr=0x%08x\n", psp_ring, kr);
        return -1;
    }

    char toc_path[512];
    snprintf(toc_path, sizeof(toc_path), "%s/fw/%s", gpu_dir, chip->fw_psp_toc);
    if (stage_file(toc_path, 256, 2304, 0x0, NULL) != 0)
        return -1;

    uint64_t toc_mc = active_fb_mc() + 0x04000000ull;
    uint64_t raw_in[7] = {
        0x20,
        toc_mc & 0xFFFFFFFFull,
        toc_mc >> 32,
        0x900,
        0,
        0,
        0
    };
    uint64_t raw_out[4] = {0};
    uint32_t rn = 4;
    kr = IOConnectCallScalarMethod(conn, SEL_DBG_PSP_RAW, raw_in, 7, raw_out, &rn);
    if (kr != KERN_SUCCESS || (uint32_t)raw_out[0] != 0) {
        fprintf(stderr, "phxwake_fast: LOAD_TOC failed kr=0x%08x status=0x%08x\n", kr, (uint32_t)raw_out[0]);
        return -1;
    }

    uint32_t resp_words[8] = {0};
    uint64_t tmr_size = 0x8900000ull;
    if (vram_read_words(psp_resp, 8, resp_words) == 0) {
        uint32_t cand = resp_words[4];
        if (cand != 0 && cand <= 0x10000000u)
            tmr_size = cand;
    }
    if (kext_tmr_size != 0 && kext_tmr_size <= 0x10000000ull && kext_tmr_size >= tmr_size)
        tmr_size = kext_tmr_size;
    tmr_size = (tmr_size + 0xFFFFFull) & ~0xFFFFFull;

    if (kext_fb_size < 0x20000000ull || kext_fb_mc == 0 || kext_fb_phys == 0) {
        fprintf(stderr, "phxwake_fast: missing FB layout mc=0x%llx size=0x%llx phys=0x%llx\n",
                (unsigned long long)kext_fb_mc, (unsigned long long)kext_fb_size, (unsigned long long)kext_fb_phys);
        return -1;
    }
    uint64_t tmr_off = 0;
    if (kext_tmr_off != 0 && kext_tmr_off >= 0x08000000ull && kext_tmr_off + tmr_size <= kext_fb_size) {
        tmr_off = kext_tmr_off;
    } else if (kext_fb_size >= 0x40000000ull) {
        tmr_off = kext_fb_size - 0x20000000ull;
    } else if (kext_fb_size > tmr_size + 0x200000ull) {
        tmr_off = (kext_fb_size - 0x200000ull - tmr_size) & ~0x1FFFFFull;
    }
    if (tmr_off < 0x08000000ull || tmr_off + tmr_size > kext_fb_size) {
        fprintf(stderr, "phxwake_fast: TMR does not fit VRAM\n");
        return -1;
    }
    uint64_t tmr_mc = kext_fb_mc + tmr_off;
    uint64_t tmr_pa = kext_fb_phys + tmr_off;
    uint64_t tmr_in[7] = {
        0x5,
        tmr_mc & 0xFFFFFFFFull,
        tmr_mc >> 32,
        tmr_size,
        0x2,
        tmr_pa & 0xFFFFFFFFull,
        tmr_pa >> 32
    };
    rn = 4;
    kr = IOConnectCallScalarMethod(conn, SEL_DBG_PSP_RAW, tmr_in, 7, raw_out, &rn);
    if (kr != KERN_SUCCESS || (uint32_t)raw_out[0] != 0) {
        fprintf(stderr, "phxwake_fast: SETUP_TMR failed kr=0x%08x status=0x%08x\n", kr, (uint32_t)raw_out[0]);
        return -1;
    }

    char cmd[768];
    snprintf(cmd, sizeof(cmd), "%s/phxctl/fwplan %s/fw %s %s", gpu_dir, gpu_dir, chip->fw_gc, chip->fw_sdma);
    FILE *pipe = popen(cmd, "r");
    if (!pipe) {
        fprintf(stderr, "phxwake_fast: popen fwplan failed\n");
        return -1;
    }
    char line[512];
    int loaded_cnt = 0;
    int bad_cnt = 0;
    while (fgets(line, sizeof(line), pipe)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\0')
            continue;
        char fw_name[128] = {0};
        unsigned long foff = 0, fsize = 0, fwtype = 0;
        if (sscanf(line, "%127s %lu %lu %lu", fw_name, &foff, &fsize, &fwtype) != 4)
            continue;
        uint32_t slot_off = 0, slot_cap = 0;
        if (!fw_slot_for_type((uint32_t)fwtype, &slot_off, &slot_cap) || fsize > slot_cap) {
            fprintf(stderr, "phxwake_fast: bad fwplan slot type=%lu size=%lu (%s)\n", fwtype, fsize, fw_name);
            pclose(pipe);
            return -1;
        }
        char fw_path[512];
        snprintf(fw_path, sizeof(fw_path), "%s/fw/%s", gpu_dir, fw_name);
        uint32_t staged = 0;
        if (stage_file(fw_path, (uint32_t)foff, (uint32_t)fsize, slot_off, &staged) != 0) {
            pclose(pipe);
            return -1;
        }
        uint64_t lin[3] = {(uint32_t)fwtype, slot_off, staged}, lout[4] = {0};
        uint32_t ln = 4;
        kr = IOConnectCallScalarMethod(conn, SEL_DBG_PSP_LOADIPFW, lin, 3, lout, &ln);
        if (kr != KERN_SUCCESS || (uint32_t)lout[0] != 0) {
            fprintf(stderr, "phxwake_fast: LOAD_IP_FW %s type %lu failed kr=0x%08x status=0x%08x\n",
                    fw_name, fwtype, kr, (uint32_t)lout[0]);
            bad_cnt++;
        }
        loaded_cnt++;
    }
    int prc = pclose(pipe);
    if (prc != 0 || loaded_cnt < 17 || bad_cnt != 0) {
        fprintf(stderr, "phxwake_fast: fw load incomplete prc=%d loaded=%d bad=%d\n", prc, loaded_cnt, bad_cnt);
        return -1;
    }

    uint64_t ain[2] = {2, 0}, aout[4] = {0};
    uint32_t an = 4;
    kr = IOConnectCallScalarMethod(conn, SEL_DBG_PSP_CTL, ain, 2, aout, &an);
    if (kr != KERN_SUCCESS || (uint32_t)aout[0] != 0) {
        fprintf(stderr, "phxwake_fast: AUTOLOAD_RLC failed kr=0x%08x status=0x%08x\n", kr, (uint32_t)aout[0]);
        return -1;
    }

    uint32_t resp = 0, after = 0;
    if (smu_call(0x03, 0, &resp, &after) != 0 || resp != 0x01) {
        fprintf(stderr, "phxwake_fast: SMU 0x03 failed resp=0x%02x\n", resp);
        return -1;
    }
    if (smu_call(0x02, 0, &resp, &after) != 0 || resp != 0x01) {
        fprintf(stderr, "phxwake_fast: SMU 0x02 failed resp=0x%02x\n", resp);
        return -1;
    }
    if (smu_call(0x16, 1, &resp, &after) != 0 || resp != 0x01) {
        fprintf(stderr, "phxwake_fast: SMU EnableGfxImu(1) failed resp=0x%02x\n", resp);
        return -1;
    }

    usleep(5000);
    double poll_t0 = mono_ms();
    bool ready = false;
    while (mono_ms() - poll_t0 < 3000.0) {
        uint32_t r_ee7e = rd_abs(0xee7e);
        uint32_t r_21a0 = rd_abs(0x21a0);
        uint32_t r_2004 = rd_abs(0x2004);
        uint32_t r_263e = rd_abs(0x263e);
        if (r_2004 != 0 && r_2004 != 0xffffffffu &&
            r_263e != 0 && r_263e != 0xffffffffu &&
            r_ee7e != 0 && r_ee7e != 0xffffffffu &&
            r_21a0 == 0) {
            ready = true;
            break;
        }
        usleep(2000);
    }
    if (!ready) {
        fprintf(stderr, "phxwake_fast: GFX regs not ready within 3s (grbm=0x%08x gb=0x%08x ee7e=0x%08x cp=0x%08x)\n",
                rd_abs(0x2004), rd_abs(0x263e), rd_abs(0xee7e), rd_abs(0x21a0));
        return -1;
    }
    return 0;
}

static int step_gart_fast(void)
{
    /*
     * 精准清零 0x2500000..0x25fffff 中全部会被使用到的 22 个 4 KiB 页（88 KiB）+ DUMMY_PG（4 KiB）。
     * 覆盖 KIQ/SCH/TESTBUF/CMP/CMP_FENCE/GFX_RING(8K)/GFX_WB/GFX_MQD/GFX_CSB(8K)/GFX_FENCE/MES_RES1/DUMMY_PG。
     */
    static const struct { uint64_t off; uint64_t len; } used_regions[] = {
        {KIQ_RING,  0x4000},   /* KIQ RING/WB/MQD/EOP */
        {SCH_RING,  0x4000},   /* SCH RING/WB/MQD/EOP */
        {TESTBUF,   0x1000},   /* TESTBUF */
        {CMP_RING,  0x4000},   /* CMP RING/WB/MQD/EOP */
        {CMP_FENCE, 0x1000},   /* compute fence */
        {GFX_RING,  0x2000},   /* GFX 8 KiB ring */
        {GFX_WB,    0x4000},   /* GFX WB/MQD/CSB(8K) */
        {GFX_FENCE, 0x1000},   /* gfx fence */
        {MES_RES1,  0x1000},   /* MES resource_1 */
        {DUMMY_PG,  0x1000},   /* L2 fault redirect dummy page */
    };
    for (size_t idx = 0; idx < sizeof(used_regions) / sizeof(used_regions[0]); idx++)
        vzero(used_regions[idx].off, used_regions[idx].len);
    if (vr(MES_RES1 + 0xffc) != 0 || vr(DUMMY_PG + 0xffc) != 0) {
        fprintf(stderr, "phxwake_fast: vzero readback not zero (mes_res1=0x%08x dummy=0x%08x)\n",
                vr(MES_RES1 + 0xffc), vr(DUMMY_PG + 0xffc));
        return -1;
    }

    for (uint64_t idx = 0; idx < GART_N; idx++) {
        uint64_t pte = (fb_pa + idx * 4096ull) | 0x71ull;
        vw(GART_PT + idx * 8, (uint32_t)pte);
        vw(GART_PT + idx * 8 + 4, (uint32_t)(pte >> 32));
    }

    wr(SEG0(0x1713), (uint32_t)(GART_VA >> 12));
    wr(SEG0(0x1714), (uint32_t)(GART_VA >> 44));
    wr(SEG0(0x1733), (uint32_t)((GART_VA + (uint64_t)GART_N * 4096ull - 1) >> 12));
    wr(SEG0(0x1734), (uint32_t)((GART_VA + (uint64_t)GART_N * 4096ull - 1) >> 44));
    wr(SEG0(0x16f3), (uint32_t)((fb_pa + GART_PT) | 1ull));
    wr(SEG0(0x16f4), (uint32_t)((fb_pa + GART_PT) >> 32));
    wr(SEG0(0x167c), 0);
    wr(SEG0(0x167b), 0x00ffffffu);
    wr(SEG0(0x167a), 0);

    uint64_t fb_start = (uint64_t)(rd(SEG0(0x1678)) & 0xffffffu) << 24;
    uint64_t fb_end = ((uint64_t)(rd(SEG0(0x1679)) & 0xffffffu) << 24) | 0xffffffull;
    uint64_t dummy = fb_pa + DUMMY_PG;
    wr(SEG0(0x167d), (uint32_t)(fb_start >> 18));
    wr(SEG0(0x167e), (uint32_t)(fb_end >> 18));
    wr(SEG0(0x15a8), (uint32_t)(dummy >> 12));
    wr(SEG0(0x15a9), (uint32_t)(dummy >> 44));
    wr(SEG0(0x15cb), (uint32_t)(dummy >> 12));
    wr(SEG0(0x15cc), (uint32_t)(dummy >> 44));

    wr(SEG0(0x15c5), 0x00060000u);
    wr(SEG0(0x15c4), 0x3ffffffcu);
    wr(SEG0(0x15ce), 0xffffffffu);
    wr(SEG0(0x15cf), 0x0000000fu);
    wr(SEG0(0x15d0), 0);
    wr(SEG0(0x167f), 0x1859u);
    wr(SEG0(0x15bc), 0x00080e01u);
    wr(SEG0(0x15bd), 0x00000003u);
    wr(SEG0(0x15be), 0x80130009u);
    wr(SEG0(0x15d4), 0x00000001u);
    wr(SEG0(0x15da), 0x00003fe0u);
    wr(SEG0(0x1688), 0x01fffe01u);

    for (int eng = 0; eng < 18; eng++) {
        wr(0x292f + 2 * eng, 0xffffffffu);
        wr(0x2930 + 2 * eng, 0x0000001fu);
    }
    for (int ctx = 1; ctx < 16; ctx++) {
        wr(0x28e8 + ctx, 0x01fffe07u);
        wr(0x2973 + 2 * ctx, 0);
        wr(0x2974 + 2 * ctx, 0);
        wr(0x2993 + 2 * ctx, 0xffffffffu);
        wr(0x2994 + 2 * ctx, 0x0000000fu);
    }
    for (int vmid = 0; vmid < 16; vmid++) {
        wr(SEG1(0x900), (uint32_t)(vmid << 4));
        wr(0xa9e4, 0x0000c00cu);
        if (vmid)
            wr(0xa9e3, vmid < 8 ? 0x20001000u : 0x00010002u);
    }
    wr(SEG1(0x900), 0);
    wr(SEG0(0x1e1f), rd(SEG0(0x1e1f)) | 0x8000u);
    wr(SEG0(0x16ab + 17), 0x00F80001u);
    usleep(2000);
    return 0;
}

static void step_mes_start(void)
{
    const uint64_t uc = 0xFFFFFFFFF0005000ull >> 2;
    wr(SEG1(0x2807), (1u << 16) | (1u << 17));
    for (int pipe = 0; pipe < 2; pipe++) {
        grbm_select(3, (uint32_t)pipe, 0, 0);
        wr(SEG1(0x2800), (uint32_t)uc);
        wr(SEG1(0x289d), (uint32_t)(uc >> 32));
    }
    grbm_select(0, 0, 0, 0);
    wr(SEG1(0x2807), (1u << 26) | (1u << 27));
    usleep(2000);
}

static void mqd_build(uint64_t mqd, uint64_t ring, uint64_t wb, uint64_t eop, int doorbell, uint32_t db_index)
{
    for (int idx = 0; idx < 512; idx++)
        vw(mqd + idx * 4, 0);
#define M(i, v) vw(mqd + (i) * 4, (uint32_t)(v))
    M(0, 0xC0310800u);
    M(11, 1);
    M(23, 0xffffffffu); M(24, 0xffffffffu); M(26, 0xffffffffu); M(27, 0xffffffffu);
    M(32, 7);
    M(128, VA(mqd) & 0xfffffffcu); M(129, VA(mqd) >> 32);
    M(130, 1);
    M(131, 0);
    M(132, (0x0be05501u & ~(0xffu << 8)) | (0x55u << 8));
    M(135, 0);
    M(136, VA(ring) >> 8); M(137, VA(ring) >> 40);
    M(138, 0);
    M(139, VA(wb) & 0xfffffffcu); M(140, (VA(wb) >> 32) & 0xffffu);
    M(141, VA(wb + 16) & 0xfffffff8u); M(142, (VA(wb + 16) >> 32) & 0xffffu);
    M(143, doorbell ? ((db_index << 2) | (1u << 30)) : 0u);
    uint32_t pq = 0x00308509u;
    pq = (pq & ~0xffu) | 9u;
    pq = (pq & ~(0x3fu << 8)) | (9u << 8);
    pq |= (1u << 28) | (1u << 30) | (1u << 31) | (1u << 27);
    pq &= ~(1u << 29);
    M(145, pq);
    M(149, 0x00300000u); M(150, 0);
    M(162, 0x00000100u);
    M(165, VA(eop) >> 8); M(166, VA(eop) >> 40);
    M(167, 8);
    M(182, 0); M(183, 0);
#undef M
}

static void hqd_program(uint32_t me, uint32_t pipe, uint64_t mqd, uint64_t ring, uint64_t wb, uint32_t pq, uint32_t dbctl)
{
    grbm_select(me, pipe, 0, 0);
    wr(SEG0(0x1fab), 0);
    wr(SEG0(0x1fb3), 0); wr(SEG0(0x323f), 0); wr(SEG0(0x3240), 0);
    wr(SEG0(0x1fac), 0);
    wr(SEG0(0x1fb8), 0);
    wr(SEG0(0x1fa9), (uint32_t)(VA(mqd) & 0xfffffffcu));
    wr(SEG0(0x1faa), (uint32_t)(VA(mqd) >> 32));
    wr(SEG0(0x1fcb), 0);
    wr(SEG0(0x1fb1), (uint32_t)(VA(ring) >> 8));
    wr(SEG0(0x1fb2), (uint32_t)(VA(ring) >> 40));
    wr(SEG0(0x1fb4), (uint32_t)(VA(wb) & 0xfffffffcu));
    wr(SEG0(0x1fb5), (uint32_t)((VA(wb) >> 32) & 0xffffu));
    wr(SEG0(0x1fba), pq);
    wr(SEG0(0x1fb6), (uint32_t)(VA(wb + 16) & 0xfffffff8u));
    wr(SEG0(0x1fb7), (uint32_t)((VA(wb + 16) >> 32) & 0xffffu));
    wr(SEG0(0x1fb8), dbctl);
    wr(SEG0(0x1fad), (0x0be05501u & ~(0xffu << 8)) | (0x55u << 8));
    wr(SEG0(0x1fab), 1);
    grbm_select(0, 0, 0, 0);
}

static int mes_submit(void *pkt, size_t size, size_t api_status_off, const char *what)
{
    uint32_t *dw = (uint32_t *)pkt;
    uint64_t status_va = VA(SCH_WB + 64);
    for (int idx = 0; idx < 4; idx++)
        vw(SCH_WB + 64 + idx * 4, 0);
    *(uint64_t *)((char *)pkt + api_status_off) = status_va;
    *(uint64_t *)((char *)pkt + api_status_off + 8) = 1;
    union MESAPI__QUERY_MES_STATUS query;
    memset(&query, 0, sizeof(query));
    query.header.type = MES_API_TYPE_SCHEDULER;
    query.header.opcode = MES_SCH_API_QUERY_SCHEDULER_STATUS;
    query.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    sch_seq++;
    query.api_status.api_completion_fence_addr = VA(SCH_WB + 32);
    query.api_status.api_completion_fence_value = sch_seq;
    uint32_t *qdw = (uint32_t *)&query;
    for (size_t idx = 0; idx < size / 4; idx++)
        vw(SCH_RING + (sch_wptr + idx) * 4, dw[idx]);
    for (size_t idx = 0; idx < sizeof(query) / 4; idx++)
        vw(SCH_RING + (sch_wptr + size / 4 + idx) * 4, qdw[idx]);
    sch_wptr += (uint32_t)((size + sizeof(query)) / 4);
    vw(SCH_WB + 16, sch_wptr);
    vw(SCH_WB + 20, 0);
    db(0x16 * 4, sch_wptr);
    for (int step = 0; step < 4000; step++) {
        usleep(500);
        if (vr(SCH_WB + 32) == (uint32_t)sch_seq)
            break;
    }
    uint32_t fence = vr(SCH_WB + 32), status = vr(SCH_WB + 64);
    if (!(fence == sch_seq && status)) {
        fprintf(stderr, "phxwake_fast: mes %s TIMEOUT fence=%u want=%llu status=%u\n",
                what, fence, (unsigned long long)sch_seq, status);
        return -1;
    }
    return 0;
}

static int step_queues_and_adopt(void)
{
    if (lnx_on("db")) {
        wr(SEG0(0x1dfc), 0);
        wr(SEG0(0x1dfd), 0x450);
    }

    /* KIQ init */
    uint32_t rlc_sched = rd(SEG1(0x98a)) & 0xffffff00u;
    rlc_sched |= (3u << 5) | (1u << 3);
    wr(SEG1(0x98a), rlc_sched);
    wr(SEG1(0x98a), rlc_sched | 0x80u);
    mqd_build(KIQ_MQD, KIQ_RING, KIQ_WB, KIQ_EOP, 1, 0x18);
    hqd_program(3, 1, KIQ_MQD, KIQ_RING, KIQ_WB, 0xd8308011u, (0x18u << 2) | (1u << 30));

    /* Scheduler HQD */
    mqd_build(SCH_MQD, SCH_RING, SCH_WB, SCH_EOP, 1, 0x16);
    uint32_t pq = 0x00308509u;
    pq = (pq & ~0xffu) | 9u;
    pq = (pq & ~(0x3fu << 8)) | (9u << 8);
    pq |= (1u << 28) | (1u << 30) | (1u << 31) | (1u << 27);
    pq &= ~(1u << 29);
    hqd_program(3, 0, SCH_MQD, SCH_RING, SCH_WB, pq, (0x16u << 2) | (1u << 30));
    sch_wptr = 0;
    sch_seq = 0;

    /* SET_HW_RESOURCES */
    union MESAPI_SET_HW_RESOURCES rsrc;
    memset(&rsrc, 0, sizeof(rsrc));
    rsrc.header.type = MES_API_TYPE_SCHEDULER;
    rsrc.header.opcode = MES_SCH_API_SET_HW_RSRC;
    rsrc.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    rsrc.vmid_mask_mmhub = 0x0000ff00u;
    rsrc.vmid_mask_gfxhub = 0x0000ff00u;
    rsrc.gds_size = 0;
    rsrc.paging_vmid = 0;
    rsrc.g_sch_ctx_gpu_mc_ptr = VA(SCH_WB + 128);
    rsrc.query_status_fence_gpu_mc_ptr = VA(SCH_WB + 136);
    for (int idx = 0; idx < 4; idx++)
        rsrc.compute_hqd_mask[idx] = 0xc;
    rsrc.gfx_hqd_mask[0] = 0x2;
    rsrc.sdma_hqd_mask[0] = 0xfc;
    for (int idx = 0; idx < 5; idx++) {
        rsrc.gc_base[idx] = chip->mes.gc[idx];
        rsrc.mmhub_base[idx] = chip->mes.mmhub[idx];
        rsrc.osssys_base[idx] = chip->mes.osssys[idx];
    }
    if (lnx_on("agg")) {
        for (int idx = 0; idx < AMD_PRIORITY_NUM_LEVELS; idx++)
            rsrc.aggregated_doorbells[idx] = 0x800u + 2u * (uint32_t)idx;
    }
    rsrc.disable_reset = 1;
    rsrc.disable_mes_log = 1;
    rsrc.use_different_vmid_compute = 1;
    rsrc.enable_reg_active_poll = 1;
    rsrc.enable_level_process_quantum_check = 1;
    if (mes_submit(&rsrc, sizeof(rsrc), offsetof(union MESAPI_SET_HW_RESOURCES, api_status), "SET_HW_RESOURCES"))
        return -1;

    /* SET_HW_RESOURCES_1 (Strix Point) */
    union MESAPI_SET_HW_RESOURCES_1 rsrc1;
    memset(&rsrc1, 0, sizeof(rsrc1));
    rsrc1.header.type = MES_API_TYPE_SCHEDULER;
    rsrc1.header.opcode = MES_SCH_API_SET_HW_RSRC_1;
    rsrc1.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    rsrc1.enable_mes_info_ctx = 1;
    rsrc1.cleaner_shader_fence_mc_addr = VA(MES_RES1);
    if (mes_submit(&rsrc1, sizeof(rsrc1), offsetof(union MESAPI_SET_HW_RESOURCES_1, api_status), "SET_HW_RESOURCES_1"))
        return -1;

    union MESAPI__QUERY_MES_STATUS qstat;
    memset(&qstat, 0, sizeof(qstat));
    qstat.header.type = MES_API_TYPE_SCHEDULER;
    qstat.header.opcode = MES_SCH_API_QUERY_SCHEDULER_STATUS;
    qstat.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    if (mes_submit(&qstat, sizeof(qstat), offsetof(union MESAPI__QUERY_MES_STATUS, api_status), "QUERY_SCHED_STATUS"))
        return -1;

    union MESAPI__MISC misc;
    memset(&misc, 0, sizeof(misc));
    misc.header.type = MES_API_TYPE_SCHEDULER;
    misc.header.opcode = MES_SCH_API_MISC;
    misc.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    misc.opcode = MESAPI_MISC__CHANGE_CONFIG;
    misc.change_config.opcode = MESAPI_MISC__CHANGE_CONFIG_OPTION_LIMIT_SINGLE_PROCESS;
    misc.change_config.option.bits.limit_single_process = 0;
    if (mes_submit(&misc, sizeof(misc), offsetof(union MESAPI__MISC, api_status), "CHANGE_CONFIG"))
        return -1;

    /* Compute queue + self-test + adopt */
    mqd_build(CMP_MQD, CMP_RING, CMP_WB, CMP_EOP, 1, 6);
    union MESAPI__ADD_QUEUE add_cmp;
    memset(&add_cmp, 0, sizeof(add_cmp));
    add_cmp.header.type = MES_API_TYPE_SCHEDULER;
    add_cmp.header.opcode = MES_SCH_API_ADD_QUEUE;
    add_cmp.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    add_cmp.pipe_id = 0;
    add_cmp.queue_id = 0;
    add_cmp.doorbell_offset = 6;
    add_cmp.mqd_addr = VA(CMP_MQD);
    add_cmp.wptr_addr = VA(CMP_WB + 16);
    add_cmp.queue_type = MES_QUEUE_TYPE_COMPUTE;
    add_cmp.map_legacy_kq = 1;
    if (mes_submit(&add_cmp, sizeof(add_cmp), offsetof(union MESAPI__ADD_QUEUE, api_status), "ADD_QUEUE(compute)"))
        return -1;

    wr(SEG1(0x2040), 0xCAFEDEADu);
    vw(CMP_RING + 0, 0xC0017900u); vw(CMP_RING + 4, 0x40u); vw(CMP_RING + 8, 0xDEADBEEFu);
    vw(CMP_RING + 12, 0xC0033700u); vw(CMP_RING + 16, 0x00100500u);
    vw(CMP_RING + 20, (uint32_t)VA(TESTBUF));
    vw(CMP_RING + 24, (uint32_t)(VA(TESTBUF) >> 32));
    vw(CMP_RING + 28, 0xFEEDF00Du);
    vw(CMP_WB + 16, 8); vw(CMP_WB + 20, 0);
    db(6 * 4, 8);
    for (int step = 0; step < 1000; step++) {
        usleep(500);
        if (rd(SEG1(0x2040)) == 0xDEADBEEFu && vr(TESTBUF) == 0xFEEDF00Du)
            break;
    }
    uint32_t c_sc = rd(SEG1(0x2040)), c_tb = vr(TESTBUF);
    if (c_sc != 0xDEADBEEFu || c_tb != 0xFEEDF00Du) {
        fprintf(stderr, "phxwake_fast: compute test failed scratch=0x%08x tb=0x%08x\n", c_sc, c_tb);
        return -1;
    }
    uint64_t adopt_cmp[6] = {CMP_RING, 1024, CMP_WB, 6 * 4, 8, CMP_FENCE};
    kern_return_t kr = IOConnectCallScalarMethod(conn, SEL_DBG_ADOPTQ, adopt_cmp, 6, NULL, NULL);
    if (kr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: adopt compute failed kr=0x%08x\n", kr);
        return -1;
    }

    /* GFX queue + CSB + self-test + adopt */
    const unsigned ncsb = (unsigned)(sizeof(kCsbGfx11) / 4);
    for (unsigned idx = 0; idx < ncsb; idx++)
        vw(GFX_CSB + idx * 4, kCsbGfx11[idx]);
    wr(SEG1(0x988), (uint32_t)(MC(GFX_CSB) >> 32));
    wr(SEG1(0x987), (uint32_t)MC(GFX_CSB) & 0xfffffffcu);
    wr(SEG1(0x989), ncsb);
    vw(TESTBUF + 0x40, 0);
    wr(SEG0(0x1dfa), GFX_DB << 2);
    wr(SEG0(0x1dfb), 0x7f8);

    const uint64_t gring = MC(GFX_RING), rb = gring >> 8;
    const uint64_t rptr = MC(GFX_WB), wpoll = MC(GFX_WB + 16), gmqd = MC(GFX_MQD);
    struct { uint32_t off, val; } gmqd_entries[] = {
        {128, (uint32_t)gmqd & 0xfffffffcu}, {129, (uint32_t)(gmqd >> 32)},
        {162, 0x00000100u},
        {131, 0}, {134, 0}, {135, 0x00000a01u},
        {136, (uint32_t)rb}, {137, (uint32_t)(rb >> 32)},
        {139, (uint32_t)rptr & 0xfffffffcu}, {140, (uint32_t)(rptr >> 32) & 0xffffu},
        {141, (uint32_t)wpoll & 0xfffffffcu}, {142, (uint32_t)(wpoll >> 32) & 0xffffu},
        {145, 0x00a00000u | 10u | (8u << 8)},
        {143, (GFX_DB << 2) | (1u << 30)},
        {138, 0}, {149, 0}, {150, 0},
        {130, 1},
    };
    for (size_t idx = 0; idx < sizeof(gmqd_entries) / sizeof(gmqd_entries[0]); idx++)
        vw(GFX_MQD + gmqd_entries[idx].off * 4, gmqd_entries[idx].val);
    if (lnx_on("cpstart")) {
        wr(SEG0(0x1e4e), 7);
        wr(SEG0(0x1deb), 1);
    }

    union MESAPI__ADD_QUEUE add_gfx;
    memset(&add_gfx, 0, sizeof(add_gfx));
    add_gfx.header.type = MES_API_TYPE_SCHEDULER;
    add_gfx.header.opcode = MES_SCH_API_ADD_QUEUE;
    add_gfx.header.dwsize = API_FRAME_SIZE_IN_DWORDS;
    add_gfx.pipe_id = 0;
    add_gfx.queue_id = 0;
    add_gfx.doorbell_offset = GFX_DB;
    add_gfx.mqd_addr = gmqd;
    add_gfx.wptr_addr = wpoll;
    add_gfx.queue_type = MES_QUEUE_TYPE_GFX;
    add_gfx.map_legacy_kq = 1;
    if (mes_submit(&add_gfx, sizeof(add_gfx), offsetof(union MESAPI__ADD_QUEUE, api_status), "ADD_QUEUE(gfx)"))
        return -1;

    grbm_select(0, 0, 0, 0);
    wr(SEG1(0x2041), 0xCAFEDEADu);
    uint32_t gw = 0;
    for (unsigned idx = 0; idx < ncsb; idx++)
        vw(GFX_RING + gw++ * 4, kCsbGfx11[idx]);
    vw(GFX_RING + gw++ * 4, 0xC0017900u);
    vw(GFX_RING + gw++ * 4, 0x41u);
    vw(GFX_RING + gw++ * 4, 0xDEADBEEFu);
    vw(GFX_RING + gw++ * 4, 0xC0033700u);
    vw(GFX_RING + gw++ * 4, 0x00100500u);
    vw(GFX_RING + gw++ * 4, (uint32_t)MC(TESTBUF + 0x40));
    vw(GFX_RING + gw++ * 4, (uint32_t)(MC(TESTBUF + 0x40) >> 32));
    vw(GFX_RING + gw++ * 4, 0x6F7A6F7Au);
    vw(GFX_WB + 16, gw);
    vw(GFX_WB + 20, 0);
    db(GFX_DB * 4, gw);
    for (int step = 0; step < 1000; step++) {
        usleep(500);
        if (rd(SEG1(0x2041)) == 0xDEADBEEFu && vr(TESTBUF + 0x40) == 0x6F7A6F7Au)
            break;
    }
    uint32_t g_sc = rd(SEG1(0x2041)), g_tb = vr(TESTBUF + 0x40);
    if (g_sc != 0xDEADBEEFu || g_tb != 0x6F7A6F7Au) {
        fprintf(stderr, "phxwake_fast: gfx test failed scratch1=0x%08x tb=0x%08x\n", g_sc, g_tb);
        return -1;
    }
    uint64_t adopt_gfx[6] = {GFX_RING, GFX_RDW, GFX_WB, GFX_DB * 4, gw, GFX_FENCE | 1ull};
    kr = IOConnectCallScalarMethod(conn, SEL_DBG_ADOPTQ, adopt_gfx, 6, NULL, NULL);
    if (kr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: adopt gfx failed kr=0x%08x\n", kr);
        return -1;
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) {
        fprintf(stderr, "usage: phxwake_fast selftest | probe | wake [gpu_dir] | boot [gpu_dir]\n");
        return 2;
    }
    (void)setpriority(PRIO_PROCESS, 0, -20);

    if (!strcmp(argv[1], "selftest")) {
        /* 纯离线静态校验：不连接驱动、不触碰硬件 */
        uint32_t off = 0, cap = 0;
        static const uint32_t expected_types[17] = {2, 1, 4, 8, 71, 72, 33, 34, 81, 82, 68, 69, 20, 21, 26, 48, 25};
        for (size_t idx = 0; idx < 17; idx++) {
            if (!fw_slot_for_type(expected_types[idx], &off, &cap) || cap == 0) {
                fprintf(stderr, "selftest FAIL: missing slot for fwtype %u\n", expected_types[idx]);
                return 1;
            }
        }
        if (sizeof(kCsbGfx11) == 0 || sizeof(kCsbGfx11) > 0x2000u) {
            fprintf(stderr, "selftest FAIL: unexpected CSB size %zu\n", sizeof(kCsbGfx11));
            return 1;
        }
        if (SEG1(0x900) != 0xA900u) {
            fprintf(stderr, "selftest FAIL: GRBM_GFX_CNTL offset mismatch 0x%x\n", SEG1(0x900));
            return 1;
        }
        printf("phxwake_fast selftest PASS (17 fw slots, csb=%lu dw)\n",
               (unsigned long)(sizeof(kCsbGfx11) / 4));
        return 0;
    }

    if (open_kext() != 0)
        return 1;

    bool accel_ok = has_nmxaccel();
    uint32_t grbm0 = 0;
    kern_return_t gkr = rd_abs_kr(0x2004, &grbm0);
    if (!strcmp(argv[1], "probe")) {
        if (gkr != KERN_SUCCESS) {
            printf("probe: chip=%s build=%llu nmxaccel=%d grbm=unreadable(kr=0x%08x) hdp=0x%x fb_mc=0x%llx fb_size=0x%llx fb_pa=0x%llx\n",
                   kext_chip, (unsigned long long)kext_build, accel_ok ? 1 : 0, gkr, hdp_flush_dword,
                   (unsigned long long)kext_fb_mc, (unsigned long long)kext_fb_size, (unsigned long long)kext_fb_phys);
            IOServiceClose(conn);
            return 12;
        }
        printf("probe: chip=%s build=%llu nmxaccel=%d grbm=0x%08x hdp=0x%x fb_mc=0x%llx fb_size=0x%llx fb_pa=0x%llx\n",
               kext_chip, (unsigned long long)kext_build, accel_ok ? 1 : 0, grbm0, hdp_flush_dword,
               (unsigned long long)kext_fb_mc, (unsigned long long)kext_fb_size, (unsigned long long)kext_fb_phys);
        IOServiceClose(conn);
        return (grbm0 == 0x00000000u) ? 0 : 10;
    }

    bool is_wake = (strcmp(argv[1], "wake") == 0);
    bool is_boot = (strcmp(argv[1], "boot") == 0);
    if (!is_wake && !is_boot) {
        fprintf(stderr, "unknown command '%s'\n", argv[1]);
        IOServiceClose(conn);
        return 2;
    }

    if (is_wake && !accel_ok) {
        printf("no accelerator: nothing to do\n");
        IOServiceClose(conn);
        return 11;
    }
    if (is_boot && accel_ok) {
        printf("boot: NMXAccel already running, refusing bring-up\n");
        IOServiceClose(conn);
        return 13;
    }

    if (geteuid() != 0 || gkr != KERN_SUCCESS) {
        fprintf(stderr, "phxwake_fast: cannot read GRBM_STATUS (euid=%u kr=0x%08x)\n",
                (unsigned)geteuid(), gkr);
        IOServiceClose(conn);
        return 12;
    }

    if (grbm0 != 0x00000000u) {
        printf("GPU still up (GRBM_STATUS 0x%08x): nothing to do\n", grbm0);
        IOServiceClose(conn);
        return 10;
    }

    const char *gpu_dir = (argc >= 3) ? argv[2] : strixarc_home_dir();
    double t_start = mono_ms();

    if (step_psp_and_smu(gpu_dir) != 0) {
        IOServiceClose(conn);
        return 3;
    }
    double t_psp = mono_ms();

    /* full.sh doorbells & CP unhalt */
    wr_abs(0xDE0, 1);
    wr_abs(0xA802, 0);
    wr_abs(0xA803, 0x01000000u);

    uint32_t fb_off = rd(SEG0(0x15a7)) & 0xffffffu;
    if (!fb_off) {
        fprintf(stderr, "phxwake_fast: GCMC_VM_FB_OFFSET reads 0 after SMU\n");
        IOServiceClose(conn);
        return 4;
    }
    fb_pa = (uint64_t)fb_off << 24;

    if (step_gart_fast() != 0) {
        IOServiceClose(conn);
        return 4;
    }
    double t_gart = mono_ms();

    step_mes_start();
    double t_mes = mono_ms();

    if (step_queues_and_adopt() != 0) {
        IOServiceClose(conn);
        return 5;
    }
    double t_end = mono_ms();

    uint32_t grbm_end = 0;
    kern_return_t ekr = rd_abs_kr(0x2004, &grbm_end);
    if (ekr != KERN_SUCCESS || grbm_end == 0x00000000u || grbm_end == 0xffffffffu) {
        fprintf(stderr, "phxwake_fast: post-wake GRBM_STATUS invalid (kr=0x%08x grbm=0x%08x)\n", ekr, grbm_end);
        IOServiceClose(conn);
        return 6;
    }
    printf("phxwake_fast%s: ok (psp+smu=%.0fms gart=%.0fms mes=%.0fms queues=%.0fms total=%.0fms grbm=0x%08x)\n",
           is_boot ? "(boot)" : "",
           t_psp - t_start, t_gart - t_psp, t_mes - t_gart, t_end - t_mes, t_end - t_start, grbm_end);
    IOServiceClose(conn);
    return 0;
}
