//
//  PhxBringup.cpp — Phoenix (Radeon 780M, 1002:1900) bring-up kext, step E1.
//
//  Publishes the service the RADV Darwin backend opens (class PhxBringup, user client type 'N48N')
//  and answers ABI v1 selectors 0..8 with the same rules as Mesa's in-process mock kext
//  (src/amd/common/darwin/ac_darwin_mock.c): buffers are kernel/user shared system memory,
//  GPU VA mappings are bookkeeping only, and Submit retires at once without touching the GPU.
//  E1 proves the IOKit transport end to end; E3/E4 put the GPU behind the same calls.
//
//  Boot-arg -phxbringupoff disables it. ReadRegs (MMIO read) is root-only; nothing else touches hardware.
//

#include <IOKit/IOService.h>
#include <IOKit/IOUserClient.h>
#include <IOKit/IOLib.h>
#include <IOKit/IOLocks.h>
#include <IOKit/IOBufferMemoryDescriptor.h>
#include <IOKit/pci/IOPCIDevice.h>
#include <IOKit/acpi/IOACPIPlatformDevice.h>
#include <libkern/OSAtomic.h>
#include <libkern/c++/OSString.h>
#include <pexpert/pexpert.h>
#include <sys/sysctl.h>
#include <kern/clock.h>
#include <kern/thread.h>
#include <kern/sched_prim.h>
#include <mach/vm_param.h>
#include <stddef.h>

#include "PhxNativeABI.h"
#include "rdna3_chip.h"
#include "vcn_v4_0_5.h"

// Newer upstream clang (seen with 23.1) lowers the static destructors (the OSMetaClass objects) to a __cxa_atexit
// registration on Darwin even under -mkernel/-fapple-kext, and the kernel exports no __cxa_atexit: such a kext would
// not link at load. Apple's clang puts them in __mod_term_func instead. Keep that behaviour here: record what gets
// registered and run it, newest first, from our own __mod_term_func entry when the kext is unloaded.
extern "C" {
static void (*gAtexitFn[8])(void *);
static void *gAtexitArg[8];
static unsigned gAtexitN;
__attribute__((visibility("hidden"))) int __cxa_atexit(void (*fn)(void *), void *arg, void *) {
    if (gAtexitN >= 8)
        return -1;
    gAtexitFn[gAtexitN] = fn;
    gAtexitArg[gAtexitN++] = arg;
    return 0;
}
static void phxRunAtexit() {
    while (gAtexitN) {
        gAtexitN--;
        gAtexitFn[gAtexitN](gAtexitArg[gAtexitN]);
    }
}
__attribute__((used, section("__DATA,__mod_term_func,mod_term_funcs"))) static void (*const gPhxTerm)() = phxRunAtexit;
}

extern "C" int proc_selfpid(void);
extern "C" int cpu_number(void);
extern "C" void mp_rendezvous_no_intrs(void (*action_func)(void *), void *arg);

#define PHX_KEXT_BUILD 83u

// One-shot capture, off by default. No MMIO writes or GPU packet changes.
// State: 0 idle, 1 armed, 2 copying, 3 ready, 4 reading, 5 configuring.
// Capture is bounded to 8 IBs, 2048 dwords each, at most two levels of indirect buffers.
static volatile UInt32 gIbState;
static int gIbPid;
static int gIbFilterDw = 168;
static int gIbArmedDw = 168;   // frozen while armed/copying
struct PhxCapturedIb {
    uint64_t va;
    uint32_t requestedDw, copiedDw, depth, parent, flags, reserved;
    uint32_t data[2048];
};
struct PhxIbCapture {
    uint32_t magic, version, pid, count;
    uint64_t seq, at;
    uint32_t submitStatus, totalDw, reserved[2];
    PhxCapturedIb ib[8];
};
static PhxIbCapture gIbCapture;
static int phxgpu_capture_sysctl SYSCTL_HANDLER_ARGS;
static int phxgpu_ib_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_INT(_debug, OID_AUTO, phxgpu_capture_dw, CTLFLAG_RW | CTLFLAG_LOCKED | CTLFLAG_KERN, &gIbFilterDw, 0,
           "one-shot GFX capture: total top-level IB dwords to match; 0 matches any length");
SYSCTL_PROC(_debug, OID_AUTO, phxgpu_capture, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED | CTLFLAG_KERN, nullptr, 0,
            phxgpu_capture_sysctl, "I", "read state 0=idle 1=armed 2=copying 3=ready; write PID to arm, 0 to discard");
SYSCTL_PROC(_debug, OID_AUTO, phxgpu_ib, CTLTYPE_OPAQUE | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0,
            phxgpu_ib_sysctl, "S", "captured PM4 IB snapshot (PIBC v1), no live GPU reads");

// build 46: debug.phxalloc (read, text): every refused client allocation / mapping / submission, by reason, the last
// one (pid, size, pool used/cap) and per-pool high-water marks across all clients. Counting only: no limit changed.
enum { kAfVram, kAfGtt, kAfBoSlots, kAfBoMem, kAfHostCap, kAfHostPrep, kAfMapSlots, kAfVmMap, kAfSubmitBusy, kAfN };
static const char *const kAfName[kAfN] = { "vram_full", "gtt_full", "bo_handles", "bo_kalloc", "host_cap",
                                           "host_prepare", "map_slots", "vm_map", "submit_busy" };
static volatile SInt64 gAfCnt[kAfN];
static char gAfLast[200] = "none";
static volatile SInt64 gAfPeak[7];   // vis, hi, gtt, host bytes; map slots; BO handle high-water
static const char *const kAfPeakName[7] = { "vis", "hi", "gtt", "host", "maps", "bo_hwm", "pt_pages" };
static void afPeak(int i, uint64_t v) {
    SInt64 o;
    while ((o = gAfPeak[i]) < static_cast<SInt64>(v) &&
           !OSCompareAndSwap64(static_cast<UInt64>(o), static_cast<UInt64>(v), &gAfPeak[i])) {}
}
static void afFail(int why, uint64_t size, uint64_t used, uint64_t cap, int err);
static volatile SInt64 gHostImportRo;   // build 50: host imports wired read-only (debug.phxhost_ro)

// debug.phxbos_flush: how a client's BOs are made coherent around each submission and each completed wait.
// 2 = clflush every line (the bring-up way), 1 = clflushopt (the same lines, pipelined), 0 = none (the GPU maps system
// memory snooped, kPteSysFlags). With clflush, WindowServer spent ~73% of its CPU here and composited ~13 fps; with
// none, 41 fps and no artifacts (2026-10-20), hence the default.
// build 43: MMHUB flushes while VCN is adopted that went without the hub semaphore / without an ack
static volatile SInt32 gVcnSemMiss, gVcnAckMiss, gVcnSemLogged;
SYSCTL_INT(_debug, OID_AUTO, phxvcn_sem_miss, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gVcnSemMiss, 0,
           "MMHUB TLB flushes done without the ENG17 semaphore");
SYSCTL_INT(_debug, OID_AUTO, phxvcn_ack_miss, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gVcnAckMiss, 0,
           "MMHUB TLB flushes not acked within 1 ms");
// build 55: a client that goes away with work still on the GPU. Its buffers are released only after the GPU is past its
// last submission and its page tables are cleared (2026-11-17 18:19: they were released first, the GPU kept writing
// through the old tables into freed pages, and one of them had become a page table: "PTE Corruption" panic).
static volatile SInt32 gCloseWaits, gCloseTimeouts, gBoFreeStale;
SYSCTL_INT(_debug, OID_AUTO, phxclose_waits, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gCloseWaits, 0,
           "build 55: client contexts released that still had GPU work in flight (waited for it first)");
SYSCTL_INT(_debug, OID_AUTO, phxclose_timeouts, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gCloseTimeouts, 0,
           "build 55: of those, the GPU was not done within ~2 s (tables cleared and flushed before the buffers went)");
SYSCTL_INT(_debug, OID_AUTO, phxbofree_stale, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gBoFreeStale, 0,
           "build 55: buffers freed while still GPU-mapped (their mappings were taken out of the tables first)");
// build 44: VCN jobs clients put on the ring since boot - a player decoding on VCN makes it grow, without root
static volatile SInt32 gVcnJobs;
SYSCTL_INT(_debug, OID_AUTO, phxvcn_jobs, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gVcnJobs, 0,
           "VCN jobs submitted by clients since boot");
static SInt64 gVcnBar0Skips = 0;
SYSCTL_QUAD(_debug, OID_AUTO, phxvcn_bar0_skips, CTLFLAG_RD | CTLFLAG_LOCKED, &gVcnBar0Skips,
            "build 82: VCN idle BAR0 fence reads skipped by using cached sequence");
// build 66: VideoToolbox answers "is there a VP9 hardware decoder" from Apple's AppleGVAVPXDecoder.bundle, whose
// dependency is the IOGVAXDecode key under a Metal device's accelerator (VTCopyRenderIDArrayForIORegistryKey searches
// NMXAccel and its children). WebKit's GPU process asks once per Safari session, before our Metal driver - and with
// it the StrixVCN decoders - is loaded, so without the key Safari never offers VP9 (no 1440p/2160p/HDR on YouTube).
// The key is published on NMXAccel while the VCN ring is adopted; debug.phxvcn_gvax=0 withdraws it at once.
static volatile SInt32 gVcnUp;
static int gGvaxWanted = 1;
static int gGvaxShown;
static int gGvaEncWanted = 1;
static int gGvaEncShown;
static IOLock *gGvaxLock;
static IONotifier *gGvaxNotifier;
static int phxvcn_gvax_sysctl SYSCTL_HANDLER_ARGS;
static int phxvcn_gva_enc_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_PROC(_debug, OID_AUTO, phxvcn_gvax, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxvcn_gvax_sysctl, "I",
            "build 66: 1 (default) = publish IOGVAXDecode on NMXAccel while VCN is up (Safari/VideoToolbox then see VP9 "
            "hardware decode); 0 = withdraw it now");
SYSCTL_INT(_debug, OID_AUTO, phxvcn_gvax_shown, CTLFLAG_RD | CTLFLAG_LOCKED, &gGvaxShown, 0,
           "build 66: NMXAccel instances carrying IOGVAXDecode now");
SYSCTL_PROC(_debug, OID_AUTO, phxvcn_gva_enc, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxvcn_gva_enc_sysctl, "I",
            "build 80: 1 (default) = publish IOGVACodec and IOGVAHEVCEncode on NMXAccel while VCN is up; 0 = withdraw them");
SYSCTL_INT(_debug, OID_AUTO, phxvcn_gva_enc_shown, CTLFLAG_RD | CTLFLAG_LOCKED, &gGvaEncShown, 0,
           "build 80: NMXAccel instances carrying IOGVACodec and IOGVAHEVCEncode now");

static void phxGvaxSet(IOService *accelService, bool enabled) {
    if (enabled)
        accelService->setProperty("IOGVAXDecode", 1ull, 32);
    else
        accelService->removeProperty("IOGVAXDecode");
}

static void phxGvaEncSet(IOService *accelService, bool enabled) {
    if (enabled) {
        OSString *codecName = OSString::withCString("StrixVCN");
        if (codecName) {
            accelService->setProperty("IOGVACodec", codecName);
            codecName->release();
        }
        OSString *hevcEncodeFlag = OSString::withCString("0");
        if (hevcEncodeFlag) {
            accelService->setProperty("IOGVAHEVCEncode", hevcEncodeFlag);
            hevcEncodeFlag->release();
        }
    } else {
        accelService->removeProperty("IOGVACodec");
        accelService->removeProperty("IOGVAHEVCEncode");
    }
}

static void phxGvaxApply() {
    if (!gGvaxLock)
        return;
    IOLockLock(gGvaxLock);
    const bool decodeEnabled = (gVcnUp != 0) && (gGvaxWanted != 0);
    const bool encodeEnabled = (gVcnUp != 0) && (gGvaEncWanted != 0);
    int matchedCount = 0;
    if (OSDictionary *matchingDict = IOService::serviceMatching("NMXAccel")) {
        if (OSIterator *serviceIter = IOService::getMatchingServices(matchingDict)) {
            while (OSObject *entryObj = serviceIter->getNextObject()) {
                if (IOService *accelService = OSDynamicCast(IOService, entryObj)) {
                    phxGvaxSet(accelService, decodeEnabled);
                    phxGvaEncSet(accelService, encodeEnabled);
                    matchedCount++;
                }
            }
            serviceIter->release();
        }
        matchingDict->release();
    }
    gGvaxShown = decodeEnabled ? matchedCount : 0;
    gGvaEncShown = encodeEnabled ? matchedCount : 0;
    IOLockUnlock(gGvaxLock);
    IOLog("PhxBringup: IOGVAXDecode=%s IOGVACodec/IOGVAHEVCEncode=%s on %d NMXAccel\n",
          decodeEnabled ? "published" : "withdrawn",
          encodeEnabled ? "published" : "withdrawn",
          matchedCount);
}

static bool phxGvaxPublished(void *, void *, IOService *accelService, IONotifier *) {
    if (!gGvaxLock || !accelService)
        return true;
    IOLockLock(gGvaxLock);
    const bool decodeEnabled = (gVcnUp != 0) && (gGvaxWanted != 0);
    const bool encodeEnabled = (gVcnUp != 0) && (gGvaEncWanted != 0);
    if (decodeEnabled) {
        phxGvaxSet(accelService, true);
        gGvaxShown++;
    }
    if (encodeEnabled) {
        phxGvaEncSet(accelService, true);
        gGvaEncShown++;
    }
    IOLockUnlock(gGvaxLock);
    if (decodeEnabled || encodeEnabled)
        IOLog("PhxBringup: published GVA keys (decode=%d enc=%d) on a newly registered NMXAccel\n",
              decodeEnabled ? 1 : 0, encodeEnabled ? 1 : 0);
    return true;
}

static int phxvcn_gvax_sysctl SYSCTL_HANDLER_ARGS {
    int wantedValue = gGvaxWanted;
    int statusCode = sysctl_handle_int(oidp, &wantedValue, 0, req);
    if (statusCode || !req->newptr)
        return statusCode;
    if (wantedValue != 0 && wantedValue != 1)
        return EINVAL;
    gGvaxWanted = wantedValue;
    phxGvaxApply();
    return 0;
}

static int phxvcn_gva_enc_sysctl SYSCTL_HANDLER_ARGS {
    int wantedValue = gGvaEncWanted;
    int statusCode = sysctl_handle_int(oidp, &wantedValue, 0, req);
    if (statusCode || !req->newptr)
        return statusCode;
    gGvaEncWanted = (wantedValue != 0) ? 1 : 0;
    phxGvaxApply();
    return 0;
}

// build 67: one hung VCN job (2026-11-20 17:59, Safari) froze gpuRetired(), so no hardware VMID could be lent again and
// every process that needed one (Finder, Clash Verge's WebKit, Terminal...) waited 2 s inside gpuLock and lost its device.
// A VCN job unfinished after 3 s is now a hung engine: its queue is wedged (no new VCN jobs, StrixVCN decodes in software),
// its entries stop holding back gpuRetired() and the clients' waits, and the VMIDs it ran in are never lent again.
static char gVcnHungInfo[384] = "none";
static volatile SInt32 gVcnHungN;
SYSCTL_STRING(_debug, OID_AUTO, phxvcn_hung, CTLFLAG_RD | CTLFLAG_LOCKED, gVcnHungInfo, sizeof(gVcnHungInfo),
              "build 67: when VCN was declared hung, its oldest job, and the MMHUB fault / VCN ring registers then");
SYSCTL_INT(_debug, OID_AUTO, phxvcn_hung_n, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gVcnHungN, 0,
           "build 67: times VCN was declared hung since boot");
// build 67: waits for a hardware VMID / ring space now release gpuLock between tries (they spun inside it for up to 2 s)
static volatile SInt64 gVmBindWaits, gVmBindTimeouts, gRingWaits;
SYSCTL_QUAD(_debug, OID_AUTO, phxvmbind_waits, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gVmBindWaits,
            "build 67: submissions that found no hardware VMID free at once");
SYSCTL_QUAD(_debug, OID_AUTO, phxvmbind_timeouts, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gVmBindTimeouts,
            "build 67: submissions refused after 2 s without a hardware VMID");
SYSCTL_QUAD(_debug, OID_AUTO, phxring_waits, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gRingWaits,
            "build 67: submissions that waited for ring space or a history slot");
// build 67: RADV's sync provider takes "seq N done" to mean every seq below N is done (_wait_generic raises one watermark
// to N), but the three queues share one sequence and finish out of order. A wait now answers done only once the target and
// every earlier submission of the same client have finished; these count the waits that answer differed from build 66's.
static volatile SInt64 gWaitFifo, gWaitFifoVcn;
SYSCTL_QUAD(_debug, OID_AUTO, phxwait_fifo, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gWaitFifo,
            "build 67: waits whose target was done while an earlier submission of the same client was still running");
SYSCTL_QUAD(_debug, OID_AUTO, phxwait_fifo_vcn, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gWaitFifoVcn,
            "build 67: of those, waits held back by a running VCN job");
static volatile SInt32 gSleepCount = 0, gWakeCount = 0;
static volatile SInt32 gPowerPauseCount = 0, gPowerResumeCount = 0;
static volatile int gSuspendedMask = 0;
SYSCTL_INT(_debug, OID_AUTO, phx_sleep_count, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gSleepCount, 0,
           "build 68: system sleep transitions handled by PhxBringup");
SYSCTL_INT(_debug, OID_AUTO, phx_wake_count, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gWakeCount, 0,
           "build 68: system wake transitions handled by PhxBringup");
SYSCTL_INT(_debug, OID_AUTO, phx_power_pauses, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gPowerPauseCount, 0,
           "build 69: power/gov timer pauses on system sleep");
SYSCTL_INT(_debug, OID_AUTO, phx_power_resumes, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gPowerResumeCount, 0,
           "build 69: power/gov timer resumes after system wake");
SYSCTL_INT(_debug, OID_AUTO, phx_suspended, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gSuspendedMask, 0,
           "build 68: suspended mask (bit 0 = gfx/compute held, bit 1 = vcn held)");
static int phx_vcn_resume_abort_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_PROC(_debug, OID_AUTO, phx_vcn_resume_abort, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_vcn_resume_abort_sysctl, "I",
            "build 68: write 1 if VCN re-bringup fails after wake, releasing waiting VCN clients");
static int gBosFlush = 0;
static volatile SInt64 gBosFlushBytes;
SYSCTL_INT(_debug, OID_AUTO, phxbos_flush, CTLFLAG_RW | CTLFLAG_LOCKED, &gBosFlush, 0,
           "BO cache maintenance per submit/wait: 0 none, 1 clflushopt, 2 clflush");
SYSCTL_QUAD(_debug, OID_AUTO, phxbos_flush_bytes, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gBosFlushBytes,
            "bytes of BOs flushed from the CPU caches");
SYSCTL_QUAD(_debug, OID_AUTO, phxhost_ro, CTLFLAG_RD | CTLFLAG_LOCKED, (SInt64 *)&gHostImportRo,
            "build 50: host imports wired read-only (read-only mappings of other processes' surfaces)");
// Scan-out copies by SDMA (build 36): debug.phxscanout_verify checks 32 pixels of each copied frame against its source
// before the flip (a mismatch puts the firmware's frame back and turns GPU copies off until reboot).
static int gScanoutVerify = 1;
SYSCTL_INT(_debug, OID_AUTO, phxscanout_verify, CTLFLAG_RW | CTLFLAG_LOCKED, &gScanoutVerify, 0,
           "1 = check 32 pixels of every SDMA-copied frame before it is flipped to");
static int gScanoutTriple = 1;
SYSCTL_INT(_debug, OID_AUTO, phxscanout_triple, CTLFLAG_RW | CTLFLAG_LOCKED, &gScanoutTriple, 0,
           "build 71: 1 = triple-buffered scan-out using EARLIEST_INUSE (skip SURFACE_FLIP_PENDING wait), 0 = legacy double buffer");
static SInt64 gScanoutCopies, gScanoutUsSum, gScanoutBusy, gScanoutMismatch, gScanoutMoving, gScanoutGpuWaitUs, gScanoutGpuLate;
static SInt64 gScanoutLateOk, gScanoutRecoveries;
static SInt64 gScanoutTripleHits, gScanoutFlipWaitUs, gScanoutPidWaits;
static SInt64 gScanoutP1Copies, gScanoutP1Busy;
static volatile uint32_t gHdmiReqSeq = 0;
static volatile uint32_t gHdmiSwitching = 0;
static SInt64 gVaMaps, gVaUnmaps, gVaUsSum;
static char gScanoutLastBad[96] = "none";
static char gScanoutState[96] = "not used yet";
static char gScanoutP1State[96] = "not used yet";
SYSCTL_STRING(_debug, OID_AUTO, phxscanout_state, CTLFLAG_RD | CTLFLAG_LOCKED, gScanoutState, sizeof(gScanoutState),
              "scan-out copies: on, or why they are off");
SYSCTL_STRING(_debug, OID_AUTO, phxscanout_p1_state, CTLFLAG_RD | CTLFLAG_LOCKED, gScanoutP1State, sizeof(gScanoutP1State),
              "pipe 1 scan-out copies: on, or why they are off");
class PhxBringup;
static PhxBringup *gBringup;
static int gScanoutSelftestRes;   // 0 not run, 1 passed, 2 wrong data, 3 timed out, 4 not set up
static int phxscanout_selftest_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_PROC(_debug, OID_AUTO, phxscanout_selftest, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phxscanout_selftest_sysctl, "I",
            "write 1: SDMA copies 1 MiB of system RAM into the carve-out; reads 1 passed, 2 wrong data, 3 timed out, 4 not set up");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_copies, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutCopies, "frames SDMA copied and the display flipped to");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_us_sum, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutUsSum, "microseconds those copies took, call to flip");
// debug.phxdmcub (read, binary: sysctl -b): what the firmware left DMCUB, for 120 Hz (a link retrain at HBR3 goes through
// DMCUB's VBIOS command tables, as Linux's DC does it). Read-only: 'DMCB', the DMU register block 0x3580..0x36ff, and
// 1 MiB of the carve-out from DMCUB's region 4 (its inbox) on, which holds the windows of its firmware, trace buffer and
// state (the GOP left them at the top of VRAM).
static int phxdmcub_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_PROC(_debug, OID_AUTO, phxdmcub, CTLTYPE_OPAQUE | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxdmcub_sysctl, "S",
            "DMCUB snapshot: 'DMCB', DMU registers 0x3580..0x36ff, 1 MiB of its carve-out windows");
// build 45: debug.phxgpu_prof (read, binary: sysctl -b): a lock-free snapshot of every queue's outstanding submissions
// (sequence, mach time put on the ring, submitting pid, IB dwords) and its fence. A user-space poller sees each fence
// pass each sequence and attributes GPU time per process. Bookkeeping only: nothing new goes to the GPU.
static int phxgpu_prof_sysctl SYSCTL_HANDLER_ARGS;
static int phxalloc_sysctl SYSCTL_HANDLER_ARGS;
SYSCTL_PROC(_debug, OID_AUTO, phxalloc, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxalloc_sysctl, "A",
            "refused client allocations/mappings/submits by reason, the last one, and pool high-water marks");
SYSCTL_PROC(_debug, OID_AUTO, phxgpu_prof, CTLTYPE_OPAQUE | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxgpu_prof_sysctl, "S",
            "GPU queue snapshot: 'GPRF', per queue fence + outstanding {seq, submit abs time, pid, IB dwords}");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_moving, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutMoving,
            "frames dropped because the source still changed after the copy (the GPU still drawing it)");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_gpuwait_us, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutGpuWaitUs,
            "microseconds frames waited for the GPU work submitted before them, summed");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_gpulate, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutGpuLate,
            "frames copied although the GPU work before them had not finished in 50 ms");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_mismatch, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutMismatch,
            "frames dropped because a checked pixel differed from the source (8 in a row turn GPU copies off)");
SYSCTL_STRING(_debug, OID_AUTO, phxscanout_lastbad, CTLFLAG_RD | CTLFLAG_LOCKED, gScanoutLastBad, sizeof(gScanoutLastBad),
              "the last pixel that differed: offset, copied, source");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_busy, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutBusy, "frames skipped: the previous flip had not landed yet");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_late_ok, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutLateOk,
            "build 69: SDMA copies confirmed done on fence recheck after a long stall/preemption");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_recoveries, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutRecoveries,
            "build 69: SDMA0 soft-reset recoveries triggered after genuine copy timeouts");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_triple_hits, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutTripleHits,
            "build 71: frames that bypassed SURFACE_FLIP_PENDING via the 3rd scan-out buffer");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_flipwait_us, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutFlipWaitUs,
            "build 71: microseconds spent waiting for SURFACE_FLIP_PENDING, summed");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_pid_waits, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutPidWaits,
            "build 71: scan-out GPU waits filtered by explicit WindowServer PID (PSA3)");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_p1_copies, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutP1Copies,
            "build 77: pipe 1 frames SDMA copied and flipped");
SYSCTL_QUAD(_debug, OID_AUTO, phxscanout_p1_busy, CTLFLAG_RD | CTLFLAG_LOCKED, &gScanoutP1Busy,
            "build 77: pipe 1 frames skipped while previous flip was pending");
SYSCTL_INT(_debug, OID_AUTO, phx_hdmi_req_seq, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gHdmiReqSeq, 0,
           "build 78: HDMI physical mode request sequence");
SYSCTL_INT(_debug, OID_AUTO, phx_hdmi_switching, CTLFLAG_RD | CTLFLAG_LOCKED, (int *)&gHdmiSwitching, 0,
           "build 78: 1 while pipe 1 HDMI physical mode switch is active");
SYSCTL_QUAD(_debug, OID_AUTO, phxva_maps, CTLFLAG_RD | CTLFLAG_LOCKED, &gVaMaps,
            "build 72: GPUVM map operations completed outside gpuLock/client->lock");
SYSCTL_QUAD(_debug, OID_AUTO, phxva_unmaps, CTLFLAG_RD | CTLFLAG_LOCKED, &gVaUnmaps,
            "build 72: GPUVM unmap operations completed outside gpuLock/client->lock");
SYSCTL_QUAD(_debug, OID_AUTO, phxva_us_sum, CTLFLAG_RD | CTLFLAG_LOCKED, &gVaUsSum,
            "build 72: total microseconds spent in GPUVM map/unmap operations");
static int phxpower_sysctl SYSCTL_HANDLER_ARGS;
static int phxcppc_sysctl SYSCTL_HANDLER_ARGS;
static int phxcppc_enable_sysctl SYSCTL_HANDLER_ARGS;
static int phxcppc_mhz_sysctl SYSCTL_HANDLER_ARGS;
static int phxcppc_epp_sysctl SYSCTL_HANDLER_ARGS;
static int phxcppc_boost_epp_sysctl SYSCTL_HANDLER_ARGS;
static SInt64 gPhxCppcBoostN;
static int phxcpu_mode_sysctl SYSCTL_HANDLER_ARGS;
static int phxcpu_epp_sysctl SYSCTL_HANDLER_ARGS;
static int phxalib_sysctl SYSCTL_HANDLER_ARGS;
static char gAlibStatus[192] = "never called";
static int phxpm_sysctl SYSCTL_HANDLER_ARGS;
static int phxpm_table_sysctl SYSCTL_HANDLER_ARGS;
static char gPmStatus[192] = "never read";
static int phxsmu_features_sysctl SYSCTL_HANDLER_ARGS;
static int phxgfx_max_sysctl SYSCTL_HANDLER_ARGS;
static char gGfxStatus[160] = "never set";
static int phxgfx_gov_sysctl SYSCTL_HANDLER_ARGS;
static char gGovStatus[224] = "not started";
static int phxgfx_min_sysctl SYSCTL_HANDLER_ARGS;
static int phxboost_gfx_min_sysctl SYSCTL_HANDLER_ARGS;
static int phxboost_min_frames_sysctl SYSCTL_HANDLER_ARGS;
static int phxboost_min_wait_us_sysctl SYSCTL_HANDLER_ARGS;
static int phxboost_hold_ms_sysctl SYSCTL_HANDLER_ARGS;
static int phxboost_filter_sysctl SYSCTL_HANDLER_ARGS;
static int phx_bg_inflight_cap_sysctl SYSCTL_HANDLER_ARGS;
static int phx_wait_spin_us_sysctl SYSCTL_HANDLER_ARGS;
static int phx_wait_sleep_us_sysctl SYSCTL_HANDLER_ARGS;
static int phx_bo_nc_sysctl SYSCTL_HANDLER_ARGS;
static int phx_wb_fence_sysctl SYSCTL_HANDLER_ARGS;
static int phx_wb_fence_status_sysctl SYSCTL_HANDLER_ARGS;
static int phx_vbl_gate_us_sysctl SYSCTL_HANDLER_ARGS;
static int phx_bg_hard_ms_sysctl SYSCTL_HANDLER_ARGS;
static int phx_dvfs_auto_sysctl SYSCTL_HANDLER_ARGS;
static int phx_dvfs_status_sysctl SYSCTL_HANDLER_ARGS;
static int phx_dvfs_t2_wait_us_sysctl SYSCTL_HANDLER_ARGS;
static int phx_dvfs_t2_dw_sysctl SYSCTL_HANDLER_ARGS;
static volatile int gBoostActive = 0;
static int gGfxMinManual = 0;
static int gBoostGfxMin = 1600;
static int gBoostGfxCur = 0;
static int gBoostGfxErr = 0;
static int gBoostGfxDisabled = 0;
static int gBoostGfxLoggedErr = 0;
static int gBoostMinFrames = 6;
static int gBoostMinWaitUs = 800;
static int gBoostHoldMs = 400;
static int gDvfsAuto = 1;
static int gDvfsTier2WaitUs = 2800;
static int gDvfsTier2Dw = 2500;
static volatile int gDvfsUiTier = 0;
static volatile int gDvfsTier3Active = 0;
static volatile int gDvfsLastRecordedTier = 0;
static volatile int gDvfsGfxMaxCur = 0;
static volatile int gDvfsGfxMaxNeedRestore = 0;
static volatile uint32_t gDvfsWsDwEma = 0;
static volatile uint64_t gDvfsLastWsGfxAbs = 0;
static volatile uint64_t gDvfsLastNonWsAbs = 0;
static volatile uint64_t gDvfsTier2UntilAbs = 0;
static volatile uint64_t gDvfsTier3UntilAbs = 0;
static SInt64 gDvfsTierHits[4] = { 1, 0, 0, 0 };
static SInt64 gDvfsWinNonWsSubmits = 0;
static SInt64 gDvfsWinNonWsDwords = 0;
static SInt64 gDvfsWinWsSubmits = 0;
static SInt64 gDvfsWinWsDwords = 0;
static volatile int gDvfsPollArmed = 0;
static thread_call_t gDvfsPollCall = nullptr;
static uint32_t gDvfsNonWsBusyMask = 0;
static uint32_t gDvfsNonWsDomMask = 0;
static uint32_t gDvfsNonWsRunTicks = 0;
static uint32_t gDvfsPollIdleTicks = 0;
static volatile int gBoostRingResetPending = 0;
static SInt64 gBoostFilteredFps = 0;
static SInt64 gBoostFilteredWait = 0;
static SInt64 gBoostPressureHits = 0;
static IOLock *gGfxMinLock = nullptr;
static volatile UInt32 gGfxMinPaused = 0;
static int32_t gWsPid = 0;
static int gBgInflightCap = 1;
static SInt64 gBgThrottled = 0;
static SInt64 gBgWaitUs = 0;
static int gWaitSpinUs = 100;
static int gWaitSleepUs = 100;
static SInt64 gWaitSleepN = 0;
static SInt64 gBoostFastHits = 0;
static SInt64 gPhxCppcRdvCount = 0;
static int gBoNcEnable = 1;
static SInt64 gBoNcAllocs = 0;
static SInt64 gBoNcLive = 0;
static SInt64 gBoNcBytes = 0;
static SInt64 gBoNcPeakBytes = 0;
static SInt64 gBoNcUcSkip = 0;
static SInt64 gBoNcWakeWbinvd = 0;
static int gWbFenceEnable = 1;
static SInt64 gWbFenceHits = 0;
static SInt64 gWbFenceRebinds = 0;
static SInt64 gWbFenceSdmaHits = 0;
static uint64_t gScanoutWaitEmaUs = 0;
static int gVblGateUs = 4500;
static int gBgHardMs = 9;
static SInt64 gVblGatedN = 0;
static SInt64 gVblGatedUs = 0;
static SInt64 gVblWsGatedN = 0;
static int gVblPeriodUs = 8333;
SYSCTL_PROC(_debug, OID_AUTO, phxpower, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxpower_sysctl, "A",
            "build 54: EC battery/AC status + Zen 5 CPPC frequency scaling telemetry");
SYSCTL_PROC(_debug, OID_AUTO, phxcppc, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxcppc_sysctl, "A",
            "build 74: per-core CPPC CAP1/REQ/ENABLE, HWCR CpbDis, P-state status (on-demand MSR sample on read)");
SYSCTL_PROC(_debug, OID_AUTO, phxcppc_enable, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxcppc_enable_sysctl, "I",
            "build 63: write 1 (root, by hand only, never at boot) = per core REQ{max=highest,min=lowest_nonlinear,des,epp=0} then CPPC_ENABLE=1; cannot be undone until a full power-off");
SYSCTL_PROC(_debug, OID_AUTO, phxcppc_mhz, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxcppc_mhz_sysctl, "I",
            "build 64: CPPC desired clock in MHz (400..6000), clamped per core to lowest_nonlinear..highest; 0 = each core's highest; -1 = DesPerf 0 (autonomous, EPP)");
SYSCTL_PROC(_debug, OID_AUTO, phxcppc_epp, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxcppc_epp_sysctl, "I",
            "build 65: CPPC_REQ EPP 0..255 (0 = performance, 0x80 = balanced, 0xFF = power save); -1 (default) = follow the EC Fn+X mode (thm_mode): 2 performance -> 0x00, 1 balanced -> 0x80, 0 quiet -> 0xC0");
SYSCTL_PROC(_debug, OID_AUTO, phxcppc_boost_epp, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxcppc_boost_epp_sysctl, "I",
            "build 76: temporary EPP (0..127, default -1 = off) in balanced mode during dual-gated UI animations");
SYSCTL_QUAD(_debug, OID_AUTO, phxcppc_boost_n, CTLFLAG_RD | CTLFLAG_LOCKED, &gPhxCppcBoostN,
            "build 71: times balanced-mode interactive animation EPP boost activated");
SYSCTL_QUAD(_debug, OID_AUTO, phxcppc_rdv_count, CTLFLAG_RD | CTLFLAG_LOCKED, &gPhxCppcRdvCount,
            "build 74: total mp_rendezvous_no_intrs calls executed by CPPC/power engine");
SYSCTL_PROC(_debug, OID_AUTO, phxalib, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxalib_sysctl, "I",
            "build 58: 0 = \\_SB.ALIB(1) AC (SMU 0x11), 1 = DC (SMU 0x12), 2 = firmware ACAD._PSR, 3 = ACAD._STA probe, 4 = EC0.THMM(2) performance limits, 5 = EC0.THMM(1) balanced");
SYSCTL_STRING(_debug, OID_AUTO, phxalib_status, CTLFLAG_RD | CTLFLAG_LOCKED, gAlibStatus, sizeof(gAlibStatus),
              "build 58: the last call: mode, IOReturn, result, time");
SYSCTL_PROC(_debug, OID_AUTO, phxpm, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxpm_sysctl, "I",
            "build 58: write 1 (root) to have the SMU copy its PM table (RyzenAdj --info) into memory; reads the number of copies");
SYSCTL_PROC(_debug, OID_AUTO, phxpm_table, CTLTYPE_OPAQUE | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxpm_table_sysctl, "S",
            "build 58: the last PM table: u32 version, u32 size, u32 copies, then the table (no hardware access)");
SYSCTL_STRING(_debug, OID_AUTO, phxpm_status, CTLFLAG_RD | CTLFLAG_LOCKED, gPmStatus, sizeof(gPmStatus), "build 58: PM table status");
SYSCTL_PROC(_debug, OID_AUTO, phxsmu_features, CTLTYPE_QUAD | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0, phxsmu_features_sysctl, "Q",
            "build 59: PMFW enabled features (GetEnabledSmuFeatures 0x12, words 0 and 1); bit 20 GFX_DPM, 21 DS_GFXCLK");
SYSCTL_PROC(_debug, OID_AUTO, phxgfx_max, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxgfx_max_sysctl, "I",
            "build 59: write MHz 400..2900 (root) = SMU SetSoftMaxGfxClk 0x1B; 0 = back to 2900; reads the last value set (0 = never)");
SYSCTL_STRING(_debug, OID_AUTO, phxgfx_status, CTLFLAG_RD | CTLFLAG_LOCKED, gGfxStatus, sizeof(gGfxStatus), "build 59: the last SetSoftMaxGfxClk");
SYSCTL_PROC(_debug, OID_AUTO, phxgfx_gov, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxgfx_gov_sysctl, "I",
            "build 61: GFX clock governor, 0 = off (default since the bring-up fix, the PMFW scales the GFX itself), 1 = on; 0 sends 2900 MHz; writing debug.phxgfx_max turns it off");
SYSCTL_STRING(_debug, OID_AUTO, phxgfx_gov_status, CTLFLAG_RD | CTLFLAG_LOCKED, gGovStatus, sizeof(gGovStatus),
              "build 60: governor state: cap, busy samples of the last 10 ticks, totals");
SYSCTL_PROC(_debug, OID_AUTO, phxcpu_mode, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_ANYBODY | CTLFLAG_LOCKED, nullptr, 0,
            phxcpu_mode_sysctl, "I", "build 54: Zen 5 CPPC mode: 0=Auto(AC/Batt) 1=PowerSave 2=Balanced 3=Performance");
SYSCTL_PROC(_debug, OID_AUTO, phxcpu_epp, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_ANYBODY | CTLFLAG_LOCKED, nullptr, 0,
            phxcpu_epp_sysctl, "I", "build 54: Zen 5 CPPC EPP override (-1=auto by mode, 0=max perf .. 255=max save)");
SYSCTL_PROC(_debug, OID_AUTO, phxgfx_min, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0, phxgfx_min_sysctl, "I",
            "build 82: manual SMU SetSoftMinGfxclk (0x09) in MHz (600..2900), 0 = restore 600 and auto boost");
SYSCTL_PROC(_debug, OID_AUTO, phxboost_gfx_min, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phxboost_gfx_min_sysctl, "I",
            "build 82: animation soft min GFX clock in MHz (600..2900, default 1600, 0 = off; legacy fallback when phx_dvfs_auto=0)");
SYSCTL_INT(_debug, OID_AUTO, phxboost_gfx_cur, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoostGfxCur, 0,
           "build 73: currently applied SetSoftMinGfxclk MHz (0 = uncached)");
SYSCTL_INT(_debug, OID_AUTO, phxboost_gfx_err, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoostGfxErr, 0,
           "build 73: last non-OK error code from SMU SetSoftMinGfxclk (0 = OK)");
SYSCTL_QUAD(_debug, OID_AUTO, phxboost_fast_hits, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoostFastHits,
            "build 76: legacy 40 ms fast-path counter (disabled in build 76, kept for compatibility)");
SYSCTL_PROC(_debug, OID_AUTO, phxboost_min_frames, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phxboost_min_frames_sysctl, "I",
            "build 83: minimum frames in 100 ms sliding window for animation boost (3..30, default 6)");
SYSCTL_PROC(_debug, OID_AUTO, phxboost_min_wait_us, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phxboost_min_wait_us_sysctl, "I",
            "build 82: per-frame GPU wait threshold in us for boost pressure gate (0..20000, default 800, 0 = FPS only)");
SYSCTL_PROC(_debug, OID_AUTO, phxboost_hold_ms, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phxboost_hold_ms_sysctl, "I",
            "build 76: animation boost hold and renewal duration in ms (100..3000, default 400)");
SYSCTL_PROC(_debug, OID_AUTO, phxboost_filter, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0,
            phxboost_filter_sysctl, "A",
            "build 76: animation boost dual-gate configuration and filter counters");
SYSCTL_PROC(_debug, OID_AUTO, phx_bg_inflight_cap, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_bg_inflight_cap_sysctl, "I",
            "build 73: max concurrent non-WindowServer GFX ring submissions during animation (0 = off, default 1)");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bg_throttled, CTLFLAG_RD | CTLFLAG_LOCKED, &gBgThrottled,
            "build 73: background GFX submissions yielded for WindowServer priority");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bg_wait_us, CTLFLAG_RD | CTLFLAG_LOCKED, &gBgWaitUs,
            "build 73: cumulative microseconds background GFX submissions yielded");
SYSCTL_PROC(_debug, OID_AUTO, phx_wait_spin_us, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_wait_spin_us_sysctl, "I",
            "build 73: busy-spin threshold in microseconds before switching fence waits to sleep polling");
SYSCTL_PROC(_debug, OID_AUTO, phx_wait_sleep_us, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_wait_sleep_us_sysctl, "I",
            "build 74: sleep polling step in microseconds (default 100, 0 = legacy pure-spin mode)");
SYSCTL_QUAD(_debug, OID_AUTO, phx_wait_sleep_n, CTLFLAG_RD | CTLFLAG_LOCKED, &gWaitSleepN,
            "build 73: total assert_wait_deadline sleep iterations in scanoutCopy and doWaitSeq");
SYSCTL_PROC(_debug, OID_AUTO, phx_bo_nc, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_bo_nc_sysctl, "I",
            "build 75: enable MTYPE_NC (0x73) PTEs for VRAM-domain NO_CPU_ACCESS private BOs (default 1)");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_allocs, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcAllocs,
            "build 75: total VRAM-domain NO_CPU_ACCESS BOs allocated on the MTYPE_NC path");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_live, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcLive,
            "build 75: currently live VRAM-domain NO_CPU_ACCESS MTYPE_NC BOs");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_bytes, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcBytes,
            "build 75: currently live bytes across MTYPE_NC BOs");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_peak_bytes, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcPeakBytes,
            "build 75: peak live bytes across MTYPE_NC BOs");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_uc_skip, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcUcSkip,
            "build 75: MTYPE_NC BO mappings forced to snooped PTE due to AMDGPU_VM_MTYPE_UC");
SYSCTL_QUAD(_debug, OID_AUTO, phx_bo_nc_wbinvd, CTLFLAG_RD | CTLFLAG_LOCKED, &gBoNcWakeWbinvd,
            "build 74: full-CPU wbinvd rendezvous executed on wake before releasing GPU submissions");
SYSCTL_PROC(_debug, OID_AUTO, phx_wb_fence, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_wb_fence_sysctl, "I",
            "build 81: enable WB snooped GTT system-memory fence for GFX/Compute/SDMA (default 1, 0 = VRAM fallback)");
SYSCTL_QUAD(_debug, OID_AUTO, phx_wb_fence_hits, CTLFLAG_RD | CTLFLAG_LOCKED, &gWbFenceHits,
            "build 81: total GFX/Compute/SDMA submissions executed with WB GTT fence");
SYSCTL_QUAD(_debug, OID_AUTO, phx_wb_fence_rebinds, CTLFLAG_RD | CTLFLAG_LOCKED, &gWbFenceRebinds,
            "build 81: VMID0 GART WB fence PTE binds and post-wake rebinds");
SYSCTL_PROC(_debug, OID_AUTO, phx_wb_fence_status, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0,
            phx_wb_fence_status_sysctl, "A",
            "build 81: WB GTT fence runtime state, addresses, and counters");
SYSCTL_PROC(_debug, OID_AUTO, phx_vbl_gate_us, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_vbl_gate_us_sysctl, "I",
            "build 81: pre-VBL critical window in microseconds for background GFX gating during animation (default 4500, 0 = off)");
SYSCTL_PROC(_debug, OID_AUTO, phx_bg_hard_ms, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_bg_hard_ms_sysctl, "I",
            "build 81: hard deadlock-prevention deadline in milliseconds for background GFX gating (1..50, default 9)");
SYSCTL_QUAD(_debug, OID_AUTO, phx_vbl_gated_n, CTLFLAG_RD | CTLFLAG_LOCKED, &gVblGatedN,
            "build 81: background GFX submissions paused by VBL critical window or WindowServer inflight priority");
SYSCTL_QUAD(_debug, OID_AUTO, phx_vbl_gated_us, CTLFLAG_RD | CTLFLAG_LOCKED, &gVblGatedUs,
            "build 81: cumulative microseconds background GFX submissions paused by VBL/WS priority gate");
SYSCTL_QUAD(_debug, OID_AUTO, phx_vbl_ws_gated_n, CTLFLAG_RD | CTLFLAG_LOCKED, &gVblWsGatedN,
            "build 81: subset of VBL/WS gated submissions triggered by active WindowServer inflight GFX IB");
SYSCTL_INT(_debug, OID_AUTO, phx_vbl_period_us, CTLFLAG_RD | CTLFLAG_LOCKED, &gVblPeriodUs, 0,
           "build 81: live measured OTG0 display frame period in microseconds");
SYSCTL_PROC(_debug, OID_AUTO, phx_dvfs_auto, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_dvfs_auto_sysctl, "I",
            "build 82: 3-mode x 4-tier adaptive CPU/GPU DVFS state machine (default 1, 0 = legacy boost)");
SYSCTL_PROC(_debug, OID_AUTO, phx_dvfs_status, CTLTYPE_STRING | CTLFLAG_RD | CTLFLAG_LOCKED, nullptr, 0,
            phx_dvfs_status_sysctl, "A",
            "build 83: adaptive DVFS tier, clock limits, EPP, WS dword EMA, tier 2 thresholds, tier counters, and VCN BAR0 skips");
SYSCTL_PROC(_debug, OID_AUTO, phx_dvfs_t2_wait_us, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_dvfs_t2_wait_us_sysctl, "I",
            "build 83: tier 2 per-frame GPU wait threshold in us (500..20000, default 2800)");
SYSCTL_PROC(_debug, OID_AUTO, phx_dvfs_t2_dw, CTLTYPE_INT | CTLFLAG_RW | CTLFLAG_LOCKED, nullptr, 0,
            phx_dvfs_t2_dw_sysctl, "I",
            "build 83: tier 2 WindowServer dword EMA threshold (200..65536, default 2500)");
static void phxPowerStart(void);
static void phxPowerStop(void);
static void phxPowerSetPaused(bool paused);
static bool phxBoostNoteFrameLocked(uint64_t gpuWaitUs, bool tripleHitNow);
static void phxBoostScheduleLocked(void);
static void phxBoostSchedule(void);
static void phxBoostSyncGfxMin(void);
static void phxDvfsNoteSubmit(bool isGfx, bool isWs, uint32_t totalDw);
static volatile UInt32 gSysctlUp;

// psp_gfx_rb_frame (64 B) — the ring entry the PSP reads. Only 5 fields are set; the rest stay zero
// (Linux amdgpu_psp.c:3485: a non-zero cmd_buf_size makes the PSP silently drop the frame).
struct PhxGfxRbFrame {
    uint32_t cmd_buf_addr_lo, cmd_buf_addr_hi, cmd_buf_size;
    uint32_t fence_addr_lo, fence_addr_hi, fence_value;
    uint32_t sid_lo, sid_hi;
    uint8_t vmid, frame_type, reserved1[2];
    uint32_t reserved2[7];
} __attribute__((packed));
static_assert(sizeof(PhxGfxRbFrame) == 64, "PhxGfxRbFrame must be 64 B");

// GB_ADDR_CONFIG and the GC version come from the chip profile (src/amd/rdna3_chip.h): Mesa's canned "phoenix" or
// "strix1" table values.

// Pools reported to RADV. E1 backs every BO with system memory, so these are budgets, not hardware:
// BAR0 is 256 MiB on this machine, the UMA carve-out 6 GiB.
// Build 51: 256 MiB visible + 512 MiB GTT hit vram_full during 4K HDR playback (41.5 MB per FP16 display surface);
// raise budgets since all BOs are system RAM pages anyway.
static uint64_t gVisTotal = 1536ull << 20;
static uint64_t gHiTotal = 2048ull << 20;
static uint64_t gGttCap = 1536ull << 20;
static uint64_t gGttMaxBo = 512ull << 20;
static uint64_t gHostCap = 4096ull << 20;
static uint64_t gHostMaxBo = 1024ull << 20;

static void phxInitPoolBudgets() {
    const uint64_t hostRam = max_mem;
    if (hostRam >= (24ull << 30)) {
        gVisTotal = 1536ull << 20;
        gHiTotal = 2048ull << 20;
        gGttCap = 1536ull << 20;
        gGttMaxBo = 512ull << 20;
        gHostCap = 4096ull << 20;
        gHostMaxBo = 1024ull << 20;
    } else if (hostRam >= (12ull << 30)) {
        gVisTotal = 768ull << 20;
        gHiTotal = 1024ull << 20;
        gGttCap = 768ull << 20;
        gGttMaxBo = 384ull << 20;
        gHostCap = 2048ull << 20;
        gHostMaxBo = 512ull << 20;
    } else {
        gVisTotal = 512ull << 20;
        gHiTotal = 512ull << 20;
        gGttCap = 512ull << 20;
        gGttMaxBo = 256ull << 20;
        gHostCap = 1024ull << 20;
        gHostMaxBo = 256ull << 20;
    }
}
static constexpr uint64_t kVaMask = (1ull << 48) - 1;
static constexpr int kMaxMaps = 4096;

static bool vaCanonical(uint64_t va) {
    uint64_t top = va >> 47;
    return top == 0 || top == 0x1FFFF;
}

class PhxBringup : public IOService {
    OSDeclareDefaultStructors(PhxBringup)
public:
    bool start(IOService *provider) override;
    void stop(IOService *provider) override;
    IOReturn setPowerState(unsigned long ordinal, IOService *whichDevice) override;
    IOReturn newUserClient(task_t owningTask, void *securityID, UInt32 type, IOUserClient **handler) override;

    bool claimSession();
    void releaseSession();
    IOReturn readRegs(uint32_t first, uint32_t count, uint32_t *out);
    IOReturn vramRead(uint32_t byteOff, uint32_t count, uint32_t *out);
    IOReturn writeReg(uint32_t reg, uint32_t value, uint32_t *readback);
    IOReturn vramWrite(uint32_t byteOff, uint32_t value);
    IOReturn doorbellWrite(uint64_t byteOff, uint64_t value);
    IOReturn sysMem(uint64_t op, uint64_t a, uint64_t b, uint64_t *out0, uint64_t *out1);
    IOReturn smuMessage(uint32_t msg, uint32_t arg, uint32_t *resp, uint32_t *argAfter);
    IOReturn psmuMessage(uint32_t msg, uint32_t args[6], uint32_t *resp);
    IOReturn pspRing(uint32_t op, uint64_t carveOffset, uint64_t out[4]);
    IOReturn pspSubmit(uint32_t cmdId, uint64_t out[4]);
    IOReturn fwStage(uint32_t dstOffset, const void *bytes, uint32_t len);
    IOReturn loadIpFw(uint32_t fwType, uint32_t fwBufOffset, uint32_t size, uint64_t out[4]);
    IOReturn pspCtl(uint32_t op, uint32_t arg, uint64_t out[4]);
    IOReturn pspRaw(uint32_t cmdId, const uint32_t words[6], uint64_t out[4]);
    bool debugEnabled() const { return debug; }
    const rdna3_chip *chipProfile() const { return chip; }
    // E8: GPU execution. The userspace bring-up maps MES queues (compute = 0, gfx = 1) and hands them over (adoptQueue);
    // user BOs are then mapped into the VMID 8 page table and SUBMIT writes INDIRECT_BUFFERs into the queue's ring.
    IOReturn adoptQueue(const uint64_t in[6]);
    IOReturn claimAccel();
    bool gpuReady() const {
        return __atomic_load_n(&gq[0].ready, __ATOMIC_ACQUIRE) ||
               __atomic_load_n(&gq[1].ready, __ATOMIC_ACQUIRE) ||
               __atomic_load_n(&suspended, __ATOMIC_ACQUIRE);
    }
    bool isSuspended() const { return __atomic_load_n(&suspended, __ATOMIC_ACQUIRE); }
    void abortVcnResumeWait();
    // build 60: a GFX or compute submission has not signalled its fence yet (lock-free, as gpuRetiredGfxCompute)
    bool gpuBusyGfxCompute() const { return gpuRetiredGfxCompute() < __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE); }
    void gpuBusySplit(int32_t wsPid, bool *wsBusyOut, bool *nonWsBusyOut, bool *computeNonWsOut) const;
    // one GPUVM context (VMID 8..15) per client process: RADV instances allocate VAs independently
    uint32_t vmidAlloc();
    void vmidFree(uint32_t vmid, uint64_t lastSeq);
    IOReturn vmMap(uint32_t vmid, uint64_t va, IOMemoryDescriptor *md, uint64_t off, uint64_t size, bool readOnly = false,
                   bool noCpu = false);
    IOReturn vmUnmap(uint32_t vmid, uint64_t va, uint64_t size);
    IOReturn gpuSubmit(uint32_t vmid, bool gfx, const uint64_t *ibVa, const uint32_t *ibDw, uint32_t n, uint64_t *seq);
    // Build 42: VCN 4.0.5 (Strix Point's video engine). `mesboot vcn up` powers it up, has the PSP load its firmware
    // and DPG SRAM, starts the unified ring and hands the ring over (adoptVcn); AMDGPU_HW_IP_VCN_ENC submissions then
    // run on it in the client's VMID. VCN reaches memory through MMHUB, so from then on every client VMID is also
    // programmed and flushed there.
    IOReturn adoptVcn(const uint64_t in[5]);
    bool vcnReady() const {
        return (__atomic_load_n(&gq[2].ready, __ATOMIC_ACQUIRE) || vcnSuspended) &&
               !__atomic_load_n(&gq[2].wedged, __ATOMIC_ACQUIRE);
    }
    uint32_t vcnFirmware() const { return vcnFw; }
    IOReturn gpuSubmitVcn(uint32_t vmid, const uint64_t *ibVa, const uint32_t *ibDw, uint32_t n, uint64_t *seq);
    uint64_t gpuRetired() const;
    bool gpuSeqDone(uint64_t seq) const;
    // build 67: done for a client = its seq `seq` and every earlier submission of that client (context handle) finished,
    // the order RADV's sync provider assumes. *held: seq itself was done but an earlier one of the client was not.
    bool clientSeqDone(uint32_t handle, uint64_t seq, bool *held = nullptr, bool *heldVcn = nullptr) const;
    // build 67: declares VCN hung when its oldest job is older than 3 s (cheap lock-free peek otherwise)
    void vcnWatch();
    // Build 36: a finished frame goes to the panel without the CPU (PhxAMDFB calls "phxScanoutCopy": p1 the frame's
    // IOMemoryDescriptor, p2 its byte count, p3 the firmware frame's carve-out offset, p4 uint64_t * for the
    // microseconds it took). Under macOS the display cannot fetch system RAM (DCN 3.5 sends it to an rIOMMU nobody
    // turns on), but SDMA reaches both: one COPY_LINEAR into one of two buffers in the carve-out, then pipe 0 flips to it
    // at the next vblank. Returns kIOReturnBusy when the last flip has not landed (the frame is skipped); any other
    // failure puts the firmware's frame back on the panel first, so the caller's CPU copy is what shows.
    // phxScanoutCopy's 4th parameter from PhxAccel 40+ ('PSA2'): the caller's own kernel mapping of the frame, read here
    // after the copy (cache lines flushed first) to check 32 pixels. Build 38 mapped the frame in the kernel from inside
    // the display pipe's transaction and the boot hung (2026-10-26 22:11): no mapping made here. 'PSA1' (PhxAccel 39:
    // pixels sampled before the copy, racing the GPU still drawing the frame - Launchpad's blur, 23:11) and a bare
    // uint64_t * for the microseconds (older) get no check.
    struct ScanArgs {
        uint32_t magic, n;   // 'PSA2', samples (up to 32)
        uint64_t us;         // out: microseconds the copy took
        uint64_t srcKva;     // the frame's first byte, in the caller's mapping (valid during the call)
        uint32_t off[32];
    };
    struct ScanArgsV3 {
        uint32_t magic, n;
        uint64_t us;
        uint64_t srcKva;
        uint32_t off[32];
        int32_t callerPid;
        uint32_t flags;
        uint64_t targetSeq;
    };
    IOReturn scanoutCopy(IOMemoryDescriptor *src, uint64_t bytes, uint64_t gopOff, const ScanArgs *chk,
                         int32_t explicitPid, uint64_t explicitSeq, uint64_t *usOut);
    IOReturn scanoutCopyPipe(uint32_t pipeIdx, IOMemoryDescriptor *src, uint64_t bytes, uint64_t staticOffIn,
                             const ScanArgs *chk, int32_t explicitPid, uint64_t explicitSeq, uint64_t *usOut);
    void scanoutRelease();   // the firmware's frame back on the panel (the caller copies by CPU from now on)
    void scanoutReleasePipe(uint32_t pipeIdx);
    void scanoutResetPipe(uint32_t pipeIdx);
    IOReturn setHdmiState(const phx_hdmi_state &inState);
    IOReturn getHdmiState(phx_hdmi_state *outState);
    IOReturn getHdmiStateV1(phx_hdmi_state_v1 *outState);
    IOReturn requestHdmiMode(const phx_hdmi_mode_req *reqIn, uint32_t *outSeq);
    IOReturn queryHdmiModeReq(phx_hdmi_mode_req *outReq);
    IOReturn ackHdmiModeReq(const phx_hdmi_mode_req &inReq, phx_hdmi_mode_req *outReq);
    // debug.phxscanout_selftest: SDMA copies 1 MiB of system RAM into the carve-out, checked by the CPU. Returns
    // 1 passed, 2 wrong data, 3 timed out (GPU copies off until reboot), 4 could not be set up.
    int scanoutSelftest();
    int dmcubDump(struct sysctl_req *req);
    void applyWbFencePolicy();
    int wbFenceStatusDump(struct sysctl_req *req) const;
    IOReturn callPlatformFunction(const OSSymbol *functionName, bool waitForFunction, void *param1, void *param2,
                                  void *param3, void *param4) override;

private:
    uint32_t rreg(uint32_t reg) const;
    void wreg(uint32_t reg, uint32_t value) const;
    uint32_t smuPoll() const;
    bool pspWaitTos(uint32_t timeoutMs) const;
    IOReturn pspRunCmd(uint32_t cmdId, const uint32_t *unionWords, uint32_t nWords, uint64_t out[4]);
    void hdpFlush() const;
    void readFbLayout();
    void clearRing();

    IOPCIDevice *pci{nullptr};
    const rdna3_chip *chip{nullptr};   // set in start() from the PCI device ID
    IOMemoryMap *mmio{nullptr};
    volatile uint32_t *mmioBase{nullptr};
    IOLock *smuLock{nullptr};
    // UMA carve-out ("VRAM"): GPU MC address range and the system physical address behind it.
    uint64_t fbMcBase{0}, fbSize{0}, fbPhys{0};
    // BAR0 framebuffer aperture: the CPU window into the first fbAperLen bytes of VRAM. It is an MMIO
    // region above system RAM (phys 0x8_2040_0000 here, 256 MiB), so CPU writes through it reach the
    // GPU's local memory and never the macOS heap. This is how the PSP ring is initialised.
    IOMemoryMap *fbAper{nullptr};
    uintptr_t fbAperKva{0};
    IOMemoryMap *doorbellMap{nullptr}; // BAR2: doorbell aperture (2 MiB)
    uintptr_t doorbellKva{0};
    static constexpr uint32_t kWbOffCompute = 0x000u;
    static constexpr uint32_t kWbOffGfx = 0x040u;
    static constexpr uint32_t kWbOffSdma = 0x080u;
    IOBufferMemoryDescriptor *wbFenceBuf{nullptr};
    volatile uint8_t *wbFenceKva{nullptr};
    uint64_t wbFencePhys{0};
    uint64_t wbGartVa{0};
    volatile bool wbGartBound{false};
    volatile bool sdWbAllowed{true};
    bool sdLastUseWb{false};
    void initWbFencePage();
    bool ensureWbGartBoundLocked();
    IOBufferMemoryDescriptor *sysBuf{nullptr}; // debug: physically contiguous system memory for GPU VM experiments
    uint64_t fbAperPhys{0}, fbAperLen{0};
    // MMIO dword to write 0 to for an HDP flush (0 if the NBIO remap register was implausible).
    uint32_t hdpFlushDword{0};
    // PSP KM ring (debug selector 101): MC address once created, else 0. The GPCOM command + fence buffers
    // (selector 103) live just above the ring in VRAM; offsets are VRAM byte offsets, Mc the matching MC address.
    uint64_t ringMc{0}, ringOff{0};
    uint64_t cmdOff{0}, cmdMc{0}, fenceOff{0}, fenceMc{0};
    uint32_t fenceCounter{0};
    // Firmware bring-up regions (set when the ring is created): TMR the PSP copies firmware into, and fw_buf
    // where the CPU stages ucode for LOAD_IP_FW. Offsets are VRAM byte offsets, Mc the matching MC addresses.
    uint64_t tmrOff{0}, tmrMc{0}, tmrSize{0};
    uint64_t fTmrOff{0}, fTmrSize{0}, fCursorOff{0};
    uint64_t fwBufOff{0}, fwBufMc{0}, fwBufSize{0};
    bool tmrSetUp{false};
    // E8 state: the adopted queues (ring/wb/fence are VRAM byte offsets reached through BAR0) and the VMID 8
    // page-table pool (physically contiguous system memory; page 0 is the root). Sequence numbers are global across
    // the queues; each queue's fence holds the last sequence it finished, and fseq/fend keep its outstanding
    // submissions in order (sequence, ring position after it).
    struct GpuQueue {
        bool ready, gfx, vcn;
        uint32_t ringOff, ringDw, wbOff, fenceOff;
        uint64_t dbByte, wptr, doneEnd;
        uint64_t fseq[64], fend[64];
        // build 45 (debug.phxgpu_prof): when each outstanding entry was put on the ring, by whom, how many IB dwords
        uint64_t fsub[64];
        int32_t fpid[64];
        uint32_t fdw[64];
        uint32_t fctx[64];            // build 67: the context handle that submitted it
        volatile uint32_t head, tail;
        bool wedged;                  // build 67: VCN hung; no new jobs, its entries no longer hold back retire or waits
        uint32_t wbSlotOff;
        volatile bool wbActive;
        uint64_t cachedFence;
        uint32_t gen;
    };
    GpuQueue gq[3]{};                 // compute, gfx, VCN (build 42)
    static void profRecord(GpuQueue &q, uint32_t n, const uint32_t *ibDw) {
        uint32_t dw = 0;
        for (uint32_t i = 0; i < n; i++)
            dw += ibDw[i];
        const uint32_t ringSlot = q.tail & 63u;
        __atomic_store_n(&q.fsub[ringSlot], mach_absolute_time(), __ATOMIC_RELAXED);
        __atomic_store_n(&q.fpid[ringSlot], proc_selfpid(), __ATOMIC_RELAXED);
        __atomic_store_n(&q.fdw[ringSlot], dw, __ATOMIC_RELAXED);
    }
public:
    int profDump(struct sysctl_req *req);
private:
    bool vcnHub{false};               // MMHUB carries the client VMIDs too (set when VCN is adopted)
    mutable uint32_t mmhubDirty{0};   // build 52: VMIDs whose MMHUB TLB flush was deferred while VCN was idle
    uint32_t vcnFw{0};
    uint64_t gSeq{0};
    void syncQueueWbModeLocked(GpuQueue &queueRef, bool wantWb);
    uint64_t queueFence(const GpuQueue &q) const;
    uint64_t gpuRetiredGfxCompute() const;
    bool scanoutGpuDone(int32_t callerPid, uint64_t fallbackTarget) const;
    void countGfxInflight(int32_t wsPid, uint32_t *bgOut, uint32_t *wsOut) const;
    uint32_t countGfxBgInflight(int32_t wsPid) const;
    void noteOtgVblSample();
    bool timeToNextVblUs(uint64_t *remainingUsOut, uint64_t *periodUsOut) const;
    void throttleBgGfxSubmit() const;
    mutable uint32_t otgLastFrameCount{0};
    mutable uint32_t otgLastVtot{0};
    mutable uint64_t otgLastSampleAbs{0};
    uint64_t lastScanoutPipe0Abs{0};
    IOLock *gpuLock{nullptr};
    // One GPUVM context (page tables) per client, and the eight hardware VMIDs lent to contexts at submission time,
    // as amdgpu does: a fixed VMID per client capped Metal at eight processes, and with every app allowed Metal the
    // ninth got no device (2026-10-20). A context's handle is its index + 1.
    // A context's page tables, in physically contiguous 64 KiB chunks allocated as it maps (most contexts need one or
    // two): a single 4 MiB contiguous pool per context failed once memory was fragmented. Table i is page i % 16 of
    // chunk i / 16; table 0 is the root.
    static constexpr uint32_t kPtChunkBytes = 64u << 10, kPtChunkPages = kPtChunkBytes / 4096, kPtChunks = 256;   // build 47: 64 (2 GiB mapped) ran WindowServer out of tables
    struct VmCtx {
        IOBufferMemoryDescriptor *chunk[kPtChunks];
        uint64_t chunkPhys[kPtChunks];
        uint64_t phys;                    // the root table
        uint32_t pages, used;
        bool busy;
        uint32_t hw;                      // the hardware VMID pointed at these tables, 0 = none
        IOLock *ptLock;
    };
    static constexpr uint32_t kMaxCtx = 96;
    VmCtx vm[kMaxCtx]{};
    struct HwVmid {
        uint32_t ctx;                     // handle of the context it points at, 0 = free
        uint64_t lastSeqQ[3], lastUse;    // build 67: its newest submission on each queue; when it was last bound or used
    };
    HwVmid hwv[8]{};
    uint64_t hwTick{0};
    bool hwvIdle(const HwVmid &hwSlot) const;
    uint32_t vmBindTry(uint32_t handle);
    IOReturn gpuAcquire(GpuQueue &queueRef, uint32_t handle, uint32_t need, uint32_t *vmidOut);
    VmCtx *vmCtx(uint32_t handle) { return handle && handle <= kMaxCtx && vm[handle - 1].busy ? &vm[handle - 1] : nullptr; }
    uint64_t *ptTable(const VmCtx &c, uint64_t phys) const;
    uint64_t ptTablePhys(VmCtx &c, uint32_t i);
    uint64_t *vmPte(VmCtx &c, uint64_t va, bool alloc);
    void vmFlushTlb(uint32_t vmid) const;
    void mmhubBind(uint32_t vmid, uint64_t phys) const;
    void mmhubFlush(uint32_t vmid) const;
    void ringPut(GpuQueue &q, uint32_t idx, uint32_t value);
    // Scan-out copies (build 36): SDMA0 queue 0 (its ring, write-back and IB in the carve-out), VMID 7 (outside the 8..15
    // lent to clients) over a page-table context of its own that maps the IB, the two scan-out buffers and the frames
    // (WindowServer rotates two or three display surfaces; each stays mapped, and retained, until a newer one takes its
    // slot). mesboot sdmatest proved every piece on the 880M: 28 GB/s, a 3072x1920 frame in 0.84 ms (2026-10-26).
    static constexpr uint32_t kScanPipeCount = 2;
    static constexpr uint32_t kBlitSlots = 4;
    static constexpr uint64_t kBlitSlotSpan = 128ull << 20;
    static constexpr uint64_t kBlitSrcVaBase[kScanPipeCount] = {0x100000000ull, 0x120000000ull};
    struct BlitSrc {
        IOMemoryDescriptor *md;
        uint64_t len, lastUse;
    };
    struct ScanPipeState {
        IOLock *lock{nullptr};
        const char *broken{nullptr};
        uint32_t badRun{0};
        int scanFront{-1};
        int scanPrevFront{-1};
        uint32_t gopHi{0};
        uint32_t gopLo{0};
        uint64_t gopOff{~0ull};
        uint64_t scanBytes{0};
        uint64_t blitTick{0};
        BlitSrc blitSrc[kBlitSlots]{};
    };
    ScanPipeState pipe[kScanPipeCount]{};
    IOLock *sdmaLock{nullptr};
    IOLock *hdmiLock{nullptr};
    phx_hdmi_state fHdmiState{};
    uint32_t hdmiReqSeq{0};
    uint32_t hdmiAckSeq{0};
    uint32_t hdmiReqW{0};
    uint32_t hdmiReqH{0};
    uint32_t hdmiReqHzMilli{0};
    uint32_t hdmiReqFlags{0};
    volatile uint32_t pipe1Switching{0};
    bool hdmiExtDisabled{false};
    bool pipe1Mapped{false};
    uint64_t scanBufOff[kScanPipeCount][3]{};
    uint64_t scanBufCap[kScanPipeCount]{};
    // Debug window past the BAR (build 41): the BAR shows the first 256 MiB of the 4 GiB carve-out under macOS, and
    // DMCUB's inbox (the 120 Hz work) sits at its top. One 1 MiB chunk mapped uncached at a time, for the debug
    // VRAM read/write selectors only (never from the display path).
    IOLock *carveLock{nullptr};
    IOMemoryMap *carveMap{nullptr};
    uint64_t carveChunk{~0ull};
    volatile uint32_t *carvePtr(uint64_t off);
    uint32_t blitCtx{0};
    bool sdmaUp{false};
    bool blitHwDirty{false};
    const char *sdmaBroken{nullptr};
    uint32_t sdWp{0}, sdSeq{0}, sdTimeoutRun{0};
    void blitReleaseAll();
    bool blitSetup(uint32_t reqPipeIdx, uint64_t reqBytes = 0);
    bool scanSetup(uint32_t pipeIdx, uint64_t bytes, uint64_t gopOffIn);
    bool sdmaStart();
    void sdmaStop(bool reset);
    void sdPut(uint32_t v);
    void sdKick();
    IOReturn sdRun(uint32_t ibDw, uint32_t timeoutMs, uint64_t copyBytes = 0);
    void scanToGop(uint32_t pipeIdx);
    IOReturn pipeFail(uint32_t pipeIdx, const char *why, IOReturn retVal);
    IOReturn sdmaFailLocked(const char *why, IOReturn retVal);
    IOReturn dispatchScanoutCopy(uint32_t pipeIdx, IOMemoryDescriptor *src, uint64_t bytes, uint64_t staticOff,
                                 void *argsPtr);
    IOReturn vmMapLocal(uint32_t handle, uint64_t va, uint64_t phys, uint64_t size);
    volatile uint32_t &vram32(uint64_t off) const {
        return *reinterpret_cast<volatile uint32_t *>(fbAperKva + off);
    }
    bool debug{false};
    bool smuUsed{false};
    bool isSleeping{false};
    bool didSleep{false};
    volatile bool suspended{false};
    volatile bool vcnSuspended{false};
    volatile bool wakeWbinvdPending{false};
    void runWakeWbinvd();
    uint64_t retiredAtSleep{0};
    char resumeEvent{0};
    char vcnResumeEvent{0};
    volatile SInt32 sessionOpen{0};
};

OSDefineMetaClassAndStructors(PhxBringup, IOService)

class IOAccelPhxNativeClient : public IOUserClient {
    OSDeclareDefaultStructors(IOAccelPhxNativeClient)
public:
    bool initWithTask(task_t owningTask, void *securityID, UInt32 type) override;
    bool start(IOService *provider) override;
    IOReturn clientClose() override;
    void free() override;
    IOReturn externalMethod(uint32_t selector, IOExternalMethodArguments *args, IOExternalMethodDispatch *dispatch,
                            OSObject *target, void *reference) override;
    IOReturn clientMemoryForType(UInt32 type, IOOptionBits *options, IOMemoryDescriptor **memory) override;

private:
    struct Bo {
        IOMemoryDescriptor *md;   // an IOBufferMemoryDescriptor, or the caller's own pages (host, prepared)
        uint64_t size;
        uint32_t domain;
        uint32_t bits;
        uint8_t *kva;             // the kernel's view of the BO; NULL for host imports, which the kernel never reads
        bool host;
        bool ro;                  // build 50: a host import wired read-only (GPU maps it without WRITE)
        bool noCpu;
        uint32_t vaBusy;
    };
    struct Map {
        bool used;
        bool busy;
        uint32_t handle;
        uint64_t va, size, off;
        uint32_t flags;
    };

    IOReturn doHello(IOExternalMethodArguments *a);
    IOReturn doQueryInfo(IOExternalMethodArguments *a);
    IOReturn doReadRegs(IOExternalMethodArguments *a);
    IOReturn doBoCreate(IOExternalMethodArguments *a);
    IOReturn doBoFree(IOExternalMethodArguments *a);
    IOReturn doBoImportHost(IOExternalMethodArguments *a);
    void boRelease(Bo &b);
    IOReturn doGemVa(IOExternalMethodArguments *a);
    IOReturn doCtx(IOExternalMethodArguments *a);
    IOReturn doSubmit(IOExternalMethodArguments *a);
    IOReturn doWaitSeq(IOExternalMethodArguments *a);
    IOReturn doDbgSmu(IOExternalMethodArguments *a);
    IOReturn doDbgPspRing(IOExternalMethodArguments *a);
    IOReturn doDbgVramRead(IOExternalMethodArguments *a);
    IOReturn doDbgPspSubmit(IOExternalMethodArguments *a);
    IOReturn doDbgFwStage(IOExternalMethodArguments *a);
    IOReturn doDbgLoadIpFw(IOExternalMethodArguments *a);
    IOReturn doDbgPspCtl(IOExternalMethodArguments *a);
    IOReturn doDbgPspRaw(IOExternalMethodArguments *a);
    IOReturn doDbgWriteReg(IOExternalMethodArguments *a);
    IOReturn doDbgVramWrite(IOExternalMethodArguments *a);
    IOReturn doDbgDoorbell(IOExternalMethodArguments *a);
    IOReturn doDbgSysMem(IOExternalMethodArguments *a);
    IOReturn doDbgAdoptQueue(IOExternalMethodArguments *a);
    IOReturn doDbgClaim(IOExternalMethodArguments *a);
    IOReturn doDbgAdoptVcn(IOExternalMethodArguments *a);
    IOReturn doDbgHdmiState(IOExternalMethodArguments *args);
    IOReturn doDbgHdmiModeReq(IOExternalMethodArguments *args);
    void flushBos();
    Bo *findBo(uint32_t h);
    uint32_t allocBoHandle();
    void invalidateIbMru();
    void touchIbMru(int slotIdx);
    bool ibCovered(uint64_t vaCanon, uint64_t bytes);
    void shrinkMapHi();
    void captureIb(uint64_t va, uint32_t dw, uint32_t depth, uint32_t parent);
    void freeAll();

    PhxBringup *owner{nullptr};
    IOLock *lock{nullptr};
    bool privileged{false};
    bool hello{false};
    bool sessionClaimed{false};
    uint32_t vmid{0};        // this client's GPUVM context, taken on its first GPU mapping or submission
    uint64_t lastSeq{0};     // its newest submission: the context is released only once the GPU is past it
    bool ensureVmid() { return vmid || (vmid = owner->vmidAlloc()) != 0; }
    Bo *bos{nullptr};      // PHXN_MAX_BOS entries, index = handle
    Map *maps{nullptr};    // kMaxMaps entries
    int mapHi{0};
    static constexpr int kIbMruSlots = 8;
    int ibMru[kIbMruSlots]{-1, -1, -1, -1, -1, -1, -1, -1};
    uint32_t freeBoHint{1};
    bool ctx[PHXN_MAX_CTX + 1]{};
    uint64_t visUsed{0}, hiUsed{0}, gttUsed{0}, hostUsed{0};
    task_t task{nullptr};
    uint64_t emitted{0};
    uint32_t pendFenceHandle{0}, pendFenceOffset{0};
    uint64_t pendFenceSeq{0};
    uint32_t gemVaActive{0};
    bool closing{false};
    char vaDoneEvent{0};
};

OSDefineMetaClassAndStructors(IOAccelPhxNativeClient, IOUserClient)

// ---- service ---------------------------------------------------------------------------------------------

static int phx_vcn_resume_abort_sysctl SYSCTL_HANDLER_ARGS {
    int val = 0;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val != 0 && gBringup)
        gBringup->abortVcnResumeWait();
    return 0;
}

bool PhxBringup::start(IOService *provider) {
    int dummy = 0;
    if (PE_parse_boot_argn("-phxbringupoff", &dummy, sizeof(dummy)))
        return false;
    if (!IOService::start(provider))
        return false;
    pci = OSDynamicCast(IOPCIDevice, provider);
    if (!pci)
        return false;
    {
        const uint16_t dev = pci->configRead16(kIOPCIConfigDeviceID);
        chip = rdna3_chip_for_pci(dev);
        if (!chip) {
            IOLog("PhxBringup: GPU 1002:%04x is not one nullarc knows\n", dev);
            pci = nullptr;
            return false;
        }
        // A chip whose profile never ran on hardware (Strix Point) only starts with -phxexperimental: a wrong
        // register there can hang the machine at boot, and phxboot runs the bring-up at every boot.
        if (!chip->verified_on_hardware && !PE_parse_boot_argn("-phxexperimental", &dummy, sizeof(dummy))) {
            IOLog("PhxBringup: %s support is untested; boot with -phxexperimental to load anyway\n", chip->name);
            pci = nullptr;
            return false;
        }
    }
    pci->retain();
    phxInitPoolBudgets();
    {   // the GPU must be a bus master before it can DMA to/from system memory (page tables, user BOs)
        uint16_t cmd = pci->configRead16(kIOPCIConfigCommand);
        setProperty("phx-pci-cmd-before", cmd, 16);
        pci->setBusMasterEnable(true);
        pci->setMemoryEnable(true);
        setProperty("phx-pci-cmd-after", pci->configRead16(kIOPCIConfigCommand), 16);
    }
    mmio = pci->mapDeviceMemoryWithRegister(kIOPCIConfigBaseAddress5);
    mmioBase = mmio ? reinterpret_cast<volatile uint32_t *>(mmio->getVirtualAddress()) : nullptr;
    fbAper = pci->mapDeviceMemoryWithRegister(kIOPCIConfigBaseAddress0);
    if (fbAper) {
        fbAperKva = static_cast<uintptr_t>(fbAper->getVirtualAddress());
        fbAperLen = fbAper->getLength();
        fbAperPhys = fbAper->getPhysicalAddress();
    }
    doorbellMap = pci->mapDeviceMemoryWithRegister(kIOPCIConfigBaseAddress2);
    doorbellKva = doorbellMap ? static_cast<uintptr_t>(doorbellMap->getVirtualAddress()) : 0;
    initWbFencePage();
    smuLock = IOLockAlloc();
    gpuLock = IOLockAlloc();
    sdmaLock = IOLockAlloc();
    hdmiLock = IOLockAlloc();
    for (uint32_t pipeIdx = 0; pipeIdx < kScanPipeCount; pipeIdx++)
        pipe[pipeIdx].lock = IOLockAlloc();
    carveLock = IOLockAlloc();
    for (uint32_t i = 0; i < kMaxCtx; i++)
        vm[i].ptLock = IOLockAlloc();
    uint32_t dbg = 0;
    debug = PE_parse_boot_argn("phxdebug", &dbg, sizeof(dbg)) && dbg == 1;
    int noextArg = 0;
    hdmiExtDisabled = PE_parse_boot_argn("-strixnoext", &noextArg, sizeof(noextArg)) != 0;
    bzero(&fHdmiState, sizeof(fHdmiState));
    fHdmiState.version = PHX_HDMI_STATE_VER;
    fHdmiState.fb_bar_off = 0x0E000000u;
    hdmiReqSeq = 0;
    hdmiAckSeq = 0;
    hdmiReqW = 0;
    hdmiReqH = 0;
    hdmiReqHzMilli = 0;
    hdmiReqFlags = 0;
    __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&gHdmiReqSeq, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
    if (hdmiExtDisabled)
        snprintf(gScanoutP1State, sizeof(gScanoutP1State), "%s", "disabled (-strixnoext)");
    if (mmio) {
        readFbLayout();
        // HDP flush window: the NBIO remap register holds the BAR5 byte offset where writing 0 flushes the
        // host data path. Accept it only if it is a plausible dword offset inside our MMIO aperture.
        // (0 in the profile = not known for this chip; a register beyond BAR5 would need indirect access)
        const uint32_t remapReg = chip->nbio_hdp_remap;
        uint32_t remap = remapReg && (uint64_t)remapReg * 4 + 4 <= mmio->getLength() ? rreg(remapReg) : 0;
        if (remap && remap != 0xFFFFFFFFu && (remap & 3) == 0 && remap + 4 <= mmio->getLength())
            hdpFlushDword = remap >> 2;
        // Strix Point: the remap register sits beyond BAR5 (NBIO 7.11 segment 5), so flush through the HDP flush
        // register itself, the one Linux's NBIO 7.11 code writes (BIF_BX_PF1_HDP_MEM_COHERENCY_FLUSH_CNTL)
        const char *hdpSrc = hdpFlushDword ? "remap" : "none";
        if (!hdpFlushDword && chip->hdp_flush_direct &&
            (uint64_t)chip->hdp_flush_direct * 4 + 4 <= mmio->getLength()) {
            hdpFlushDword = chip->hdp_flush_direct;
            hdpSrc = "direct";
        }
        setProperty("phx-hdp-flush-dword", hdpFlushDword, 32);
        setProperty("phx-hdp-flush-src", hdpSrc);
    }
    setProperty("phx-build", PHX_KEXT_BUILD, 32);
    setProperty("phx-chip", chip->name);
    setProperty("phx-scanout-copy", "sdma");
    setProperty("phx-hdmi-ext-disabled", hdmiExtDisabled);
    setProperty("phx-hdmi-online", false);
    setProperty("phx-hdmi-gen", 0ull, 64);
    setProperty("phx-hdmi-mode", hdmiExtDisabled ? "disabled" : "offline");
    setProperty("phx-hdmi-req-seq", 0ull, 32);
    setProperty("phx-hdmi-switching", false);
    {   // how the firmware typed the carve-out for the CPU: CPU writes into it ran at ~55 MB/s under macOS (uncached
        // speed), with no variable MTRR above 4 GiB under Linux; TOM2/SYSCFG decide whether memory above 4 GiB is WB
        auto rdmsr = [](uint32_t msr) {
            uint32_t lo, hi;
            __asm__ __volatile__("rdmsr" : "=a"(lo), "=d"(hi) : "c"(msr));
            return (static_cast<uint64_t>(hi) << 32) | lo;
        };
        setProperty("phx-msr-tom", rdmsr(0xC001001Au), 64);
        setProperty("phx-msr-tom2", rdmsr(0xC001001Du), 64);
        setProperty("phx-msr-syscfg", rdmsr(0xC0010010u), 64);
        setProperty("phx-msr-mtrr-deftype", rdmsr(0x2FFu), 64);
        setProperty("phx-msr-pat", rdmsr(0x277u), 64);
        const uint32_t nVar = static_cast<uint32_t>(rdmsr(0xFEu) & 0xFF);   // MTRRcap.VCNT
        uint64_t var[32];
        uint32_t n = 0;
        for (uint32_t i = 0; i < nVar && i < 16; i++) {
            var[n++] = rdmsr(0x200u + 2 * i);
            var[n++] = rdmsr(0x201u + 2 * i);
        }
        if (OSData *d = OSData::withBytes(var, n * 8)) {   // base, mask pairs
            setProperty("phx-msr-mtrr-var", d);
            d->release();
        }
    }
    gBringup = this;
    setProperty("phx-stage", "E3");
    setProperty("phx-debug", debug);
    setProperty("phx-fb-aper-phys", fbAperPhys, 64);
    setProperty("phx-fb-aper-len", fbAperLen, 64);
    setProperty("phx-vram-tmr-off", fTmrOff, 64);
    setProperty("phx-vram-tmr-size", fTmrSize, 64);
    setProperty("phx-vram-cursor-off", fCursorOff, 64);
    if (!gGvaxLock)
        gGvaxLock = IOLockAlloc();
    if (gGvaxLock && !gGvaxNotifier) {
        if (OSDictionary *m = serviceMatching("NMXAccel")) {
            gGvaxNotifier = addMatchingNotification(gIOFirstPublishNotification, m, phxGvaxPublished, nullptr);
            m->release();
        }
    }
    static IOPMPowerState kPowerStates[2] = {
        { kIOPMPowerStateVersion1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
        { kIOPMPowerStateVersion1, kIOPMPowerOn, kIOPMPowerOn, kIOPMPowerOn, 0, 0, 0, 0, 0, 0, 0, 0 },
    };
    PMinit();
    provider->joinPMtree(this);
    registerPowerDriver(this, kPowerStates, 2);
    IOLog("PhxBringup: service up (mmio %s, bar0 %s %llu MiB, debug %d)\n", mmio ? "mapped" : "unmapped",
          fbAper ? "mapped" : "unmapped", (unsigned long long)(fbAperLen >> 20), debug);
    registerService();
    return true;
}

IOReturn PhxBringup::setPowerState(unsigned long ordinal, IOService *) {
    if (ordinal == 0) {
        isSleeping = true;
        didSleep = true;
        OSIncrementAtomic(&gSleepCount);
        if (gpuLock && (gq[0].ready || gq[1].ready)) {
            for (int sleepIter = 0; sleepIter < 2000 && gpuRetired() < __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE); sleepIter++)
                IOSleep(1);
            IOLockLock(gpuLock);
            __atomic_store_n(&retiredAtSleep, gpuRetired(), __ATOMIC_RELEASE);
            const bool hadVcn = gq[2].ready && !gq[2].wedged;
            __atomic_store_n(&suspended, true, __ATOMIC_RELEASE);
            vcnSuspended = hadVcn;
            gSuspendedMask = 1 | (hadVcn ? 2 : 0);
            __atomic_store_n(&gq[0].ready, false, __ATOMIC_RELEASE);
            __atomic_store_n(&gq[1].ready, false, __ATOMIC_RELEASE);
            __atomic_store_n(&gq[2].ready, false, __ATOMIC_RELEASE);
            __atomic_store_n(&gq[0].wbActive, false, __ATOMIC_RELEASE);
            __atomic_store_n(&gq[1].wbActive, false, __ATOMIC_RELEASE);
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
            vcnHub = false;
            mmhubDirty = 0;
            IOLockUnlock(gpuLock);
            IOLog("PhxBringup: sleep: submissions held at seq %llu (emitted %llu, vcn=%d)\n",
                  static_cast<unsigned long long>(__atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE)),
                  static_cast<unsigned long long>(__atomic_load_n(&gSeq, __ATOMIC_ACQUIRE)), hadVcn ? 1 : 0);
        }
        if (pipe[0].lock && pipe[1].lock && sdmaLock) {
            IOLockLock(pipe[0].lock);
            IOLockLock(pipe[1].lock);
            IOLockLock(sdmaLock);
            if (sdmaUp)
                sdmaStop(false);
            sdmaUp = false;
            sdLastUseWb = false;
            __atomic_store_n(&sdWbAllowed, true, __ATOMIC_RELEASE);
            if (blitCtx)
                blitHwDirty = true;
            for (uint32_t pipeIdx = 0; pipeIdx < kScanPipeCount; pipeIdx++) {
                pipe[pipeIdx].scanFront = -1;
                pipe[pipeIdx].scanPrevFront = -1;
            }
            pipe[1].gopHi = 0;
            pipe[1].gopLo = 0;
            pipe[1].gopOff = 0;
            pipe[1].scanBytes = 0;
            __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
            __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
            sdTimeoutRun = 0;
            IOLockUnlock(sdmaLock);
            IOLockUnlock(pipe[1].lock);
            IOLockUnlock(pipe[0].lock);
        }
        if (hdmiLock) {
            IOLockLock(hdmiLock);
            hdmiReqFlags &= ~PHX_HDMI_REQ_F_SWITCHING;
            __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
            __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
            IOLockUnlock(hdmiLock);
        }
        setProperty("phx-hdmi-switching", false);
        phxPowerSetPaused(true);
    } else if (didSleep) {
        isSleeping = false;
        wakeWbinvdPending = true;
        OSIncrementAtomic(&gWakeCount);
        if (pci) {
            pci->setBusMasterEnable(true);
            pci->setMemoryEnable(true);
        }
        phxPowerSetPaused(false);
        IOLog("PhxBringup: wake: %s (vcn=%d)\n",
              suspended ? "waiting for bring-up to re-adopt queues" : "nothing held",
              vcnSuspended ? 1 : 0);
    }
    return kIOPMAckImplied;
}

void PhxBringup::abortVcnResumeWait() {
    if (!gpuLock)
        return;
    IOLockLock(gpuLock);
    if (vcnSuspended) {
        vcnSuspended = false;
        gSuspendedMask = suspended ? 1 : 0;
        IOLockWakeup(gpuLock, &vcnResumeEvent, false);
        IOLog("PhxBringup: VCN resume wait aborted, waiting VCN submissions released\n");
    }
    IOLockUnlock(gpuLock);
    setProperty("phx-vcn", 0ull, 32);
    gVcnUp = 0;
    phxGvaxApply();
}

void PhxBringup::stop(IOService *provider) {
    if (gGvaxNotifier) {
        gGvaxNotifier->remove();
        gGvaxNotifier = nullptr;
    }
    gVcnUp = 0;
    phxGvaxApply();
    if (gGvaxLock) {
        IOLock *l = gGvaxLock;
        gGvaxLock = nullptr;
        IOLockFree(l);
    }
    if (gSysctlUp) {
        sysctl_unregister_oid(&sysctl__debug_phxbos_flush);
        sysctl_unregister_oid(&sysctl__debug_phxbos_flush_bytes);
        sysctl_unregister_oid(&sysctl__debug_phxhost_ro);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_sem_miss);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_ack_miss);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_gvax);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_gvax_shown);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_gva_enc);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_gva_enc_shown);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_hung);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_hung_n);
        sysctl_unregister_oid(&sysctl__debug_phxvmbind_waits);
        sysctl_unregister_oid(&sysctl__debug_phxvmbind_timeouts);
        sysctl_unregister_oid(&sysctl__debug_phxring_waits);
        sysctl_unregister_oid(&sysctl__debug_phxwait_fifo);
        sysctl_unregister_oid(&sysctl__debug_phxwait_fifo_vcn);
        sysctl_unregister_oid(&sysctl__debug_phx_sleep_count);
        sysctl_unregister_oid(&sysctl__debug_phx_wake_count);
        sysctl_unregister_oid(&sysctl__debug_phx_power_pauses);
        sysctl_unregister_oid(&sysctl__debug_phx_power_resumes);
        sysctl_unregister_oid(&sysctl__debug_phx_suspended);
        sysctl_unregister_oid(&sysctl__debug_phx_vcn_resume_abort);
        sysctl_unregister_oid(&sysctl__debug_phxclose_waits);
        sysctl_unregister_oid(&sysctl__debug_phxclose_timeouts);
        sysctl_unregister_oid(&sysctl__debug_phxbofree_stale);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_jobs);
        sysctl_unregister_oid(&sysctl__debug_phxvcn_bar0_skips);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_verify);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_state);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_copies);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_us_sum);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_busy);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_mismatch);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_moving);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_gpuwait_us);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_gpulate);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_lastbad);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_late_ok);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_recoveries);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_triple);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_triple_hits);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_flipwait_us);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_pid_waits);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_p1_copies);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_p1_state);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_p1_busy);
        sysctl_unregister_oid(&sysctl__debug_phx_hdmi_req_seq);
        sysctl_unregister_oid(&sysctl__debug_phx_hdmi_switching);
        sysctl_unregister_oid(&sysctl__debug_phxva_maps);
        sysctl_unregister_oid(&sysctl__debug_phxva_unmaps);
        sysctl_unregister_oid(&sysctl__debug_phxva_us_sum);
        sysctl_unregister_oid(&sysctl__debug_phxdmcub);
        sysctl_unregister_oid(&sysctl__debug_phxgpu_capture_dw);
        sysctl_unregister_oid(&sysctl__debug_phxgpu_capture);
        sysctl_unregister_oid(&sysctl__debug_phxgpu_ib);
        sysctl_unregister_oid(&sysctl__debug_phxgpu_prof);
        sysctl_unregister_oid(&sysctl__debug_phxalloc);
        sysctl_unregister_oid(&sysctl__debug_phxscanout_selftest);
        sysctl_unregister_oid(&sysctl__debug_phxpower);
        sysctl_unregister_oid(&sysctl__debug_phxcppc);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_enable);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_mhz);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_epp);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_boost_epp);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_boost_n);
        sysctl_unregister_oid(&sysctl__debug_phxcppc_rdv_count);
        sysctl_unregister_oid(&sysctl__debug_phxcpu_mode);
        sysctl_unregister_oid(&sysctl__debug_phxcpu_epp);
        sysctl_unregister_oid(&sysctl__debug_phxalib);
        sysctl_unregister_oid(&sysctl__debug_phxalib_status);
        sysctl_unregister_oid(&sysctl__debug_phxpm);
        sysctl_unregister_oid(&sysctl__debug_phxpm_table);
        sysctl_unregister_oid(&sysctl__debug_phxpm_status);
        sysctl_unregister_oid(&sysctl__debug_phxsmu_features);
        sysctl_unregister_oid(&sysctl__debug_phxgfx_max);
        sysctl_unregister_oid(&sysctl__debug_phxgfx_status);
        sysctl_unregister_oid(&sysctl__debug_phxgfx_gov);
        sysctl_unregister_oid(&sysctl__debug_phxgfx_gov_status);
        sysctl_unregister_oid(&sysctl__debug_phxgfx_min);
        sysctl_unregister_oid(&sysctl__debug_phxboost_gfx_min);
        sysctl_unregister_oid(&sysctl__debug_phxboost_gfx_cur);
        sysctl_unregister_oid(&sysctl__debug_phxboost_gfx_err);
        sysctl_unregister_oid(&sysctl__debug_phxboost_fast_hits);
        sysctl_unregister_oid(&sysctl__debug_phxboost_min_frames);
        sysctl_unregister_oid(&sysctl__debug_phxboost_min_wait_us);
        sysctl_unregister_oid(&sysctl__debug_phxboost_hold_ms);
        sysctl_unregister_oid(&sysctl__debug_phxboost_filter);
        sysctl_unregister_oid(&sysctl__debug_phx_bg_inflight_cap);
        sysctl_unregister_oid(&sysctl__debug_phx_bg_throttled);
        sysctl_unregister_oid(&sysctl__debug_phx_bg_wait_us);
        sysctl_unregister_oid(&sysctl__debug_phx_wait_spin_us);
        sysctl_unregister_oid(&sysctl__debug_phx_wait_sleep_us);
        sysctl_unregister_oid(&sysctl__debug_phx_wait_sleep_n);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_allocs);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_live);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_bytes);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_peak_bytes);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_uc_skip);
        sysctl_unregister_oid(&sysctl__debug_phx_bo_nc_wbinvd);
        sysctl_unregister_oid(&sysctl__debug_phx_wb_fence);
        sysctl_unregister_oid(&sysctl__debug_phx_wb_fence_hits);
        sysctl_unregister_oid(&sysctl__debug_phx_wb_fence_rebinds);
        sysctl_unregister_oid(&sysctl__debug_phx_wb_fence_status);
        sysctl_unregister_oid(&sysctl__debug_phx_vbl_gate_us);
        sysctl_unregister_oid(&sysctl__debug_phx_bg_hard_ms);
        sysctl_unregister_oid(&sysctl__debug_phx_vbl_gated_n);
        sysctl_unregister_oid(&sysctl__debug_phx_vbl_gated_us);
        sysctl_unregister_oid(&sysctl__debug_phx_vbl_ws_gated_n);
        sysctl_unregister_oid(&sysctl__debug_phx_vbl_period_us);
        sysctl_unregister_oid(&sysctl__debug_phx_dvfs_auto);
        sysctl_unregister_oid(&sysctl__debug_phx_dvfs_status);
        sysctl_unregister_oid(&sysctl__debug_phx_dvfs_t2_wait_us);
        sysctl_unregister_oid(&sysctl__debug_phx_dvfs_t2_dw);
        gSysctlUp = 0;
    }
    if (pipe[0].lock && pipe[1].lock && sdmaLock) {
        IOLockLock(pipe[0].lock);
        IOLockLock(pipe[1].lock);
        IOLockLock(sdmaLock);
        blitReleaseAll();
        IOLockUnlock(sdmaLock);
        IOLockUnlock(pipe[1].lock);
        IOLockUnlock(pipe[0].lock);
    }
    PMstop();
    phxPowerStop();
    gBringup = nullptr;
    clearRing();
    __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
    wbFenceKva = nullptr;
    wbFencePhys = 0;
    wbGartVa = 0;
    if (wbFenceBuf) {
        wbFenceBuf->release();
        wbFenceBuf = nullptr;
    }
    fbAperKva = 0;
    if (fbAper) {
        fbAper->release();
        fbAper = nullptr;
    }
    if (sysBuf) {
        sysBuf->release();
        sysBuf = nullptr;
    }
    OSSafeReleaseNULL(carveMap);
    if (carveLock) {
        IOLockFree(carveLock);
        carveLock = nullptr;
    }
    if (sdmaLock) {
        IOLockFree(sdmaLock);
        sdmaLock = nullptr;
    }
    if (hdmiLock) {
        IOLockFree(hdmiLock);
        hdmiLock = nullptr;
    }
    for (uint32_t pipeIdx = 0; pipeIdx < kScanPipeCount; pipeIdx++) {
        if (pipe[pipeIdx].lock) {
            IOLockFree(pipe[pipeIdx].lock);
            pipe[pipeIdx].lock = nullptr;
        }
    }
    __atomic_store_n(&gq[0].ready, false, __ATOMIC_RELEASE);
    __atomic_store_n(&gq[1].ready, false, __ATOMIC_RELEASE);
    __atomic_store_n(&gq[2].ready, false, __ATOMIC_RELEASE);
    vcnHub = false;
    mmhubDirty = 0;
    for (VmCtx &c : vm) {
        if (c.ptLock)
            IOLockFree(c.ptLock);
        for (IOBufferMemoryDescriptor *b : c.chunk)
            if (b)
                b->release();
        c = VmCtx{};
    }
    for (HwVmid &h : hwv)
        h = HwVmid{};
    if (gpuLock) {
        IOLockFree(gpuLock);
        gpuLock = nullptr;
    }
    if (doorbellMap) {
        doorbellKva = 0;
        doorbellMap->release();
        doorbellMap = nullptr;
    }
    if (mmio) {
        mmioBase = nullptr;
        mmio->release();
        mmio = nullptr;
    }
    if (pci) {
        pci->release();
        pci = nullptr;
    }
    if (smuLock) {
        IOLockFree(smuLock);
        smuLock = nullptr;
    }
    IOService::stop(provider);
}

uint32_t PhxBringup::rreg(uint32_t reg) const {
    return mmioBase[reg];
}

void PhxBringup::wreg(uint32_t reg, uint32_t value) const {
    mmioBase[reg] = value;
}

// FB location (MC, 16 MiB units, FB_BASE bits 23:0) and the system physical address of the carve-out (FB_OFFSET << 24).
void PhxBringup::readFbLayout() {
    // MMHUB 3.0.1 on Phoenix, 3.3.x on Strix Point: the same registers 0x100 dwords apart (src/amd/rdna3_chip.h)
    uint32_t base = rreg(chip->mmhub_fb_location_base) & 0x00FFFFFF;
    uint32_t top = rreg(chip->mmhub_fb_location_top) & 0x00FFFFFF;
    fbMcBase = static_cast<uint64_t>(base) << 24;
    fbSize = top >= base ? (static_cast<uint64_t>(top - base) + 1) << 24 : 0;
    fbPhys = static_cast<uint64_t>(rreg(chip->mmhub_fb_offset)) << 24;
    setProperty("phx-fb-mc-base", fbMcBase, 64);
    setProperty("phx-fb-size", fbSize, 64);
    setProperty("phx-fb-phys", fbPhys, 64);
    static constexpr uint64_t kCursorReserveOff = 0x06400000ull;
    static constexpr uint64_t kCursorReserveSize = 0x80000ull;
    if (fbAperLen >= kCursorReserveOff + kCursorReserveSize)
        fCursorOff = kCursorReserveOff;
    else
        fCursorOff = 0ull;
    if (rdna3_is_gc115(chip)) {
        if (fbSize >= 0x40000000ull)
            fTmrOff = fbSize - 0x20000000ull;
        else if (fbSize > 0x0A000000ull)
            fTmrOff = (fbSize - 0x0A000000ull) & ~0x1FFFFFull;
        else
            fTmrOff = 0ull;
        fTmrSize = 0ull;
    } else {
        fTmrOff = PHX_VRAM_TMR_OFF;
        fTmrSize = 0ull;
    }
    setProperty("phx-vram-tmr-off", fTmrOff, 64);
    setProperty("phx-vram-tmr-size", fTmrSize, 64);
    setProperty("phx-vram-cursor-off", fCursorOff, 64);
    // About This Mac / System Information name the GPU from the PCI device's "model" and size its memory from
    // "VRAM,totalMB"; without them the 780M read "Display, 15 MB" (the boot framebuffer)
    if (OSData *m = OSData::withBytes(chip->model, static_cast<unsigned>(strlen(chip->model) + 1))) {
        pci->setProperty("model", m);
        m->release();
    }
    if (fbSize)
        pci->setProperty("VRAM,totalMB", fbSize >> 20, 32);
}

void PhxBringup::clearRing() {
    ringMc = ringOff = 0;
    cmdOff = cmdMc = fenceOff = fenceMc = 0;
    fenceCounter = 0;
    tmrOff = tmrMc = tmrSize = 0;
    fTmrSize = 0;
    fwBufOff = fwBufMc = fwBufSize = 0;
    tmrSetUp = false;
}

// Drain the host data path so the PSP sees our VRAM writes before we ring the doorbell (C2PMSG_67).
void PhxBringup::hdpFlush() const {
    if (hdpFlushDword)
        wreg(hdpFlushDword, 0);
    (void)rreg(0x0DE3);   // read-back barrier (GRBM_STATUS), as in the reference
}

// Read-only: count dwords from VRAM at byteOff, through the BAR0 aperture. Used by debug selector 102 to
// find the live console framebuffer and a free (all-zero) VRAM region for the PSP structures.
// The carve-out past the BAR, one uncached 1 MiB chunk at a time (carveLock held). nullptr past the carve-out.
volatile uint32_t *PhxBringup::carvePtr(uint64_t off) {
    if (!fbPhys || off + 4 > fbSize)
        return nullptr;
    const uint64_t chunk = off & ~0xFFFFFull;
    if (chunk != carveChunk) {
        OSSafeReleaseNULL(carveMap);
        carveChunk = ~0ull;
        if (IOMemoryDescriptor *md = IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(fbPhys + chunk),
                                                                              1u << 20, kIODirectionInOut)) {
            carveMap = md->map(kIOMapInhibitCache);
            md->release();
        }
        if (!carveMap)
            return nullptr;
        carveChunk = chunk;
    }
    return reinterpret_cast<volatile uint32_t *>(carveMap->getVirtualAddress() + (off - chunk));
}

IOReturn PhxBringup::vramRead(uint32_t byteOff, uint32_t count, uint32_t *out) {
    if (!fbAper)
        return kIOReturnNotReady;
    if ((byteOff & 3) || count > 256)
        return kIOReturnBadArgument;
    if (static_cast<uint64_t>(byteOff) + static_cast<uint64_t>(count) * 4 > fbAperLen) {   // past the BAR (build 41)
        if (!carveLock || ((byteOff + count * 4 - 1) & ~0xFFFFFu) != (byteOff & ~0xFFFFFu))
            return kIOReturnBadArgument;   // one chunk per call
        IOLockLock(carveLock);
        volatile uint32_t *p = carvePtr(byteOff);
        for (uint32_t i = 0; p && i < count; i++)
            out[i] = p[i];
        IOLockUnlock(carveLock);
        return p ? kIOReturnSuccess : kIOReturnBadArgument;
    }
    volatile uint32_t *v = reinterpret_cast<volatile uint32_t *>(fbAper->getVirtualAddress() + byteOff);
    for (uint32_t i = 0; i < count; i++)
        out[i] = v[i];
    return kIOReturnSuccess;
}

// Write one MMIO dword (bring-up experimentation; root + phxdebug only). Returns the readback.
IOReturn PhxBringup::writeReg(uint32_t reg, uint32_t value, uint32_t *readback) {
    if (!mmio)
        return kIOReturnNotReady;
    if ((static_cast<uint64_t>(reg) + 1) * 4 > mmio->getLength())
        return kIOReturnBadArgument;
    wreg(reg, value);
    __asm__ __volatile__("mfence" ::: "memory");
    *readback = rreg(reg);
    return kIOReturnSuccess;
}

// Write one dword into VRAM at byteOff through the BAR0 aperture.
// op 1: allocate a physically contiguous buffer of a bytes (replaces any previous), out0 = physical address
// op 2: read dword at byte offset a -> out1;  op 3: write dword b at byte offset a;  op 4: free
IOReturn PhxBringup::sysMem(uint64_t op, uint64_t a, uint64_t b, uint64_t *out0, uint64_t *out1) {
    *out0 = *out1 = 0;
    if (op == 1) {
        if (sysBuf) {
            sysBuf->release();
            sysBuf = nullptr;
        }
        if (a == 0 || a > (64ull << 20))
            return kIOReturnBadArgument;
        sysBuf = IOBufferMemoryDescriptor::inTaskWithPhysicalMask(
            kernel_task, kIODirectionInOut | kIOMemoryPhysicallyContiguous, a, 0x00007FFFFFFFF000ull);
        if (!sysBuf)
            return kIOReturnNoMemory;
        bzero(sysBuf->getBytesNoCopy(), a);
        *out0 = sysBuf->getPhysicalAddress();
        *out1 = sysBuf->getLength();
        return kIOReturnSuccess;
    }
    if (!sysBuf)
        return kIOReturnNotReady;
    if (op == 4) {
        sysBuf->release();
        sysBuf = nullptr;
        return kIOReturnSuccess;
    }
    if ((a & 3) || a + 4 > sysBuf->getLength())
        return kIOReturnBadArgument;
    volatile uint32_t *p = reinterpret_cast<volatile uint32_t *>(static_cast<uint8_t *>(sysBuf->getBytesNoCopy()) + a);
    if (op == 2) {
        __asm__ __volatile__("clflush (%0)\n\tmfence" ::"r"(p) : "memory");
        *out1 = *p;
        *out0 = sysBuf->getPhysicalAddress();
        return kIOReturnSuccess;
    }
    if (op == 3) {
        *p = static_cast<uint32_t>(b);
        __asm__ __volatile__("clflush (%0)\n\tmfence" ::"r"(p) : "memory"); // GPU walker may not snoop CPU caches
        return kIOReturnSuccess;
    }
    return kIOReturnBadArgument;
}

// ---- E8: GPU execution ------------------------------------------------------------------------------------
// Everything here reproduces what tools/phxctl/mesboot.c proved on the 780M: VMID 8 with a 4-level table in
// system memory (PDE = next|VALID|SYSTEM|SNOOPED, no BFS/TF since gmc_v11 has translate_further off), system-page
// PTEs with MTYPE 4, invalidation on engine 17, and an ACQUIRE/RELEASE_MEM GL2 writeback after each IB.
static constexpr uint32_t kFirstUserVmid = 8, kNumUserVmids = 8;   // VMIDs 8..15, lent to client contexts (vmBind)
static constexpr uint64_t kPteSysFlags = 0x77ull | (4ull << 48);  // VALID SYSTEM SNOOPED EXEC READ WRITE, MTYPE 4
static constexpr uint64_t kPteSysNcFlags = 0x73ull;
static constexpr uint64_t kPteWrite = 1ull << 6;                   // AMDGPU_PTE_WRITEABLE
static constexpr uint64_t kPtAddrMask = 0x0000FFFFFFFFF000ull;
// GC registers from the chip profile (absolute dword index): context n = context 0 + n (CNTL) / + 2n (address pairs);
// TLB invalidations go through engine 17, the one amdgpu uses for GMC flushes.
static constexpr uint32_t kInvEng = 17;

static inline void flushLine(const volatile void *p) {
    __asm__ __volatile__("clflush (%0)" ::"r"(p) : "memory");
}

static inline void flushLineOpt(const volatile void *p) {
    __asm__ __volatile__("clflushopt (%0)" ::"r"(p) : "memory");
}

static void phxWbinvdCb(void *) {
    __asm__ __volatile__("wbinvd" ::: "memory");
}

uint64_t *PhxBringup::ptTable(const VmCtx &c, uint64_t phys) const {
    for (uint32_t i = 0; i < kPtChunks && c.chunk[i]; i++)
        if (phys - c.chunkPhys[i] < kPtChunkBytes)
            return reinterpret_cast<uint64_t *>(static_cast<uint8_t *>(c.chunk[i]->getBytesNoCopy()) + (phys - c.chunkPhys[i]));
    return nullptr;
}

// The physical address of table i, allocating (zeroed, flushed) the chunk it lives in; 0 when that fails.
uint64_t PhxBringup::ptTablePhys(VmCtx &c, uint32_t i) {
    const uint32_t k = i / kPtChunkPages;
    if (k >= kPtChunks)
        return 0;
    if (!c.chunk[k]) {
        IOBufferMemoryDescriptor *b = IOBufferMemoryDescriptor::inTaskWithPhysicalMask(
            kernel_task, kIODirectionInOut | kIOMemoryPhysicallyContiguous, kPtChunkBytes, kPtAddrMask);
        if (!b)
            return 0;
        uint8_t *p = static_cast<uint8_t *>(b->getBytesNoCopy());
        bzero(p, kPtChunkBytes);
        for (uint32_t o = 0; o < kPtChunkBytes; o += 64)
            flushLineOpt(p + o);
        __asm__ __volatile__("mfence" ::: "memory");
        c.chunk[k] = b;
        c.chunkPhys[k] = b->getPhysicalAddress();
    }
    return c.chunkPhys[k] + static_cast<uint64_t>(i % kPtChunkPages) * 4096;
}

uint64_t *PhxBringup::vmPte(VmCtx &c, uint64_t va, bool alloc) {
    uint64_t tbl = c.phys;
    for (int shift = 39; shift >= 21; shift -= 9) {
        uint64_t *t = ptTable(c, tbl);
        if (!t)
            return nullptr;
        uint64_t *e = t + ((va >> shift) & 511);
        if (!(*e & 1)) {
            if (!alloc || c.used >= c.pages)
                return nullptr;
            const uint64_t child = ptTablePhys(c, c.used);
            if (!child)
                return nullptr;
            c.used++;
            afPeak(6, c.used);
            *e = child | 7;
            flushLineOpt(e);
            __asm__ __volatile__("mfence" ::: "memory");
        }
        tbl = *e & kPtAddrMask;
    }
    uint64_t *t = ptTable(c, tbl);
    return t ? t + ((va >> 12) & 511) : nullptr;
}

void PhxBringup::vmFlushTlb(uint32_t vmid) const {
    __asm__ __volatile__("mfence" ::: "memory");
    wreg(chip->gcvm.inv_eng0_req + kInvEng, 0x00F80000u | (1u << vmid) | 1u);
    for (int i = 0; i < 1000 && !(rreg(chip->gcvm.inv_eng0_ack + kInvEng) & (1u << vmid)); i++)
        IODelay(1);
    if (vcnHub && vmid >= kFirstUserVmid && vmid < kFirstUserVmid + kNumUserVmids) {
        const GpuQueue &vcnQueue = gq[2];
        const uint64_t vmidVcnSeq = hwv[vmid - kFirstUserVmid].lastSeqQ[2];
        bool vmidVcnBusy = false;
        if (vcnQueue.ready && vmidVcnSeq != 0ull) {
            const uint32_t vcnHead = __atomic_load_n(&vcnQueue.head, __ATOMIC_ACQUIRE);
            const uint32_t vcnTail = __atomic_load_n(&vcnQueue.tail, __ATOMIC_ACQUIRE);
            uint64_t vcnDone = 0ull;
            if (vcnHead == vcnTail) {
                vcnDone = __atomic_load_n(&vcnQueue.cachedFence, __ATOMIC_ACQUIRE);
                OSAddAtomic64(1, &gVcnBar0Skips);
            } else {
                vcnDone = queueFence(vcnQueue);
            }
            vmidVcnBusy = (vcnDone < vmidVcnSeq);
        }
        if (vmidVcnBusy)
            mmhubFlush(vmid);
        else
            mmhubDirty |= (1u << vmid);
    }
}

// MMHUB's context for a client VMID: the same page tables as the GC hub's (Linux shares one root between the hubs too)
void PhxBringup::mmhubBind(uint32_t vmid, uint64_t phys) const {
    wreg(MMVM_CONTEXT0_PAGE_TABLE_BASE_ADDR_LO32 + 2 * vmid, static_cast<uint32_t>(phys | 3));
    wreg(MMVM_CONTEXT0_PAGE_TABLE_BASE_ADDR_HI32 + 2 * vmid, static_cast<uint32_t>(phys >> 32));
    wreg(MMVM_CONTEXT0_CNTL + vmid, 0x01fffe07);
    wreg(MMVM_CONTEXT0_PAGE_TABLE_START_ADDR_LO32 + 2 * vmid, 0);
    wreg(MMVM_CONTEXT0_PAGE_TABLE_START_ADDR_HI32 + 2 * vmid, 0);
    wreg(MMVM_CONTEXT0_PAGE_TABLE_END_ADDR_LO32 + 2 * vmid, 0xffffffff);
    wreg(MMVM_CONTEXT0_PAGE_TABLE_END_ADDR_HI32 + 2 * vmid, 0xf);
}

// MMHUB TLB flush of one VMID on invalidation engine 17, with FLUSH_TYPE 1 (mmhub_v3_3_get_invalidate_req).
// Build 52: serialized by gpuLock, so skip reading MMVM_INVALIDATE_ENG17_SEM (which never returned 1 under XNU and
// burned 20 us of IODelay(1) inside gpuLock on every single vmMap/vmUnmap: 172k misses = 3.45 s of lock hold).
void PhxBringup::mmhubFlush(uint32_t vmid) const {
    mmhubDirty &= ~(1u << vmid);
    wreg(MMVM_INVALIDATE_ENG17_REQ, 0x00F90000u | (1u << vmid));
    bool acked = false;
    for (int i = 0; i < 1000 && !(acked = rreg(MMVM_INVALIDATE_ENG17_ACK) & (1u << vmid)); i++)
        IODelay(1);
    if (!acked) {
        OSIncrementAtomic(&gVcnAckMiss);
        if (OSIncrementAtomic(&gVcnSemLogged) < 3)
            IOLog("PhxBringup: MMHUB flush of VMID %u NOT acked in 1 ms (ack 0x%08x)\n",
                  vmid, rreg(MMVM_INVALIDATE_ENG17_ACK));
    }
}

// Takes a free context: empty tables (root only), no hardware VMID until its first submission. Returns its handle,
// 0 when all kMaxCtx are in use.
uint32_t PhxBringup::vmidAlloc() {
    if (!gpuReady())
        return 0;
    IOLockLock(gpuLock);
    for (uint32_t i = 0; i < kMaxCtx; i++) {
        VmCtx &c = vm[i];
        if (c.busy)
            continue;
        if (!c.chunk[0]) {
            c.phys = ptTablePhys(c, 0);
            if (!c.phys)
                break;
            c.pages = kPtChunks * kPtChunkPages;
        }
        c.used = 1;
        c.busy = true;
        c.hw = 0;
        IOLockUnlock(gpuLock);
        return i + 1;
    }
    IOLockUnlock(gpuLock);
    return 0;
}

// build 67: a hardware VMID can be pointed elsewhere once every queue it ran on is past its newest job there. Build 66
// asked gpuRetired() instead, so one hung VCN job (any client's) pinned all eight VMIDs for good. A wedged VCN queue's
// fence never moves: the VMIDs its jobs ran in stay out of use, which is what they must (MMHUB may still reach them).
bool PhxBringup::hwvIdle(const HwVmid &hwSlot) const {
    for (int queueIdx = 0; queueIdx < 3; queueIdx++) {
        const GpuQueue &queueRef = gq[queueIdx];
        const uint64_t targetSeq = hwSlot.lastSeqQ[queueIdx];
        if (!queueRef.ready || targetSeq == 0ull)
            continue;
        uint64_t doneFence = 0ull;
        if (queueRef.vcn) {
            const uint32_t vcnHead = __atomic_load_n(&queueRef.head, __ATOMIC_ACQUIRE);
            const uint32_t vcnTail = __atomic_load_n(&queueRef.tail, __ATOMIC_ACQUIRE);
            if (vcnHead == vcnTail) {
                doneFence = __atomic_load_n(&queueRef.cachedFence, __ATOMIC_ACQUIRE);
                OSAddAtomic64(1, &gVcnBar0Skips);
            } else {
                doneFence = queueFence(queueRef);
            }
        } else {
            doneFence = queueFence(queueRef);
        }
        if (targetSeq > doneFence)
            return false;
    }
    return true;
}

// Points a hardware VMID at the context's tables for a submission (gpuLock held): the one it already has, a free one,
// or the least recently used one whose submissions the GPU has all finished. 0 when none is idle now: build 67 waits in
// gpuAcquire with gpuLock released (build 66 spun here, inside the lock, for up to 2 s).
uint32_t PhxBringup::vmBindTry(uint32_t handle) {
    VmCtx &c = vm[handle - 1];
    const uint64_t now = ++hwTick;
    if (c.hw) {
        hwv[c.hw - kFirstUserVmid].lastUse = now;
        return c.hw;
    }
    int pick = -1;
    uint64_t oldest = ~0ull;
    for (uint32_t i = 0; i < kNumUserVmids; i++) {
        // build 55: a VMID whose context was released after a timed-out wait may still have work running
        if (!hwvIdle(hwv[i]))
            continue;
        if (!hwv[i].ctx) {
            pick = static_cast<int>(i);
            break;
        }
        if (hwv[i].lastUse < oldest) {
            oldest = hwv[i].lastUse;
            pick = static_cast<int>(i);
        }
    }
    if (pick < 0)
        return 0;
    HwVmid &h = hwv[pick];
    if (h.ctx)
        vm[h.ctx - 1].hw = 0;
    h.ctx = handle;
    h.lastSeqQ[0] = h.lastSeqQ[1] = h.lastSeqQ[2] = 0;
    h.lastUse = now;
    const uint32_t vmid = kFirstUserVmid + static_cast<uint32_t>(pick);
    c.hw = vmid;
    const rdna3_gcvm_regs &g = chip->gcvm;
    wreg(g.ctx0_pt_base_lo + 2 * vmid, static_cast<uint32_t>(c.phys | 3));
    wreg(g.ctx0_pt_base_lo + 2 * vmid + 1, static_cast<uint32_t>(c.phys >> 32));
    wreg(g.ctx0_cntl + vmid, 0x01fffe07);
    wreg(g.ctx0_pt_start_lo + 2 * vmid, 0);
    wreg(g.ctx0_pt_start_lo + 2 * vmid + 1, 0);
    wreg(g.ctx0_pt_end_lo + 2 * vmid, 0xffffffff);
    wreg(g.ctx0_pt_end_lo + 2 * vmid + 1, 0xf);
    if (vcnHub)
        mmhubBind(vmid, c.phys);
    vmFlushTlb(vmid);
    return vmid;
}

// Returns a context once the GPU is past the client's last submission (bounded wait): the tables used so far are
// cleared, so nothing the client mapped stays reachable, and its hardware VMID (if any) is freed.
void PhxBringup::vmidFree(uint32_t handle, uint64_t lastSeq) {
    if (!vmCtx(handle))
        return;
    // build 67: the client's own work (every queue, a wedged VCN's jobs aside), not everything the GPU was given before it
    vcnWatch();
    bool late = false;
    if (!clientSeqDone(handle, lastSeq)) {
        OSIncrementAtomic(&gCloseWaits);
        for (int i = 0; i < 2000 && !clientSeqDone(handle, lastSeq); i++)
            IOSleep(1);
        if ((late = !clientSeqDone(handle, lastSeq))) {
            OSIncrementAtomic(&gCloseTimeouts);
            IOLog("PhxBringup: a closing client's GPU work (seq %llu, retired %llu) is not done after 2 s; its tables are "
                  "cleared before its buffers are released\n", (unsigned long long)lastSeq, (unsigned long long)gpuRetired());
        }
    }
    VmCtx &c = vm[handle - 1];
    if (c.ptLock)
        IOLockLock(c.ptLock);
    IOLockLock(gpuLock);
    const uint32_t hwWas = c.hw;
    if (c.hw) {
        vmFlushTlb(c.hw);
        hwv[c.hw - kFirstUserVmid].ctx = 0;
        c.hw = 0;
    }
    // Build 52: keep c.busy = true so vmidAlloc skips this context, but zero + clflush its page tables OUTSIDE gpuLock
    // so an exiting browser/helper process never stalls WindowServer's submissions for milliseconds.
    const uint32_t usedPages = c.used;
    IOLockUnlock(gpuLock);
    for (uint32_t k = 0; k < kPtChunks && c.chunk[k] && k * kPtChunkPages < usedPages; k++) {
        const uint32_t n = usedPages - k * kPtChunkPages < kPtChunkPages ? usedPages - k * kPtChunkPages : kPtChunkPages;
        uint8_t *p = static_cast<uint8_t *>(c.chunk[k]->getBytesNoCopy());
        bzero(p, static_cast<size_t>(n) * 4096);
        for (uint32_t o = 0; o < n * 4096u; o += 64)
            flushLineOpt(p + o);
    }
    __asm__ __volatile__("mfence" ::: "memory");
    IOLockLock(gpuLock);
    if (late && hwWas)   // work still running on that VMID: drop what its TLB cached between the first flush and the zeroing
        vmFlushTlb(hwWas);
    c.used = 1;
    c.busy = false;
    IOLockUnlock(gpuLock);
    if (c.ptLock)
        IOLockUnlock(c.ptLock);
}

void PhxBringup::runWakeWbinvd() {
    wakeWbinvdPending = false;
    mp_rendezvous_no_intrs(phxWbinvdCb, nullptr);
    OSAddAtomic64(1, &gBoNcWakeWbinvd);
    IOLog("PhxBringup: wake: full-CPU wbinvd completed (nc_live=%lld, nc_bytes=%lld, count=%lld)\n",
          static_cast<long long>(__atomic_load_n(&gBoNcLive, __ATOMIC_ACQUIRE)),
          static_cast<long long>(__atomic_load_n(&gBoNcBytes, __ATOMIC_ACQUIRE)),
          static_cast<long long>(__atomic_load_n(&gBoNcWakeWbinvd, __ATOMIC_ACQUIRE)));
}

void PhxBringup::initWbFencePage() {
    if (wbFenceBuf)
        return;
    IOBufferMemoryDescriptor *pageDesc = IOBufferMemoryDescriptor::inTaskWithPhysicalMask(
        kernel_task, kIODirectionInOut | kIOMemoryPhysicallyContiguous, PAGE_SIZE, kPtAddrMask);
    if (!pageDesc) {
        IOLog("PhxBringup: WB fence page allocation failed; staying on VRAM fence\n");
        return;
    }
    uint8_t *pagePtr = static_cast<uint8_t *>(pageDesc->getBytesNoCopy());
    const uint64_t physAddr = pageDesc->getPhysicalAddress();
    if (!pagePtr || !physAddr || (physAddr & 0xFFFull) != 0ull) {
        pageDesc->release();
        return;
    }
    bzero(pagePtr, PAGE_SIZE);
    for (uint32_t lineOff = 0u; lineOff < PAGE_SIZE; lineOff += 64u)
        flushLineOpt(pagePtr + lineOff);
    __asm__ __volatile__("mfence" ::: "memory");
    wbFenceBuf = pageDesc;
    wbFenceKva = pagePtr;
    wbFencePhys = physAddr;
}

bool PhxBringup::ensureWbGartBoundLocked() {
    const bool anyQueueWb = __atomic_load_n(&gq[0].wbActive, __ATOMIC_ACQUIRE) ||
                            __atomic_load_n(&gq[1].wbActive, __ATOMIC_ACQUIRE);
    if (!wbFenceKva || !wbFencePhys || !mmioBase || !fbAperKva || !fbPhys || !chip) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const rdna3_gcvm_regs &gcvmRegs = chip->gcvm;
    const uint32_t ctx0Cntl = rreg(gcvmRegs.ctx0_cntl);
    if (ctx0Cntl == 0xFFFFFFFFu || (ctx0Cntl & 1u) == 0u || ((ctx0Cntl >> 1) & 3u) != 0u) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t ptBaseLo = rreg(gcvmRegs.ctx0_pt_base_lo);
    const uint64_t ptBaseHi = rreg(gcvmRegs.ctx0_pt_base_lo + 1u);
    const uint64_t ptBaseRaw = (ptBaseHi << 32) | ptBaseLo;
    if ((ptBaseRaw & 3ull) != 1ull) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t ptBasePhys = ptBaseRaw & kPtAddrMask;
    if (ptBasePhys < fbPhys || ptBasePhys - fbPhys >= fbAperLen) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t ptVramOff = ptBasePhys - fbPhys;
    const uint64_t startLo = rreg(gcvmRegs.ctx0_pt_start_lo);
    const uint64_t startHi = rreg(gcvmRegs.ctx0_pt_start_lo + 1u);
    const uint64_t endLo = rreg(gcvmRegs.ctx0_pt_end_lo);
    const uint64_t endHi = rreg(gcvmRegs.ctx0_pt_end_lo + 1u);
    const uint64_t startPage = (startHi << 32) | startLo;
    const uint64_t endPage = (endHi << 32) | endLo;
    if (endPage <= startPage) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t gartPages = endPage - startPage + 1ull;
    if (gartPages < 16ull || gartPages > 1048576ull || ptVramOff + gartPages * 8ull > fbAperLen) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t slotIdx = gartPages - 1ull;
    const uint64_t targetVa = (startPage + slotIdx) << 12;
    if (!vaCanonical(targetVa)) {
        if (!anyQueueWb)
            __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
        return false;
    }
    const uint64_t slotVramOff = ptVramOff + slotIdx * 8ull;
    const uint64_t expectedPte = (wbFencePhys & kPtAddrMask) | kPteSysFlags;
    const uint32_t expectedLo = static_cast<uint32_t>(expectedPte);
    const uint32_t expectedHi = static_cast<uint32_t>(expectedPte >> 32);
    const uint32_t curLo = vram32(slotVramOff);
    const uint32_t curHi = vram32(slotVramOff + 4u);
    if (curLo != expectedLo || curHi != expectedHi || !__atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE) ||
        wbGartVa != targetVa) {
        vram32(slotVramOff) = expectedLo;
        vram32(slotVramOff + 4u) = expectedHi;
        __asm__ __volatile__("sfence" ::: "memory");
        const uint32_t checkLo = vram32(slotVramOff);
        const uint32_t checkHi = vram32(slotVramOff + 4u);
        if (checkLo != expectedLo || checkHi != expectedHi) {
            if (!anyQueueWb)
                __atomic_store_n(&wbGartBound, false, __ATOMIC_RELEASE);
            return false;
        }
        hdpFlush();
        vmFlushTlb(0u);
        wbGartVa = targetVa;
        __atomic_store_n(&wbGartBound, true, __ATOMIC_RELEASE);
        OSAddAtomic64(1, &gWbFenceRebinds);
    }
    return true;
}

void PhxBringup::syncQueueWbModeLocked(GpuQueue &queueRef, bool wantWb) {
    if (queueRef.vcn || !queueRef.ready)
        return;
    const bool curWb = __atomic_load_n(&queueRef.wbActive, __ATOMIC_ACQUIRE);
    if (curWb == wantWb)
        return;
    const uint64_t curDone = queueFence(queueRef);
    const bool isDrained = (queueRef.head == queueRef.tail) || (curDone >= queueRef.fseq[(queueRef.tail - 1u) & 63u]);
    if (!isDrained)
        return;
    if (wantWb) {
        if (!wbFenceKva || !__atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE))
            return;
        volatile uint64_t *wbSlotPtr = reinterpret_cast<volatile uint64_t *>(wbFenceKva + queueRef.wbSlotOff);
        __atomic_store_n(wbSlotPtr, curDone, __ATOMIC_RELEASE);
        flushLineOpt(wbSlotPtr);
        __asm__ __volatile__("mfence" ::: "memory");
        __atomic_store_n(&queueRef.wbActive, true, __ATOMIC_RELEASE);
    } else {
        if (!fbAperKva || queueRef.fenceOff == 0u || static_cast<uint64_t>(queueRef.fenceOff) + 8ull > fbAperLen)
            return;
        volatile uint32_t *vramSlotPtr = reinterpret_cast<volatile uint32_t *>(fbAperKva + queueRef.fenceOff);
        vramSlotPtr[0] = static_cast<uint32_t>(curDone);
        vramSlotPtr[1] = static_cast<uint32_t>(curDone >> 32);
        __asm__ __volatile__("sfence" ::: "memory");
        (void)vramSlotPtr[0];
        hdpFlush();
        __atomic_store_n(&queueRef.wbActive, false, __ATOMIC_RELEASE);
    }
}

void PhxBringup::applyWbFencePolicy() {
    if (!gpuLock)
        return;
    for (uint32_t tryIdx = 0u; tryIdx < 50u; tryIdx++) {
        IOLockLock(gpuLock);
        const bool enableCfg = __atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE) != 0;
        bool gartOk = __atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE);
        if (enableCfg && !gartOk && !__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            gartOk = ensureWbGartBoundLocked();
        const bool wantWb = enableCfg && gartOk && wbFenceKva != nullptr;
        syncQueueWbModeLocked(gq[0], wantWb);
        syncQueueWbModeLocked(gq[1], wantWb);
        const bool q0Aligned = !gq[0].ready || (__atomic_load_n(&gq[0].wbActive, __ATOMIC_ACQUIRE) == wantWb);
        const bool q1Aligned = !gq[1].ready || (__atomic_load_n(&gq[1].wbActive, __ATOMIC_ACQUIRE) == wantWb);
        IOLockUnlock(gpuLock);
        if (q0Aligned && q1Aligned)
            return;
        IOSleep(1);
    }
}

int PhxBringup::wbFenceStatusDump(struct sysctl_req *req) const {
    char outBuf[256];
    const int enabledCfg = __atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE);
    const int boundNow = __atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE) ? 1 : 0;
    const int q0Wb = __atomic_load_n(&gq[0].wbActive, __ATOMIC_ACQUIRE) ? 1 : 0;
    const int q1Wb = __atomic_load_n(&gq[1].wbActive, __ATOMIC_ACQUIRE) ? 1 : 0;
    const int sdmaAllowed = __atomic_load_n(&sdWbAllowed, __ATOMIC_ACQUIRE) ? 1 : 0;
    const int sdmaWb = (enabledCfg && boundNow && sdmaAllowed && wbFenceKva != nullptr) ? 1 : 0;
    const SInt64 rebindsVal = __atomic_load_n(&gWbFenceRebinds, __ATOMIC_RELAXED);
    const SInt64 hitsVal = __atomic_load_n(&gWbFenceHits, __ATOMIC_RELAXED);
    const SInt64 sdmaHitsVal = __atomic_load_n(&gWbFenceSdmaHits, __ATOMIC_RELAXED);
    int outLen = snprintf(
        outBuf, sizeof(outBuf),
        "build=%u enabled=%d bound=%d q0_wb=%d q1_wb=%d q2_vcn_wb=0 sdma_wb=%d rebinds=%lld hits=%lld sdma_hits=%lld gart_va=0x%llx phys=0x%llx",
        PHX_KEXT_BUILD, enabledCfg, boundNow, q0Wb, q1Wb, sdmaWb,
        static_cast<long long>(rebindsVal), static_cast<long long>(hitsVal),
        static_cast<long long>(sdmaHitsVal),
        static_cast<unsigned long long>(wbGartVa), static_cast<unsigned long long>(wbFencePhys));
    if (outLen < 0)
        outLen = 0;
    if (outLen >= static_cast<int>(sizeof(outBuf)))
        outLen = static_cast<int>(sizeof(outBuf)) - 1;
    return SYSCTL_OUT(req, outBuf, static_cast<size_t>(outLen) + 1u);
}

IOReturn PhxBringup::adoptQueue(const uint64_t in[6]) {
    if (!fbAper || !doorbellMap || !mmio || !fbMcBase || !gpuLock)
        return kIOReturnNotReady;
    // in[5] = fence offset | queue index (0 compute, 1 gfx): the fence is 8-byte aligned, so bit 0 is free
    const uint64_t qRingOff = in[0], ringDw = in[1], wbOff = in[2], dbByte = in[3], wptr = in[4], qFenceOff = in[5] & ~1ull;
    const uint32_t qi = static_cast<uint32_t>(in[5] & 1);
    if (ringDw < 256 || ringDw > 65536 || (ringDw & (ringDw - 1)) || (qRingOff & 0xFF) ||
        qRingOff + ringDw * 4 > fbAperLen || (wbOff & 7) || wbOff + 32 > fbAperLen || qFenceOff == 0 || (qFenceOff & 7) ||
        qFenceOff + 8 > fbAperLen || (dbByte & 7) || dbByte + 8 > doorbellMap->getLength())
        return kIOReturnBadArgument;
    if ((qi == 1 && suspended) || (!suspended && wakeWbinvdPending))
        runWakeWbinvd();
    IOLockLock(gpuLock);
    GpuQueue &q = gq[qi];
    __atomic_store_n(&q.ready, false, __ATOMIC_RELEASE);
    const uint32_t savedGen = __atomic_load_n(&q.gen, __ATOMIC_RELAXED);
    const uint32_t oddGen = (savedGen & 1u) ? savedGen : (savedGen + 1u);
    const uint32_t evenGen = oddGen + 1u;
    __atomic_store_n(&q.gen, oddGen, __ATOMIC_RELEASE);
    __atomic_thread_fence(__ATOMIC_ACQ_REL);
    bzero(&q, offsetof(GpuQueue, gen));
    if (qi == 0) {
        uint32_t dropped = 0;
        for (uint32_t i = 0; i < kMaxCtx; i++) {
            if (vm[i].hw) {
                vm[i].hw = 0;
                dropped++;
            }
        }
        for (uint32_t i = 0; i < 8; i++) {
            hwv[i].ctx = 0;
            hwv[i].lastSeqQ[0] = 0;
            hwv[i].lastSeqQ[1] = 0;
            hwv[i].lastSeqQ[2] = 0;
        }
        mmhubDirty = 0;
        if (dropped)
            IOLog("PhxBringup: re-adoption: %u VMID binding(s) dropped\n", dropped);
    }
    q.gfx = qi == 1;
    q.ringOff = static_cast<uint32_t>(qRingOff);
    q.ringDw = static_cast<uint32_t>(ringDw);
    q.wbOff = static_cast<uint32_t>(wbOff);
    __atomic_store_n(&q.fenceOff, static_cast<uint32_t>(qFenceOff), __ATOMIC_RELAXED);
    q.wbSlotOff = (qi == 0u) ? kWbOffCompute : kWbOffGfx;
    q.dbByte = dbByte;
    q.wptr = q.doneEnd = wptr;
    const bool gartBoundNow = ensureWbGartBoundLocked();
    volatile uint32_t *fence = reinterpret_cast<volatile uint32_t *>(fbAperKva + qFenceOff);
    const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
    fence[0] = static_cast<uint32_t>(curSeq);
    fence[1] = static_cast<uint32_t>(curSeq >> 32);
    __asm__ __volatile__("sfence" ::: "memory");
    (void)fence[0];
    if (wbFenceKva) {
        volatile uint64_t *wbSlotPtr = reinterpret_cast<volatile uint64_t *>(wbFenceKva + q.wbSlotOff);
        __atomic_store_n(wbSlotPtr, curSeq, __ATOMIC_RELEASE);
        flushLineOpt(wbSlotPtr);
        __asm__ __volatile__("mfence" ::: "memory");
    }
    hdpFlush();
    const bool useWbNow = (__atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE) != 0) && gartBoundNow && wbFenceKva != nullptr;
    __atomic_store_n(&q.wbActive, useWbNow, __ATOMIC_RELEASE);
    __atomic_store_n(&q.head, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&q.tail, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&q.gen, evenGen, __ATOMIC_RELEASE);
    __atomic_store_n(&q.ready, true, __ATOMIC_RELEASE);
    if (qi == 1 && suspended) {
        __atomic_store_n(&suspended, false, __ATOMIC_RELEASE);
        gSuspendedMask = vcnSuspended ? 2 : 0;
        IOLockWakeup(gpuLock, &resumeEvent, false);
        if (!vcnSuspended)
            IOLockWakeup(gpuLock, &vcnResumeEvent, false);
        IOLog("PhxBringup: resume: gfx/compute submissions released\n");
    }
    IOLockUnlock(gpuLock);
    IOLog("PhxBringup: adopted %s queue ring=+0x%llx (%llu dw) wptr=%llu doorbell=+0x%llx\n",
          qi ? "gfx" : "compute", qRingOff, ringDw, wptr, dbByte);
    return kIOReturnSuccess;
}

// PhxAccel (the NullMoth accelerator in its AMD configuration) starts only on a GPU marked as driven; matching is
// re-run so the accelerator personality, refused at boot, is offered the device again.
IOReturn PhxBringup::claimAccel() {
    if (!pci || !gpuReady())
        return kIOReturnNotReady;
    pci->setProperty("nmxgpu-claimed", kOSBooleanTrue);
    pci->registerService();
    IOLog("PhxBringup: GPU claimed for PhxAccel, matching re-run\n");
    return kIOReturnSuccess;
}

IOReturn PhxBringup::vmMap(uint32_t handle, uint64_t va, IOMemoryDescriptor *md, uint64_t off, uint64_t size, bool readOnly,
                           bool noCpu) {
    const uint64_t basePteFlags = noCpu ? kPteSysNcFlags : kPteSysFlags;
    const uint64_t pteFlags = readOnly ? (basePteFlags & ~kPteWrite) : basePteFlags;
    if (!vmCtx(handle))
        return kIOReturnNotReady;
    VmCtx &c = vm[handle - 1];
    if (!c.ptLock)
        return kIOReturnNotReady;
    IOReturn r = kIOReturnSuccess;
    // Build 49: this runs under gpuLock, which every process's submit takes. Per 4 KiB page it walked all four table
    // levels, asked the descriptor for the page's physical address, and flushed the PTE's cache line, eight times per
    // line: ~3 ms for a large buffer, with every GPU client of the machine waiting. Now the leaf table is walked to
    // once per 2 MiB, a physically contiguous segment is used to its end, and each PTE line is flushed once.
    uint64_t *leaf = nullptr;
    uint64_t leafKey = ~0ull;          // (va >> 21) of `leaf`
    uintptr_t dirty = 0;               // the cache line of PTEs written and not yet flushed
    addr64_t segPa = 0;
    uint64_t segLeft = 0;
    IOLockLock(c.ptLock);
    for (uint64_t p = 0; p < size; p += 4096) {
        if (!segLeft) {
            IOByteCount segLen = 0;
            segPa = md->getPhysicalSegment(off + p, &segLen, kIOMemoryMapperNone);
            segLeft = segPa ? segLen : 0;
        }
        if (!segPa) {
            r = kIOReturnVMError;
            break;
        }
        const uint64_t v = va + p;
        if ((v >> 21) != leafKey) {
            uint64_t *e = vmPte(c, v, true);
            if (!e) {
                r = kIOReturnNoMemory;
                break;
            }
            leaf = e - ((v >> 12) & 511);
            leafKey = v >> 21;
        }
        uint64_t *pte = leaf + ((v >> 12) & 511);
        *pte = (segPa & kPtAddrMask) | pteFlags;
        const uintptr_t line = reinterpret_cast<uintptr_t>(pte) & ~static_cast<uintptr_t>(63);
        if (line != dirty) {
            if (dirty)
                flushLineOpt(reinterpret_cast<const void *>(dirty));
            dirty = line;
        }
        segPa += 4096;
        segLeft = segLeft > 4096 ? segLeft - 4096 : 0;
    }
    if (dirty)
        flushLineOpt(reinterpret_cast<const void *>(dirty));
    __asm__ __volatile__("mfence" ::: "memory");
    IOLockLock(gpuLock);
    if (c.hw)   // an unbound context is flushed when it is next bound
        vmFlushTlb(c.hw);
    IOLockUnlock(gpuLock);
    IOLockUnlock(c.ptLock);
    return r;
}

IOReturn PhxBringup::vmUnmap(uint32_t handle, uint64_t va, uint64_t size) {
    if (!vmCtx(handle))
        return kIOReturnNotReady;
    VmCtx &c = vm[handle - 1];
    if (!c.ptLock)
        return kIOReturnNotReady;
    // Build 49: one table walk per 2 MiB and one flush per PTE line, as in vmMap; a 2 MiB range without a leaf table
    // has nothing mapped and is skipped whole.
    uint64_t *leaf = nullptr;
    uint64_t leafKey = ~0ull;
    uintptr_t dirty = 0;
    IOLockLock(c.ptLock);
    for (uint64_t p = 0; p < size; p += 4096) {
        const uint64_t v = va + p;
        if ((v >> 21) != leafKey) {
            uint64_t *e = vmPte(c, v, false);
            leaf = e ? e - ((v >> 12) & 511) : nullptr;
            leafKey = v >> 21;
        }
        if (!leaf)
            continue;
        uint64_t *pte = leaf + ((v >> 12) & 511);
        *pte = 0;
        const uintptr_t line = reinterpret_cast<uintptr_t>(pte) & ~static_cast<uintptr_t>(63);
        if (line != dirty) {
            if (dirty)
                flushLineOpt(reinterpret_cast<const void *>(dirty));
            dirty = line;
        }
    }
    if (dirty)
        flushLineOpt(reinterpret_cast<const void *>(dirty));
    __asm__ __volatile__("mfence" ::: "memory");
    IOLockLock(gpuLock);
    if (c.hw)
        vmFlushTlb(c.hw);
    IOLockUnlock(gpuLock);
    IOLockUnlock(c.ptLock);
    return kIOReturnSuccess;
}

void PhxBringup::ringPut(GpuQueue &q, uint32_t idx, uint32_t value) {
    const uint64_t slot = (q.wptr + idx) & (q.ringDw - 1);
    *reinterpret_cast<volatile uint32_t *>(fbAperKva + q.ringOff + slot * 4) = value;
}

uint64_t PhxBringup::queueFence(const GpuQueue &q) const {
    if (!q.vcn && __atomic_load_n(&q.wbActive, __ATOMIC_ACQUIRE) && wbFenceKva != nullptr)
        return __atomic_load_n(reinterpret_cast<const volatile uint64_t *>(wbFenceKva + q.wbSlotOff), __ATOMIC_ACQUIRE);
    if (!fbAperKva)
        return 0;
    const uint32_t fenceOffVal = __atomic_load_n(&q.fenceOff, __ATOMIC_RELAXED);
    if (fenceOffVal == 0u || (fenceOffVal & 7u) != 0u || static_cast<uint64_t>(fenceOffVal) + 8ull > fbAperLen)
        return 0;
    const volatile uint32_t *fencePtr = reinterpret_cast<const volatile uint32_t *>(fbAperKva + fenceOffVal);
    return static_cast<uint64_t>(fencePtr[0]) | (static_cast<uint64_t>(fencePtr[1]) << 32);
}

// Everything up to the returned sequence has finished: the oldest submission still running on any queue, minus one.
// Lock-free reader: an entry is written before `tail` moves past it. Build 67: a wedged VCN queue is left out (its jobs
// will never finish), and a snapshot whose head already passed the tail read first is skipped (all of it was done).
uint64_t PhxBringup::gpuRetired() const {
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
        const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        uint64_t minRetired = curSeq;
        bool snapshotConflict = false;
        for (const GpuQueue &queue : gq) {
            const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE) || __atomic_load_n(&queue.wedged, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            uint64_t queueMin = curSeq;
            if (queue.vcn && headBefore == tailSnap) {
                OSAddAtomic64(1, &gVcnBar0Skips);
            } else if (headBefore != tailSnap) {
                const uint64_t doneFence = queueFence(queue);
                for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                    const uint64_t slotSeq = __atomic_load_n(&queue.fseq[slotCursor & 63u], __ATOMIC_RELAXED);
                    if (slotSeq > doneFence) {
                        if (slotSeq - 1 < queueMin)
                            queueMin = slotSeq - 1;
                        break;
                    }
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
            if (queueMin < minRetired)
                minRetired = queueMin;
        }
        if (!snapshotConflict) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
            return minRetired;
        }
    }
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    uint64_t fallbackRetired = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
    for (const GpuQueue &queue : gq) {
        const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
        if ((genBefore & 1u) != 0u) {
            fallbackRetired = 0;
            break;
        }
        if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE) || __atomic_load_n(&queue.wedged, __ATOMIC_ACQUIRE)) {
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                fallbackRetired = 0;
                break;
            }
            continue;
        }
        const uint32_t headSnap = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
        const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
        uint64_t doneFence = 0ull;
        if (queue.vcn && headSnap == tailSnap) {
            doneFence = __atomic_load_n(&queue.cachedFence, __ATOMIC_ACQUIRE);
            OSAddAtomic64(1, &gVcnBar0Skips);
        } else {
            doneFence = queueFence(queue);
        }
        __atomic_thread_fence(__ATOMIC_ACQ_REL);
        const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
        const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
        if (headAfter != headSnap || genAfter != genBefore) {
            fallbackRetired = 0;
            break;
        }
        if (doneFence < fallbackRetired)
            fallbackRetired = doneFence;
    }
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    return fallbackRetired;
}

// Build 52: When scanoutCopy is called from WindowServer (callerPid > 0), only wait for WindowServer's own submissions
// (fseq <= fallbackTarget && fpid == callerPid) on gq[0]/gq[1]. Because each ring executes strictly in FIFO order, any
// earlier client render on the same ring before WindowServer's composite is automatically ordered before it, while newer
// Chrome/app submissions queued after WindowServer's composite (or unrelated compute work) no longer stall scan-out.
bool PhxBringup::scanoutGpuDone(int32_t callerPid, uint64_t fallbackTarget) const {
    if (callerPid <= 0)
        return gpuRetiredGfxCompute() >= fallbackTarget;
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return false;
        const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        if (fallbackTarget > curSeq)
            return false;
        bool snapshotConflict = false;
        bool stillRunning = false;
        for (int queueIdx = 0; queueIdx < 2; queueIdx++) {
            const GpuQueue &queue = gq[queueIdx];
            const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
            const uint64_t doneFence = queueFence(queue);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                const uint32_t ringSlot = slotCursor & 63u;
                const uint64_t slotSeq = __atomic_load_n(&queue.fseq[ringSlot], __ATOMIC_RELAXED);
                const int32_t slotPid = __atomic_load_n(&queue.fpid[ringSlot], __ATOMIC_RELAXED);
                if (slotSeq > doneFence && slotSeq <= fallbackTarget && slotPid == callerPid) {
                    stillRunning = true;
                    break;
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
            if (stillRunning)
                return false;
        }
        if (!snapshotConflict) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return false;
            return true;
        }
    }
    return false;
}
uint64_t PhxBringup::gpuRetiredGfxCompute() const {
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
        const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        uint64_t minRetired = curSeq;
        bool snapshotConflict = false;
        for (int queueIdx = 0; queueIdx < 2; queueIdx++) {
            const GpuQueue &queue = gq[queueIdx];
            const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
            const uint64_t doneFence = queueFence(queue);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            uint64_t queueMin = curSeq;
            for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                const uint64_t slotSeq = __atomic_load_n(&queue.fseq[slotCursor & 63u], __ATOMIC_RELAXED);
                if (slotSeq > doneFence) {
                    if (slotSeq - 1 < queueMin)
                        queueMin = slotSeq - 1;
                    break;
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
            if (queueMin < minRetired)
                minRetired = queueMin;
        }
        if (!snapshotConflict) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
            return minRetired;
        }
    }
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    uint64_t fallbackRetired = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
    for (int queueIdx = 0; queueIdx < 2; queueIdx++) {
        const GpuQueue &queue = gq[queueIdx];
        const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
        if ((genBefore & 1u) != 0u) {
            fallbackRetired = 0;
            break;
        }
        if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE)) {
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                fallbackRetired = 0;
                break;
            }
            continue;
        }
        const uint64_t doneFence = queueFence(queue);
        __atomic_thread_fence(__ATOMIC_ACQ_REL);
        const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
        if (genAfter != genBefore) {
            fallbackRetired = 0;
            break;
        }
        if (doneFence < fallbackRetired)
            fallbackRetired = doneFence;
    }
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
    return fallbackRetired;
}

// Has this one submission finished? A queue's sequences only grow and its fence holds the newest one it completed, so
// a submission is done once its own queue has passed it, whatever the other queue does. gpuRetired() (everything up to
// r is done) stays the answer for releasing VMIDs and page tables; with it alone a hung gfx job made every later compute
// fence look unsignalled too (try6/try7: vkprobe on the compute queue timed out behind kexttest's stuck gfx IB).
// Only sequences already handed back by gpuSubmit are asked for: those are in a queue's history or retired from it.
bool PhxBringup::gpuSeqDone(uint64_t seq) const {
    if (seq <= gpuRetired())
        return true;
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return seq <= __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
        const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        if (seq > curSeq)
            return false;
        bool snapshotConflict = false;
        bool foundSeq = false;
        bool foundDone = false;
        for (const GpuQueue &queue : gq) {
            const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            if (queue.vcn && headBefore == tailSnap) {
                OSAddAtomic64(1, &gVcnBar0Skips);
            } else if (headBefore != tailSnap) {
                const uint64_t doneFence = queueFence(queue);
                for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                    const uint64_t slotSeq = __atomic_load_n(&queue.fseq[slotCursor & 63u], __ATOMIC_RELAXED);
                    if (slotSeq == seq) {
                        foundSeq = true;
                        foundDone = __atomic_load_n(&queue.wedged, __ATOMIC_ACQUIRE) || doneFence >= seq;
                        break;
                    }
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
            if (foundSeq) {
                if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                    return seq <= __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
                return foundDone;
            }
        }
        if (!snapshotConflict) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return seq <= __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
            return true;
        }
    }
    return false;
}

// build 67: RADV's sync provider (_wait_generic/_sync_query in libvulkan_radeon) keeps one watermark per device: when a
// wait says seq N is done it raises the watermark to N and reports every point <= N signalled. The kernel's sequence is
// shared by three queues that finish out of order, so a compute copy finishing before the VCN decode submitted ahead of
// it marked the decode done, and its buffers went back to the decoder while VCN still read them (the likeliest cause of
// the 2026-11-20 VCN hang). Here a seq is done for a client only when no earlier submission of that client still runs.
bool PhxBringup::clientSeqDone(uint32_t handle, uint64_t seq, bool *held, bool *heldVcn) const {
    if (seq <= gpuRetired())
        return true;
    if (!gpuSeqDone(seq))
        return false;
    if (!handle)
        return true;
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return seq <= __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
        const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        if (seq > curSeq)
            return false;
        bool snapshotConflict = false;
        bool blockedByEarlier = false;
        bool blockedByVcn = false;
        for (const GpuQueue &queue : gq) {
            const uint32_t genBefore = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queue.ready, __ATOMIC_ACQUIRE) || __atomic_load_n(&queue.wedged, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queue.tail, __ATOMIC_ACQUIRE);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            if (queue.vcn && headBefore == tailSnap) {
                OSAddAtomic64(1, &gVcnBar0Skips);
            } else if (headBefore != tailSnap) {
                const uint64_t doneFence = queueFence(queue);
                for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                    const uint32_t ringSlot = slotCursor & 63u;
                    const uint64_t slotSeq = __atomic_load_n(&queue.fseq[ringSlot], __ATOMIC_RELAXED);
                    const uint32_t slotCtx = __atomic_load_n(&queue.fctx[ringSlot], __ATOMIC_RELAXED);
                    if (slotSeq > doneFence && slotSeq < seq && slotCtx == handle) {
                        blockedByEarlier = true;
                        if (queue.vcn)
                            blockedByVcn = true;
                        break;
                    }
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queue.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queue.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
            if (blockedByEarlier) {
                if (held)
                    *held = true;
                if (heldVcn && blockedByVcn)
                    *heldVcn = true;
                return false;
            }
        }
        if (!snapshotConflict) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return seq <= __atomic_load_n(&retiredAtSleep, __ATOMIC_ACQUIRE);
            return true;
        }
    }
    return false;
}

void PhxBringup::countGfxInflight(int32_t wsPid, uint32_t *bgOut, uint32_t *wsOut) const {
    if (bgOut)
        *bgOut = 0u;
    if (wsOut)
        *wsOut = 0u;
    const GpuQueue &gfxQueue = gq[1];
    if (!__atomic_load_n(&gfxQueue.ready, __ATOMIC_ACQUIRE) ||
        __atomic_load_n(&suspended, __ATOMIC_ACQUIRE) || wsPid <= 0)
        return;
    for (uint32_t attempt = 0; attempt < 8u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return;
        const uint32_t genBefore = __atomic_load_n(&gfxQueue.gen, __ATOMIC_ACQUIRE);
        if ((genBefore & 1u) != 0u)
            continue;
        if (!__atomic_load_n(&gfxQueue.ready, __ATOMIC_ACQUIRE)) {
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            if (__atomic_load_n(&gfxQueue.gen, __ATOMIC_ACQUIRE) != genBefore)
                continue;
            return;
        }
        const uint32_t headBefore = __atomic_load_n(&gfxQueue.head, __ATOMIC_ACQUIRE);
        const uint32_t tailSnap = __atomic_load_n(&gfxQueue.tail, __ATOMIC_ACQUIRE);
        const uint64_t hwFence = queueFence(gfxQueue);
        if ((tailSnap - headBefore) > 64u)
            continue;
        uint32_t bgCount = 0u;
        uint32_t wsCount = 0u;
        for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
            const uint32_t ringSlot = slotCursor & 63u;
            const uint64_t slotSeq = __atomic_load_n(&gfxQueue.fseq[ringSlot], __ATOMIC_RELAXED);
            const int32_t slotPid = __atomic_load_n(&gfxQueue.fpid[ringSlot], __ATOMIC_RELAXED);
            if (slotSeq > hwFence && slotPid > 0) {
                if (slotPid == wsPid)
                    wsCount++;
                else
                    bgCount++;
            }
        }
        __atomic_thread_fence(__ATOMIC_ACQ_REL);
        const uint32_t headAfter = __atomic_load_n(&gfxQueue.head, __ATOMIC_ACQUIRE);
        const uint32_t genAfter = __atomic_load_n(&gfxQueue.gen, __ATOMIC_ACQUIRE);
        if (headAfter == headBefore && genAfter == genBefore) {
            if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
                return;
            if (bgOut)
                *bgOut = bgCount;
            if (wsOut)
                *wsOut = wsCount;
            return;
        }
    }
}

uint32_t PhxBringup::countGfxBgInflight(int32_t wsPid) const {
    uint32_t bgCount = 0u;
    countGfxInflight(wsPid, &bgCount, nullptr);
    return bgCount;
}

void PhxBringup::gpuBusySplit(int32_t wsPid, bool *wsBusyOut, bool *nonWsBusyOut, bool *computeNonWsOut) const {
    if (wsBusyOut)
        *wsBusyOut = false;
    if (nonWsBusyOut)
        *nonWsBusyOut = false;
    if (computeNonWsOut)
        *computeNonWsOut = false;
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return;
    for (uint32_t attempt = 0; attempt < 4u; attempt++) {
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
            return;
        bool snapshotConflict = false;
        bool wsBusy = false;
        bool nonWsBusy = false;
        bool computeNonWsBusy = false;
        for (int queueIdx = 0; queueIdx < 2; queueIdx++) {
            const GpuQueue &queueRef = gq[queueIdx];
            const uint32_t genBefore = __atomic_load_n(&queueRef.gen, __ATOMIC_ACQUIRE);
            if ((genBefore & 1u) != 0u) {
                snapshotConflict = true;
                break;
            }
            if (!__atomic_load_n(&queueRef.ready, __ATOMIC_ACQUIRE)) {
                __atomic_thread_fence(__ATOMIC_ACQ_REL);
                if (__atomic_load_n(&queueRef.gen, __ATOMIC_ACQUIRE) != genBefore) {
                    snapshotConflict = true;
                    break;
                }
                continue;
            }
            const uint32_t headBefore = __atomic_load_n(&queueRef.head, __ATOMIC_ACQUIRE);
            const uint32_t tailSnap = __atomic_load_n(&queueRef.tail, __ATOMIC_ACQUIRE);
            if ((tailSnap - headBefore) > 64u) {
                snapshotConflict = true;
                break;
            }
            if (headBefore != tailSnap) {
                const uint64_t doneFence = queueFence(queueRef);
                for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
                    const uint32_t ringSlot = slotCursor & 63u;
                    const uint64_t slotSeq = __atomic_load_n(&queueRef.fseq[ringSlot], __ATOMIC_RELAXED);
                    const int32_t slotPid = __atomic_load_n(&queueRef.fpid[ringSlot], __ATOMIC_RELAXED);
                    if (slotSeq > doneFence && slotPid > 0) {
                        if (wsPid > 0 && slotPid == wsPid) {
                            wsBusy = true;
                        } else {
                            nonWsBusy = true;
                            if (queueIdx == 0)
                                computeNonWsBusy = true;
                        }
                    }
                }
            }
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            const uint32_t headAfter = __atomic_load_n(&queueRef.head, __ATOMIC_ACQUIRE);
            const uint32_t genAfter = __atomic_load_n(&queueRef.gen, __ATOMIC_ACQUIRE);
            if (headAfter != headBefore || genAfter != genBefore) {
                snapshotConflict = true;
                break;
            }
        }
        if (!snapshotConflict) {
            if (wsBusyOut)
                *wsBusyOut = wsBusy;
            if (nonWsBusyOut)
                *nonWsBusyOut = nonWsBusy;
            if (computeNonWsOut)
                *computeNonWsOut = computeNonWsBusy;
            return;
        }
    }
}

void PhxBringup::noteOtgVblSample() {
    const uint64_t nowAbs = mach_absolute_time();
    __atomic_store_n(&lastScanoutPipe0Abs, nowAbs, __ATOMIC_RELEASE);
    if (!mmioBase || !chip || !rdna3_is_gc115(chip) || __atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return;
    const uint32_t otgCtl = rreg(chip->otg0.control);
    if (otgCtl == 0xFFFFFFFFu || (otgCtl & 1u) == 0u)
        return;
    const uint32_t vtotVal = (rreg(chip->otg0.v_total) & 0x7FFFu) + 1u;
    if (vtotVal < 200u || vtotVal > 8192u)
        return;
    const uint32_t frameCnt = rreg(chip->otg0.frame_count) & 0xFFFFFFu;
    const uint32_t prevVtot = __atomic_load_n(&otgLastVtot, __ATOMIC_RELAXED);
    if (otgLastSampleAbs == 0ull || prevVtot != vtotVal) {
        otgLastFrameCount = frameCnt;
        __atomic_store_n(&otgLastVtot, vtotVal, __ATOMIC_RELAXED);
        otgLastSampleAbs = nowAbs;
        const int fallbackPeriod = (vtotVal > 2400u) ? 16667 : 8333;
        __atomic_store_n(&gVblPeriodUs, fallbackPeriod, __ATOMIC_RELEASE);
        return;
    }
    const uint32_t deltaFrames = (frameCnt - otgLastFrameCount) & 0xFFFFFFu;
    if (deltaFrames < 4u)
        return;
    uint64_t deltaNs = 0ull;
    absolutetime_to_nanoseconds(nowAbs - otgLastSampleAbs, &deltaNs);
    const uint64_t deltaUs = deltaNs / 1000ull;
    otgLastFrameCount = frameCnt;
    otgLastSampleAbs = nowAbs;
    if (deltaFrames > 120u || deltaUs < 4000ull || deltaUs > 2000000ull)
        return;
    uint64_t measuredUs = deltaUs / deltaFrames;
    if (measuredUs < 2000ull || measuredUs > 50000ull)
        return;
    static constexpr uint32_t kStdPeriodsUs[] = { 4167u, 6061u, 6944u, 8333u, 11111u, 13333u, 16667u, 20000u };
    for (uint32_t stdUs : kStdPeriodsUs) {
        const uint64_t diffUs = (measuredUs > stdUs) ? (measuredUs - stdUs) : (stdUs - measuredUs);
        if (diffUs * 100ull <= static_cast<uint64_t>(stdUs)) {
            measuredUs = stdUs;
            break;
        }
    }
    const int prevPeriod = __atomic_load_n(&gVblPeriodUs, __ATOMIC_RELAXED);
    const uint64_t smoothUs = (prevPeriod >= 2000 && prevPeriod <= 50000)
                                  ? ((static_cast<uint64_t>(prevPeriod) * 3ull + measuredUs) / 4ull)
                                  : measuredUs;
    __atomic_store_n(&gVblPeriodUs, static_cast<int>(smoothUs), __ATOMIC_RELEASE);
}

bool PhxBringup::timeToNextVblUs(uint64_t *remainingUsOut, uint64_t *periodUsOut) const {
    int periodCfg = __atomic_load_n(&gVblPeriodUs, __ATOMIC_ACQUIRE);
    uint64_t periodUs = (periodCfg >= 2000 && periodCfg <= 50000) ? static_cast<uint64_t>(periodCfg) : 8333ull;
    if (mmioBase && chip && rdna3_is_gc115(chip) && !__atomic_load_n(&suspended, __ATOMIC_ACQUIRE)) {
        const uint32_t otgCtl = rreg(chip->otg0.control);
        if (otgCtl != 0xFFFFFFFFu && (otgCtl & 1u) != 0u) {
            const uint32_t vtotVal = (rreg(chip->otg0.v_total) & 0x7FFFu) + 1u;
            const uint32_t vblkStart = rreg(RDNA3_DCN_SEG2 + 0x1b38u) & 0x7FFFu;
            const uint32_t vposVal = rreg(RDNA3_DCN_SEG2 + 0x1b4au) & 0x7FFFu;
            if (vtotVal >= 200u && vtotVal <= 8192u && vblkStart < vtotVal && vposVal < vtotVal) {
                const uint32_t cachedVtot = __atomic_load_n(&otgLastVtot, __ATOMIC_RELAXED);
                if (cachedVtot != 0u && cachedVtot != vtotVal)
                    periodUs = (vtotVal > 2400u) ? 16667ull : 8333ull;
                const uint32_t linesToVbl = (vposVal <= vblkStart)
                                                ? (vblkStart - vposVal)
                                                : (vtotVal - vposVal + vblkStart);
                const uint64_t remainUs = (static_cast<uint64_t>(linesToVbl) * periodUs) / vtotVal;
                if (remainingUsOut)
                    *remainingUsOut = remainUs;
                if (periodUsOut)
                    *periodUsOut = periodUs;
                return true;
            }
        }
    }
    const uint64_t lastFlipAbs = __atomic_load_n(&lastScanoutPipe0Abs, __ATOMIC_ACQUIRE);
    if (lastFlipAbs == 0ull)
        return false;
    const uint64_t nowAbs = mach_absolute_time();
    if (nowAbs < lastFlipAbs)
        return false;
    uint64_t elapsedNs = 0ull;
    absolutetime_to_nanoseconds(nowAbs - lastFlipAbs, &elapsedNs);
    const uint64_t elapsedUs = elapsedNs / 1000ull;
    if (elapsedUs > periodUs * 2ull)
        return false;
    const uint64_t phaseUs = elapsedUs % periodUs;
    if (remainingUsOut)
        *remainingUsOut = periodUs - phaseUs;
    if (periodUsOut)
        *periodUsOut = periodUs;
    return true;
}

void PhxBringup::throttleBgGfxSubmit() const {
    const int capVal = __atomic_load_n(&gBgInflightCap, __ATOMIC_ACQUIRE);
    const int vblGateCfg = __atomic_load_n(&gVblGateUs, __ATOMIC_ACQUIRE);
    if (capVal <= 0 && vblGateCfg <= 0)
        return;
    if (!__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE))
        return;
    const int32_t wsPid = __atomic_load_n(&gWsPid, __ATOMIC_ACQUIRE);
    const int32_t callerPid = proc_selfpid();
    if (wsPid <= 0 || callerPid <= 0 || callerPid == wsPid)
        return;
    auto shouldGate = [&](bool *hitVblOrWs, bool *hitWsInflight) -> bool {
        const int curCap = __atomic_load_n(&gBgInflightCap, __ATOMIC_ACQUIRE);
        const int curVblGate = __atomic_load_n(&gVblGateUs, __ATOMIC_ACQUIRE);
        if (curCap <= 0 && curVblGate <= 0)
            return false;
        uint32_t bgInflight = 0u;
        uint32_t wsInflight = 0u;
        countGfxInflight(wsPid, &bgInflight, &wsInflight);
        const bool bgCapHit = (curCap > 0 && bgInflight >= static_cast<uint32_t>(curCap));
        bool wsHit = false;
        bool vblHit = false;
        if (curVblGate > 0) {
            if (wsInflight > 0u) {
                wsHit = true;
            } else {
                uint64_t remainUs = 0ull;
                uint64_t periodUs = 8333ull;
                if (timeToNextVblUs(&remainUs, &periodUs)) {
                    uint64_t maxGateUs = (periodUs * 3ull) / 4ull;
                    uint64_t effGateUs = static_cast<uint64_t>(curVblGate);
                    if (effGateUs > maxGateUs)
                        effGateUs = maxGateUs;
                    if (remainUs <= effGateUs)
                        vblHit = true;
                }
            }
        }
        if (hitVblOrWs)
            *hitVblOrWs = (wsHit || vblHit);
        if (hitWsInflight)
            *hitWsInflight = wsHit;
        return bgCapHit || wsHit || vblHit;
    };
    bool gatedByVblOrWs = false;
    bool gatedByWs = false;
    if (!shouldGate(&gatedByVblOrWs, &gatedByWs))
        return;
    OSAddAtomic64(1, &gBgThrottled);
    if (gatedByVblOrWs)
        OSAddAtomic64(1, &gVblGatedN);
    if (gatedByWs)
        OSAddAtomic64(1, &gVblWsGatedN);
    const uint64_t waitStartAbs = mach_absolute_time();
    const int hardMsCfg = __atomic_load_n(&gBgHardMs, __ATOMIC_ACQUIRE);
    const uint64_t hardMsVal = (hardMsCfg >= 1 && hardMsCfg <= 50) ? static_cast<uint64_t>(hardMsCfg) : 9ull;
    uint64_t maxWaitAbs = 0;
    nanoseconds_to_absolutetime(hardMsVal * 1000000ull, &maxWaitAbs);
    const uint64_t hardDeadline = waitStartAbs + maxWaitAbs;
    while (!__atomic_load_n(&suspended, __ATOMIC_ACQUIRE)) {
        if (!__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE))
            break;
        const uint64_t nowAbs = mach_absolute_time();
        if (nowAbs - waitStartAbs >= maxWaitAbs)
            break;
        bool iterVblOrWs = false;
        if (!shouldGate(&iterVblOrWs, nullptr))
            break;
        if (iterVblOrWs)
            gatedByVblOrWs = true;
        uint64_t stepDeadline = 0;
        clock_interval_to_deadline(200u, kMicrosecondScale, &stepDeadline);
        if (stepDeadline > hardDeadline)
            stepDeadline = hardDeadline;
        uint32_t waitToken = 0;
        assert_wait_deadline(reinterpret_cast<event_t>(&waitToken), THREAD_UNINT, stepDeadline);
        thread_block(THREAD_CONTINUE_NULL);
    }
    uint64_t waitedNs = 0;
    absolutetime_to_nanoseconds(mach_absolute_time() - waitStartAbs, &waitedNs);
    const SInt64 waitedUs = static_cast<SInt64>(waitedNs / 1000ull);
    OSAddAtomic64(waitedUs, &gBgWaitUs);
    if (gatedByVblOrWs)
        OSAddAtomic64(waitedUs, &gVblGatedUs);
}

// build 67: room on the queue (ring space and a history slot) and a hardware VMID for the context; returns with gpuLock
// held on success. Between tries gpuLock is released, so a wait (a full ring, every VMID busy) no longer stops every
// other client's submissions - WindowServer's among them - for up to 2 s: 1 ms of 50 us spins, then 1 ms sleeps.
IOReturn PhxBringup::gpuAcquire(GpuQueue &queueRef, uint32_t handle, uint32_t need, uint32_t *vmidOut) {
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE))
        return kIOReturnNotReady;
    uint64_t start = 0, limit = 0;
    bool waitedRing = false, waitedVmid = false;
    for (uint32_t spin = 0;; spin++) {
        IOLockLock(gpuLock);
        if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE) || (queueRef.vcn && vcnSuspended) || !queueRef.ready || queueRef.wedged || !vmCtx(handle)) {
            IOLockUnlock(gpuLock);
            return kIOReturnNotReady;
        }
        uint64_t doneFence = 0ull;
        if (queueRef.vcn && queueRef.head == queueRef.tail) {
            doneFence = __atomic_load_n(&queueRef.cachedFence, __ATOMIC_ACQUIRE);
            OSAddAtomic64(1, &gVcnBar0Skips);
        } else {
            doneFence = queueFence(queueRef);
            if (queueRef.vcn && doneFence > __atomic_load_n(&queueRef.cachedFence, __ATOMIC_RELAXED))
                __atomic_store_n(&queueRef.cachedFence, doneFence, __ATOMIC_RELEASE);
        }
        while (queueRef.head != queueRef.tail && queueRef.fseq[queueRef.head & 63u] <= doneFence) {
            queueRef.doneEnd = queueRef.fend[queueRef.head & 63u];
            __atomic_store_n(&queueRef.head, queueRef.head + 1u, __ATOMIC_RELEASE);
        }
        const bool room = queueRef.tail - queueRef.head < 63u && queueRef.wptr + need - queueRef.doneEnd <= queueRef.ringDw - 16u;
        if (room) {
            const uint32_t vmid = vmBindTry(handle);
            if (vmid) {
                *vmidOut = vmid;
                return kIOReturnSuccess;
            }
            if (!waitedVmid) {
                waitedVmid = true;
                OSIncrementAtomic64(&gVmBindWaits);
            }
        } else if (!waitedRing) {
            waitedRing = true;
            OSIncrementAtomic64(&gRingWaits);
        }
        IOLockUnlock(gpuLock);
        const uint64_t now = mach_absolute_time();
        if (!start) {
            start = now;
            nanoseconds_to_absolutetime(2000000000ull, &limit);
        } else if (now - start >= limit) {
            if (room)
                OSIncrementAtomic64(&gVmBindTimeouts);
            return kIOReturnBusy;
        }
        if (spin < 20)
            IODelay(50);
        else
            IOSleep(1);
    }
}

IOReturn PhxBringup::gpuSubmit(uint32_t handle, bool gfx, const uint64_t *ibVa, const uint32_t *ibDw, uint32_t n, uint64_t *seqOut) {
    if (suspended && gpuLock) {
        IOLockLock(gpuLock);
        while (suspended)
            IOLockSleep(gpuLock, &resumeEvent, THREAD_UNINT);
        IOLockUnlock(gpuLock);
    }
    // graphics IBs go to the gfx queue and compute IBs to the compute queue; with one of them missing, the other runs both
    GpuQueue *qp = gfx ? (gq[1].ready ? &gq[1] : &gq[0]) : (gq[0].ready ? &gq[0] : &gq[1]);
    if (!qp->ready || !vmCtx(handle))
        return kIOReturnNotReady;
    GpuQueue &q = *qp;
    const int qi = static_cast<int>(qp - gq);
    const uint32_t need = n * 4 + 8;
    if (need + 16 > q.ringDw)
        return kIOReturnBadArgument;
    vcnWatch();
    if (qi == 1)
        throttleBgGfxSubmit();
    uint32_t vmid = 0;
    const IOReturn ar = gpuAcquire(q, handle, need, &vmid);   // gpuLock held from here on success
    if (ar != kIOReturnSuccess)
        return ar;
    uint32_t k = 0;
    for (uint32_t i = 0; i < n; i++) {
        ringPut(q, k++, 0xC0023F00);                               // INDIRECT_BUFFER
        // the CP wants the canonical (sign-extended) address: an upper-half IB (bit 47, where RADV puts them) with a
        // bare 16-bit high word silently wedges the queue
        const uint64_t cva = (ibVa[i] & (1ull << 47)) ? (ibVa[i] | 0xFFFF000000000000ull) : ibVa[i];
        ringPut(q, k++, static_cast<uint32_t>(cva) & ~3u);
        ringPut(q, k++, static_cast<uint32_t>(cva >> 32));
        // size | VMID, plus VALID on compute (gfx_v11_0_ring_emit_ib_compute; the gfx variant has no VALID bit)
        ringPut(q, k++, ibDw[i] | (q.gfx ? 0u : (1u << 23)) | (vmid << 24));
    }
    const uint64_t seq = gSeq + 1;
    hwv[vmid - kFirstUserVmid].lastSeqQ[qi] = seq;
    const bool wantWbFence = (__atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE) != 0) &&
                             __atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE) && wbFenceKva != nullptr;
    syncQueueWbModeLocked(q, wantWbFence);
    const bool useWbFence = __atomic_load_n(&q.wbActive, __ATOMIC_ACQUIRE) && wbGartVa != 0ull;
    const uint64_t qFenceMc = useWbFence ? (wbGartVa + q.wbSlotOff) : (fbMcBase + q.fenceOff);
    if (useWbFence)
        OSAddAtomic64(1, &gWbFenceHits);
    ringPut(q, k++, 0xC0064900);                                   // RELEASE_MEM, as gfx_v11_0_ring_emit_fence
    ringPut(q, k++, 0x06603514);                                   // GCR SEQ|GL2_WB|GLM_INV|GLM_WB, CP 3, CACHE_FLUSH_AND_INV_TS, idx 5
    ringPut(q, k++, 0x40000000);                                   // DATA_SEL 2 (64-bit), no interrupt
    ringPut(q, k++, static_cast<uint32_t>(qFenceMc));
    ringPut(q, k++, static_cast<uint32_t>(qFenceMc >> 32));
    ringPut(q, k++, static_cast<uint32_t>(seq));
    ringPut(q, k++, static_cast<uint32_t>(seq >> 32));
    ringPut(q, k++, 0);
    q.wptr += k;
    const uint32_t ringSlot = q.tail & 63u;
    __atomic_store_n(&q.fseq[ringSlot], seq, __ATOMIC_RELAXED);
    q.fend[ringSlot] = q.wptr;
    __atomic_store_n(&q.fctx[ringSlot], handle, __ATOMIC_RELAXED);
    profRecord(q, n, ibDw);
    const uint32_t submitDw = __atomic_load_n(&gq[qi].fdw[ringSlot], __ATOMIC_RELAXED);
    const int32_t submitPid = __atomic_load_n(&gq[qi].fpid[ringSlot], __ATOMIC_RELAXED);
    __atomic_store_n(&q.tail, q.tail + 1, __ATOMIC_RELEASE);
    __atomic_store_n(&gSeq, seq, __ATOMIC_RELEASE);
    __asm__ __volatile__("sfence" ::: "memory");
    (void)*reinterpret_cast<volatile uint32_t *>(fbAperKva + q.ringOff);
    hdpFlush();
    volatile uint32_t *wbPtr = reinterpret_cast<volatile uint32_t *>(fbAperKva + q.wbOff + 16u);
    wbPtr[0] = static_cast<uint32_t>(q.wptr);
    wbPtr[1] = static_cast<uint32_t>(q.wptr >> 32);
    __asm__ __volatile__("sfence" ::: "memory");
    (void)wbPtr[0];
    hdpFlush();
    __asm__ __volatile__("mfence" ::: "memory");
    *reinterpret_cast<volatile uint64_t *>(doorbellKva + q.dbByte) = q.wptr;
    IOLockUnlock(gpuLock);
    const int32_t wsPid = __atomic_load_n(&gWsPid, __ATOMIC_ACQUIRE);
    const bool isWsSubmit = (wsPid > 0 && submitPid == wsPid);
    phxDvfsNoteSubmit(qi == 1, isWsSubmit, submitDw);
    *seqOut = seq;
    return kIOReturnSuccess;
}

// ---- VCN 4.0.5 (build 42) --------------------------------------------------------------------------------------
// The unified ring `mesboot vcn up` started (VRAM, VMID 0), handed over here. Packets as Linux's vcn_v2_0_enc_ring_*
// write them (VCN 4.0.5 uses those): IB {cmd 2, vmid, address lo/hi, dwords}, FENCE {cmd 3, address lo/hi, 32-bit
// sequence}, END {cmd 1}, NOP-padded to 64 dwords (align_mask 0x3f). No TRAP: nothing takes VCN's interrupt, the fence
// is polled like the other queues'. The write pointer goes to UVD_RB_WPTR, not a doorbell: under DPG that write wakes VCN
// (`mesboot vcn ringtest`, round 49).
IOReturn PhxBringup::adoptVcn(const uint64_t in[5]) {
    if (!fbAper || !mmio || !fbMcBase || !gpuLock || !rdna3_is_gc115(chip))
        return kIOReturnNotReady;
    GpuQueue &q = gq[2];
    if (in[0] == 0) {                                  // give the ring back (mesboot vcn down follows), once idle
        IOLockLock(gpuLock);
        const bool idle = !q.ready || q.head == q.tail || queueFence(q) >= q.fseq[(q.tail - 1) & 63];
        if (idle) {
            __atomic_store_n(&q.ready, false, __ATOMIC_RELEASE);
            const uint32_t savedGen = __atomic_load_n(&q.gen, __ATOMIC_RELAXED);
            const uint32_t oddGen = (savedGen & 1u) ? savedGen : (savedGen + 1u);
            const uint32_t evenGen = oddGen + 1u;
            __atomic_store_n(&q.gen, oddGen, __ATOMIC_RELEASE);
            __atomic_thread_fence(__ATOMIC_ACQ_REL);
            vcnHub = false;                            // MMHUB no longer needs the client VMIDs
            mmhubDirty = 0;
            __atomic_store_n(&q.gen, evenGen, __ATOMIC_RELEASE);
        }
        IOLockUnlock(gpuLock);
        if (idle) {
            setProperty("phx-vcn", 0ull, 32);
            gVcnUp = 0;
            phxGvaxApply();
        }
        IOLog("PhxBringup: VCN ring %s\n", idle ? "given back" : "still busy, kept");
        return idle ? kIOReturnSuccess : kIOReturnBusy;
    }
    const uint64_t vcnRingOff = in[0], ringDw = in[1], vcnFenceOff = in[2], wptr = in[3];
    if (ringDw < 256 || ringDw > 65536 || (ringDw & (ringDw - 1)) || (vcnRingOff & 0xFF) || vcnRingOff + ringDw * 4 > fbAperLen ||
        vcnFenceOff == 0 || (vcnFenceOff & 7) || vcnFenceOff + 8 > fbAperLen || wptr >= ringDw)
        return kIOReturnBadArgument;
    if (!suspended && wakeWbinvdPending)
        runWakeWbinvd();
    IOLockLock(gpuLock);
    __atomic_store_n(&q.ready, false, __ATOMIC_RELEASE);
    const uint32_t savedGen = __atomic_load_n(&q.gen, __ATOMIC_RELAXED);
    const uint32_t oddGen = (savedGen & 1u) ? savedGen : (savedGen + 1u);
    const uint32_t evenGen = oddGen + 1u;
    __atomic_store_n(&q.gen, oddGen, __ATOMIC_RELEASE);
    __atomic_thread_fence(__ATOMIC_ACQ_REL);
    bzero(&q, offsetof(GpuQueue, gen));
    q.vcn = true;
    q.ringOff = static_cast<uint32_t>(vcnRingOff);
    q.ringDw = static_cast<uint32_t>(ringDw);
    __atomic_store_n(&q.fenceOff, static_cast<uint32_t>(vcnFenceOff), __ATOMIC_RELAXED);
    q.wptr = q.doneEnd = wptr;
    volatile uint32_t *fence = reinterpret_cast<volatile uint32_t *>(fbAperKva + vcnFenceOff);
    const uint64_t curSeq = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
    fence[0] = static_cast<uint32_t>(curSeq);
    fence[1] = static_cast<uint32_t>(curSeq >> 32);
    hdpFlush();
    vcnFw = static_cast<uint32_t>(in[4]);
    // MMHUB gets every client VMID bound now; vmBind adds the later ones
    vcnHub = true;
    for (uint32_t i = 0; i < kNumUserVmids; i++) {
        if (!hwv[i].ctx)
            continue;
        mmhubBind(kFirstUserVmid + i, vm[hwv[i].ctx - 1].phys);
        mmhubFlush(kFirstUserVmid + i);
    }
    __atomic_store_n(&q.head, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&q.tail, 0u, __ATOMIC_RELEASE);
    __atomic_store_n(&gq[2].cachedFence, curSeq, __ATOMIC_RELEASE);
    __atomic_store_n(&q.gen, evenGen, __ATOMIC_RELEASE);
    __atomic_store_n(&q.ready, true, __ATOMIC_RELEASE);
    if (vcnSuspended) {
        vcnSuspended = false;
        gSuspendedMask = suspended ? 1 : 0;
        IOLockWakeup(gpuLock, &vcnResumeEvent, false);
        IOLog("PhxBringup: resume: VCN submissions released\n");
    }
    IOLockUnlock(gpuLock);
    setProperty("phx-vcn", 1ull, 32);
    gVcnUp = 1;
    phxGvaxApply();
    IOLog("PhxBringup: adopted the VCN ring +0x%llx (%llu dw) wptr %llu, fence +0x%llx, firmware 0x%08x\n", vcnRingOff, ringDw,
          wptr, vcnFenceOff, vcnFw);
    return kIOReturnSuccess;
}

IOReturn PhxBringup::gpuSubmitVcn(uint32_t handle, const uint64_t *ibVa, const uint32_t *ibDw, uint32_t n, uint64_t *seqOut) {
    if ((suspended || vcnSuspended) && gpuLock) {
        uint64_t deadline = 0;
        clock_interval_to_deadline(15000, kMillisecondScale, &deadline);
        IOLockLock(gpuLock);
        while (suspended || vcnSuspended) {
            if (IOLockSleepDeadline(gpuLock, &vcnResumeEvent, deadline, THREAD_UNINT) == THREAD_TIMED_OUT)
                break;
        }
        IOLockUnlock(gpuLock);
    }
    GpuQueue &q = gq[2];
    if (!q.ready || q.wedged || !vmCtx(handle))
        return kIOReturnNotReady;
    const uint32_t need = vcn45_job_dwords(n);
    if (need + 16 > q.ringDw)
        return kIOReturnBadArgument;
    vcnWatch();
    uint32_t vmid = 0;
    // given back (adoptVcn release) or wedged since the check above: gpuAcquire answers NotReady under the lock
    const IOReturn ar = gpuAcquire(q, handle, need, &vmid);
    if (ar != kIOReturnSuccess)
        return ar;
    if (mmhubDirty & (1u << vmid))
        mmhubFlush(vmid);
    const uint64_t seq = gSeq + 1;
    hwv[vmid - kFirstUserVmid].lastSeqQ[2] = seq;
    uint32_t pkt[PHXN_MAX_IBS * 5 + 5 + VCN45_RING_ALIGN_DW];
    const uint32_t k = vcn45_job(pkt, vmid, ibVa, ibDw, n, fbMcBase + q.fenceOff, static_cast<uint32_t>(seq));
    for (uint32_t i = 0; i < k; i++)
        ringPut(q, i, pkt[i]);
    q.wptr += k;
    const uint32_t ringSlot = q.tail & 63u;
    __atomic_store_n(&q.fseq[ringSlot], seq, __ATOMIC_RELAXED);
    q.fend[ringSlot] = q.wptr;
    __atomic_store_n(&q.fctx[ringSlot], handle, __ATOMIC_RELAXED);
    profRecord(q, n, ibDw);
    __atomic_store_n(&q.tail, q.tail + 1, __ATOMIC_RELEASE);
    __atomic_store_n(&gSeq, seq, __ATOMIC_RELEASE);
    __asm__ __volatile__("sfence" ::: "memory");
    (void)*reinterpret_cast<volatile uint32_t *>(fbAperKva + q.ringOff);
    hdpFlush();
    __asm__ __volatile__("mfence" ::: "memory");
    wreg(VCN_UVD_RB_WPTR, static_cast<uint32_t>(q.wptr & (q.ringDw - 1)));
    IOLockUnlock(gpuLock);
    OSIncrementAtomic(&gVcnJobs);
    *seqOut = seq;
    return kIOReturnSuccess;
}

// build 67: VCN 4.0.5 does not come back from a hang by itself (2026-11-20: 15 jobs unfinished for hours, from 17:59).
// When the oldest VCN job is older than 3 s (a 4K frame takes tens of ms) the queue is wedged: new VCN jobs are refused
// and QueryInfo stops offering VCN (StrixVCN decodes in software), its entries no longer hold back gpuRetired() or the
// clients' waits (gpuSeqDone gives them up), the hardware VMIDs they ran in are never lent again (hwvIdle: MMHUB may still
// reach them), IOGVAXDecode and phx-vcn go, and debug.phxvcn_hung keeps what the hub and VCN registers said then. Only
// reads: no VCN or MMHUB register is written. Lock-free peek otherwise; called before submissions, in waits and closes.
static constexpr uint64_t kVcnHangNs = 3000000000ull;
void PhxBringup::vcnWatch() {
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE) || vcnSuspended)
        return;
    GpuQueue &vcnQueue = gq[2];
    const uint32_t genBefore = __atomic_load_n(&vcnQueue.gen, __ATOMIC_ACQUIRE);
    if ((genBefore & 1u) != 0u)
        return;
    if (!__atomic_load_n(&vcnQueue.ready, __ATOMIC_ACQUIRE) || __atomic_load_n(&vcnQueue.wedged, __ATOMIC_ACQUIRE) || !fbAper)
        return;
    const uint32_t headBefore = __atomic_load_n(&vcnQueue.head, __ATOMIC_ACQUIRE);
    const uint32_t tailSnap = __atomic_load_n(&vcnQueue.tail, __ATOMIC_ACQUIRE);
    if (headBefore == tailSnap) {
        OSAddAtomic64(1, &gVcnBar0Skips);
        return;
    }
    if ((tailSnap - headBefore) > 64u)
        return;
    const uint64_t fence = queueFence(vcnQueue);
    uint64_t sub = 0, seq = 0;
    int32_t pid = 0;
    for (uint32_t slotCursor = headBefore; slotCursor != tailSnap; slotCursor++) {
        const uint32_t ringSlot = slotCursor & 63u;
        const uint64_t slotSeq = __atomic_load_n(&vcnQueue.fseq[ringSlot], __ATOMIC_RELAXED);
        if (slotSeq > fence) {
            seq = slotSeq;
            sub = __atomic_load_n(&vcnQueue.fsub[ringSlot], __ATOMIC_RELAXED);
            pid = __atomic_load_n(&vcnQueue.fpid[ringSlot], __ATOMIC_RELAXED);
            break;
        }
    }
    __atomic_thread_fence(__ATOMIC_ACQ_REL);
    const uint32_t headAfter = __atomic_load_n(&vcnQueue.head, __ATOMIC_ACQUIRE);
    const uint32_t genAfter = __atomic_load_n(&vcnQueue.gen, __ATOMIC_ACQUIRE);
    if (headAfter != headBefore || genAfter != genBefore)
        return;
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE) || vcnSuspended)
        return;
    if (!seq) {
        IOLockLock(gpuLock);
        if (!__atomic_load_n(&suspended, __ATOMIC_ACQUIRE) && !vcnSuspended &&
            vcnQueue.ready && !vcnQueue.wedged &&
            __atomic_load_n(&vcnQueue.gen, __ATOMIC_ACQUIRE) == genBefore) {
            if (fence > __atomic_load_n(&vcnQueue.cachedFence, __ATOMIC_RELAXED))
                __atomic_store_n(&vcnQueue.cachedFence, fence, __ATOMIC_RELEASE);
            while (vcnQueue.head != vcnQueue.tail && vcnQueue.fseq[vcnQueue.head & 63u] <= fence) {
                vcnQueue.doneEnd = vcnQueue.fend[vcnQueue.head & 63u];
                __atomic_store_n(&vcnQueue.head, vcnQueue.head + 1u, __ATOMIC_RELEASE);
            }
        }
        IOLockUnlock(gpuLock);
        return;
    }
    static uint64_t hangAbs;
    if (!hangAbs)
        nanoseconds_to_absolutetime(kVcnHangNs, &hangAbs);
    const uint64_t now = mach_absolute_time();
    if (sub > now || now - sub < hangAbs)
        return;
    uint32_t pending = 0, fault, faultLo, faultHi, rptr, rwptr, status, power;
    uint64_t fenceNow, wptr;
    IOLockLock(gpuLock);
    if (__atomic_load_n(&suspended, __ATOMIC_ACQUIRE) || vcnSuspended || !vcnQueue.ready || vcnQueue.wedged ||
        __atomic_load_n(&vcnQueue.gen, __ATOMIC_ACQUIRE) != genBefore) {
        IOLockUnlock(gpuLock);
        return;
    }
    fenceNow = queueFence(vcnQueue);
    if (fenceNow >= seq) {
        if (fenceNow > __atomic_load_n(&vcnQueue.cachedFence, __ATOMIC_RELAXED))
            __atomic_store_n(&vcnQueue.cachedFence, fenceNow, __ATOMIC_RELEASE);
        while (vcnQueue.head != vcnQueue.tail && vcnQueue.fseq[vcnQueue.head & 63u] <= fenceNow) {
            vcnQueue.doneEnd = vcnQueue.fend[vcnQueue.head & 63u];
            __atomic_store_n(&vcnQueue.head, vcnQueue.head + 1u, __ATOMIC_RELEASE);
        }
        IOLockUnlock(gpuLock);
        return;
    }
    __atomic_store_n(&vcnQueue.wedged, true, __ATOMIC_RELEASE);
    for (uint32_t slotCursor = vcnQueue.head; slotCursor != vcnQueue.tail && vcnQueue.tail - slotCursor <= 64u; slotCursor++)
        if (vcnQueue.fseq[slotCursor & 63u] > fenceNow)
            pending++;
    wptr = vcnQueue.wptr;
    fault = rreg(MMVM_L2_PROTECTION_FAULT_STATUS);
    faultLo = rreg(MMVM_L2_PROTECTION_FAULT_ADDR_LO32);
    faultHi = rreg(MMVM_L2_PROTECTION_FAULT_ADDR_HI32);
    rptr = rreg(VCN_UVD_RB_RPTR);
    rwptr = rreg(VCN_UVD_RB_WPTR);
    status = rreg(VCN_UVD_STATUS);
    power = rreg(VCN_UVD_POWER_STATUS);
    IOLockUnlock(gpuLock);
    OSIncrementAtomic(&gVcnHungN);
    uint64_t ageNs = 0, upNs = 0;
    absolutetime_to_nanoseconds(now - sub, &ageNs);
    absolutetime_to_nanoseconds(now, &upNs);
    const uint64_t page = (static_cast<uint64_t>(faultLo) << 12) | ((static_cast<uint64_t>(faultHi) & 0xf) << 44);
    snprintf(gVcnHungInfo, sizeof(gVcnHungInfo),
             "hung at uptime %llu s: seq %llu (pid %d) unfinished for %llu ms, %u jobs pending, fence %llu; "
             "MMVM_L2_PROTECTION_FAULT_STATUS 0x%08x ADDR_LO32 0x%08x HI32 0x%08x (page 0x%llx); "
             "UVD_RB_RPTR 0x%x UVD_RB_WPTR 0x%x (driver 0x%llx) UVD_STATUS 0x%08x UVD_POWER_STATUS 0x%08x",
             (unsigned long long)(upNs / 1000000000ull), (unsigned long long)seq, pid, (unsigned long long)(ageNs / 1000000ull),
             pending, (unsigned long long)fenceNow, fault, faultLo, faultHi, (unsigned long long)page, rptr, rwptr,
             (unsigned long long)(wptr & (vcnQueue.ringDw - 1u)), status, power);
    IOLog("PhxBringup: VCN declared hung, VCN jobs refused from now on (software decode) - %s\n", gVcnHungInfo);
    gVcnUp = 0;
    phxGvaxApply();
    setProperty("phx-vcn", 0ull, 32);
    setProperty("phx-vcn-hung", 1ull, 32);
}

// ---- scan-out copies by SDMA, double-buffered (build 36) -------------------------------------------------------
// Builds 34/35 copied the frame with CP DMA on the compute queue WindowServer's Metal runs on: a stuck copy stuck
// WindowServer too. SDMA is an engine of its own (Linux's TTM moves buffers with it), so a stuck copy here costs only the
// copies: the engine is halted and reset, the firmware's frame goes back on the panel, PhxAccel copies by CPU again.
// Strix Point only (the DCN 3.5 pipe 0 registers below, checked with mesboot sdmatest S5 on the 880M).
namespace {
// SDMA0 registers: GC base 0 / 1 + the GC 11.0 offsets, also right on 11.5 (Linux sdma_v6_0.c uses gc_11_0_0 for both)
constexpr uint32_t rSdSemWaitFail = RDNA3_GC_SEG0 + 0x22, rSdFreeze = RDNA3_GC_SEG0 + 0x2b;
constexpr uint32_t rSdUtcl1Cntl = RDNA3_GC_SEG0 + 0x3c, rSdUtcl1Page = RDNA3_GC_SEG0 + 0x3f;
constexpr uint32_t rSdRbCntl = RDNA3_GC_SEG0 + 0x80, rSdRbBase = RDNA3_GC_SEG0 + 0x81, rSdRbBaseHi = RDNA3_GC_SEG0 + 0x82;
constexpr uint32_t rSdRbRptr = RDNA3_GC_SEG0 + 0x83, rSdRbRptrHi = RDNA3_GC_SEG0 + 0x84;
constexpr uint32_t rSdRbWptr = RDNA3_GC_SEG0 + 0x85, rSdRbWptrHi = RDNA3_GC_SEG0 + 0x86;
constexpr uint32_t rSdRptrAddrHi = RDNA3_GC_SEG0 + 0x88, rSdRptrAddrLo = RDNA3_GC_SEG0 + 0x89, rSdIbCntl = RDNA3_GC_SEG0 + 0x8a;
constexpr uint32_t rSdDoorbell = RDNA3_GC_SEG0 + 0x92, rSdPreempt = RDNA3_GC_SEG0 + 0xb0;
constexpr uint32_t rSdPollHi = RDNA3_GC_SEG0 + 0xb2, rSdPollLo = RDNA3_GC_SEG0 + 0xb3, rSdMinorPtr = RDNA3_GC_SEG0 + 0xb5;
constexpr uint32_t rSdF32Cntl = RDNA3_GC_SEG1 + 0x589a, rGrbmSoftReset = RDNA3_GC_SEG0 + 0xda8;
struct ScanPipeRegs {
    uint32_t hubpCntl;
    uint32_t hubpViewport;
    uint32_t hubpPitch;
    uint32_t surfAddr;
    uint32_t surfAddrHi;
    uint32_t flipCntl;
    uint32_t surfInUse;
    uint32_t surfInUseHi;
};
constexpr uint32_t kScanPipeNum = 2;
constexpr ScanPipeRegs kScanPipeRegs[kScanPipeNum] = {
    {
        RDNA3_DCN_SEG2 + 0x5f3u,
        RDNA3_DCN_SEG2 + 0x5eau,
        RDNA3_DCN_SEG2 + 0x607u,
        RDNA3_DCN_SEG2 + 0x60au,
        RDNA3_DCN_SEG2 + 0x60bu,
        RDNA3_DCN_SEG2 + 0x61bu,
        RDNA3_DCN_SEG2 + 0x624u,
        RDNA3_DCN_SEG2 + 0x625u,
    },
    {
        RDNA3_DCN_SEG2 + 0x6cfu,
        RDNA3_DCN_SEG2 + 0x6c6u,
        RDNA3_DCN_SEG2 + 0x6e3u,
        RDNA3_DCN_SEG2 + 0x6e6u,
        RDNA3_DCN_SEG2 + 0x6e7u,
        RDNA3_DCN_SEG2 + 0x6f7u,
        RDNA3_DCN_SEG2 + 0x700u,
        RDNA3_DCN_SEG2 + 0x701u,
    },
};
constexpr uint64_t kSdRingOff = 0x6000000ull, kSdWbOff = 0x6010000ull, kSdIbOff = 0x6020000ull, kSdTestOff = 0x6100000ull;
constexpr uint32_t kSdRingDw = 16384;
constexpr uint32_t kScanBufCount = 3;
constexpr uint64_t kScanBufDefaultCap = 32ull << 20;
constexpr uint64_t kScanBufMaxCap = 64ull << 20;
constexpr uint64_t kVramCursorReserveSize = 0x80000ull;
constexpr uint32_t kBlitVmid = 7;
constexpr uint64_t kSdVaIb = 0x10000000ull, kSdVaTest = 0x20000000ull, kSdVaTestSrc = 0x30000000ull;
constexpr uint64_t kSdVaBuf[kScanPipeNum][kScanBufCount] = {
    {0x40000000ull, 0x44000000ull, 0x48000000ull},
    {0x50000000ull, 0x54000000ull, 0x58000000ull},
};
}

static int phxscanout_selftest_sysctl SYSCTL_HANDLER_ARGS {
    int v = gScanoutSelftestRes;
    const int err = sysctl_handle_int(oidp, &v, 0, req);
    if (err || !req->newptr)
        return err;
    if (v == 1 && gBringup)
        gScanoutSelftestRes = gBringup->scanoutSelftest();
    return 0;
}

static void scanoutState(const char *s) {
    snprintf(gScanoutState, sizeof(gScanoutState), "%s", s);
}

static void scanoutP1State(const char *stateStr) {
    snprintf(gScanoutP1State, sizeof(gScanoutP1State), "%s", stateStr);
}

// The VMID 7 context's local (carve-out) pages: the GART's PTE flags (VALID EXEC READ WRITE, MTYPE 0), physical address.
IOReturn PhxBringup::vmMapLocal(uint32_t handle, uint64_t va, uint64_t phys, uint64_t size) {
    if (!vmCtx(handle))
        return kIOReturnNotReady;
    VmCtx &c = vm[handle - 1];
    if (!c.ptLock)
        return kIOReturnNotReady;
    IOReturn r = kIOReturnSuccess;
    uintptr_t dirty = 0;
    IOLockLock(c.ptLock);
    for (uint64_t p = 0; p < size; p += 4096) {
        uint64_t *pte = vmPte(c, va + p, true);
        if (!pte) {
            r = kIOReturnNoMemory;
            break;
        }
        *pte = ((phys + p) & kPtAddrMask) | 0x71ull;
        const uintptr_t line = reinterpret_cast<uintptr_t>(pte) & ~static_cast<uintptr_t>(63);
        if (line != dirty) {
            if (dirty)
                flushLineOpt(reinterpret_cast<const void *>(dirty));
            dirty = line;
        }
    }
    if (dirty)
        flushLineOpt(reinterpret_cast<const void *>(dirty));
    __asm__ __volatile__("mfence" ::: "memory");
    IOLockLock(gpuLock);
    if (c.hw)
        vmFlushTlb(c.hw);
    IOLockUnlock(gpuLock);
    IOLockUnlock(c.ptLock);
    return r;
}

void PhxBringup::sdPut(uint32_t v) {
    vram32(kSdRingOff + static_cast<uint64_t>(sdWp & (kSdRingDw - 1)) * 4) = v;
    sdWp++;
}

// the write pointer, in bytes, by register (no doorbell), and its shadow for F32 polling (sdma_v6_0_ring_set_wptr)
void PhxBringup::sdKick() {
    __asm__ __volatile__("sfence" ::: "memory");
    (void)static_cast<uint32_t>(vram32(kSdIbOff));
    hdpFlush();
    vram32(kSdWbOff + 0x10) = sdWp * 4;
    vram32(kSdWbOff + 0x14) = 0;
    __asm__ __volatile__("sfence" ::: "memory");
    (void)static_cast<uint32_t>(vram32(kSdWbOff + 0x10));
    hdpFlush();
    wreg(rSdRbWptr, sdWp * 4);
    wreg(rSdRbWptrHi, 0);
}

void PhxBringup::sdmaStop(bool reset) {
    wreg(rSdRbCntl, rreg(rSdRbCntl) & ~1u);
    wreg(rSdIbCntl, rreg(rSdIbCntl) & ~1u);
    if (reset) {   // sdma_v6_0_soft_reset, SDMA0 only
        wreg(rSdFreeze, rreg(rSdFreeze) | 0x10u);
        wreg(rSdF32Cntl, rreg(rSdF32Cntl) | 1u | (1u << 13));   // HALT, TH1_RESET
        wreg(rSdPreempt, 0);
        IODelay(100);
        wreg(rGrbmSoftReset, 1u << 23);
        (void)rreg(rGrbmSoftReset);
        IODelay(100);
        wreg(rGrbmSoftReset, 0);
        (void)rreg(rGrbmSoftReset);
        IODelay(100);
        wreg(rSdFreeze, rreg(rSdFreeze) & ~0x10u);
    }
    sdmaUp = false;
}

// Queue 0 as sdma_v6_0_gfx_resume_instance programs it (ring 64 KiB, rptr write-back, wptr by register), then one
// FENCE to see it run.
bool PhxBringup::sdmaStart() {
    if (sdmaUp)
        return true;
    if (rreg(rSdRbCntl) & 1u) {
        IOLog("PhxBringup: SDMA0 queue 0 is enabled by someone else (mesboot sdmatest?)\n");
        return false;
    }
    bool wbBoundNow = false;
    if (gpuLock) {
        IOLockLock(gpuLock);
        wbBoundNow = ensureWbGartBoundLocked();
        IOLockUnlock(gpuLock);
    }
    __atomic_store_n(&sdWbAllowed, true, __ATOMIC_RELEASE);
    for (uint32_t startPass = 0u; startPass < 2u; startPass++) {
        const bool tryWbFence = (startPass == 0u) &&
                                (__atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE) != 0) &&
                                wbBoundNow && wbFenceKva != nullptr && wbGartVa != 0ull;
        for (uint32_t zeroOff = 0u; zeroOff < 0x40u; zeroOff += 4u)
            vram32(kSdWbOff + zeroOff) = 0u;
        for (uint32_t sdRingZeroOff = 0u; sdRingZeroOff < 256u; sdRingZeroOff += 4u)
            vram32(kSdRingOff + sdRingZeroOff) = 0u;
        if (wbFenceKva) {
            volatile uint32_t *wbSdmaPtr = reinterpret_cast<volatile uint32_t *>(wbFenceKva + kWbOffSdma);
            __atomic_store_n(wbSdmaPtr, 0u, __ATOMIC_RELEASE);
            flushLineOpt(wbSdmaPtr);
            __asm__ __volatile__("mfence" ::: "memory");
        }
        const uint64_t sdRingMc = fbMcBase + kSdRingOff;
        const uint64_t wbMc = fbMcBase + kSdWbOff;
        wreg(rSdSemWaitFail, 0u);
        uint32_t rbCntl = rreg(rSdRbCntl) & ~1u;
        rbCntl = (rbCntl & ~(0x1fu << 1)) | (14u << 1);
        rbCntl = (rbCntl | (1u << 23)) & ~(0xfu << 24);
        wreg(rSdRbCntl, rbCntl);
        wreg(rSdRbRptr, 0u);
        wreg(rSdRbRptrHi, 0u);
        wreg(rSdRbWptr, 0u);
        wreg(rSdRbWptrHi, 0u);
        wreg(rSdPollLo, static_cast<uint32_t>(wbMc + 0x10ull));
        wreg(rSdPollHi, static_cast<uint32_t>((wbMc + 0x10ull) >> 32));
        wreg(rSdRptrAddrHi, static_cast<uint32_t>(wbMc >> 32));
        wreg(rSdRptrAddrLo, static_cast<uint32_t>(wbMc) & ~3u);
        rbCntl = (rbCntl | (1u << 12) | (1u << 11)) & ~(1u << 8);
        wreg(rSdRbBase, static_cast<uint32_t>(sdRingMc >> 8));
        wreg(rSdRbBaseHi, static_cast<uint32_t>(sdRingMc >> 40));
        wreg(rSdMinorPtr, 1u);
        wreg(rSdRbWptr, 0u);
        wreg(rSdRbWptrHi, 0u);
        wreg(rSdDoorbell, rreg(rSdDoorbell) & ~(1u << 28));
        wreg(rSdMinorPtr, 0u);
        wreg(rSdUtcl1Cntl, (rreg(rSdUtcl1Cntl) & ~0x61fu) | (3u << 9) | 9u);
        wreg(rSdUtcl1Page, (rreg(rSdUtcl1Page) & 0xFF0FFFu) | (2u << 12) | (3u << 14) | (1u << 24));
        wreg(rSdF32Cntl, rreg(rSdF32Cntl) & ~(1u | (1u << 13)));
        wreg(rSdRbCntl, rbCntl | 1u);
        wreg(rSdIbCntl, rreg(rSdIbCntl) | 1u);
        sdWp = 0u;
        sdSeq = 0u;
        sdmaUp = true;
        const uint64_t fenceAddr = tryWbFence ? (wbGartVa + kWbOffSdma) : (fbMcBase + kSdWbOff + 0x20ull);
        sdPut(5u | (3u << 16));
        sdPut(static_cast<uint32_t>(fenceAddr));
        sdPut(static_cast<uint32_t>(fenceAddr >> 32));
        sdPut(++sdSeq);
        sdKick();
        volatile uint32_t *wbSdmaPtr = wbFenceKva
                                           ? reinterpret_cast<volatile uint32_t *>(wbFenceKva + kWbOffSdma)
                                           : nullptr;
        for (uint32_t pollIdx = 0u; pollIdx < 1000u; pollIdx++) {
            const uint32_t obsVal = tryWbFence ? __atomic_load_n(wbSdmaPtr, __ATOMIC_ACQUIRE)
                                               : static_cast<uint32_t>(vram32(kSdWbOff + 0x20ull));
            if (obsVal == sdSeq) {
                sdLastUseWb = tryWbFence;
                IOLog("PhxBringup: SDMA0 queue 0 up (%s fence)\n", tryWbFence ? "wb-gtt" : "vram");
                return true;
            }
            IODelay(50);
        }
        sdmaStop(true);
        if (!tryWbFence) {
            IOLog("PhxBringup: SDMA0 queue 0 did not run its first FENCE\n");
            return false;
        }
        IOLog("PhxBringup: SDMA0 WB GTT startup FENCE timed out; falling back to VRAM fence\n");
        __atomic_store_n(&sdWbAllowed, false, __ATOMIC_RELEASE);
        wbBoundNow = false;
    }
    return false;
}

IOReturn PhxBringup::sdRun(uint32_t ibDw, uint32_t timeoutMs, uint64_t copyBytes) {
    while ((sdWp + 6u) & 7u)
        sdPut(0u);
    sdPut(4u | (kBlitVmid << 16));
    sdPut(static_cast<uint32_t>(kSdVaIb));
    sdPut(static_cast<uint32_t>(kSdVaIb >> 32));
    sdPut(ibDw);
    sdPut(0u);
    sdPut(0u);
    const uint32_t gcrFlags = (1u << 15) | (1u << 14) | (1u << 9) | (1u << 8) | (1u << 7) | (1u << 5) | 1u;
    sdPut(17u);
    sdPut(0u);
    sdPut((gcrFlags & 0xffffu) << 16);
    sdPut((gcrFlags >> 16) & 7u);
    sdPut(0u);
    const bool useWbFence = (__atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE) != 0) &&
                            __atomic_load_n(&wbGartBound, __ATOMIC_ACQUIRE) &&
                            __atomic_load_n(&sdWbAllowed, __ATOMIC_ACQUIRE) &&
                            wbFenceKva != nullptr && wbGartVa != 0ull;
    volatile uint32_t *wbSdmaPtr = wbFenceKva
                                       ? reinterpret_cast<volatile uint32_t *>(wbFenceKva + kWbOffSdma)
                                       : nullptr;
    if (useWbFence != sdLastUseWb) {
        if (useWbFence && wbSdmaPtr) {
            __atomic_store_n(wbSdmaPtr, sdSeq, __ATOMIC_RELEASE);
            flushLineOpt(wbSdmaPtr);
            __asm__ __volatile__("mfence" ::: "memory");
        } else {
            vram32(kSdWbOff + 0x20ull) = sdSeq;
            __asm__ __volatile__("sfence" ::: "memory");
            (void)static_cast<uint32_t>(vram32(kSdWbOff + 0x20ull));
            hdpFlush();
        }
        sdLastUseWb = useWbFence;
    }
    const uint64_t fenceAddr = useWbFence ? (wbGartVa + kWbOffSdma) : (fbMcBase + kSdWbOff + 0x20ull);
    const uint32_t seq = ++sdSeq;
    if (useWbFence) {
        OSAddAtomic64(1, &gWbFenceHits);
        OSAddAtomic64(1, &gWbFenceSdmaHits);
    }
    sdPut(5u | (3u << 16));
    sdPut(static_cast<uint32_t>(fenceAddr));
    sdPut(static_cast<uint32_t>(fenceAddr >> 32));
    sdPut(seq);
    sdKick();
    auto readSdFence = [&]() -> uint32_t {
        return useWbFence ? __atomic_load_n(wbSdmaPtr, __ATOMIC_ACQUIRE)
                          : static_cast<uint32_t>(vram32(kSdWbOff + 0x20ull));
    };
    if (static_cast<int32_t>(readSdFence() - seq) >= 0)
        return kIOReturnSuccess;
    uint64_t limitAbs = 0ull;
    const uint64_t startAbs = mach_absolute_time();
    nanoseconds_to_absolutetime(static_cast<uint64_t>(timeoutMs) * 1000000ull, &limitAbs);
    if (copyBytes >= (4ull << 20) && __atomic_load_n(&gWaitSleepUs, __ATOMIC_RELAXED) > 0) {
        uint64_t sleepUs = (copyBytes >> 20) * 22ull;
        if (sleepUs < 100ull)
            sleepUs = 100ull;
        if (sleepUs > 340ull)
            sleepUs = 340ull;
        uint64_t sleepDeadline = 0ull;
        clock_interval_to_deadline(static_cast<uint32_t>(sleepUs), kMicrosecondScale, &sleepDeadline);
        const uint64_t hardDeadline = startAbs + limitAbs;
        if (sleepDeadline > hardDeadline)
            sleepDeadline = hardDeadline;
        uint32_t waitToken = 0u;
        assert_wait_deadline(reinterpret_cast<event_t>(&waitToken), THREAD_UNINT, sleepDeadline);
        thread_block(THREAD_CONTINUE_NULL);
    }
    uint32_t polls = 0u;
    bool sawLate = false;
    while (static_cast<int32_t>(readSdFence() - seq) < 0) {
        polls++;
        if (mach_absolute_time() - startAbs > limitAbs) {
            sawLate = true;
            __asm__ __volatile__("lfence" ::: "memory");
            if (static_cast<int32_t>(readSdFence() - seq) >= 0) {
                OSAddAtomic64(1, &gScanoutLateOk);
                return kIOReturnSuccess;
            }
            if (polls >= 1000u) {
                IOLog("PhxBringup: SDMA copy %u did not finish in %u ms after %u polls (rptr %u wptr %u): engine halted and reset\n",
                      seq, timeoutMs, polls, vram32(kSdWbOff), sdWp * 4);
                sdmaStop(true);
                return kIOReturnTimeout;
            }
        }
        IODelay(5);
    }
    if (sawLate)
        OSAddAtomic64(1, &gScanoutLateOk);
    return kIOReturnSuccess;
}

void PhxBringup::scanToGop(uint32_t pipeIdx) {
    if (pipeIdx >= kScanPipeCount)
        return;
    ScanPipeState &pipeState = pipe[pipeIdx];
    if (pipeState.scanFront < 0)
        return;
    const ScanPipeRegs &regs = kScanPipeRegs[pipeIdx];
    wreg(regs.surfAddrHi, pipeState.gopHi);
    wreg(regs.surfAddr, pipeState.gopLo);
    pipeState.scanFront = -1;
    pipeState.scanPrevFront = -1;
}

IOReturn PhxBringup::pipeFail(uint32_t pipeIdx, const char *why, IOReturn retVal) {
    if (pipeIdx >= kScanPipeCount)
        return retVal;
    scanToGop(pipeIdx);
    __atomic_store_n(&pipe[pipeIdx].broken, why, __ATOMIC_RELEASE);
    char msgBuf[96];
    if (pipeIdx == 0) {
        snprintf(msgBuf, sizeof(msgBuf), "off until reboot: %s", why);
        scanoutState(msgBuf);
    } else {
        snprintf(msgBuf, sizeof(msgBuf), "off: %s", why);
        scanoutP1State(msgBuf);
    }
    IOLog("PhxBringup: pipe %u scan-out copies %s (0x%x); static frame restored\n", pipeIdx, msgBuf, retVal);
    return retVal;
}

IOReturn PhxBringup::sdmaFailLocked(const char *why, IOReturn retVal) {
    __atomic_store_n(&sdmaBroken, why, __ATOMIC_RELEASE);
    char msgBuf[96];
    snprintf(msgBuf, sizeof(msgBuf), "off until reboot: %s", why);
    scanoutState(msgBuf);
    scanoutP1State(msgBuf);
    IOLog("PhxBringup: SDMA scan-out copies %s (0x%x)\n", msgBuf, retVal);
    return retVal;
}

void PhxBringup::blitReleaseAll() {
    for (uint32_t pipeIdx = 0; pipeIdx < kScanPipeCount; pipeIdx++) {
        if (mmio)
            scanToGop(pipeIdx);
    }
    if (sdmaUp && mmio)
        sdmaStop(false);
    for (uint32_t pipeIdx = 0; pipeIdx < kScanPipeCount; pipeIdx++) {
        for (uint32_t slotIdx = 0; slotIdx < kBlitSlots; slotIdx++) {
            BlitSrc &slotEntry = pipe[pipeIdx].blitSrc[slotIdx];
            if (slotEntry.md) {
                if (blitCtx)
                    vmUnmap(blitCtx, kBlitSrcVaBase[pipeIdx] + static_cast<uint64_t>(slotIdx) * kBlitSlotSpan, slotEntry.len);
                slotEntry.md->complete();
                slotEntry.md->release();
            }
            slotEntry = BlitSrc{};
        }
    }
    if (blitCtx && mmio) {   // VMID 7 back to an empty context, as the bring-up left it
        const rdna3_gcvm_regs &g = chip->gcvm;
        wreg(g.ctx0_pt_base_lo + 2 * kBlitVmid, 0);
        wreg(g.ctx0_pt_base_lo + 2 * kBlitVmid + 1, 0);
        vmFlushTlb(kBlitVmid);
    }
    __atomic_store_n(&blitCtx, 0u, __ATOMIC_RELEASE);
    pipe1Mapped = false;
    scanBufCap[0] = 0ull;
    scanBufCap[1] = 0ull;
    sdTimeoutRun = 0;
}

bool PhxBringup::blitSetup(uint32_t reqPipeIdx, uint64_t reqBytes) {
    const uint64_t sdmaMinAper = kSdTestOff + (1ull << 20);
    if (__atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr || !fbAper ||
        fbAperLen < sdmaMinAper || !fbMcBase || !fbPhys)
        return false;
    if (reqPipeIdx == 1 && hdmiExtDisabled)
        return false;
    const uint64_t tmrLimit = (fTmrOff > 0ull && fTmrOff < fbSize) ? fTmrOff : fbSize;
    const uint64_t cursorEnd = fCursorOff ? (fCursorOff + kVramCursorReserveSize) : 0ull;
    if (!blitCtx) {
        uint64_t pipe0Slots[kScanBufCount] = {0x08000000ull, 0x0A000000ull, 0x0C000000ull};
        uint64_t pipe0Cap = kScanBufDefaultCap;
        if (reqPipeIdx == 0u && reqBytes > kScanBufDefaultCap &&
            fbSize >= 0x28000000ull && tmrLimit >= 0x28000000ull) {
            pipe0Slots[0] = 0x1C000000ull;
            pipe0Slots[1] = 0x20000000ull;
            pipe0Slots[2] = 0x24000000ull;
            pipe0Cap = kScanBufMaxCap;
        }
        const uint64_t pipe0End = pipe0Slots[kScanBufCount - 1] + pipe0Cap;
        if (pipe0Slots[0] < cursorEnd || pipe0End > fbSize || pipe0End > tmrLimit)
            return false;
        const uint32_t newCtx = vmidAlloc();
        if (!newCtx)
            return false;
        VmCtx &vmEntry = vm[newCtx - 1];
        const rdna3_gcvm_regs &gcvmRegs = chip->gcvm;
        IOLockLock(gpuLock);
        wreg(gcvmRegs.ctx0_pt_base_lo + 2 * kBlitVmid, static_cast<uint32_t>(vmEntry.phys | 3));
        wreg(gcvmRegs.ctx0_pt_base_lo + 2 * kBlitVmid + 1, static_cast<uint32_t>(vmEntry.phys >> 32));
        wreg(gcvmRegs.ctx0_cntl + kBlitVmid, 0x01fffe07);
        wreg(gcvmRegs.ctx0_pt_start_lo + 2 * kBlitVmid, 0);
        wreg(gcvmRegs.ctx0_pt_start_lo + 2 * kBlitVmid + 1, 0);
        wreg(gcvmRegs.ctx0_pt_end_lo + 2 * kBlitVmid, 0xffffffff);
        wreg(gcvmRegs.ctx0_pt_end_lo + 2 * kBlitVmid + 1, 0xf);
        vmEntry.hw = kBlitVmid;
        vmFlushTlb(kBlitVmid);
        IOLockUnlock(gpuLock);
        if (vmMapLocal(newCtx, kSdVaIb, fbPhys + kSdIbOff, 4096) != kIOReturnSuccess ||
            vmMapLocal(newCtx, kSdVaTest, fbPhys + kSdTestOff, 1u << 20) != kIOReturnSuccess ||
            vmMapLocal(newCtx, kSdVaBuf[0][0], fbPhys + pipe0Slots[0], pipe0Cap) != kIOReturnSuccess ||
            vmMapLocal(newCtx, kSdVaBuf[0][1], fbPhys + pipe0Slots[1], pipe0Cap) != kIOReturnSuccess ||
            vmMapLocal(newCtx, kSdVaBuf[0][2], fbPhys + pipe0Slots[2], pipe0Cap) != kIOReturnSuccess) {
            __atomic_store_n(&blitCtx, newCtx, __ATOMIC_RELEASE);
            sdmaFailLocked("could not map the scan-out buffers", kIOReturnNoMemory);
            return false;
        }
        for (uint32_t bufIdx = 0; bufIdx < kScanBufCount; bufIdx++)
            scanBufOff[0][bufIdx] = pipe0Slots[bufIdx];
        scanBufCap[0] = pipe0Cap;
        if (!hdmiExtDisabled) {
            uint64_t pipe1Slots[kScanBufCount] = {0x10000000ull, 0x12000000ull, 0x14000000ull};
            uint64_t pipe1Cap = 0ull;
            if (fbSize >= 0x1C000000ull && tmrLimit >= 0x1C000000ull) {
                pipe1Slots[0] = 0x10000000ull;
                pipe1Slots[1] = 0x14000000ull;
                pipe1Slots[2] = 0x18000000ull;
                pipe1Cap = kScanBufMaxCap;
            } else if (fbSize >= 0x16000000ull && tmrLimit >= 0x16000000ull) {
                pipe1Cap = kScanBufDefaultCap;
            }
            if (pipe1Cap > 0ull) {
                if (vmMapLocal(newCtx, kSdVaBuf[1][0], fbPhys + pipe1Slots[0], pipe1Cap) == kIOReturnSuccess &&
                    vmMapLocal(newCtx, kSdVaBuf[1][1], fbPhys + pipe1Slots[1], pipe1Cap) == kIOReturnSuccess &&
                    vmMapLocal(newCtx, kSdVaBuf[1][2], fbPhys + pipe1Slots[2], pipe1Cap) == kIOReturnSuccess) {
                    for (uint32_t bufIdx = 0; bufIdx < kScanBufCount; bufIdx++)
                        scanBufOff[1][bufIdx] = pipe1Slots[bufIdx];
                    scanBufCap[1] = pipe1Cap;
                    pipe1Mapped = true;
                } else {
                    IOLog("PhxBringup: pipe 1 triple-buffer mapping failed; pipe 0 unaffected\n");
                }
            } else {
                IOLog("PhxBringup: pipe 1 carve-out bounds check failed (fbSize=0x%llx, tmr=0x%llx)\n",
                      static_cast<unsigned long long>(fbSize), static_cast<unsigned long long>(tmrLimit));
            }
        }
        __atomic_store_n(&blitCtx, newCtx, __ATOMIC_RELEASE);
        blitHwDirty = false;
    } else if (reqPipeIdx == 0u && reqBytes > scanBufCap[0] && reqBytes <= kScanBufMaxCap &&
               pipe[0].scanFront < 0 && fbSize >= 0x28000000ull && tmrLimit >= 0x28000000ull) {
        const uint64_t highSlots[kScanBufCount] = {0x1C000000ull, 0x20000000ull, 0x24000000ull};
        for (uint32_t bufIdx = 0; bufIdx < kScanBufCount; bufIdx++)
            vmUnmap(blitCtx, kSdVaBuf[0][bufIdx], scanBufCap[0]);
        if (vmMapLocal(blitCtx, kSdVaBuf[0][0], fbPhys + highSlots[0], kScanBufMaxCap) == kIOReturnSuccess &&
            vmMapLocal(blitCtx, kSdVaBuf[0][1], fbPhys + highSlots[1], kScanBufMaxCap) == kIOReturnSuccess &&
            vmMapLocal(blitCtx, kSdVaBuf[0][2], fbPhys + highSlots[2], kScanBufMaxCap) == kIOReturnSuccess) {
            for (uint32_t bufIdx = 0; bufIdx < kScanBufCount; bufIdx++)
                scanBufOff[0][bufIdx] = highSlots[bufIdx];
            scanBufCap[0] = kScanBufMaxCap;
            IOLockLock(gpuLock);
            vmFlushTlb(kBlitVmid);
            IOLockUnlock(gpuLock);
        } else {
            sdmaFailLocked("could not expand pipe 0 scan-out buffers", kIOReturnNoMemory);
            return false;
        }
    } else if (blitHwDirty) {
        VmCtx &vmEntry = vm[blitCtx - 1];
        const rdna3_gcvm_regs &gcvmRegs = chip->gcvm;
        IOLockLock(gpuLock);
        wreg(gcvmRegs.ctx0_pt_base_lo + 2 * kBlitVmid, static_cast<uint32_t>(vmEntry.phys | 3));
        wreg(gcvmRegs.ctx0_pt_base_lo + 2 * kBlitVmid + 1, static_cast<uint32_t>(vmEntry.phys >> 32));
        wreg(gcvmRegs.ctx0_cntl + kBlitVmid, 0x01fffe07);
        wreg(gcvmRegs.ctx0_pt_start_lo + 2 * kBlitVmid, 0);
        wreg(gcvmRegs.ctx0_pt_start_lo + 2 * kBlitVmid + 1, 0);
        wreg(gcvmRegs.ctx0_pt_end_lo + 2 * kBlitVmid, 0xffffffff);
        wreg(gcvmRegs.ctx0_pt_end_lo + 2 * kBlitVmid + 1, 0xf);
        vmFlushTlb(kBlitVmid);
        IOLockUnlock(gpuLock);
        blitHwDirty = false;
        IOLog("PhxBringup: re-programmed VMID %u for SDMA scan-out after wake\n", kBlitVmid);
    }
    if (!sdmaStart()) {
        sdmaFailLocked("SDMA0 did not start", kIOReturnNotReady);
        return false;
    }
    if (reqPipeIdx == 1 && !pipe1Mapped)
        return false;
    return true;
}

bool PhxBringup::scanSetup(uint32_t pipeIdx, uint64_t bytes, uint64_t gopOffIn) {
    ScanPipeState &pipeState = pipe[pipeIdx];
    const ScanPipeRegs &regs = kScanPipeRegs[pipeIdx];
    if (pipeState.gopOff == gopOffIn && pipeState.scanBytes == bytes)
        return true;
    if (pipeState.scanFront >= 0) {
        pipeFail(pipeIdx, "the frame size changed under a flip", kIOReturnBadArgument);
        return false;
    }
    const uint32_t hiVal = rreg(regs.surfAddrHi);
    const uint32_t loVal = rreg(regs.surfAddr);
    const uint32_t vpVal = rreg(regs.hubpViewport);
    const uint32_t pitchReg = rreg(regs.hubpPitch);
    const uint64_t curAddr = (static_cast<uint64_t>(hiVal & 0xffffu) << 32) | loVal;
    const uint32_t heightPx = (vpVal >> 16) & 0x3fffu;
    const uint32_t pitchPx = (pitchReg & 0x3fffu) + 1u;
    if (curAddr != fbMcBase + gopOffIn || static_cast<uint64_t>(pitchPx) * 4ull * heightPx != bytes ||
        bytes > scanBufCap[pipeIdx]) {
        IOLog("PhxBringup: pipe %u scans 0x%llx (%u rows, pitch %u px), not static frame at 0x%llx of %llu bytes\n",
              pipeIdx, curAddr, heightPx, pitchPx, fbMcBase + gopOffIn, bytes);
        pipeFail(pipeIdx, pipeIdx == 0 ? "pipe 0 is not on the firmware's frame" : "pipe 1 is not on the static frame",
                 kIOReturnUnsupported);
        return false;
    }
    pipeState.gopHi = hiVal;
    pipeState.gopLo = loVal;
    pipeState.gopOff = gopOffIn;
    pipeState.scanBytes = bytes;
    return true;
}

IOReturn PhxBringup::scanoutCopy(IOMemoryDescriptor *src, uint64_t bytes, uint64_t gopOffIn, const ScanArgs *chk,
                                 int32_t explicitPid, uint64_t explicitSeq, uint64_t *usOut) {
    return scanoutCopyPipe(0u, src, bytes, gopOffIn, chk, explicitPid, explicitSeq, usOut);
}

IOReturn PhxBringup::scanoutCopyPipe(uint32_t pipeIdx, IOMemoryDescriptor *src, uint64_t bytes, uint64_t staticOffIn,
                                     const ScanArgs *chk, int32_t explicitPid, uint64_t explicitSeq, uint64_t *usOut) {
    *usOut = 0;
    if (!rdna3_is_gc115(chip))
        return kIOReturnUnsupported;
    if (pipeIdx >= kScanPipeCount)
        return kIOReturnBadArgument;
    if (pipeIdx == 1 && hdmiExtDisabled)
        return kIOReturnUnsupported;
    if (pipeIdx == 1 && __atomic_load_n(&pipe1Switching, __ATOMIC_ACQUIRE) != 0u)
        return kIOReturnBusy;
    if (suspended)
        return kIOReturnNotReady;
    ScanPipeState &pipeState = pipe[pipeIdx];
    if (!gpuReady() || !sdmaLock || !pipeState.lock || !src || !bytes || (bytes & 3) || bytes > kScanBufMaxCap ||
        src->getLength() < bytes)
        return kIOReturnBadArgument;
    if (__atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr) {
        if (pipeState.scanFront >= 0) {
            IOLockLock(pipeState.lock);
            scanToGop(pipeIdx);
            IOLockUnlock(pipeState.lock);
        }
        return kIOReturnNotReady;
    }
    if (__atomic_load_n(&pipeState.broken, __ATOMIC_ACQUIRE) != nullptr)
        return kIOReturnNotReady;
    const uint64_t startAbs = mach_absolute_time();
    uint64_t frameGpuWaitUs = 0;
    {
        const uint64_t targetSeq = explicitSeq ? explicitSeq : __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        const uint64_t waitStartAbs = mach_absolute_time();
        const int32_t callerPid = explicitPid > 0 ? explicitPid : proc_selfpid();
        if (callerPid > 0) {
            __atomic_store_n(&gWsPid, callerPid, __ATOMIC_RELEASE);
            OSAddAtomic64(1, &gScanoutPidWaits);
        }
        const int spinThresholdUs = __atomic_load_n(&gWaitSpinUs, __ATOMIC_RELAXED);
        const int sleepStepUs = __atomic_load_n(&gWaitSleepUs, __ATOMIC_RELAXED);
        bool gpuReadyNow = scanoutGpuDone(callerPid, targetSeq);
        if (!gpuReadyNow) {
            uint64_t limitAbs = 0ull;
            uint64_t legacyStepAbs = 0ull;
            nanoseconds_to_absolutetime(50ull * 1000000ull, &limitAbs);
            nanoseconds_to_absolutetime(50ull * 1000ull, &legacyStepAbs);
            const uint64_t maxDeadline = waitStartAbs + limitAbs;
            const uint64_t emaWaitUs = __atomic_load_n(&gScanoutWaitEmaUs, __ATOMIC_RELAXED);
            const uint32_t coarseStepUs = (sleepStepUs == 100)
                                              ? 180u
                                              : ((sleepStepUs > 0 && sleepStepUs < 150) ? 160u : static_cast<uint32_t>(sleepStepUs));
            const uint32_t fineStepUs = (sleepStepUs == 100)
                                            ? 90u
                                            : ((sleepStepUs > 100) ? 100u : static_cast<uint32_t>(sleepStepUs));
            (void)spinThresholdUs;
            for (int spinIter = 0; !gpuReadyNow; spinIter++) {
                const uint64_t nowAbs = mach_absolute_time();
                const uint64_t elapsedAbs = nowAbs - waitStartAbs;
                if (elapsedAbs >= limitAbs)
                    break;
                if (sleepStepUs <= 0) {
                    if (spinIter < 4)
                        IODelay(10);
                    else
                        clock_delay_until(nowAbs + legacyStepAbs);
                } else {
                    uint64_t elapsedNs = 0ull;
                    absolutetime_to_nanoseconds(elapsedAbs, &elapsedNs);
                    const uint64_t elapsedUs = elapsedNs / 1000ull;
                    const bool nearDone = (emaWaitUs > 0ull && elapsedUs + 350ull >= emaWaitUs) || (elapsedUs >= 600ull);
                    const uint32_t curStepUs = nearDone ? fineStepUs : coarseStepUs;
                    uint64_t sleepDeadline = 0ull;
                    clock_interval_to_deadline(curStepUs, kMicrosecondScale, &sleepDeadline);
                    if (sleepDeadline > maxDeadline)
                        sleepDeadline = maxDeadline;
                    uint32_t waitToken = 0u;
                    assert_wait_deadline(reinterpret_cast<event_t>(&waitToken), THREAD_UNINT, sleepDeadline);
                    thread_block(THREAD_CONTINUE_NULL);
                    OSAddAtomic64(1, &gWaitSleepN);
                }
                gpuReadyNow = scanoutGpuDone(callerPid, targetSeq);
            }
        }
        uint64_t waitNs = 0;
        absolutetime_to_nanoseconds(mach_absolute_time() - waitStartAbs, &waitNs);
        frameGpuWaitUs = waitNs / 1000ull;
        OSAddAtomic64(static_cast<SInt64>(frameGpuWaitUs), &gScanoutGpuWaitUs);
        if (gpuReadyNow && frameGpuWaitUs > 0ull) {
            const uint64_t prevEma = __atomic_load_n(&gScanoutWaitEmaUs, __ATOMIC_RELAXED);
            const uint64_t nextEma = (prevEma == 0ull) ? frameGpuWaitUs : ((prevEma * 3ull + frameGpuWaitUs) / 4ull);
            __atomic_store_n(&gScanoutWaitEmaUs, nextEma, __ATOMIC_RELAXED);
        }
        if (!gpuReadyNow) {
            OSAddAtomic64(1, &gScanoutGpuLate);
            uint64_t lateNs = 0;
            absolutetime_to_nanoseconds(mach_absolute_time() - startAbs, &lateNs);
            *usOut = lateNs / 1000ull;
            return kIOReturnBusy;
        }
    }
    const ScanPipeRegs &regs = kScanPipeRegs[pipeIdx];
    IOLockLock(pipeState.lock);
    IOReturn copyRet = kIOReturnSuccess;
    if (pipeIdx == 1 && __atomic_load_n(&pipe1Switching, __ATOMIC_ACQUIRE) != 0u) {
        copyRet = kIOReturnBusy;
    } else if (__atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr) {
        scanToGop(pipeIdx);
        copyRet = kIOReturnNotReady;
    } else if (__atomic_load_n(&pipeState.broken, __ATOMIC_ACQUIRE) != nullptr) {
        copyRet = kIOReturnNotReady;
    }
    uint32_t activeBlitCtx = 0;
    if (copyRet == kIOReturnSuccess) {
        IOLockLock(sdmaLock);
        const bool setupOk = blitSetup(pipeIdx, bytes);
        activeBlitCtx = blitCtx;
        IOLockUnlock(sdmaLock);
        if (!setupOk || !activeBlitCtx || bytes > scanBufCap[pipeIdx]) {
            if (__atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr)
                scanToGop(pipeIdx);
            copyRet = kIOReturnNotReady;
        }
    }
    if (copyRet == kIOReturnSuccess && !scanSetup(pipeIdx, bytes, staticOffIn))
        copyRet = kIOReturnNotReady;
    if (copyRet == kIOReturnSuccess && pipeState.scanFront >= 0 && ((rreg(regs.hubpCntl) >> 28) & 7u))
        copyRet = pipeFail(pipeIdx, pipeIdx == 0 ? "pipe 0 underflowed" : "pipe 1 underflowed", kIOReturnIOError);
    const uint64_t gopMcBase = ((static_cast<uint64_t>(pipeState.gopHi & 0xffffu) << 32) | pipeState.gopLo) - pipeState.gopOff;
    int backBuf = pipeState.scanFront == 0 ? 1 : 0;
    bool tripleHitNow = false;
    if (copyRet == kIOReturnSuccess) {
        bool needFlipWait = true;
        const SInt64 pipeCopies = (pipeIdx == 0) ? gScanoutCopies : gScanoutP1Copies;
        if (pipeState.scanFront < 0) {
            backBuf = 0;
            needFlipWait = true;
        } else if (gScanoutTriple && pipeCopies >= 16) {
            const uint64_t inUseMc = (static_cast<uint64_t>(rreg(regs.surfInUseHi) & 0xffffu) << 32) | rreg(regs.surfInUse);
            const uint64_t progMc = (static_cast<uint64_t>(rreg(regs.surfAddrHi) & 0xffffu) << 32) | rreg(regs.surfAddr);
            const bool pending = (rreg(regs.flipCntl) & 0x100u) != 0;
            int pickedBuf = -1;
            for (int candIdx = 0; candIdx < static_cast<int>(kScanBufCount); candIdx++) {
                if (candIdx == pipeState.scanFront || (pending && candIdx == pipeState.scanPrevFront))
                    continue;
                const uint64_t candMc = gopMcBase + scanBufOff[pipeIdx][candIdx];
                if (candMc != inUseMc && candMc != progMc) {
                    pickedBuf = candIdx;
                    break;
                }
            }
            if (pickedBuf >= 0) {
                backBuf = pickedBuf;
                needFlipWait = false;
                if (pending) {
                    OSAddAtomic64(1, &gScanoutTripleHits);
                    tripleHitNow = true;
                }
            } else {
                backBuf = (pipeState.scanFront == 0) ? 1 : 0;
                needFlipWait = true;
            }
        }
        if (needFlipWait && (rreg(regs.flipCntl) & 0x100u)) {
            const uint64_t fwStartAbs = mach_absolute_time();
            for (int waitIdx = 0; waitIdx < 500 && (rreg(regs.flipCntl) & 0x100u); waitIdx++)
                IODelay(50);
            uint64_t fwNs = 0;
            absolutetime_to_nanoseconds(mach_absolute_time() - fwStartAbs, &fwNs);
            OSAddAtomic64(static_cast<SInt64>(fwNs / 1000), &gScanoutFlipWaitUs);
            if (rreg(regs.flipCntl) & 0x100u) {
                if (pipeIdx == 0)
                    OSAddAtomic64(1, &gScanoutBusy);
                else
                    OSAddAtomic64(1, &gScanoutP1Busy);
                copyRet = kIOReturnBusy;
            }
        }
    }
    const uint64_t srcSpan = round_page_64(bytes);
    uint32_t chosenSlot = kBlitSlots;
    if (copyRet == kIOReturnSuccess) {
        for (uint32_t slotIdx = 0; slotIdx < kBlitSlots; slotIdx++)
            if (pipeState.blitSrc[slotIdx].md == src && pipeState.blitSrc[slotIdx].len >= srcSpan)
                chosenSlot = slotIdx;
        if (chosenSlot == kBlitSlots) {
            chosenSlot = 0;
            for (uint32_t slotIdx = 0; slotIdx < kBlitSlots; slotIdx++) {
                if (!pipeState.blitSrc[slotIdx].md) {
                    chosenSlot = slotIdx;
                    break;
                }
                if (pipeState.blitSrc[slotIdx].lastUse < pipeState.blitSrc[chosenSlot].lastUse)
                    chosenSlot = slotIdx;
            }
            BlitSrc &slotEntry = pipeState.blitSrc[chosenSlot];
            const uint64_t slotVa = kBlitSrcVaBase[pipeIdx] + static_cast<uint64_t>(chosenSlot) * kBlitSlotSpan;
            if (slotEntry.md) {
                vmUnmap(activeBlitCtx, slotVa, slotEntry.len);
                slotEntry.md->complete();
                slotEntry.md->release();
                slotEntry = BlitSrc{};
            }
            const uint64_t mapLen = round_page_64(src->getLength()) < srcSpan ? round_page_64(src->getLength()) : srcSpan;
            if (src->prepare() != kIOReturnSuccess) {
                copyRet = kIOReturnVMError;
            } else if (vmMap(activeBlitCtx, slotVa, src, 0, mapLen) != kIOReturnSuccess) {
                vmUnmap(activeBlitCtx, slotVa, mapLen);
                src->complete();
                copyRet = kIOReturnNoMemory;
            } else {
                src->retain();
                slotEntry.md = src;
                slotEntry.len = mapLen;
            }
        }
        if (copyRet == kIOReturnSuccess)
            pipeState.blitSrc[chosenSlot].lastUse = ++pipeState.blitTick;
    }
    if (copyRet == kIOReturnSuccess) {
        const uint64_t srcVa = kBlitSrcVaBase[pipeIdx] + static_cast<uint64_t>(chosenSlot) * kBlitSlotSpan;
        const uint64_t dstVa = kSdVaBuf[pipeIdx][backBuf];
        const uint32_t ibWords[8] = {
            1u,
            static_cast<uint32_t>(bytes - 1),
            0u,
            static_cast<uint32_t>(srcVa),
            static_cast<uint32_t>(srcVa >> 32),
            static_cast<uint32_t>(dstVa),
            static_cast<uint32_t>(dstVa >> 32),
            0u,
        };
        IOLockLock(sdmaLock);
        if (!blitSetup(pipeIdx, bytes)) {
            copyRet = kIOReturnNotReady;
        } else {
            for (uint32_t wordIdx = 0; wordIdx < 8; wordIdx++)
                vram32(kSdIbOff + static_cast<uint64_t>(wordIdx) * 4ull) = ibWords[wordIdx];
            if (sdRun(8, 250, bytes) != kIOReturnSuccess) {
                blitHwDirty = true;
                if (++sdTimeoutRun >= 3) {
                    copyRet = sdmaFailLocked("an SDMA copy timed out", kIOReturnTimeout);
                } else {
                    OSAddAtomic64(1, &gScanoutRecoveries);
                    IOLog("PhxBringup: SDMA copy timed out (%u/3); keeping current panel buffer and restarting SDMA0 on next frame\n",
                          sdTimeoutRun);
                    copyRet = kIOReturnBusy;
                }
            } else {
                sdTimeoutRun = 0;
            }
        }
        IOLockUnlock(sdmaLock);
        if (copyRet != kIOReturnSuccess && __atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr)
            scanToGop(pipeIdx);
    }
    if (copyRet == kIOReturnSuccess && gScanoutVerify && chk && chk->srcKva) {
        const volatile uint8_t *srcPtr = reinterpret_cast<const volatile uint8_t *>(chk->srcKva);
        for (uint32_t sampleIdx = 0; sampleIdx < chk->n && sampleIdx < 32; sampleIdx++) {
            const uint64_t pixelOff = chk->off[sampleIdx] & ~3u;
            if (pixelOff + 4 > bytes)
                continue;
            const uint64_t dstOff = scanBufOff[pipeIdx][backBuf] + pixelOff;
            if (dstOff + 4 > fbAperLen)
                continue;
            flushLine(srcPtr + pixelOff);
            __asm__ __volatile__("mfence" ::: "memory");
            const uint32_t wantVal = *reinterpret_cast<const volatile uint32_t *>(srcPtr + pixelOff);
            const uint32_t gotVal = vram32(dstOff);
            if (gotVal == wantVal)
                continue;
            IODelay(50);
            flushLine(srcPtr + pixelOff);
            __asm__ __volatile__("mfence" ::: "memory");
            const uint32_t againVal = *reinterpret_cast<const volatile uint32_t *>(srcPtr + pixelOff);
            if (againVal != wantVal) {
                OSAddAtomic64(1, &gScanoutMoving);
                copyRet = kIOReturnBusy;
                break;
            }
            OSAddAtomic64(1, &gScanoutMismatch);
            snprintf(gScanoutLastBad, sizeof(gScanoutLastBad), "p%u+0x%llx: copied 0x%08x, source 0x%08x (run %u)",
                     pipeIdx, pixelOff, gotVal, wantVal, pipeState.badRun + 1);
            if (++pipeState.badRun >= 8)
                copyRet = pipeFail(pipeIdx, "8 copied frames in a row read back wrong", kIOReturnIOError);
            else
                copyRet = kIOReturnBusy;
            break;
        }
        if (copyRet == kIOReturnSuccess)
            pipeState.badRun = 0;
    }
    if (copyRet == kIOReturnSuccess) {
        const uint64_t targetMc = gopMcBase + scanBufOff[pipeIdx][backBuf];
        wreg(regs.surfAddrHi, static_cast<uint32_t>(targetMc >> 32));
        wreg(regs.surfAddr, static_cast<uint32_t>(targetMc));
        if (pipeState.scanFront < 0) {
            if (pipeIdx == 0)
                scanoutState("on");
            else
                scanoutP1State("on");
        }
        pipeState.scanPrevFront = pipeState.scanFront;
        pipeState.scanFront = backBuf;
        if (pipeIdx == 0u)
            noteOtgVblSample();
    }
    bool triggerBoost = false;
    if (copyRet == kIOReturnSuccess) {
        IOLockLock(sdmaLock);
        triggerBoost = phxBoostNoteFrameLocked(frameGpuWaitUs, tripleHitNow);
        IOLockUnlock(sdmaLock);
    }
    IOLockUnlock(pipeState.lock);
    uint64_t elapsedNs = 0;
    absolutetime_to_nanoseconds(mach_absolute_time() - startAbs, &elapsedNs);
    *usOut = elapsedNs / 1000ull;
    if (copyRet == kIOReturnSuccess) {
        if (pipeIdx == 0) {
            OSAddAtomic64(1, &gScanoutCopies);
            OSAddAtomic64(static_cast<SInt64>(elapsedNs / 1000ull), &gScanoutUsSum);
        } else {
            OSAddAtomic64(1, &gScanoutP1Copies);
        }
        if (triggerBoost)
            phxBoostSchedule();
    }
    return copyRet;
}

void PhxBringup::scanoutRelease() {
    scanoutReleasePipe(0u);
}

void PhxBringup::scanoutReleasePipe(uint32_t pipeIdx) {
    if (pipeIdx >= kScanPipeCount)
        return;
    ScanPipeState &pipeState = pipe[pipeIdx];
    if (!pipeState.lock)
        return;
    IOLockLock(pipeState.lock);
    scanToGop(pipeIdx);
    IOLockUnlock(pipeState.lock);
}

void PhxBringup::scanoutResetPipe(uint32_t pipeIdx) {
    if (pipeIdx >= kScanPipeCount)
        return;
    ScanPipeState &pipeState = pipe[pipeIdx];
    if (!pipeState.lock)
        return;
    IOLockLock(pipeState.lock);
    const uint32_t ctxHandle = __atomic_load_n(&blitCtx, __ATOMIC_ACQUIRE);
    for (uint32_t slotIdx = 0; slotIdx < kBlitSlots; slotIdx++) {
        BlitSrc &slotEntry = pipeState.blitSrc[slotIdx];
        if (slotEntry.md) {
            if (ctxHandle)
                vmUnmap(ctxHandle, kBlitSrcVaBase[pipeIdx] + static_cast<uint64_t>(slotIdx) * kBlitSlotSpan, slotEntry.len);
            slotEntry.md->complete();
            slotEntry.md->release();
        }
        slotEntry = BlitSrc{};
    }
    __atomic_store_n(&pipeState.broken, static_cast<const char *>(nullptr), __ATOMIC_RELEASE);
    pipeState.badRun = 0;
    pipeState.scanFront = -1;
    pipeState.scanPrevFront = -1;
    pipeState.gopHi = 0;
    pipeState.gopLo = 0;
    pipeState.gopOff = ~0ull;
    pipeState.scanBytes = 0;
    if (pipeIdx == 0)
        scanoutState("reset");
    else if (!hdmiExtDisabled)
        scanoutP1State("reset");
    IOLockUnlock(pipeState.lock);
}

static_assert(offsetof(phx_hdmi_state, edid) == 64u, "phx_hdmi_state edid offset");
static_assert(offsetof(phx_hdmi_state_v1, edid) == 64u, "phx_hdmi_state_v1 edid offset");

static void phxHdmiStateV2ToV1(const phx_hdmi_state &srcV2, phx_hdmi_state_v1 *outV1) {
    static const uint8_t kEdidMagic[8] = {0x00u, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0x00u};
    if (!outV1)
        return;
    bzero(outV1, sizeof(*outV1));
    bcopy(&srcV2, outV1, offsetof(phx_hdmi_state_v1, edid));
    outV1->version = PHX_HDMI_STATE_VER_V1;
    const bool truncated = (srcV2.edid_len > sizeof(outV1->edid));
    const uint32_t copyLen = truncated ? static_cast<uint32_t>(sizeof(outV1->edid)) : srcV2.edid_len;
    outV1->edid_len = copyLen;
    if (copyLen > 0u)
        bcopy(srcV2.edid, outV1->edid, copyLen);
    if (copyLen < sizeof(outV1->edid))
        bzero(outV1->edid + copyLen, sizeof(outV1->edid) - copyLen);
    if (truncated && outV1->edid_len == PHX_HDMI_EDID_MAX_V1) {
        bool magicMatch = true;
        for (uint32_t magicIdx = 0u; magicIdx < sizeof(kEdidMagic); ++magicIdx) {
            if (outV1->edid[magicIdx] != kEdidMagic[magicIdx]) {
                magicMatch = false;
                break;
            }
        }
        if (magicMatch && outV1->edid[126] > 1u) {
            outV1->edid[126] = 1u;
            uint32_t sumBytes = 0u;
            for (uint32_t byteIdx = 0u; byteIdx < 127u; ++byteIdx)
                sumBytes += outV1->edid[byteIdx];
            outV1->edid[127] = static_cast<uint8_t>((256u - (sumBytes & 0xFFu)) & 0xFFu);
        }
    }
}

static bool phxHdmiStateV1ToV2(const phx_hdmi_state_v1 &inV1, phx_hdmi_state *dstV2) {
    if (!dstV2 || inV1.version != PHX_HDMI_STATE_VER_V1 || inV1.edid_len > sizeof(inV1.edid))
        return false;
    bzero(dstV2, sizeof(*dstV2));
    bcopy(&inV1, dstV2, offsetof(phx_hdmi_state_v1, edid));
    if (inV1.edid_len > 0u)
        bcopy(inV1.edid, dstV2->edid, inV1.edid_len);
    dstV2->version = PHX_HDMI_STATE_VER;
    return true;
}

IOReturn PhxBringup::setHdmiState(const phx_hdmi_state &inState) {
    if (!hdmiLock)
        return kIOReturnNotReady;
    if (inState.version != PHX_HDMI_STATE_VER || inState.edid_len > sizeof(inState.edid))
        return kIOReturnBadArgument;
    const bool reqOnline = (inState.flags & PHX_HDMI_F_ONLINE) != 0;
    if (reqOnline) {
        if (inState.fb_bar_off != 0x0E000000u || inState.width == 0u || inState.height == 0u ||
            inState.pitch_px < inState.width)
            return kIOReturnBadArgument;
    } else if (inState.fb_bar_off != 0u && inState.fb_bar_off != 0x0E000000u) {
        return kIOReturnBadArgument;
    }
    if (hdmiExtDisabled) {
        IOLockLock(hdmiLock);
        const uint64_t keepGen = fHdmiState.generation;
        bzero(&fHdmiState, sizeof(fHdmiState));
        fHdmiState.version = PHX_HDMI_STATE_VER;
        fHdmiState.fb_bar_off = 0x0E000000u;
        fHdmiState.generation = keepGen;
        hdmiReqFlags &= ~PHX_HDMI_REQ_F_SWITCHING;
        __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
        __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
        IOLockUnlock(hdmiLock);
        setProperty("phx-hdmi-online", false);
        setProperty("phx-hdmi-gen", keepGen, 64);
        setProperty("phx-hdmi-mode", "disabled");
        setProperty("phx-hdmi-switching", false);
        return reqOnline ? kIOReturnUnsupported : kIOReturnSuccess;
    }
    phx_hdmi_state nextState = inState;
    if (!reqOnline)
        nextState.fb_bar_off = 0x0E000000u;
    if (nextState.edid_len < sizeof(nextState.edid))
        bzero(nextState.edid + nextState.edid_len, sizeof(nextState.edid) - nextState.edid_len);
    IOLockLock(hdmiLock);
    const uint64_t nextGen = fHdmiState.generation + 1ull;
    nextState.generation = nextGen;
    bcopy(&nextState, &fHdmiState, sizeof(fHdmiState));
    if (!reqOnline) {
        hdmiReqFlags &= ~PHX_HDMI_REQ_F_SWITCHING;
        __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
        __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
    }
    IOLockUnlock(hdmiLock);
    scanoutResetPipe(1u);
    setProperty("phx-hdmi-online", reqOnline);
    setProperty("phx-hdmi-gen", nextGen, 64);
    if (!reqOnline)
        setProperty("phx-hdmi-switching", false);
    char modeBuf[48];
    if (reqOnline)
        snprintf(modeBuf, sizeof(modeBuf), "%ux%u@%u", nextState.width, nextState.height,
                 (nextState.refresh_mhz + 500u) / 1000u);
    else
        snprintf(modeBuf, sizeof(modeBuf), "offline");
    setProperty("phx-hdmi-mode", modeBuf);
    return kIOReturnSuccess;
}

IOReturn PhxBringup::getHdmiState(phx_hdmi_state *outState) {
    if (!outState)
        return kIOReturnBadArgument;
    if (!hdmiLock)
        return kIOReturnNotReady;
    IOLockLock(hdmiLock);
    bcopy(&fHdmiState, outState, sizeof(phx_hdmi_state));
    IOLockUnlock(hdmiLock);
    return kIOReturnSuccess;
}

IOReturn PhxBringup::getHdmiStateV1(phx_hdmi_state_v1 *outState) {
    if (!outState)
        return kIOReturnBadArgument;
    if (!hdmiLock)
        return kIOReturnNotReady;
    IOLockLock(hdmiLock);
    phxHdmiStateV2ToV1(fHdmiState, outState);
    IOLockUnlock(hdmiLock);
    return kIOReturnSuccess;
}

IOReturn PhxBringup::requestHdmiMode(const phx_hdmi_mode_req *reqIn, uint32_t *outSeq) {
    if (hdmiExtDisabled)
        return kIOReturnUnsupported;
    if (!hdmiLock)
        return kIOReturnNotReady;
    if (!reqIn)
        return kIOReturnBadArgument;
    if (reqIn->version != 0u && reqIn->version != PHX_HDMI_REQ_VER)
        return kIOReturnBadArgument;
    if (reqIn->width < 640u || reqIn->width > 7680u || reqIn->height < 480u || reqIn->height > 4320u ||
        reqIn->refresh_mhz < 24000u || reqIn->refresh_mhz > 360000u)
        return kIOReturnBadArgument;
    IOLockLock(hdmiLock);
    uint32_t nextSeq = hdmiReqSeq + 1u;
    if (nextSeq == 0u)
        nextSeq = 1u;
    hdmiReqSeq = nextSeq;
    hdmiReqW = reqIn->width;
    hdmiReqH = reqIn->height;
    hdmiReqHzMilli = reqIn->refresh_mhz;
    hdmiReqFlags = PHX_HDMI_REQ_F_SWITCHING;
    __atomic_store_n(&pipe1Switching, 1u, __ATOMIC_RELEASE);
    __atomic_store_n(&gHdmiReqSeq, nextSeq, __ATOMIC_RELEASE);
    __atomic_store_n(&gHdmiSwitching, 1u, __ATOMIC_RELEASE);
    IOLockUnlock(hdmiLock);
    scanoutReleasePipe(1u);
    setProperty("phx-hdmi-req-seq", static_cast<uint64_t>(nextSeq), 32);
    setProperty("phx-hdmi-switching", true);
    if (outSeq)
        *outSeq = nextSeq;
    return kIOReturnSuccess;
}

IOReturn PhxBringup::queryHdmiModeReq(phx_hdmi_mode_req *outReq) {
    if (!outReq)
        return kIOReturnBadArgument;
    if (!hdmiLock)
        return kIOReturnNotReady;
    bzero(outReq, sizeof(*outReq));
    IOLockLock(hdmiLock);
    outReq->version = PHX_HDMI_REQ_VER;
    outReq->op = PHX_HDMI_REQ_OP_QUERY;
    outReq->req_seq = hdmiReqSeq;
    outReq->ack_seq = hdmiAckSeq;
    outReq->width = hdmiReqW;
    outReq->height = hdmiReqH;
    outReq->refresh_mhz = hdmiReqHzMilli;
    outReq->flags = hdmiReqFlags;
    if (__atomic_load_n(&pipe1Switching, __ATOMIC_ACQUIRE) != 0u)
        outReq->flags |= PHX_HDMI_REQ_F_SWITCHING;
    else
        outReq->flags &= ~PHX_HDMI_REQ_F_SWITCHING;
    IOLockUnlock(hdmiLock);
    return kIOReturnSuccess;
}

IOReturn PhxBringup::ackHdmiModeReq(const phx_hdmi_mode_req &inReq, phx_hdmi_mode_req *outReq) {
    if (hdmiExtDisabled)
        return kIOReturnUnsupported;
    if (!hdmiLock)
        return kIOReturnNotReady;
    if (!outReq)
        return kIOReturnBadArgument;
    const uint32_t ackFlag = (inReq.flags & PHX_HDMI_REQ_F_ACK_FAIL) != 0u ? PHX_HDMI_REQ_F_ACK_FAIL : PHX_HDMI_REQ_F_ACK_OK;
    bool needReset = false;
    bzero(outReq, sizeof(*outReq));
    IOLockLock(hdmiLock);
    if (inReq.req_seq == 0u || inReq.req_seq == hdmiReqSeq) {
        needReset = true;
    } else {
        outReq->version = PHX_HDMI_REQ_VER;
        outReq->op = PHX_HDMI_REQ_OP_ACK;
        outReq->req_seq = hdmiReqSeq;
        outReq->ack_seq = hdmiAckSeq;
        outReq->width = hdmiReqW;
        outReq->height = hdmiReqH;
        outReq->refresh_mhz = hdmiReqHzMilli;
        outReq->flags = hdmiReqFlags;
        if (__atomic_load_n(&pipe1Switching, __ATOMIC_ACQUIRE) != 0u)
            outReq->flags |= PHX_HDMI_REQ_F_SWITCHING;
        else
            outReq->flags &= ~PHX_HDMI_REQ_F_SWITCHING;
    }
    IOLockUnlock(hdmiLock);
    if (!needReset)
        return kIOReturnSuccess;
    scanoutResetPipe(1u);
    bool clearedSwitching = false;
    IOLockLock(hdmiLock);
    if (inReq.req_seq == 0u || inReq.req_seq == hdmiReqSeq) {
        hdmiAckSeq = hdmiReqSeq;
        hdmiReqFlags = ackFlag;
        __atomic_store_n(&pipe1Switching, 0u, __ATOMIC_RELEASE);
        __atomic_store_n(&gHdmiSwitching, 0u, __ATOMIC_RELEASE);
        clearedSwitching = true;
    }
    outReq->version = PHX_HDMI_REQ_VER;
    outReq->op = PHX_HDMI_REQ_OP_ACK;
    outReq->req_seq = hdmiReqSeq;
    outReq->ack_seq = hdmiAckSeq;
    outReq->width = hdmiReqW;
    outReq->height = hdmiReqH;
    outReq->refresh_mhz = hdmiReqHzMilli;
    outReq->flags = hdmiReqFlags;
    if (__atomic_load_n(&pipe1Switching, __ATOMIC_ACQUIRE) != 0u)
        outReq->flags |= PHX_HDMI_REQ_F_SWITCHING;
    else
        outReq->flags &= ~PHX_HDMI_REQ_F_SWITCHING;
    IOLockUnlock(hdmiLock);
    if (clearedSwitching)
        setProperty("phx-hdmi-switching", false);
    return kIOReturnSuccess;
}

int PhxBringup::scanoutSelftest() {
    static constexpr uint64_t kBytes = 1u << 20;
    if (!rdna3_is_gc115(chip) || !gpuReady() || !sdmaLock)
        return 4;
    if (__atomic_load_n(&sdmaBroken, __ATOMIC_ACQUIRE) != nullptr)
        return 3;
    IOBufferMemoryDescriptor *sb = IOBufferMemoryDescriptor::inTaskWithOptions(kernel_task, kIODirectionInOut, kBytes, PAGE_SIZE);
    if (!sb)
        return 4;
    uint32_t *sp = static_cast<uint32_t *>(sb->getBytesNoCopy());
    for (uint32_t i = 0; i < kBytes / 4; i++)
        sp[i] = 0x9E3779B1u * (i + 1);
    int res = 4;
    IOLockLock(sdmaLock);
    if (blitSetup(0u) && vmMap(blitCtx, kSdVaTestSrc, sb, 0, kBytes) == kIOReturnSuccess) {
        for (uint64_t o = 0; o < kBytes; o += 4)
            vram32(kSdTestOff + o) = 0xDEADBEEFu;
        const uint32_t ib[8] = {1u, static_cast<uint32_t>(kBytes - 1), 0, static_cast<uint32_t>(kSdVaTestSrc),
                                static_cast<uint32_t>(kSdVaTestSrc >> 32), static_cast<uint32_t>(kSdVaTest),
                                static_cast<uint32_t>(kSdVaTest >> 32), 0};
        for (uint32_t i = 0; i < 8; i++)
            vram32(kSdIbOff + i * 4) = ib[i];
        const uint64_t t0 = mach_absolute_time();
        const IOReturn sdRet = sdRun(8, 250, kBytes);
        uint64_t ns = 0;
        absolutetime_to_nanoseconds(mach_absolute_time() - t0, &ns);
        if (sdRet == kIOReturnTimeout) {
            res = 3;
            sdmaFailLocked("the self-test copy timed out", sdRet);
        } else if (sdRet == kIOReturnSuccess) {
            uint32_t bad = 0;
            for (uint32_t i = 0; i < kBytes / 4; i += 7)
                bad += vram32(kSdTestOff + i * 4) != 0x9E3779B1u * (i + 1);
            bad += vram32(kSdTestOff + kBytes - 4) != 0x9E3779B1u * static_cast<uint32_t>(kBytes / 4);
            res = bad ? 2 : 1;
            IOLog("PhxBringup: SDMA self-test: 1 MiB system RAM -> carve-out in %llu us, %u samples wrong\n", ns / 1000, bad);
        }
        vmUnmap(blitCtx, kSdVaTestSrc, kBytes);
    }
    IOLockUnlock(sdmaLock);
    sb->release();   // the copy finished or the engine was reset: nothing reads the pages any more
    return res;
}

static int phxgpu_capture_sysctl SYSCTL_HANDLER_ARGS {
    int value = (int)__atomic_load_n(&gIbState, __ATOMIC_ACQUIRE);
    int err = sysctl_handle_int(oidp, &value, 0, req);
    if (err || !req->newptr) return err;
    if (value < 0) return EINVAL;
    UInt32 old = __atomic_load_n(&gIbState, __ATOMIC_ACQUIRE);
    if ((old != 0 && old != 1 && old != 3) || !OSCompareAndSwap(old, 5, &gIbState)) return EBUSY;
    bzero(&gIbCapture, sizeof(gIbCapture));
    gIbPid = value;
    gIbArmedDw = gIbFilterDw;
    __atomic_store_n(&gIbState, value ? 1u : 0u, __ATOMIC_RELEASE);
    return 0;
}

static int phxgpu_ib_sysctl SYSCTL_HANDLER_ARGS {
    if (!req->oldptr) return SYSCTL_OUT(req, nullptr, sizeof(gIbCapture));
    if (!OSCompareAndSwap(3, 4, &gIbState)) return EBUSY;
    const int err = SYSCTL_OUT(req, &gIbCapture, sizeof(gIbCapture));
    __atomic_store_n(&gIbState, 3u, __ATOMIC_RELEASE);
    return err;
}

static int phxdmcub_sysctl SYSCTL_HANDLER_ARGS {
    return gBringup ? gBringup->dmcubDump(req) : ENODEV;
}

static void afFail(int why, uint64_t size, uint64_t used, uint64_t cap, int err) {
    OSAddAtomic64(1, &gAfCnt[why]);
    clock_sec_t s; clock_usec_t us; clock_get_calendar_microtime(&s, &us);
    snprintf(gAfLast, sizeof(gAfLast), "t=%lu %s pid %d size %llu KiB used %llu/%llu MiB err 0x%x",
             (unsigned long)s, kAfName[why], proc_selfpid(), size >> 10, used >> 20, cap >> 20, (unsigned)err);
    static volatile SInt32 logged;
    if (OSIncrementAtomic(&logged) < 40)
        IOLog("PhxBringup: refused %s\n", gAfLast);
}

static int phxalloc_sysctl SYSCTL_HANDLER_ARGS {
    char b[900];
    int n = snprintf(b, sizeof(b), "refused:");
    for (int i = 0; i < kAfN; i++)
        n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), " %s=%lld", kAfName[i], (long long)gAfCnt[i]);
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), "\nlast: %s\npeak:", gAfLast);
    for (int i = 0; i < 7; i++)
        n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), i < 4 ? " %s=%lldMiB" : " %s=%lld", kAfPeakName[i],
                      (long long)(i < 4 ? gAfPeak[i] >> 20 : gAfPeak[i]));
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), "\n");
    return SYSCTL_OUT(req, b, (size_t)n + 1);
}

static int phxgpu_prof_sysctl SYSCTL_HANDLER_ARGS {
    return gBringup ? gBringup->profDump(req) : ENODEV;
}

// Layout (all little-endian): header {u32 'GPRF', u32 version 1, u32 queues 3, u32 entries 64, u64 now (mach abs),
// u32 timebase numer, u32 denom}, then per queue {u64 fence, u32 head, u32 tail, u32 ready, u32 kind (0 compute,
// 1 gfx, 2 vcn), u64 pad, 64 x {u64 seq, u64 submit abs, i32 pid, u32 IB dwords}}. Read without the GPU lock: an
// entry is written before tail moves past it, and a torn read only mis-times one sample.
int PhxBringup::profDump(struct sysctl_req *req) {
    struct Ent { uint64_t seq, sub; int32_t pid; uint32_t dw; };
    struct Q { uint64_t fence; uint32_t head, tail, ready, kind; uint64_t pad; Ent e[64]; };
    struct Snap { uint32_t magic, version, nq, ne; uint64_t now; uint32_t numer, denom; Q q[3]; };
    if (!req->oldptr)
        return SYSCTL_OUT(req, nullptr, sizeof(Snap));
    Snap *s = static_cast<Snap *>(IOMalloc(sizeof(Snap)));
    if (!s)
        return ENOMEM;
    bzero(s, sizeof(*s));
    s->magic = 0x46525047;   // 'GPRF'
    s->version = 1;
    s->nq = 3;
    s->ne = 64;
    mach_timebase_info_data_t tb;
    clock_timebase_info(&tb);
    s->numer = tb.numer;
    s->denom = tb.denom;
    for (int i = 0; i < 3; i++) {
        const GpuQueue &q = gq[i];
        Q &o = s->q[i];
        o.kind = q.vcn ? 2 : (q.gfx ? 1 : 0);
        o.ready = q.ready && fbAper;
        if (!o.ready)
            continue;
        o.head = __atomic_load_n(&q.head, __ATOMIC_ACQUIRE);
        o.tail = __atomic_load_n(&q.tail, __ATOMIC_ACQUIRE);
        o.fence = queueFence(q);
        o.pad = q.wedged ? 1 : 0;   // build 67: 1 = the queue is wedged (VCN declared hung)
        for (uint32_t k = 0; k < 64; k++) {
            o.e[k].seq = q.fseq[k];
            o.e[k].sub = q.fsub[k];
            o.e[k].pid = q.fpid[k];
            o.e[k].dw = q.fdw[k];
        }
    }
    s->now = mach_absolute_time();
    const int err = SYSCTL_OUT(req, s, sizeof(Snap));
    IOFree(s, sizeof(Snap));
    return err;
}

int PhxBringup::dmcubDump(struct sysctl_req *req) {
    static constexpr uint32_t kReg0 = 0x3580, kRegs = 0x180;
    static constexpr uint64_t kWin = 1u << 20;
    const uint64_t total = 16 + kRegs * 4 + kWin;
    if (!req->oldptr)
        return SYSCTL_OUT(req, nullptr, total);   // size query
    if (!mmio || !rdna3_is_gc115(chip) || !fbMcBase || !fbPhys)
        return ENODEV;
    uint8_t *buf = static_cast<uint8_t *>(IOMalloc(total));
    if (!buf)
        return ENOMEM;
    bzero(buf, total);
    uint32_t *h = reinterpret_cast<uint32_t *>(buf);
    h[0] = 0x42434D44;   // 'DMCB'
    h[1] = kReg0;
    const uint32_t *regs = h + 4;
    for (uint32_t i = 0; i < kRegs; i++)
        h[4 + i] = rreg(kReg0 + i);
    // region 4 (DMCUB_REGION4_OFFSET / _HIGH at 0x3656 / 0x3657): an MC address in the carve-out
    const uint64_t r4 = (static_cast<uint64_t>(regs[0x3657 - kReg0]) << 32) | regs[0x3656 - kReg0];
    uint64_t off = r4 >= fbMcBase ? r4 - fbMcBase : ~0ull;
    if (off == ~0ull || off + kWin > fbSize)
        off = fbSize > kWin ? fbSize - kWin : 0;   // fall back to the top MiB, where the GOP put it on the 880M
    h[2] = static_cast<uint32_t>(off);
    h[3] = static_cast<uint32_t>(off >> 32);
    int err = 0;
    IOMemoryDescriptor *md = IOMemoryDescriptor::withPhysicalAddress(static_cast<IOPhysicalAddress>(fbPhys + off), kWin, kIODirectionIn);
    IOMemoryMap *map = md ? md->map(kIOMapInhibitCache | kIOMapReadOnly) : nullptr;
    if (map) {
        const volatile uint32_t *src = reinterpret_cast<const volatile uint32_t *>(map->getVirtualAddress());
        uint32_t *dst = reinterpret_cast<uint32_t *>(buf + 16 + kRegs * 4);
        for (uint64_t i = 0; i < kWin / 4; i++)
            dst[i] = src[i];
    } else {
        err = ENOMEM;
    }
    OSSafeReleaseNULL(map);
    OSSafeReleaseNULL(md);
    if (!err)
        err = SYSCTL_OUT(req, buf, total);
    IOFree(buf, total);
    return err;
}

IOReturn PhxBringup::dispatchScanoutCopy(uint32_t pipeIdx, IOMemoryDescriptor *src, uint64_t bytes, uint64_t staticOff,
                                         void *argsPtr) {
    uint64_t elapsedUs = 0;
    const uint32_t magic = argsPtr ? *static_cast<uint32_t *>(argsPtr) : 0u;
    const bool isV3 = (magic == 0x33415350u);
    ScanArgs *scanArgs = (magic == 0x32415350u || isV3) ? static_cast<ScanArgs *>(argsPtr) : nullptr;
    const ScanArgsV3 *scanArgsV3 = isV3 ? static_cast<const ScanArgsV3 *>(argsPtr) : nullptr;
    const int32_t explicitPid = (scanArgsV3 && scanArgsV3->callerPid > 0) ? scanArgsV3->callerPid : 0;
    const uint64_t explicitSeq = (scanArgsV3 && (scanArgsV3->flags & 1u) && scanArgsV3->targetSeq > 0) ? scanArgsV3->targetSeq : 0;
    const IOReturn copyRet = scanoutCopyPipe(pipeIdx, src, bytes, staticOff, scanArgs, explicitPid, explicitSeq, &elapsedUs);
    if (scanArgs)
        scanArgs->us = elapsedUs;
    else if (magic == 0x31415350u)
        static_cast<ScanArgs *>(argsPtr)->us = elapsedUs;
    else if (argsPtr)
        *static_cast<uint64_t *>(argsPtr) = elapsedUs;
    return copyRet;
}

IOReturn PhxBringup::callPlatformFunction(const OSSymbol *functionName, bool waitForFunction, void *param1, void *param2,
                                          void *param3, void *param4) {
    if (functionName && functionName->isEqualTo("phxGpuSeq")) {
        if (!param1)
            return kIOReturnBadArgument;
        *static_cast<uint64_t *>(param1) = __atomic_load_n(&gSeq, __ATOMIC_ACQUIRE);
        return kIOReturnSuccess;
    }
    if (functionName && functionName->isEqualTo("phxScanoutCopy")) {
        return dispatchScanoutCopy(0u, static_cast<IOMemoryDescriptor *>(param1),
                                   static_cast<uint64_t>(reinterpret_cast<uintptr_t>(param2)),
                                   static_cast<uint64_t>(reinterpret_cast<uintptr_t>(param3)), param4);
    }
    if (functionName && functionName->isEqualTo("phxScanoutCopyPipe")) {
        if (!param3)
            return kIOReturnBadArgument;
        const PhxScanPipeCall *pipeCall = static_cast<const PhxScanPipeCall *>(param3);
        if (pipeCall->pipeIdx >= kScanPipeCount)
            return kIOReturnBadArgument;
        if (pipeCall->pipeIdx == 1 && hdmiExtDisabled)
            return kIOReturnUnsupported;
        return dispatchScanoutCopy(pipeCall->pipeIdx, static_cast<IOMemoryDescriptor *>(param1),
                                   static_cast<uint64_t>(reinterpret_cast<uintptr_t>(param2)), pipeCall->staticOff, param4);
    }
    if (functionName && functionName->isEqualTo("phxScanoutRelease")) {
        scanoutRelease();
        return kIOReturnSuccess;
    }
    if (functionName && functionName->isEqualTo("phxScanoutReleasePipe")) {
        const uintptr_t rawPipe = reinterpret_cast<uintptr_t>(param1);
        if (rawPipe >= kScanPipeCount)
            return kIOReturnBadArgument;
        const uint32_t pipeIdx = static_cast<uint32_t>(rawPipe);
        if (pipeIdx == 1 && hdmiExtDisabled)
            return kIOReturnUnsupported;
        scanoutReleasePipe(pipeIdx);
        return kIOReturnSuccess;
    }
    if (functionName && functionName->isEqualTo("phxScanoutResetPipe")) {
        const uintptr_t rawPipe = reinterpret_cast<uintptr_t>(param1);
        if (rawPipe >= kScanPipeCount)
            return kIOReturnBadArgument;
        const uint32_t pipeIdx = static_cast<uint32_t>(rawPipe);
        if (pipeIdx == 1 && hdmiExtDisabled)
            return kIOReturnUnsupported;
        scanoutResetPipe(pipeIdx);
        return kIOReturnSuccess;
    }
    if (functionName && functionName->isEqualTo("phxHdmiGetState")) {
        return getHdmiStateV1(static_cast<phx_hdmi_state_v1 *>(param1));
    }
    if (functionName && functionName->isEqualTo("phxHdmiGetStateV2")) {
        return getHdmiState(static_cast<phx_hdmi_state *>(param1));
    }
    if (functionName && functionName->isEqualTo("phxHdmiRequestMode")) {
        return requestHdmiMode(static_cast<const phx_hdmi_mode_req *>(param1),
                               static_cast<uint32_t *>(param2));
    }
    if (functionName && functionName->isEqualTo("phxHdmiGetModeReq")) {
        return queryHdmiModeReq(static_cast<phx_hdmi_mode_req *>(param1));
    }
    return IOService::callPlatformFunction(functionName, waitForFunction, param1, param2, param3, param4);
}

IOReturn PhxBringup::doorbellWrite(uint64_t byteOff, uint64_t value) {
    if (!doorbellMap)
        return kIOReturnNotReady;
    if ((byteOff & 7) || byteOff + 8 > doorbellMap->getLength())
        return kIOReturnBadArgument;
    *reinterpret_cast<volatile uint64_t *>(doorbellMap->getVirtualAddress() + byteOff) = value;
    return kIOReturnSuccess;
}

IOReturn PhxBringup::vramWrite(uint32_t byteOff, uint32_t value) {
    if (!fbAper)
        return kIOReturnNotReady;
    if (byteOff & 3)
        return kIOReturnBadArgument;
    if (static_cast<uint64_t>(byteOff) + 4 > fbAperLen) {   // past the BAR (build 41)
        if (!carveLock)
            return kIOReturnNotReady;
        IOLockLock(carveLock);
        volatile uint32_t *p = carvePtr(byteOff);
        if (p) {
            *p = value;
            __asm__ __volatile__("mfence" ::: "memory");
        }
        IOLockUnlock(carveLock);
        return p ? kIOReturnSuccess : kIOReturnBadArgument;
    }
    *reinterpret_cast<volatile uint32_t *>(fbAper->getVirtualAddress() + byteOff) = value;
    __asm__ __volatile__("sfence" ::: "memory");
    return kIOReturnSuccess;
}

// psp_wait_for(C2PMSG_64, MBOX_TOS_RESP_FLAG, MBOX_TOS_RESP_MASK): response flag set and status 0.
bool PhxBringup::pspWaitTos(uint32_t timeoutMs) const {
    for (uint32_t i = 0; i < timeoutMs * 10; i++) {
        if ((rreg(PHX_PSP_C2PMSG_64) & PHX_MBOX_TOS_MASK) == PHX_MBOX_TOS_READY)
            return true;
        IODelay(100);
    }
    return false;
}

// Debug selector 101: create / destroy the PSP 13.0.4 KM ring the way Linux psp_v13_0_ring_create / _stop and
// Cobalt64 psp_v14_0.cpp do. The ring lives in VRAM at carveOffset; the CPU writes it through the BAR0
// framebuffer aperture, which is MMIO above system RAM — so the PSP sees the bytes and the macOS heap is never
// touched. The MC address handed to the PSP is fbMcBase + carveOffset.
IOReturn PhxBringup::pspRing(uint32_t op, uint64_t carveOffset, uint64_t out[4]) {
    if (!mmio || !fbAper || !fbMcBase)
        return kIOReturnNotReady;
    IOReturn r = kIOReturnSuccess;
    // Phoenix's TMR sits at 20 MiB; Strix's is 512 MiB below the top of VRAM, so there the ring may go anywhere below
    // fw_buf: bringup5.sh puts it at 48 MiB, out of a 3072x1920 firmware frame at offset 0 (build 37)
    const uint64_t ringLimit = rdna3_is_gc115(chip) ? PHX_VRAM_FWBUF_OFF : PHX_VRAM_TMR_OFF;
    IOLockLock(smuLock);
    if (op == 1) {
        if (ringMc) {
            r = kIOReturnExclusiveAccess;   // a ring is already live; destroy it first
        } else if ((carveOffset & 0xFFF) || carveOffset + PHX_PSP_FENCE_REL + 0x1000 > ringLimit ||
                   PHX_VRAM_FWBUF_OFF + PHX_VRAM_FWBUF_SIZE > fbAperLen) {
            r = kIOReturnBadArgument;        // ring+cmd+fence must sit below the TMR (fw_buf on Strix); fw_buf must fit the BAR
        } else {
            volatile uint32_t *ring = reinterpret_cast<volatile uint32_t *>(fbAper->getVirtualAddress() + carveOffset);
            uint32_t nonzero = 0;
            for (uint32_t i = 0; i < PHX_PSP_RING_BUF_SIZE / 4; i++)
                nonzero |= ring[i];
            out[2] = nonzero == 0;           // report whether the VRAM region was already clear (informational)
            for (uint32_t i = 0; i < PHX_PSP_RING_BUF_SIZE / 4; i++)
                ring[i] = 0;                 // zero the ring buffer (Linux memsets ring_mem; safe via BAR0)
            if (!pspWaitTos(2000)) {
                r = kIOReturnNotReady;       // SOS not ready to accept the ring
            } else {
                ringMc = fbMcBase + carveOffset;
                wreg(PHX_PSP_C2PMSG_69, static_cast<uint32_t>(ringMc));
                wreg(PHX_PSP_C2PMSG_70, static_cast<uint32_t>(ringMc >> 32));
                wreg(PHX_PSP_C2PMSG_71, PHX_PSP_RING_SIZE);
                wreg(PHX_PSP_C2PMSG_64, PHX_PSP_RING_TYPE_KM << 16);
                IOSleep(20);
                if (!pspWaitTos(2000)) {
                    r = kIOReturnTimeout;    // raw C2PMSG_64 (with PSP status in bits 15:0) returned in out[0]
                    ringMc = 0;              // not established: allow destroy + retry
                } else {
                    // Ring is live. Lay the GPCOM command + fence buffers just above it and zero them,
                    // then reset the doorbell so wptr agrees with our slot 0 (Linux psp_v13_0_ring_create).
                    ringOff = carveOffset;
                    cmdOff = carveOffset + PHX_PSP_CMD_REL;
                    fenceOff = carveOffset + PHX_PSP_FENCE_REL;
                    cmdMc = fbMcBase + cmdOff;
                    fenceMc = fbMcBase + fenceOff;
                    fenceCounter = 0;
                    tmrOff = PHX_VRAM_TMR_OFF;
                    tmrMc = fbMcBase + tmrOff;
                    tmrSize = 0;
                    tmrSetUp = false;
                    fwBufOff = PHX_VRAM_FWBUF_OFF;
                    fwBufMc = fbMcBase + fwBufOff;
                    fwBufSize = PHX_VRAM_FWBUF_SIZE;
                    volatile uint32_t *cmd = reinterpret_cast<volatile uint32_t *>(fbAper->getVirtualAddress() + cmdOff);
                    volatile uint32_t *fen = reinterpret_cast<volatile uint32_t *>(fbAper->getVirtualAddress() + fenceOff);
                    for (uint32_t i = 0; i < 0x1000 / 4; i++) {
                        cmd[i] = 0;
                        fen[i] = 0;
                    }
                    wreg(PHX_PSP_C2PMSG_67, 0);
                }
            }
        }
    } else if (op == 2) {
        wreg(PHX_PSP_C2PMSG_64, PHX_GFX_CTRL_CMD_ID_DESTROY_RINGS);
        IOSleep(20);
        if (!pspWaitTos(2000))
            r = kIOReturnTimeout;
        clearRing();
    } else if (op != 3) {
        r = kIOReturnBadArgument;
    }
    out[0] = rreg(PHX_PSP_C2PMSG_64);
    out[1] = ringMc;
    out[3] = rreg(PHX_PSP_C2PMSG_67);
    IOLockUnlock(smuLock);
    return r;
}

// Core GPCOM submit (caller holds smuLock and a ring exists): write a prepared command — cmd_id plus up to
// nWords union dwords at +28 — into the VRAM command buffer, ring the doorbell, wait for the PSP's fence and
// read the response. Ports Linux psp_cmd_submit_buf / Cobalt64 psp_ring_cmd_submit.
IOReturn PhxBringup::pspRunCmd(uint32_t cmdId, const uint32_t *unionWords, uint32_t nWords, uint64_t out[4]) {
    volatile uint8_t *base = reinterpret_cast<volatile uint8_t *>(fbAper->getVirtualAddress());
    volatile uint32_t *cmd = reinterpret_cast<volatile uint32_t *>(base + cmdOff);
    volatile uint32_t *fen = reinterpret_cast<volatile uint32_t *>(base + fenceOff);

    // Command buffer: zero it, set cmd_id (buf_size/buf_version stay 0, as upstream does), then the union.
    for (uint32_t i = 0; i < PHX_PSP_CMD_BUF_SIZE / 4; i++)
        cmd[i] = 0;
    cmd[PHX_PSP_CMD_HDR_CMD_ID_OFFSET / 4] = cmdId;
    for (uint32_t i = 0; i < nWords && i < 14; i++)
        cmd[PHX_PSP_GFX_CMD_UNION_OFFSET / 4 + i] = unionWords[i];

    uint32_t fence = ++fenceCounter;
    fen[0] = 0;

    // Ring frame at the slot the current wptr points to.
    uint32_t wptr = rreg(PHX_PSP_C2PMSG_67);
    const uint32_t ringSizeDw = PHX_PSP_RING_SIZE / 4;         // 1024
    const uint32_t frameSizeDw = PHX_PSP_GFX_FRAME_SIZE / 4;   // 16
    uint32_t slot = (wptr % ringSizeDw == 0) ? 0 : wptr / frameSizeDw;
    if (slot >= PHX_PSP_RING_SIZE / PHX_PSP_GFX_FRAME_SIZE)
        return kIOReturnInternalError;
    PhxGfxRbFrame frame;
    bzero(&frame, sizeof(frame));
    frame.cmd_buf_addr_lo = static_cast<uint32_t>(cmdMc);
    frame.cmd_buf_addr_hi = static_cast<uint32_t>(cmdMc >> 32);
    frame.fence_addr_lo = static_cast<uint32_t>(fenceMc);
    frame.fence_addr_hi = static_cast<uint32_t>(fenceMc >> 32);
    frame.fence_value = fence;
    volatile uint32_t *slotp =
        reinterpret_cast<volatile uint32_t *>(base + ringOff + static_cast<uint64_t>(slot) * PHX_PSP_GFX_FRAME_SIZE);
    const uint32_t *src = reinterpret_cast<const uint32_t *>(&frame);
    for (uint32_t i = 0; i < PHX_PSP_GFX_FRAME_SIZE / 4; i++)
        slotp[i] = src[i];

    // Drain CPU write buffers, flush the host data path, then ring the doorbell.
    __asm__ __volatile__("sfence" ::: "memory");
    hdpFlush();
    wptr = (wptr + frameSizeDw) % ringSizeDw;
    wreg(PHX_PSP_C2PMSG_67, wptr);

    // Wait for the PSP to write the fence value into VRAM (BAR0 read bypasses the CPU cache).
    uint32_t observed = 0, us = 0;
    const uint32_t budgetUs = 5000000;
    while (us < budgetUs) {
        observed = fen[0];
        if (observed == fence)
            break;
        IOSleep(1);
        us += 1000;
    }
    uint32_t status = cmd[PHX_PSP_GFX_RESP_OFFSET / 4];
    // Always succeed at the transport level so IOKit delivers the outputs; the PSP result is in out[].
    // out[1] = elapsed us (≈budget on a fence timeout), so userspace distinguishes timeout from a status code.
    out[0] = (observed == fence) ? status : 0xFFFFFFFFu;  // 0xFFFFFFFF = fence never arrived
    out[1] = us;
    out[2] = cmd[(PHX_PSP_GFX_RESP_OFFSET + 8) / 4];   // resp.fw_addr_lo / session_id
    out[3] = cmd[(PHX_PSP_GFX_RESP_OFFSET + 12) / 4];  // resp.fw_addr_hi
    return kIOReturnSuccess;
}

// Selector 103: no-payload query command (FB_FW_RESERV_ADDR/EXT only) — validates the ring without touching GPU power.
IOReturn PhxBringup::pspSubmit(uint32_t cmdId, uint64_t out[4]) {
    if (!mmio || !fbAper)
        return kIOReturnNotReady;
    if (cmdId != PHX_PSP_GFX_CMD_FB_FW_RESERV_ADDR && cmdId != PHX_PSP_GFX_CMD_FB_FW_RESERV_EXT_ADDR)
        return kIOReturnNotPermitted;
    IOLockLock(smuLock);
    IOReturn r = ringMc ? pspRunCmd(cmdId, nullptr, 0, out) : kIOReturnNotReady;
    IOLockUnlock(smuLock);
    return r;
}

// Selector 104: stage a chunk of firmware bytes into the VRAM fw_buf through BAR0 (no submit).
IOReturn PhxBringup::fwStage(uint32_t dstOffset, const void *bytes, uint32_t len) {
    if (!fbAper || !fwBufSize)
        return kIOReturnNotReady;
    if ((dstOffset & 3) || static_cast<uint64_t>(dstOffset) + len > fwBufSize)
        return kIOReturnBadArgument;
    IOLockLock(smuLock);
    volatile uint8_t *dst = reinterpret_cast<volatile uint8_t *>(fbAper->getVirtualAddress() + fwBufOff + dstOffset);
    const uint8_t *s = static_cast<const uint8_t *>(bytes);
    uint32_t i = 0;
    for (; i + 4 <= len; i += 4) {
        uint32_t v;
        memcpy(&v, s + i, 4);
        *reinterpret_cast<volatile uint32_t *>(dst + i) = v;
    }
    if (i < len) {
        uint32_t v = 0;
        memcpy(&v, s + i, len - i);
        *reinterpret_cast<volatile uint32_t *>(dst + i) = v;
    }
    __asm__ __volatile__("sfence" ::: "memory");
    IOLockUnlock(smuLock);
    return kIOReturnSuccess;
}

// Selector 105: submit GFX_CMD_ID_LOAD_IP_FW for the firmware already staged in fw_buf at fwBufOffset.
IOReturn PhxBringup::loadIpFw(uint32_t fwType, uint32_t fwBufOffset, uint32_t size, uint64_t out[4]) {
    if (!mmio || !fbAper)
        return kIOReturnNotReady;
    if ((fwBufOffset & 3) || size == 0 || static_cast<uint64_t>(fwBufOffset) + size > fwBufSize)
        return kIOReturnBadArgument;
    IOLockLock(smuLock);
    IOReturn r;
    if (!ringMc) {
        r = kIOReturnNotReady;
    } else {
        uint64_t mc = fwBufMc + fwBufOffset;
        uint32_t u[4] = {static_cast<uint32_t>(mc), static_cast<uint32_t>(mc >> 32), size, fwType};
        r = pspRunCmd(PHX_PSP_GFX_CMD_LOAD_IP_FW, u, 4, out);
    }
    IOLockUnlock(smuLock);
    return r;
}

// Selector 106: op 1 = SETUP_TMR (driver-managed TMR, Phoenix psp_13_0_4 is not in psp_skip_tmr), op 2 = AUTOLOAD_RLC.
IOReturn PhxBringup::pspCtl(uint32_t op, uint32_t arg, uint64_t out[4]) {
    if (!mmio || !fbAper)
        return kIOReturnNotReady;
    IOLockLock(smuLock);
    IOReturn r;
    if (!ringMc) {
        r = kIOReturnNotReady;
    } else if (op == 1 && rdna3_is_gc115(chip) &&
               (!arg || arg > 0x10000000u || fbSize < 0x20000000ull)) {
        r = kIOReturnBadArgument;    // Strix: pass the LOAD_TOC response's tmr_size (0x8900000 on the 880M)
    } else if (op == 1) {
        uint32_t size = arg ? arg : 0x400000u;
        bool tmrLayoutOk = true;
        if (rdna3_is_gc115(chip)) {
            if (fbSize >= 0x40000000ull) {
                size = (size + 0xFFFFFu) & ~0xFFFFFu;
                tmrOff = fbSize - 0x20000000ull;
            } else {
                const uint64_t topReserve = 0x200000ull;
                const uint64_t alignedSize = (static_cast<uint64_t>(size) + 0x1FFFFFull) & ~0x1FFFFFull;
                if (alignedSize > 0x10000000ull || fbSize <= topReserve + alignedSize) {
                    tmrLayoutOk = false;
                } else {
                    const uint64_t candidateOff = (fbSize - topReserve - alignedSize) & ~0x1FFFFFull;
                    if (candidateOff < 0x0E000000ull) {
                        tmrLayoutOk = false;
                    } else {
                        size = static_cast<uint32_t>(alignedSize);
                        tmrOff = candidateOff;
                    }
                }
            }
            tmrMc = fbMcBase + tmrOff;
        } else if (size > PHX_VRAM_TMR_CAP) {
            size = PHX_VRAM_TMR_CAP;
        }
        if (!tmrLayoutOk) {
            r = kIOReturnBadArgument;
        } else {
            tmrSize = size;
            uint64_t tmrPa = fbPhys + tmrOff;
            uint32_t tmrWords[6] = {static_cast<uint32_t>(tmrMc), static_cast<uint32_t>(tmrMc >> 32), size, 0x2u,
                                    static_cast<uint32_t>(tmrPa), static_cast<uint32_t>(tmrPa >> 32)};
            r = pspRunCmd(PHX_PSP_GFX_CMD_SETUP_TMR, tmrWords, 6, out);
            if (r == kIOReturnSuccess) {
                tmrSetUp = true;
                fTmrOff = tmrOff;
                fTmrSize = tmrSize;
                setProperty("phx-vram-tmr-off", fTmrOff, 64);
                setProperty("phx-vram-tmr-size", fTmrSize, 64);
            }
        }
    } else if (op == 2) {
        r = pspRunCmd(PHX_PSP_GFX_CMD_AUTOLOAD_RLC, nullptr, 0, out);
    } else {
        r = kIOReturnBadArgument;
    }
    IOLockUnlock(smuLock);
    return r;
}

// Selector 107: submit an arbitrary GPCOM command with six caller-supplied union dwords. For bring-up
// experiments (SETUP_TMR / LOAD_TOC parameter sweeps) without rebuilding the kext.
IOReturn PhxBringup::pspRaw(uint32_t cmdId, const uint32_t words[6], uint64_t out[4]) {
    if (!mmio || !fbAper)
        return kIOReturnNotReady;
    IOLockLock(smuLock);
    IOReturn r = ringMc ? pspRunCmd(cmdId, words, 6, out) : kIOReturnNotReady;
    IOLockUnlock(smuLock);
    return r;
}

// Polls the SMU response register for up to 2 s (Linux: usec_timeout * 20); 0 means no answer.
uint32_t PhxBringup::smuPoll() const {
    for (uint32_t i = 0; i < 200000; i++) {
        uint32_t r = rreg(PHX_SMU_RESP_REG);
        if (r)
            return r;
        IODelay(10);
    }
    return 0;
}

// One SMU 13.0.4 mailbox transaction, the sequence of Linux smu_msg_v1_send_msg().
IOReturn PhxBringup::smuMessage(uint32_t msg, uint32_t arg, uint32_t *resp, uint32_t *argAfter) {
    if (!mmio || !smuLock)
        return kIOReturnNotReady;
    IOLockLock(smuLock);
    // The first message of the boot skips the pre-poll (Linux SMU_FW_INIT): nothing may have been sent yet.
    if (smuUsed && smuPoll() == 0) {
        IOLockUnlock(smuLock);
        return kIOReturnBusy;
    }
    smuUsed = true;
    wreg(PHX_SMU_RESP_REG, 0);
    wreg(PHX_SMU_ARG_REG, arg);
    wreg(PHX_SMU_MSG_REG, msg);
    uint32_t r = smuPoll();
    *resp = r;
    *argAfter = rreg(PHX_SMU_ARG_REG);
    IOLockUnlock(smuLock);
    return r ? kIOReturnSuccess : kIOReturnTimeout;
}

// build 58: the MP1 "PSMU" mailbox RyzenAdj uses for the PM table (SMN 0x3B10A20 / 0x3B10A80 / 0x3B10A88 = C2PMSG_72 / 96 / 98).
// The driver mailbox above is C2PMSG_66 / 90 / 82 at dwords 0x16282 / 0x1629A / 0x16292, so C2PMSG_n is dword 0x16240 + n.
// Nothing else on macOS talks to this mailbox (the BIOS ALIB uses C2PMSG_10 / 30 / 38). Serialised with smuLock anyway.
static constexpr uint32_t kPsmuMsg = 0x16240u + 72u, kPsmuResp = 0x16240u + 96u, kPsmuArg0 = 0x16240u + 98u;
IOReturn PhxBringup::psmuMessage(uint32_t msg, uint32_t args[6], uint32_t *resp) {
    if (!mmio || !smuLock)
        return kIOReturnNotReady;
    IOLockLock(smuLock);
    for (uint32_t i = 0; i < 100 && rreg(kPsmuResp) == 0; i++)   // a message still in flight: give it 100 ms
        IOSleep(1);
    wreg(kPsmuResp, 0);
    for (uint32_t i = 0; i < 6; i++)
        wreg(kPsmuArg0 + i, args[i]);
    wreg(kPsmuMsg, msg);
    uint32_t r = 0;
    for (uint32_t i = 0; i < 1000 && (r = rreg(kPsmuResp)) == 0; i++)
        IOSleep(1);
    for (uint32_t i = 0; i < 6; i++)
        args[i] = rreg(kPsmuArg0 + i);
    IOLockUnlock(smuLock);
    *resp = r;
    return r ? kIOReturnSuccess : kIOReturnTimeout;
}

bool PhxBringup::claimSession() { return OSCompareAndSwap(0, 1, &sessionOpen); }

void PhxBringup::releaseSession() { OSCompareAndSwap(1, 0, &sessionOpen); }

IOReturn PhxBringup::readRegs(uint32_t first, uint32_t count, uint32_t *out) {
    if (!mmio)
        return kIOReturnNotReady;
    uint64_t len = mmio->getLength();
    if ((static_cast<uint64_t>(first) + count) * 4 > len)
        return kIOReturnBadArgument;
    volatile uint32_t *r = reinterpret_cast<volatile uint32_t *>(mmio->getVirtualAddress());
    for (uint32_t i = 0; i < count; i++)
        out[i] = r[first + i];
    return kIOReturnSuccess;
}

IOReturn PhxBringup::newUserClient(task_t owningTask, void *securityID, UInt32 type, IOUserClient **handler) {
    // the sysctls go up with the first client, from user space, rather than in start(): the bootloader injects this
    // kext into the boot collection, and it starts long before the rest of BSD
    if (!gSysctlUp && OSCompareAndSwap(0, 1, &gSysctlUp)) {
        sysctl_register_oid(&sysctl__debug_phxbos_flush);
        sysctl_register_oid(&sysctl__debug_phxbos_flush_bytes);
        sysctl_register_oid(&sysctl__debug_phxhost_ro);
        sysctl_register_oid(&sysctl__debug_phxvcn_sem_miss);
        sysctl_register_oid(&sysctl__debug_phxvcn_ack_miss);
        sysctl_register_oid(&sysctl__debug_phxvcn_gvax);
        sysctl_register_oid(&sysctl__debug_phxvcn_gvax_shown);
        sysctl_register_oid(&sysctl__debug_phxvcn_gva_enc);
        sysctl_register_oid(&sysctl__debug_phxvcn_gva_enc_shown);
        sysctl_register_oid(&sysctl__debug_phxvcn_hung);
        sysctl_register_oid(&sysctl__debug_phxvcn_hung_n);
        sysctl_register_oid(&sysctl__debug_phxvmbind_waits);
        sysctl_register_oid(&sysctl__debug_phxvmbind_timeouts);
        sysctl_register_oid(&sysctl__debug_phxring_waits);
        sysctl_register_oid(&sysctl__debug_phxwait_fifo);
        sysctl_register_oid(&sysctl__debug_phxwait_fifo_vcn);
        sysctl_register_oid(&sysctl__debug_phx_sleep_count);
        sysctl_register_oid(&sysctl__debug_phx_wake_count);
        sysctl_register_oid(&sysctl__debug_phx_power_pauses);
        sysctl_register_oid(&sysctl__debug_phx_power_resumes);
        sysctl_register_oid(&sysctl__debug_phx_suspended);
        sysctl_register_oid(&sysctl__debug_phx_vcn_resume_abort);
        sysctl_register_oid(&sysctl__debug_phxclose_waits);
        sysctl_register_oid(&sysctl__debug_phxclose_timeouts);
        sysctl_register_oid(&sysctl__debug_phxbofree_stale);
        sysctl_register_oid(&sysctl__debug_phxvcn_jobs);
        sysctl_register_oid(&sysctl__debug_phxvcn_bar0_skips);
        sysctl_register_oid(&sysctl__debug_phxscanout_verify);
        sysctl_register_oid(&sysctl__debug_phxscanout_state);
        sysctl_register_oid(&sysctl__debug_phxscanout_copies);
        sysctl_register_oid(&sysctl__debug_phxscanout_us_sum);
        sysctl_register_oid(&sysctl__debug_phxscanout_busy);
        sysctl_register_oid(&sysctl__debug_phxscanout_mismatch);
        sysctl_register_oid(&sysctl__debug_phxscanout_moving);
        sysctl_register_oid(&sysctl__debug_phxscanout_gpuwait_us);
        sysctl_register_oid(&sysctl__debug_phxscanout_gpulate);
        sysctl_register_oid(&sysctl__debug_phxscanout_lastbad);
        sysctl_register_oid(&sysctl__debug_phxscanout_late_ok);
        sysctl_register_oid(&sysctl__debug_phxscanout_recoveries);
        sysctl_register_oid(&sysctl__debug_phxscanout_triple);
        sysctl_register_oid(&sysctl__debug_phxscanout_triple_hits);
        sysctl_register_oid(&sysctl__debug_phxscanout_flipwait_us);
        sysctl_register_oid(&sysctl__debug_phxscanout_pid_waits);
        sysctl_register_oid(&sysctl__debug_phxscanout_p1_copies);
        sysctl_register_oid(&sysctl__debug_phxscanout_p1_state);
        sysctl_register_oid(&sysctl__debug_phxscanout_p1_busy);
        sysctl_register_oid(&sysctl__debug_phx_hdmi_req_seq);
        sysctl_register_oid(&sysctl__debug_phx_hdmi_switching);
        sysctl_register_oid(&sysctl__debug_phxva_maps);
        sysctl_register_oid(&sysctl__debug_phxva_unmaps);
        sysctl_register_oid(&sysctl__debug_phxva_us_sum);
        sysctl_register_oid(&sysctl__debug_phxdmcub);
        sysctl_register_oid(&sysctl__debug_phxgpu_capture_dw);
        sysctl_register_oid(&sysctl__debug_phxgpu_capture);
        sysctl_register_oid(&sysctl__debug_phxgpu_ib);
        sysctl_register_oid(&sysctl__debug_phxgpu_prof);
        sysctl_register_oid(&sysctl__debug_phxalloc);
        sysctl_register_oid(&sysctl__debug_phxscanout_selftest);
        sysctl_register_oid(&sysctl__debug_phxpower);
        sysctl_register_oid(&sysctl__debug_phxcppc);
        sysctl_register_oid(&sysctl__debug_phxcppc_enable);
        sysctl_register_oid(&sysctl__debug_phxcppc_mhz);
        sysctl_register_oid(&sysctl__debug_phxcppc_epp);
        sysctl_register_oid(&sysctl__debug_phxcppc_boost_epp);
        sysctl_register_oid(&sysctl__debug_phxcppc_boost_n);
        sysctl_register_oid(&sysctl__debug_phxcppc_rdv_count);
        sysctl_register_oid(&sysctl__debug_phxcpu_mode);
        sysctl_register_oid(&sysctl__debug_phxcpu_epp);
        sysctl_register_oid(&sysctl__debug_phxalib);
        sysctl_register_oid(&sysctl__debug_phxalib_status);
        sysctl_register_oid(&sysctl__debug_phxpm);
        sysctl_register_oid(&sysctl__debug_phxpm_table);
        sysctl_register_oid(&sysctl__debug_phxpm_status);
        sysctl_register_oid(&sysctl__debug_phxsmu_features);
        sysctl_register_oid(&sysctl__debug_phxgfx_max);
        sysctl_register_oid(&sysctl__debug_phxgfx_status);
        sysctl_register_oid(&sysctl__debug_phxgfx_gov);
        sysctl_register_oid(&sysctl__debug_phxgfx_gov_status);
        sysctl_register_oid(&sysctl__debug_phxgfx_min);
        sysctl_register_oid(&sysctl__debug_phxboost_gfx_min);
        sysctl_register_oid(&sysctl__debug_phxboost_gfx_cur);
        sysctl_register_oid(&sysctl__debug_phxboost_gfx_err);
        sysctl_register_oid(&sysctl__debug_phxboost_fast_hits);
        sysctl_register_oid(&sysctl__debug_phxboost_min_frames);
        sysctl_register_oid(&sysctl__debug_phxboost_min_wait_us);
        sysctl_register_oid(&sysctl__debug_phxboost_hold_ms);
        sysctl_register_oid(&sysctl__debug_phxboost_filter);
        sysctl_register_oid(&sysctl__debug_phx_bg_inflight_cap);
        sysctl_register_oid(&sysctl__debug_phx_bg_throttled);
        sysctl_register_oid(&sysctl__debug_phx_bg_wait_us);
        sysctl_register_oid(&sysctl__debug_phx_wait_spin_us);
        sysctl_register_oid(&sysctl__debug_phx_wait_sleep_us);
        sysctl_register_oid(&sysctl__debug_phx_wait_sleep_n);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_allocs);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_live);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_bytes);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_peak_bytes);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_uc_skip);
        sysctl_register_oid(&sysctl__debug_phx_bo_nc_wbinvd);
        sysctl_register_oid(&sysctl__debug_phx_wb_fence);
        sysctl_register_oid(&sysctl__debug_phx_wb_fence_hits);
        sysctl_register_oid(&sysctl__debug_phx_wb_fence_rebinds);
        sysctl_register_oid(&sysctl__debug_phx_wb_fence_status);
        sysctl_register_oid(&sysctl__debug_phx_vbl_gate_us);
        sysctl_register_oid(&sysctl__debug_phx_bg_hard_ms);
        sysctl_register_oid(&sysctl__debug_phx_vbl_gated_n);
        sysctl_register_oid(&sysctl__debug_phx_vbl_gated_us);
        sysctl_register_oid(&sysctl__debug_phx_vbl_ws_gated_n);
        sysctl_register_oid(&sysctl__debug_phx_vbl_period_us);
        sysctl_register_oid(&sysctl__debug_phx_dvfs_auto);
        sysctl_register_oid(&sysctl__debug_phx_dvfs_status);
        sysctl_register_oid(&sysctl__debug_phx_dvfs_t2_wait_us);
        sysctl_register_oid(&sysctl__debug_phx_dvfs_t2_dw);
        phxPowerStart();
    }
    if (type != PHXN_UC_TYPE)
        return kIOReturnBadArgument;
    IOAccelPhxNativeClient *client = OSTypeAlloc(IOAccelPhxNativeClient);
    if (!client)
        return kIOReturnNoMemory;
    if (!client->initWithTask(owningTask, securityID, type) || !client->attach(this)) {
        client->release();
        return kIOReturnNoMemory;
    }
    if (!client->start(this)) {
        client->detach(this);
        client->release();
        return kIOReturnExclusiveAccess;
    }
    *handler = client;
    return kIOReturnSuccess;
}

// ---- user client ----------------------------------------------------------------------------------------

bool IOAccelPhxNativeClient::initWithTask(task_t owningTask, void *securityID, UInt32 type) {
    if (!IOUserClient::initWithTask(owningTask, securityID, type))
        return false;
    privileged = clientHasPrivilege(owningTask, kIOClientPrivilegeAdministrator) == kIOReturnSuccess;
    task = owningTask;
    lock = IOLockAlloc();
    bos = static_cast<Bo *>(IOMallocZero(sizeof(Bo) * PHXN_MAX_BOS));
    maps = static_cast<Map *>(IOMallocZero(sizeof(Map) * kMaxMaps));
    mapHi = 0;
    invalidateIbMru();
    freeBoHint = 1;
    return lock && bos && maps;
}

bool IOAccelPhxNativeClient::start(IOService *provider) {
    owner = OSDynamicCast(PhxBringup, provider);
    if (!owner)
        return false;
    // E9: several processes at once, each in its own GPUVM context (vmidAlloc); the first one still marks the session
    if (owner->claimSession())
        sessionClaimed = true;
    return IOUserClient::start(provider);
}

void IOAccelPhxNativeClient::freeAll() {
    invalidateIbMru();
    freeBoHint = 1;
    if (!bos)
        return;
    for (uint32_t h = 1; h < PHXN_MAX_BOS; h++)
        if (bos[h].md)
            boRelease(bos[h]);
}

IOReturn IOAccelPhxNativeClient::clientClose() {
    // build 55: the GPU first (wait past lastSeq, clear the tables, flush), the memory after; free() already did it this way
    // Under `lock` (order lock -> gpuLock, as in GemVa/Submit), so no other thread of the client submits in between.
    if (lock)
        IOLockLock(lock);
    closing = true;
    while (lock && gemVaActive > 0)
        IOLockSleep(lock, &vaDoneEvent, THREAD_UNINT);
    if (vmid && owner) {
        owner->vmidFree(vmid, lastSeq);
        vmid = 0;
    }
    freeAll();
    if (lock)
        IOLockUnlock(lock);
    if (sessionClaimed && owner) {
        owner->releaseSession();
        sessionClaimed = false;
    }
    terminate();
    return kIOReturnSuccess;
}

void IOAccelPhxNativeClient::free() {
    if (vmid && owner) {
        owner->vmidFree(vmid, lastSeq);
        vmid = 0;
    }
    freeAll();
    if (sessionClaimed && owner)
        owner->releaseSession();
    if (bos)
        IOFree(bos, sizeof(Bo) * PHXN_MAX_BOS);
    if (maps)
        IOFree(maps, sizeof(Map) * kMaxMaps);
    if (lock)
        IOLockFree(lock);
    IOUserClient::free();
}

IOAccelPhxNativeClient::Bo *IOAccelPhxNativeClient::findBo(uint32_t h) {
    if (h == 0 || h >= PHXN_MAX_BOS || !bos[h].md)
        return nullptr;
    return &bos[h];
}

IOReturn IOAccelPhxNativeClient::clientMemoryForType(UInt32 type, IOOptionBits *options, IOMemoryDescriptor **memory) {
    IOLockLock(lock);
    Bo *b = findBo(type);
    if (!b) {
        IOLockUnlock(lock);
        return kIOReturnNotFound;
    }
    if (b->noCpu) {
        IOLockUnlock(lock);
        return kIOReturnNotPermitted;
    }
    b->md->retain();
    *memory = b->md;
    *options = 0;
    IOLockUnlock(lock);
    return kIOReturnSuccess;
}

// Exact shape check, as in the contract: scalar counts and struct sizes must match.
static bool shape(const IOExternalMethodArguments *a, uint32_t sin, uint32_t sout, uint32_t stin, uint32_t stout) {
    return a->scalarInputCount == sin && a->scalarOutputCount == sout && a->structureInputSize == stin &&
           a->structureOutputSize == stout && !a->structureInputDescriptor && !a->structureOutputDescriptor;
}

IOReturn IOAccelPhxNativeClient::externalMethod(uint32_t selector, IOExternalMethodArguments *a,
                                                IOExternalMethodDispatch *, OSObject *, void *) {
    if (selector == PHXN_SEL_WAITSEQ)
        return doWaitSeq(a);
    // Build 49: BO create/free/import take `lock` only around the BO table. Their memory work (allocating and zeroing
    // a buffer, wiring or unwiring a client's pages, freeing a large buffer) ran under it, 1-6 ms at a time, and every
    // other call of the same process queued behind it: WindowServer's frame submit waited for another of its threads'
    // bo_free (5.3-5.9 ms) or gem_va (2.9 ms) inside the compositing step, missed the refresh, and ran at two refreshes
    // a frame for 10-13 frames (DTrace, 2026-11-09: 13 BO creates, 18 frees, 34 maps a second under a 120 Hz animation).
    if (selector == PHXN_SEL_BOCREATE || selector == PHXN_SEL_BOFREE || selector == PHXN_SEL_BOIMPORTHOST ||
        selector == PHXN_SEL_GEMVA) {
        if (!hello)
            return kIOReturnNotReady;
        if (selector == PHXN_SEL_BOCREATE) return doBoCreate(a);
        if (selector == PHXN_SEL_BOFREE) return doBoFree(a);
        if (selector == PHXN_SEL_BOIMPORTHOST) return doBoImportHost(a);
        return doGemVa(a);
    }

    IOLockLock(lock);
    IOReturn r;
    if (selector != PHXN_SEL_HELLO && !hello) {
        r = kIOReturnNotReady;
    } else {
        switch (selector) {
        case PHXN_SEL_HELLO:     r = doHello(a); break;
        case PHXN_SEL_QUERYINFO: r = doQueryInfo(a); break;
        case PHXN_SEL_READREGS:  r = doReadRegs(a); break;
        case PHXN_SEL_GEMVA:     r = doGemVa(a); break;
        case PHXN_SEL_CTX:       r = doCtx(a); break;
        case PHXN_SEL_SUBMIT:    r = doSubmit(a); break;
        case PHXN_SEL_DBG_SMU:   r = doDbgSmu(a); break;
        case PHXN_SEL_DBG_PSP_RING: r = doDbgPspRing(a); break;
        case PHXN_SEL_DBG_VRAM_READ: r = doDbgVramRead(a); break;
        case PHXN_SEL_DBG_PSP_SUBMIT: r = doDbgPspSubmit(a); break;
        case PHXN_SEL_DBG_FW_STAGE: r = doDbgFwStage(a); break;
        case PHXN_SEL_DBG_PSP_LOADIPFW: r = doDbgLoadIpFw(a); break;
        case PHXN_SEL_DBG_PSP_CTL: r = doDbgPspCtl(a); break;
        case PHXN_SEL_DBG_PSP_RAW: r = doDbgPspRaw(a); break;
        case PHXN_SEL_DBG_WRITE_REG: r = doDbgWriteReg(a); break;
        case PHXN_SEL_DBG_VRAM_WRITE: r = doDbgVramWrite(a); break;
        case PHXN_SEL_DBG_DOORBELL: r = doDbgDoorbell(a); break;
        case PHXN_SEL_DBG_SYSMEM: r = doDbgSysMem(a); break;
        case PHXN_SEL_DBG_ADOPTQ: r = doDbgAdoptQueue(a); break;
        case PHXN_SEL_DBG_CLAIM: r = doDbgClaim(a); break;
        case PHXN_SEL_DBG_ADOPTVCN: r = doDbgAdoptVcn(a); break;
        case PHXN_SEL_DBG_HDMI_STATE: r = doDbgHdmiState(a); break;
        case PHXN_SEL_DBG_HDMI_MODE_REQ: r = doDbgHdmiModeReq(a); break;
        default:                 r = kIOReturnBadArgument; break;
        }
    }
    IOLockUnlock(lock);
    return r;
}

IOReturn IOAccelPhxNativeClient::doHello(IOExternalMethodArguments *a) {
    if (!shape(a, 2, 4, 0, 0))
        return kIOReturnBadArgument;
    if (a->scalarInput[1] != 0 && a->scalarInput[1] != PHXN_HELLO_F_MINOR)
        return kIOReturnBadArgument;
    if (a->scalarInput[0] != PHXN_ABI_VERSION)
        return kIOReturnUnsupported;
    hello = true;
    a->scalarOutput[0] = PHXN_ABI_VERSION | (a->scalarInput[1] ? static_cast<uint64_t>(PHXN_ABI_MINOR) << 16 : 0);
    a->scalarOutput[1] = PHX_KEXT_BUILD;
    a->scalarOutput[2] = PHXN_MAX_IBS;
    a->scalarOutput[3] = PHXN_VMID;
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doQueryInfo(IOExternalMethodArguments *a) {
    if (!shape(a, 0, 0, 0, sizeof(phxn_info)))
        return kIOReturnBadArgument;
    phxn_info inf;
    bzero(&inf, sizeof(inf));
    inf.abi_version = PHXN_ABI_VERSION;
    inf.kext_build = PHX_KEXT_BUILD;
    inf.reserved[2] = PHXN_ABI_MINOR;
    inf.flags = PHXN_INFO_S1B_POSITIVE | PHXN_INFO_NATIVE_BOOT;
    if (owner->vcnReady()) {
        inf.flags |= PHXN_INFO_VCN;
        inf.reserved[0] = owner->vcnFirmware();
    }
    inf.vmid = PHXN_VMID;
    inf.gb_addr_config = owner->chipProfile()->gb_addr_config;
    inf.gc_version = owner->chipProfile()->gc_version;
    inf.ring_size_dw = 4096;
    inf.max_ibs = PHXN_MAX_IBS;
    inf.vram_vis_total = gVisTotal;
    inf.vram_vis_free = gVisTotal > visUsed ? gVisTotal - visUsed : 0ull;
    inf.vram_hi_total = gHiTotal;
    inf.vram_hi_free = gHiTotal > hiUsed ? gHiTotal - hiUsed : 0ull;
    inf.gtt_cap = gGttCap;
    inf.gtt_used = gttUsed;
    inf.gtt_max_bo = gGttMaxBo;
    inf.seq_emitted = emitted;
    inf.seq_retired = owner->gpuReady() ? owner->gpuRetired() : emitted;
    inf.va_low_first = 0x10000;
    inf.va_low_last = 0x7FFFFFFFFFFFull;
    inf.va_high_first = 0xFFFF800000000000ull;
    inf.va_high_last = 0xFFFFFFFFFFFFFFFFull;
    inf.max_bos = PHXN_MAX_BOS;
    inf.fence_slots = PHXN_FENCE_SLOTS;
    bcopy(&inf, a->structureOutput, sizeof(inf));
    return kIOReturnSuccess;
}

static constexpr uint64_t kGoldenTscUpper = 0x16a2d;
IOReturn IOAccelPhxNativeClient::doReadRegs(IOExternalMethodArguments *a) {
    if (a->scalarInputCount != 3 || a->scalarOutputCount != 0 || a->structureInputSize != 0)
        return kIOReturnBadArgument;
    uint64_t count = a->scalarInput[1];
    if (count < 1 || count > 16 || a->scalarInput[2] != 0xFFFFFFFFull || a->structureOutputSize != count * 4 ||
        a->scalarInput[0] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    // SMUIO's GOLDEN_TSC (upper 0x16a2d, lower 0x16a2e on Phoenix, SMUIO 13.0.7 base 0x16a00) is the 100 MHz counter the
    // CP stamps command buffers with: every client may read it (Mesa's AMDGPU_INFO_TIMESTAMP, which calibrates GPU
    // times against the host's; without it Metal's GPUStartTime/GPUEndTime were 0 in every app).
    const uint64_t first = a->scalarInput[0];
    const bool tsc = first >= kGoldenTscUpper && first + count <= kGoldenTscUpper + 2;
    if (!privileged && !tsc)
        return kIOReturnNotPrivileged;
    return owner->readRegs(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(count),
                           static_cast<uint32_t *>(a->structureOutput));
}

IOReturn IOAccelPhxNativeClient::doBoCreate(IOExternalMethodArguments *a) {
    if (!shape(a, 0, 4, sizeof(phxn_gem_create_in), 0))
        return kIOReturnBadArgument;
    const phxn_gem_create_in *in = static_cast<const phxn_gem_create_in *>(a->structureInput);
    uint64_t size = in->bo_size;
    if (size == 0 || size > UINT64_MAX - 4095ull)
        return kIOReturnBadArgument;
    size = (size + 4095ull) & ~4095ull;
    if (size == 0)
        return kIOReturnBadArgument;
    uint64_t align = in->alignment;
    if (align && ((align & (align - 1)) || align > (2ull << 20)))
        return kIOReturnBadArgument;
    if (align < 4096)
        align = 4096;
    const uint64_t d = in->domains, f = in->domain_flags;
    if (d == 0 || (d & ~static_cast<uint64_t>(PHX_AMDGPU_GEM_DOMAIN_GTT | PHX_AMDGPU_GEM_DOMAIN_VRAM)))
        return kIOReturnUnsupported;
    if (f & (PHX_AMDGPU_GEM_CREATE_ENCRYPTED | PHX_AMDGPU_GEM_CREATE_CP_MQD_GFX9 | PHX_AMDGPU_GEM_CREATE_PREEMPTIBLE))
        return kIOReturnUnsupported;

    // Build 49: called without `lock`. The pool is charged under it first (so concurrent creates cannot overcommit),
    // the buffer is allocated and zeroed outside it, and the slot is taken under it again.
    uint32_t domain, bits;
    uint64_t *pool;
    bool useNc = false;
    IOLockLock(lock);
    if (closing) {
        IOLockUnlock(lock);
        return kIOReturnNotOpen;
    }
    if (d & PHX_AMDGPU_GEM_DOMAIN_VRAM) {
        const bool cpuReq = (f & PHX_AMDGPU_GEM_CREATE_CPU_ACCESS_REQUIRED) != 0;
        const bool noCpu = (f & PHX_AMDGPU_GEM_CREATE_NO_CPU_ACCESS) != 0 && !cpuReq;
        const bool wantNc = noCpu && !cpuReq && (__atomic_load_n(&gBoNcEnable, __ATOMIC_ACQUIRE) != 0);
        if (noCpu && hiUsed <= gHiTotal && size <= gHiTotal - hiUsed) {
            domain = 4;
            bits = PHXN_PLACED_HI_POOL | PHXN_PLACED_ZEROED;
            pool = &hiUsed;
            useNc = wantNc;
        } else if (visUsed <= gVisTotal && size <= gVisTotal - visUsed) {
            domain = 4;
            useNc = wantNc;
            bits = useNc ? PHXN_PLACED_ZEROED : (PHXN_PLACED_CPU_MAPPABLE | PHXN_PLACED_ZEROED);
            pool = &visUsed;
        } else if ((d & PHX_AMDGPU_GEM_DOMAIN_GTT) && size <= gGttMaxBo && gttUsed <= gGttCap && size <= gGttCap - gttUsed) {
            domain = 2;
            bits = PHXN_PLACED_ZEROED;
            pool = &gttUsed;
        } else {
            const uint64_t used = visUsed + hiUsed;
            IOLockUnlock(lock);
            afFail(kAfVram, size, used, gVisTotal + gHiTotal, (int)f);
            return kIOReturnNoMemory;
        }
    } else {
        if (size > gGttMaxBo || gttUsed > gGttCap || size > gGttCap - gttUsed) {
            const uint64_t used = gttUsed;
            IOLockUnlock(lock);
            afFail(kAfGtt, size, used, gGttCap, 0);
            return kIOReturnNoMemory;
        }
        domain = 2;
        bits = PHXN_PLACED_ZEROED;
        pool = &gttUsed;
    }
    *pool += size;   // charged now; given back below if the buffer or a slot cannot be had
    IOLockUnlock(lock);

    // Page alignment only: the GPU maps BOs page by page, and the client picks the VA (GEMVA) with its own alignment.
    // Handed to IOBufferMemoryDescriptor, RADV's 64 KiB..2 MiB alignment made every allocation PHYSICALLY CONTIGUOUS
    // (XNU allocates an alignment above the page size with kmem_alloc_contig): once memory was fragmented, every
    // buffer of 8 MiB or more failed after a 400 ms search, and each Metal app spent ~0.8 s at launch (2026-10-21).
    (void)align;
    IOBufferMemoryDescriptor *md = IOBufferMemoryDescriptor::inTaskWithOptions(
        kernel_task, kIODirectionInOut | kIOMemoryKernelUserShared, size, PAGE_SIZE);
    uint8_t *bufPtr = nullptr;
    if (md) {
        bufPtr = static_cast<uint8_t *>(md->getBytesNoCopy());
        if (bufPtr) {
            bzero(bufPtr, size);
            if (useNc) {
                for (uint64_t flushOff = 0; flushOff < size; flushOff += 64u)
                    flushLineOpt(bufPtr + flushOff);
                __asm__ __volatile__("mfence" ::: "memory");
            }
        } else {
            useNc = false;
        }
    }

    IOLockLock(lock);
    if (closing) {
        *pool -= size;
        IOLockUnlock(lock);
        if (md)
            md->release();
        return kIOReturnNotOpen;
    }
    if (!md) {
        *pool -= size;
        const uint64_t used = *pool;
        IOLockUnlock(lock);
        afFail(kAfBoMem, size, used, 0, 0);
        return kIOReturnNoMemory;
    }
    const uint32_t boHandle = allocBoHandle();
    if (boHandle == 0) {
        *pool -= size;
        IOLockUnlock(lock);
        md->release();
        afFail(kAfBoSlots, size, 0, 0, 0);
        return kIOReturnNoResources;
    }
    afPeak(5, boHandle);
    afPeak(pool == &visUsed ? 0 : pool == &hiUsed ? 1 : 2, *pool);
    bos[boHandle] = Bo{md, size, domain, bits, useNc ? nullptr : bufPtr, false, false, useNc, 0};
    if (useNc) {
        OSAddAtomic64(1, &gBoNcAllocs);
        OSAddAtomic64(1, &gBoNcLive);
        const SInt64 addedBytes = static_cast<SInt64>(size);
        const SInt64 curNcBytes = OSAddAtomic64(addedBytes, &gBoNcBytes) + addedBytes;
        SInt64 oldPeakBytes = __atomic_load_n(&gBoNcPeakBytes, __ATOMIC_ACQUIRE);
        while (curNcBytes > oldPeakBytes &&
               !OSCompareAndSwap64(static_cast<UInt64>(oldPeakBytes),
                                   static_cast<UInt64>(curNcBytes),
                                   &gBoNcPeakBytes)) {
            oldPeakBytes = __atomic_load_n(&gBoNcPeakBytes, __ATOMIC_ACQUIRE);
        }
    }
    IOLockUnlock(lock);
    a->scalarOutput[0] = boHandle;
    a->scalarOutput[1] = size;
    a->scalarOutput[2] = domain;
    a->scalarOutput[3] = bits;
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doBoFree(IOExternalMethodArguments *a) {
    if (!shape(a, 1, 0, 0, 0))
        return kIOReturnBadArgument;
    uint32_t h = static_cast<uint32_t>(a->scalarInput[0]);
    // Build 49: called without `lock`. The BO leaves the table under it; unwiring or freeing its memory (up to 6 ms for
    // a large buffer) happens after, where no other call of this client waits for it. Nothing reaches the memory once
    // the slot is empty: every reader (flushBos, submit's IB dump, GEMVA, clientMemoryForType) looks it up under `lock`.
    IOLockLock(lock);
    Bo *b = nullptr;
    bool stale = false;
    for (;;) {
        b = findBo(h);
        if (!b) {
            IOLockUnlock(lock);
            return kIOReturnNotFound;
        }
        if (b->vaBusy > 0) {
            IOLockSleep(lock, &vaDoneEvent, THREAD_UNINT);
            continue;
        }
        struct StaleEntry { int idx; uint64_t va; uint64_t size; };
        StaleEntry batch[32];
        int nbatch = 0;
        bool clearedNoVmid = false;
        for (int mapIdx = 0; mapIdx < mapHi && nbatch < 32; mapIdx++) {
            if (maps[mapIdx].used && maps[mapIdx].handle == h) {
                if (maps[mapIdx].busy) {
                    nbatch = -1;
                    break;
                }
                if (!vmid) {
                    maps[mapIdx].used = false;
                    clearedNoVmid = true;
                    continue;
                }
                maps[mapIdx].busy = true;
                batch[nbatch++] = StaleEntry{mapIdx, maps[mapIdx].va, maps[mapIdx].size};
                stale = true;
            }
        }
        if (clearedNoVmid)
            shrinkMapHi();
        if (nbatch < 0) {
            IOLockSleep(lock, &vaDoneEvent, THREAD_UNINT);
            continue;
        }
        if (nbatch == 0)
            break;
        invalidateIbMru();
        const uint32_t curVmid = vmid;
        b->vaBusy++;
        gemVaActive++;
        IOLockUnlock(lock);
        for (int k = 0; k < nbatch; k++)
            owner->vmUnmap(curVmid, batch[k].va, batch[k].size);
        IOLockLock(lock);
        for (int k = 0; k < nbatch; k++) {
            maps[batch[k].idx].used = false;
            maps[batch[k].idx].busy = false;
        }
        shrinkMapHi();
        gemVaActive--;
        Bo *b2 = findBo(h);
        if (b2 && b2->vaBusy)
            b2->vaBusy--;
        IOLockWakeup(lock, &vaDoneEvent, false);
    }
    if (stale)
        OSIncrementAtomic(&gBoFreeStale);
    if (b->host)
        hostUsed -= b->size;
    else if (b->domain == 2)
        gttUsed -= b->size;
    else if (b->bits & PHXN_PLACED_HI_POOL)
        hiUsed -= b->size;
    else
        visUsed -= b->size;
    Bo gone = *b;
    *b = Bo{};
    if (h < freeBoHint)
        freeBoHint = h;
    IOLockUnlock(lock);
    boRelease(gone);
    return kIOReturnSuccess;
}

void IOAccelPhxNativeClient::boRelease(Bo &b) {
    if (b.noCpu) {
        OSAddAtomic64(-1, &gBoNcLive);
        OSAddAtomic64(-static_cast<SInt64>(b.size), &gBoNcBytes);
    }
    if (b.host)
        b.md->complete();
    b.md->release();
    b = Bo{};
}

// PHXN_SEL_BOIMPORTHOST (ABI 1.9, VK_EXT_external_memory_host): a BO over the caller's own pages, wired for as long as
// it lives, GPU-mapped later through GemVa like any other. The kext reported ABI 1.12 without it, so every import
// RADV made (no-copy buffers, IOSurface textures over their surfaces' pages) failed and fell back to copies
// (2026-10-20). in: [0] host VA [1] size (both page-aligned) [2] flags 0 [3] GPU VA 0; out: [0] handle [1] size
// [2] GPU VA 0 [3] placement bits.
IOReturn IOAccelPhxNativeClient::doBoImportHost(IOExternalMethodArguments *a) {
    if (!shape(a, 4, 4, 0, 0))
        return kIOReturnBadArgument;
    const uint64_t va = a->scalarInput[0], size = a->scalarInput[1];
    if (!va || !size || (va & 4095) || (size & 4095) || a->scalarInput[2] || a->scalarInput[3] || !task)
        return kIOReturnBadArgument;
    // Build 49: called without `lock`; the cap is charged under it, the pages are wired outside it (prepare() faults
    // in and wires every page of the range), and the slot is taken under it again.
    IOLockLock(lock);
    if (size > gHostMaxBo || hostUsed + size > gHostCap) {
        const uint64_t used = hostUsed;
        IOLockUnlock(lock);
        afFail(kAfHostCap, size, used, gHostCap, 0);
        return kIOReturnNoMemory;
    }
    hostUsed += size;
    IOLockUnlock(lock);
    IOMemoryDescriptor *md = IOMemoryDescriptor::withAddressRange(va, size, kIODirectionInOut, task);
    IOReturn r = md ? md->prepare() : kIOReturnNoMemory;
    if (md && r != kIOReturnSuccess) {
        md->release();
        md = nullptr;
    }
    // Build 50: another process's IOSurface (Chrome's decoded video frames) is mapped read-only into WindowServer, and
    // wiring it for writing failed with KERN_PROTECTION_FAILURE (0x2, 740 refusals in one session): every such frame
    // fell back to a private copy, 20-27 MB per 4K frame, and 4K HDR played at 16-39 fps composited. Such a range is
    // wired for device reads only, and its GPU mapping leaves out WRITE.
    bool ro = false;
    if (!md && r == 2) {
        md = IOMemoryDescriptor::withAddressRange(va, size, kIODirectionOut, task);
        r = md ? md->prepare() : kIOReturnNoMemory;
        if (md && r != kIOReturnSuccess) {
            md->release();
            md = nullptr;
        }
        ro = md != nullptr;
        if (ro)
            OSIncrementAtomic64(&gHostImportRo);
    }
    IOLockLock(lock);
    if (!md) {
        hostUsed -= size;
        const uint64_t used = hostUsed;
        IOLockUnlock(lock);
        afFail(kAfHostPrep, size, used, gHostCap, r);
        return r;
    }
    const uint32_t boHandle = allocBoHandle();
    if (boHandle == 0) {
        hostUsed -= size;
        IOLockUnlock(lock);
        md->complete();
        md->release();
        afFail(kAfBoSlots, size, 0, 0, 1);
        return kIOReturnNoResources;
    }
    afPeak(5, boHandle);
    afPeak(3, hostUsed);
    bos[boHandle] = Bo{md, size, 2, 0, nullptr, true, ro, false, 0};
    IOLockUnlock(lock);
    a->scalarOutput[0] = boHandle;
    a->scalarOutput[1] = size;
    a->scalarOutput[2] = 0;
    a->scalarOutput[3] = 0;
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doGemVa(IOExternalMethodArguments *a) {
    if (!shape(a, 0, 0, sizeof(phxn_gem_va), 0))
        return kIOReturnBadArgument;
    const phxn_gem_va *v = static_cast<const phxn_gem_va *>(a->structureInput);
    if (v->_pad || v->vm_timeline_point || v->vm_timeline_syncobj_out || v->num_syncobj_handles ||
        v->input_fence_syncobj_handles)
        return kIOReturnBadArgument;
    if (v->handle == 0 || (v->flags & PHX_AMDGPU_VM_PAGE_PRT))
        return kIOReturnUnsupported;
    if (v->operation == PHX_AMDGPU_VA_OP_CLEAR || v->operation == PHX_AMDGPU_VA_OP_REPLACE)
        return kIOReturnUnsupported;
    if (v->operation != PHX_AMDGPU_VA_OP_MAP && v->operation != PHX_AMDGPU_VA_OP_UNMAP)
        return kIOReturnBadArgument;
    if (!vaCanonical(v->va_address))
        return kIOReturnBadArgument;
    const uint64_t va = v->va_address & kVaMask;
    if (((v->va_address | v->offset_in_bo | v->map_size) & 4095) || v->map_size == 0)
        return kIOReturnBadArgument;
    if (va < 0x10000 || va + v->map_size > (1ull << 48))
        return kIOReturnBadArgument;
    const uint64_t t0 = mach_absolute_time();

    if (v->operation == PHX_AMDGPU_VA_OP_MAP) {
        int freei = -1;
        uint32_t curVmid = 0;
        IOMemoryDescriptor *md = nullptr;
        bool ro = false;
        bool mapNoCpu = false;
        IOLockLock(lock);
        for (;;) {
            if (closing) {
                IOLockUnlock(lock);
                return kIOReturnNotReady;
            }
            Bo *b = findBo(v->handle);
            if (!b) {
                IOLockUnlock(lock);
                return kIOReturnNotFound;
            }
            if (v->offset_in_bo + v->map_size > b->size) {
                IOLockUnlock(lock);
                return kIOReturnBadArgument;
            }
            freei = -1;
            int nused = 0;
            bool waitBusy = false;
            bool overlap = false;
            for (int mapIdx = 0; mapIdx < mapHi; mapIdx++) {
                if (!maps[mapIdx].used) {
                    if (freei < 0)
                        freei = mapIdx;
                    continue;
                }
                nused++;
                if (va < maps[mapIdx].va + maps[mapIdx].size && maps[mapIdx].va < va + v->map_size) {
                    if (maps[mapIdx].busy)
                        waitBusy = true;
                    else
                        overlap = true;
                    break;
                }
            }
            if (!waitBusy && !overlap && freei < 0 && mapHi < kMaxMaps)
                freei = mapHi;
            if (waitBusy) {
                IOLockSleep(lock, &vaDoneEvent, THREAD_UNINT);
                continue;
            }
            if (overlap) {
                IOLockUnlock(lock);
                return kIOReturnBadArgument;
            }
            afPeak(4, (uint64_t)nused + 1);
            if (freei < 0) {
                IOLockUnlock(lock);
                afFail(kAfMapSlots, v->map_size, (uint64_t)nused, kMaxMaps, 0);
                return kIOReturnNoMemory;
            }
            if (!owner->gpuReady()) {
                maps[freei] = Map{true, false, v->handle, va, v->map_size, v->offset_in_bo, v->flags};
                if (freei + 1 > mapHi)
                    mapHi = freei + 1;
                IOLockUnlock(lock);
                return kIOReturnSuccess;
            }
            if (!ensureVmid()) {
                IOLockUnlock(lock);
                afFail(kAfVmMap, v->map_size, 0, 0, kIOReturnNoResources);
                return kIOReturnNoResources;
            }
            maps[freei] = Map{true, true, v->handle, va, v->map_size, v->offset_in_bo, v->flags};
            if (freei + 1 > mapHi)
                mapHi = freei + 1;
            curVmid = vmid;
            md = b->md;
            ro = b->ro;
            const bool reqUc = ((v->flags & (0xfu << 5)) == (4u << 5));
            mapNoCpu = b->noCpu && (__atomic_load_n(&gBoNcEnable, __ATOMIC_ACQUIRE) != 0);
            if (mapNoCpu && reqUc) {
                mapNoCpu = false;
                OSAddAtomic64(1, &gBoNcUcSkip);
            }
            md->retain();
            b->vaBusy++;
            gemVaActive++;
            IOLockUnlock(lock);
            break;
        }
        const IOReturn r = owner->vmMap(curVmid, va, md, v->offset_in_bo, v->map_size, ro, mapNoCpu);
        IOLockLock(lock);
        if (r != kIOReturnSuccess) {
            afFail(kAfVmMap, v->map_size, 0, 0, r);
            maps[freei].used = false;
        }
        maps[freei].busy = false;
        if (r != kIOReturnSuccess)
            shrinkMapHi();
        gemVaActive--;
        Bo *b2 = findBo(v->handle);
        if (b2 && b2->vaBusy)
            b2->vaBusy--;
        IOLockWakeup(lock, &vaDoneEvent, false);
        IOLockUnlock(lock);
        md->release();
        if (r == kIOReturnSuccess) {
            uint64_t ns = 0;
            absolutetime_to_nanoseconds(mach_absolute_time() - t0, &ns);
            OSAddAtomic64(1, &gVaMaps);
            OSAddAtomic64(static_cast<SInt64>(ns / 1000), &gVaUsSum);
        }
        return r;
    }
    int idx = -1;
    uint32_t curVmid = 0;
    bool pinnedBo = false;
    IOLockLock(lock);
    for (;;) {
        if (closing) {
            IOLockUnlock(lock);
            return kIOReturnNotReady;
        }
        Bo *b = findBo(v->handle);
        if (!b) {
            IOLockUnlock(lock);
            return kIOReturnNotFound;
        }
        if (v->offset_in_bo + v->map_size > b->size) {
            IOLockUnlock(lock);
            return kIOReturnBadArgument;
        }
        idx = -1;
        bool waitBusy = false;
        for (int mapIdx = 0; mapIdx < mapHi; mapIdx++) {
            if (maps[mapIdx].used && maps[mapIdx].handle == v->handle && maps[mapIdx].va == va && maps[mapIdx].size == v->map_size) {
                if (maps[mapIdx].busy) {
                    waitBusy = true;
                    break;
                }
                idx = mapIdx;
                break;
            }
        }
        if (waitBusy) {
            IOLockSleep(lock, &vaDoneEvent, THREAD_UNINT);
            continue;
        }
        if (idx < 0) {
            IOLockUnlock(lock);
            return kIOReturnBadArgument;
        }
        if (!vmid) {
            maps[idx].used = false;
            shrinkMapHi();
            IOLockUnlock(lock);
            return kIOReturnSuccess;
        }
        maps[idx].busy = true;
        invalidateIbMru();
        curVmid = vmid;
        b->vaBusy++;
        pinnedBo = true;
        gemVaActive++;
        IOLockUnlock(lock);
        break;
    }
    owner->vmUnmap(curVmid, va, v->map_size);
    IOLockLock(lock);
    maps[idx].used = false;
    maps[idx].busy = false;
    shrinkMapHi();
    gemVaActive--;
    if (pinnedBo) {
        Bo *b2 = findBo(v->handle);
        if (b2 && b2->vaBusy)
            b2->vaBusy--;
    }
    IOLockWakeup(lock, &vaDoneEvent, false);
    IOLockUnlock(lock);
    uint64_t ns = 0;
    absolutetime_to_nanoseconds(mach_absolute_time() - t0, &ns);
    OSAddAtomic64(1, &gVaUnmaps);
    OSAddAtomic64(static_cast<SInt64>(ns / 1000), &gVaUsSum);
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doCtx(IOExternalMethodArguments *a) {
    if (!shape(a, 0, 0, sizeof(phxn_ctx), sizeof(phxn_ctx)))
        return kIOReturnBadArgument;
    phxn_ctx in, out;
    bcopy(a->structureInput, &in, sizeof(in));
    bzero(&out, sizeof(out));
    if (in.op == PHX_AMDGPU_CTX_OP_ALLOC_CTX) {
        uint32_t id = 1;
        while (id <= PHXN_MAX_CTX && ctx[id])
            id++;
        if (id > PHXN_MAX_CTX)
            return kIOReturnNoResources;
        ctx[id] = true;
        out.op = id;
    } else if (in.op == PHX_AMDGPU_CTX_OP_FREE_CTX) {
        if (in.ctx_id == 0 || in.ctx_id > PHXN_MAX_CTX || !ctx[in.ctx_id])
            return kIOReturnNotFound;
        ctx[in.ctx_id] = false;
    } else if (in.op != PHX_AMDGPU_CTX_OP_QUERY_STATE2) {
        return kIOReturnBadArgument;
    }
    bcopy(&out, a->structureOutput, sizeof(out));
    return kIOReturnSuccess;
}

uint32_t IOAccelPhxNativeClient::allocBoHandle() {
    uint32_t startHandle = freeBoHint;
    if (startHandle == 0 || startHandle >= PHXN_MAX_BOS)
        startHandle = 1;
    uint32_t probeHandle = startHandle;
    do {
        if (!bos[probeHandle].md) {
            uint32_t nextHandle = probeHandle + 1;
            if (nextHandle >= PHXN_MAX_BOS)
                nextHandle = 1;
            freeBoHint = nextHandle;
            return probeHandle;
        }
        probeHandle++;
        if (probeHandle >= PHXN_MAX_BOS)
            probeHandle = 1;
    } while (probeHandle != startHandle);
    return 0;
}

void IOAccelPhxNativeClient::invalidateIbMru() {
    for (int mruIdx = 0; mruIdx < kIbMruSlots; mruIdx++)
        ibMru[mruIdx] = -1;
}

void IOAccelPhxNativeClient::touchIbMru(int slotIdx) {
    if (ibMru[0] == slotIdx)
        return;
    int pos = kIbMruSlots - 1;
    for (int mruIdx = 1; mruIdx < kIbMruSlots; mruIdx++) {
        if (ibMru[mruIdx] == slotIdx) {
            pos = mruIdx;
            break;
        }
    }
    for (int shiftIdx = pos; shiftIdx > 0; shiftIdx--)
        ibMru[shiftIdx] = ibMru[shiftIdx - 1];
    ibMru[0] = slotIdx;
}

void IOAccelPhxNativeClient::shrinkMapHi() {
    invalidateIbMru();
    while (mapHi > 0 && !maps[mapHi - 1].used)
        mapHi--;
}

bool IOAccelPhxNativeClient::ibCovered(uint64_t vaCanon, uint64_t bytes) {
    uint64_t cur = vaCanon & kVaMask;
    const uint64_t end = cur + bytes;
    while (cur < end) {
        bool ok = false;
        for (int mruIdx = 0; mruIdx < kIbMruSlots; mruIdx++) {
            const int slotIdx = ibMru[mruIdx];
            if (slotIdx < 0)
                break;
            if (slotIdx >= mapHi)
                continue;
            const Map &mp = maps[slotIdx];
            if (mp.used && !mp.busy && (mp.flags & PHX_AMDGPU_VM_PAGE_EXECUTABLE) && cur >= mp.va && cur < mp.va + mp.size) {
                cur = mp.va + mp.size < end ? mp.va + mp.size : end;
                if (mruIdx > 0)
                    touchIbMru(slotIdx);
                ok = true;
                break;
            }
        }
        if (ok)
            continue;
        for (int mapIdx = 0; mapIdx < mapHi; mapIdx++) {
            const Map &mp = maps[mapIdx];
            if (mp.used && !mp.busy && (mp.flags & PHX_AMDGPU_VM_PAGE_EXECUTABLE) && cur >= mp.va && cur < mp.va + mp.size) {
                cur = mp.va + mp.size < end ? mp.va + mp.size : end;
                touchIbMru(mapIdx);
                ok = true;
                break;
            }
        }
        if (!ok)
            return false;
    }
    return true;
}

void IOAccelPhxNativeClient::captureIb(uint64_t va, uint32_t dw, uint32_t depth, uint32_t parent) {
    va &= kVaMask;
    if (!dw || depth > 2 || gIbCapture.count >= 8) return;
    for (uint32_t i = 0; i < gIbCapture.count; i++) {
        if (gIbCapture.ib[i].va == va) {
            if (dw > gIbCapture.ib[i].copiedDw || depth < gIbCapture.ib[i].depth)
                gIbCapture.ib[i].flags |= 4u;   // duplicate VA with additional range/depth omitted
            return;   // cycles/shared preambles
        }
    }
    const uint32_t index = gIbCapture.count++;
    PhxCapturedIb &out = gIbCapture.ib[index];
    out.va = va; out.requestedDw = dw; out.depth = depth; out.parent = parent;
    out.flags = 2;   // unmapped/unreadable, cleared after a successful bounded read
    for (int mapIdx = 0; mapIdx < mapHi; mapIdx++) {
        const Map &mp = maps[mapIdx];
        if (!mp.used || va < mp.va || va - mp.va >= mp.size) continue;
        Bo *bo = findBo(mp.handle);
        if (!bo || !bo->kva) break;
        const uint64_t delta = va - mp.va;
        if (mp.off > bo->size || delta > bo->size - mp.off) break;
        const uint64_t offset = mp.off + delta;
        uint64_t bytes = (uint64_t)(dw < 2048 ? dw : 2048) * 4;
        if (bytes > mp.size - delta) bytes = mp.size - delta;
        if (bytes > bo->size - offset) bytes = bo->size - offset;
        bytes &= ~3ull;
        if (bytes) {
            const uint32_t words = (uint32_t)(bytes / 4);
            const uint32_t *srcWords = reinterpret_cast<const uint32_t *>(bo->kva + offset);
            for (uint32_t w = 0; w < words; w++) out.data[w] = srcWords[w];
            out.copiedDw = words;
        }
        out.flags = out.copiedDw == dw ? 0u : 1u;   // truncated
        break;
    }
    // Follow only complete type-3 INDIRECT_BUFFER packets already present in this client's mapped BOs.
    // No shader-memory traversal and no unbounded pointer dereferences.
    for (uint32_t j = 0; j < out.copiedDw;) {
        const uint32_t header = out.data[j], type = header >> 30;
        if (type == 2) { j++; continue; }
        const uint32_t words = ((header >> 16) & 0x3fff) + 2;
        if (type != 0 && type != 3) break;
        if (words > out.copiedDw - j) break;
        if (type == 3 && ((header >> 8) & 0xff) == 0x3f && words >= 4) {
            const uint64_t childVa = (uint64_t)(out.data[j + 1] & ~3u) | ((uint64_t)out.data[j + 2] << 32);
            captureIb(childVa, out.data[j + 3] & 0xfffffu, depth + 1, index);
        }
        j += words;
    }
}

IOReturn IOAccelPhxNativeClient::doSubmit(IOExternalMethodArguments *a) {
    if (a->scalarInputCount != 0 || a->scalarOutputCount != 1 || a->structureOutputSize != 0 ||
        a->structureInputDescriptor || a->structureInputSize < 64 ||
        a->structureInputSize > 32 + 32 * PHXN_MAX_IBS)
        return kIOReturnBadArgument;
    const uint8_t *in = static_cast<const uint8_t *>(a->structureInput);
    phxn_cs_in h;
    bcopy(in, &h, sizeof(h));
    if (h.abi != PHXN_ABI_VERSION || h.num_ibs < 1 || h.num_ibs > PHXN_MAX_IBS ||
        a->structureInputSize != sizeof(h) + h.num_ibs * sizeof(phxn_cs_ib) || h.reserved != 0 ||
        (h.flags & ~PHXN_CS_HAS_FENCE))
        return kIOReturnBadArgument;
    if (h.ctx_id == 0 || h.ctx_id > PHXN_MAX_CTX || !ctx[h.ctx_id])
        return kIOReturnNotFound;

    uint32_t ip0 = 0;
    for (uint32_t i = 0; i < h.num_ibs; i++) {
        phxn_cs_ib ib;
        bcopy(in + sizeof(h) + i * sizeof(ib), &ib, sizeof(ib));
        const bool vcnIb = ib.ip_type == PHX_AMDGPU_HW_IP_VCN_ENC && owner->vcnReady();
        if (ib._pad || (ib.ip_type != PHX_AMDGPU_HW_IP_GFX && ib.ip_type != PHX_AMDGPU_HW_IP_COMPUTE && !vcnIb) ||
            ib.ip_instance != 0 || ib.ring != 0)
            return kIOReturnBadArgument;
        if (i == 0)
            ip0 = ib.ip_type;
        else if ((ib.ip_type == PHX_AMDGPU_HW_IP_VCN_ENC) != (ip0 == PHX_AMDGPU_HW_IP_VCN_ENC))
            return kIOReturnBadArgument;   // one engine per submission: VCN IBs do not share a job with CP ones
        if (ib.ib_bytes == 0 || (ib.ib_bytes & 3) || ib.ib_bytes > 0xFFFFFu * 4)
            return kIOReturnBadArgument;
        if (!vaCanonical(ib.va_start) || (ib.va_start & 3))
            return kIOReturnBadArgument;
        if (ib.flags & (PHX_AMDGPU_IB_FLAG_CE | PHX_AMDGPU_IB_FLAG_RESET_GDS_MAX_WAVE_ID | PHX_AMDGPU_IB_FLAGS_SECURE |
                        PHX_AMDGPU_IB_FLAG_EMIT_MEM_SYNC))
            return kIOReturnUnsupported;
        if (ib.flags & ~static_cast<uint32_t>(PHX_AMDGPU_IB_FLAG_PREAMBLE | PHX_AMDGPU_IB_FLAG_PREEMPT |
                                              PHX_AMDGPU_IB_FLAG_TC_WB_NOT_INVALIDATE))
            return kIOReturnBadArgument;
        if (!ibCovered(ib.va_start, ib.ib_bytes))
            return kIOReturnBadArgument;
    }

    Bo *fb = nullptr;
    if (h.flags & PHXN_CS_HAS_FENCE) {
        fb = findBo(h.fence_handle);
        if (!fb)
            return kIOReturnNotFound;
        if (!fb->kva || (h.fence_offset & 7) || static_cast<uint64_t>(h.fence_offset) + 8 > fb->size)
            return kIOReturnBadArgument;   // the kernel writes the fence: not into a host import
    } else if (h.fence_handle || h.fence_offset) {
        return kIOReturnBadArgument;
    }

    if (owner->gpuReady()) {
        // E8: real execution on the adopted compute queue, IBs run in VMID 8
        uint64_t va[PHXN_MAX_IBS];
        uint32_t dw[PHXN_MAX_IBS];
        for (uint32_t i = 0; i < h.num_ibs; i++) {
            phxn_cs_ib ib;
            bcopy(in + sizeof(h) + i * sizeof(ib), &ib, sizeof(ib));
            va[i] = ib.va_start & kVaMask;
            dw[i] = ib.ib_bytes / 4;
        }
        // log the IBs RADV sends (first 96 dwords each) for bring-up: a client's first submissions only, as every
        // WindowServer frame dumped its IBs and the log held nothing else (2026-10-20)
        if (owner->debugEnabled() && emitted < 4) {
            for (uint32_t i = 0; i < h.num_ibs; i++) {
                for (int mapIdx = 0; mapIdx < mapHi; mapIdx++) {
                    if (!maps[mapIdx].used || va[i] < maps[mapIdx].va || va[i] >= maps[mapIdx].va + maps[mapIdx].size)
                        continue;
                    Bo *bo = findBo(maps[mapIdx].handle);
                    if (!bo || !bo->kva)
                        break;
                    const uint32_t *d = reinterpret_cast<const uint32_t *>(bo->kva + maps[mapIdx].off + (va[i] - maps[mapIdx].va));
                    const uint32_t cnt = dw[i] < 96 ? dw[i] : 96;
                    for (uint32_t j = 0; j < cnt; j += 8)
                        IOLog("PhxIB %u.%u +%02x: %08x %08x %08x %08x %08x %08x %08x %08x\n", (unsigned)(emitted + 1), i, j,
                              d[j], j + 1 < cnt ? d[j + 1] : 0, j + 2 < cnt ? d[j + 2] : 0, j + 3 < cnt ? d[j + 3] : 0,
                              j + 4 < cnt ? d[j + 4] : 0, j + 5 < cnt ? d[j + 5] : 0, j + 6 < cnt ? d[j + 6] : 0,
                              j + 7 < cnt ? d[j + 7] : 0);
                    break;
                }
            }
        }
        flushBos();
        uint64_t seq = 0;
        phxn_cs_ib ib0;
        bcopy(in + sizeof(h), &ib0, sizeof(ib0));
        if (!ensureVmid())
            return kIOReturnNoResources;
        bool captured = false;
        if (ip0 == PHX_AMDGPU_HW_IP_GFX && __atomic_load_n(&gIbState, __ATOMIC_ACQUIRE) == 1 && OSCompareAndSwap(1, 2, &gIbState)) {
            uint32_t totalDw = 0;
            for (uint32_t i = 0; i < h.num_ibs; i++) totalDw += dw[i];
            if (proc_selfpid() == gIbPid && (gIbArmedDw == 0 || totalDw == (uint32_t)gIbArmedDw)) {
                captured = true;
                gIbCapture.magic = 0x43424950;   // 'PIBC'
                gIbCapture.version = 1;
                gIbCapture.pid = (uint32_t)gIbPid;
                gIbCapture.at = mach_absolute_time();
                gIbCapture.totalDw = totalDw;
                for (uint32_t i = 0; i < h.num_ibs; i++) captureIb(va[i], dw[i], 0, 0xffffffffu);
            } else {
                __atomic_store_n(&gIbState, 1u, __ATOMIC_RELEASE);
            }
        }
        const IOReturn r = ib0.ip_type == PHX_AMDGPU_HW_IP_VCN_ENC ? owner->gpuSubmitVcn(vmid, va, dw, h.num_ibs, &seq)
                         : owner->gpuSubmit(vmid, ib0.ip_type == PHX_AMDGPU_HW_IP_GFX, va, dw, h.num_ibs, &seq);
        if (captured) {
            gIbCapture.seq = seq;
            gIbCapture.submitStatus = (uint32_t)r;
            __atomic_store_n(&gIbState, 3u, __ATOMIC_RELEASE);
        }
        if (r != kIOReturnSuccess) {
            afFail(kAfSubmitBusy, h.num_ibs, ib0.ip_type, 0, r);
            return r;
        }
        lastSeq = seq;
        emitted = seq;   // externalMethod already holds `lock`
        if (fb) {
            pendFenceHandle = h.fence_handle;
            pendFenceOffset = h.fence_offset;
            __atomic_store_n(&pendFenceSeq, seq, __ATOMIC_RELEASE);
        }
        a->scalarOutput[0] = seq;
        return kIOReturnSuccess;
    }
    // E1: no GPU behind the call; the submission retires at once, as in the mock.
    const uint64_t seq = ++emitted;
    if (fb)
        bcopy(&seq, fb->kva + h.fence_offset, sizeof(seq));
    a->scalarOutput[0] = seq;
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doDbgSmu(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 2, 2, 0, 0) || a->scalarInput[1] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    switch (a->scalarInput[0]) {
    case PHX_PPSMC_TestMessage:
    case PHX_PPSMC_GetPmfwVersion:
    case PHX_PPSMC_GetDriverIfVersion:
    case PHX_PPSMC_SetSoftMinGfxclk:
    case PHX_PPSMC_GetEnabledSmuFeatures:
    case PHX_PPSMC_AllowGfxOff:
    case PHX_PPSMC_DisallowGfxOff:
    case PHX_PPSMC_EnableGfxImu:
        break;
    default:
        return kIOReturnNotPermitted;
    }
    uint32_t resp = 0, after = 0;
    IOReturn r = owner->smuMessage(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(a->scalarInput[1]),
                                   &resp, &after);
    a->scalarOutput[0] = resp;
    a->scalarOutput[1] = after;
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgPspRing(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 2, 4, 0, 0))
        return kIOReturnBadArgument;
    uint64_t out[4] = {0, 0, 0, 0};
    IOReturn r = owner->pspRing(static_cast<uint32_t>(a->scalarInput[0]), a->scalarInput[1], out);
    for (int i = 0; i < 4; i++)
        a->scalarOutput[i] = out[i];
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgVramRead(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (a->scalarInputCount != 2 || a->scalarOutputCount != 0 || a->structureInputSize != 0)
        return kIOReturnBadArgument;
    uint64_t off = a->scalarInput[0], count = a->scalarInput[1];
    if (count < 1 || count > 256 || off > 0xFFFFFFFFull || a->structureOutputSize != count * 4)
        return kIOReturnBadArgument;
    return owner->vramRead(static_cast<uint32_t>(off), static_cast<uint32_t>(count),
                           static_cast<uint32_t *>(a->structureOutput));
}

IOReturn IOAccelPhxNativeClient::doDbgPspSubmit(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 1, 4, 0, 0) || a->scalarInput[0] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    uint64_t out[4] = {0, 0, 0, 0};
    IOReturn r = owner->pspSubmit(static_cast<uint32_t>(a->scalarInput[0]), out);
    for (int i = 0; i < 4; i++)
        a->scalarOutput[i] = out[i];
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgFwStage(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (a->scalarInputCount != 1 || a->scalarOutputCount != 0 || a->structureOutputSize != 0)
        return kIOReturnBadArgument;
    if (a->structureInputDescriptor || !a->structureInput || a->structureInputSize == 0 ||
        a->structureInputSize > 4096 || a->scalarInput[0] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    return owner->fwStage(static_cast<uint32_t>(a->scalarInput[0]), a->structureInput, a->structureInputSize);
}

IOReturn IOAccelPhxNativeClient::doDbgLoadIpFw(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 3, 4, 0, 0) || a->scalarInput[0] > 0xFFFFFFFFull || a->scalarInput[1] > 0xFFFFFFFFull ||
        a->scalarInput[2] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    uint64_t out[4] = {0, 0, 0, 0};
    IOReturn r = owner->loadIpFw(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(a->scalarInput[1]),
                                 static_cast<uint32_t>(a->scalarInput[2]), out);
    for (int i = 0; i < 4; i++)
        a->scalarOutput[i] = out[i];
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgPspCtl(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 2, 4, 0, 0) || a->scalarInput[0] > 0xFFFFFFFFull || a->scalarInput[1] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    uint64_t out[4] = {0, 0, 0, 0};
    IOReturn r = owner->pspCtl(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(a->scalarInput[1]), out);
    for (int i = 0; i < 4; i++)
        a->scalarOutput[i] = out[i];
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgPspRaw(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 7, 4, 0, 0))
        return kIOReturnBadArgument;
    uint32_t w[6];
    for (int i = 0; i < 6; i++)
        w[i] = static_cast<uint32_t>(a->scalarInput[i + 1]);
    uint64_t out[4] = {0, 0, 0, 0};
    IOReturn r = owner->pspRaw(static_cast<uint32_t>(a->scalarInput[0]), w, out);
    for (int i = 0; i < 4; i++)
        a->scalarOutput[i] = out[i];
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgWriteReg(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 2, 1, 0, 0) || a->scalarInput[0] > 0xFFFFFFFFull || a->scalarInput[1] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    uint32_t rb = 0;
    IOReturn r = owner->writeReg(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(a->scalarInput[1]), &rb);
    a->scalarOutput[0] = rb;
    return r;
}

IOReturn IOAccelPhxNativeClient::doDbgVramWrite(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 2, 0, 0, 0) || a->scalarInput[0] > 0xFFFFFFFFull || a->scalarInput[1] > 0xFFFFFFFFull)
        return kIOReturnBadArgument;
    return owner->vramWrite(static_cast<uint32_t>(a->scalarInput[0]), static_cast<uint32_t>(a->scalarInput[1]));
}

IOReturn IOAccelPhxNativeClient::doDbgDoorbell(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 3, 0, 0, 0))
        return kIOReturnBadArgument;
    return owner->doorbellWrite(a->scalarInput[0], a->scalarInput[1] | (a->scalarInput[2] << 32));
}

IOReturn IOAccelPhxNativeClient::doDbgSysMem(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 3, 2, 0, 0))
        return kIOReturnBadArgument;
    return owner->sysMem(a->scalarInput[0], a->scalarInput[1], a->scalarInput[2], &a->scalarOutput[0], &a->scalarOutput[1]);
}

IOReturn IOAccelPhxNativeClient::doDbgAdoptQueue(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 6, 0, 0, 0))
        return kIOReturnBadArgument;
    return owner->adoptQueue(a->scalarInput);
}

IOReturn IOAccelPhxNativeClient::doDbgAdoptVcn(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 5, 0, 0, 0))
        return kIOReturnBadArgument;
    return owner->adoptVcn(a->scalarInput);
}

IOReturn IOAccelPhxNativeClient::doDbgClaim(IOExternalMethodArguments *a) {
    if (!owner->debugEnabled())
        return kIOReturnUnsupported;
    if (!privileged)
        return kIOReturnNotPrivileged;
    if (!shape(a, 1, 0, 0, 0) || a->scalarInput[0] != 1)
        return kIOReturnBadArgument;
    return owner->claimAccel();
}

IOReturn IOAccelPhxNativeClient::doDbgHdmiState(IOExternalMethodArguments *args) {
    if (!args || args->scalarInputCount != 0 || args->scalarOutputCount != 0 ||
        args->structureInputDescriptor || args->structureOutputDescriptor)
        return kIOReturnBadArgument;
    const size_t inSize = args->structureInputSize;
    const size_t outSize = args->structureOutputSize;
    const bool inIsV1 = (inSize == sizeof(phx_hdmi_state_v1));
    const bool inIsV2 = (inSize == sizeof(phx_hdmi_state));
    const bool outIsV1 = (outSize == sizeof(phx_hdmi_state_v1));
    const bool outIsV2 = (outSize == sizeof(phx_hdmi_state));
    const bool hasInput = (inIsV1 || inIsV2) && args->structureInput != nullptr;
    const bool hasOutput = (outIsV1 || outIsV2) && args->structureOutput != nullptr;
    if ((inSize != 0u && !hasInput) || (outSize != 0u && !hasOutput) ||
        (!hasInput && !hasOutput))
        return kIOReturnBadArgument;
    if (hasInput) {
        if (!owner->debugEnabled())
            return kIOReturnUnsupported;
        if (!privileged)
            return kIOReturnNotPrivileged;
        phx_hdmi_state inState;
        if (inIsV1) {
            phx_hdmi_state_v1 inStateV1;
            bcopy(args->structureInput, &inStateV1, sizeof(inStateV1));
            if (!phxHdmiStateV1ToV2(inStateV1, &inState))
                return kIOReturnBadArgument;
        } else {
            bcopy(args->structureInput, &inState, sizeof(inState));
        }
        const IOReturn setRet = owner->setHdmiState(inState);
        if (setRet != kIOReturnSuccess)
            return setRet;
    }
    if (hasOutput) {
        if (outIsV1) {
            phx_hdmi_state_v1 outStateV1;
            const IOReturn getRet = owner->getHdmiStateV1(&outStateV1);
            if (getRet != kIOReturnSuccess)
                return getRet;
            bcopy(&outStateV1, args->structureOutput, sizeof(outStateV1));
        } else {
            phx_hdmi_state outState;
            const IOReturn getRet = owner->getHdmiState(&outState);
            if (getRet != kIOReturnSuccess)
                return getRet;
            bcopy(&outState, args->structureOutput, sizeof(outState));
        }
    }
    return kIOReturnSuccess;
}

IOReturn IOAccelPhxNativeClient::doDbgHdmiModeReq(IOExternalMethodArguments *args) {
    if (!args || !shape(args, 0, 0, sizeof(phx_hdmi_mode_req), sizeof(phx_hdmi_mode_req)) ||
        !args->structureInput || !args->structureOutput)
        return kIOReturnBadArgument;
    phx_hdmi_mode_req inReq;
    bcopy(args->structureInput, &inReq, sizeof(inReq));
    if (inReq.version != PHX_HDMI_REQ_VER)
        return kIOReturnBadArgument;
    phx_hdmi_mode_req outReq;
    bzero(&outReq, sizeof(outReq));
    IOReturn opRet = kIOReturnBadArgument;
    if (inReq.op == PHX_HDMI_REQ_OP_QUERY) {
        opRet = owner->queryHdmiModeReq(&outReq);
    } else if (inReq.op == PHX_HDMI_REQ_OP_ACK) {
        if (!owner->debugEnabled())
            return kIOReturnUnsupported;
        if (!privileged)
            return kIOReturnNotPrivileged;
        opRet = owner->ackHdmiModeReq(inReq, &outReq);
    } else if (inReq.op == PHX_HDMI_REQ_OP_SET) {
        if (!owner->debugEnabled())
            return kIOReturnUnsupported;
        if (!privileged)
            return kIOReturnNotPrivileged;
        opRet = owner->requestHdmiMode(&inReq, nullptr);
        if (opRet == kIOReturnSuccess)
            opRet = owner->queryHdmiModeReq(&outReq);
    }
    if (opRet != kIOReturnSuccess)
        return opRet;
    outReq.op = inReq.op;
    bcopy(&outReq, args->structureOutput, sizeof(outReq));
    return kIOReturnSuccess;
}

// Write back and invalidate the CPU caches over every BO: CPU-written data must be in memory before the GPU reads
// it, and the CPU must not read stale lines after the GPU wrote. Coarse: WindowServer's BOs (full-screen surfaces
// among them) made this its hottest loop, hence debug.phxbos_flush.
void IOAccelPhxNativeClient::flushBos() {
    const int mode = gBosFlush;
    if (!mode)
        return;
    uint64_t bytes = 0;
    for (uint32_t h = 1; h < PHXN_MAX_BOS; h++) {
        if (!bos[h].kva)   // host imports: the CPU's own pages, which the GPU reads and writes snooped
            continue;
        const uint8_t *p = bos[h].kva;
        if (mode == 1) {
            for (uint64_t o = 0; o < bos[h].size; o += 64)
                __asm__ __volatile__("clflushopt (%0)" ::"r"(p + o) : "memory");
        } else {
            for (uint64_t o = 0; o < bos[h].size; o += 64)
                __asm__ __volatile__("clflush (%0)" ::"r"(p + o) : "memory");
        }
        bytes += bos[h].size;
    }
    __asm__ __volatile__("mfence" ::: "memory");
    OSAddAtomic64((SInt64)bytes, &gBosFlushBytes);
}

IOReturn IOAccelPhxNativeClient::doWaitSeq(IOExternalMethodArguments *a) {
    if (!hello)
        return kIOReturnNotReady;
    if (!shape(a, 3, 3, 0, 0))
        return kIOReturnBadArgument;
    IOLockLock(lock);
    uint64_t target = a->scalarInput[0];
    const uint64_t em = emitted;
    const uint32_t handle = vmid;
    IOLockUnlock(lock);
    if (target == PHXN_SEQ_LAST)
        target = em;
    if (target > em)
        return kIOReturnBadArgument;
    if (owner->gpuReady()) {
        // E8: poll the RELEASE_MEM fence the adopted queue writes after each submission
        uint64_t timeout = a->scalarInput[1];
        if (timeout > PHXN_WAIT_CAP_NS)
            timeout = PHXN_WAIT_CAP_NS;
        // build 67: done = the target and every earlier submission of this client (RADV's watermark assumes that order)
        bool held = false, heldVcn = false;
        owner->vcnWatch();
        bool done = owner->clientSeqDone(handle, target, &held, &heldVcn);
        if (!done && timeout > 0) {
            const uint64_t waitStartAbs = mach_absolute_time();
            const int spinThresholdUs = __atomic_load_n(&gWaitSpinUs, __ATOMIC_RELAXED);
            const int sleepStepUs = __atomic_load_n(&gWaitSleepUs, __ATOMIC_RELAXED);
            const int32_t callerPid = proc_selfpid();
            const int32_t wsPid = __atomic_load_n(&gWsPid, __ATOMIC_ACQUIRE);
            const bool isWsCaller = (wsPid > 0 && callerPid == wsPid);
            uint64_t limitAbs = 0;
            uint64_t legacyStepAbs = 0;
            uint64_t spinLimitAbs = 0;
            nanoseconds_to_absolutetime(timeout, &limitAbs);
            nanoseconds_to_absolutetime(60ull * 1000, &legacyStepAbs);
            if (isWsCaller && spinThresholdUs > 0)
                nanoseconds_to_absolutetime(static_cast<uint64_t>(spinThresholdUs) * 1000ull, &spinLimitAbs);
            const uint64_t maxDeadline = waitStartAbs + limitAbs;
            uint32_t sleepIter = 0u;
            for (int spinIter = 0; !done; spinIter++) {
                const uint64_t nowAbs = mach_absolute_time();
                const uint64_t elapsedAbs = nowAbs - waitStartAbs;
                if (elapsedAbs >= limitAbs)
                    break;
                if (sleepStepUs <= 0) {
                    if (spinIter < 4)
                        IODelay(10);
                    else
                        clock_delay_until(nowAbs + legacyStepAbs);
                } else if (isWsCaller && elapsedAbs < spinLimitAbs) {
                    IODelay(10);
                } else {
                    uint32_t stepUs = static_cast<uint32_t>(sleepStepUs);
                    if (!isWsCaller) {
                        const bool boostNow = (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0);
                        if (boostNow) {
                            stepUs = (sleepIter == 0u) ? 150u : ((sleepIter == 1u) ? 300u : 600u);
                        } else {
                            stepUs = (sleepIter < 2u) ? 150u : ((sleepIter < 4u) ? 300u : 600u);
                        }
                    }
                    sleepIter++;
                    uint64_t sleepDeadline = 0;
                    clock_interval_to_deadline(stepUs, kMicrosecondScale, &sleepDeadline);
                    if (sleepDeadline > maxDeadline)
                        sleepDeadline = maxDeadline;
                    uint32_t waitToken = 0;
                    assert_wait_deadline(reinterpret_cast<event_t>(&waitToken), THREAD_UNINT, sleepDeadline);
                    thread_block(THREAD_CONTINUE_NULL);
                    OSAddAtomic64(1, &gWaitSleepN);
                }
                owner->vcnWatch();
                done = owner->clientSeqDone(handle, target, &held, &heldVcn);
            }
        }
        if (held) {
            OSIncrementAtomic64(&gWaitFifo);
            if (heldVcn)
                OSIncrementAtomic64(&gWaitFifoVcn);
        }
        const uint64_t retired = owner->gpuRetired();   // still "all up to here", for the client's bookkeeping
        if (done) {
            // drop CPU cache lines so the CPU sees what the GPU wrote; under the lock, as another thread of the same
            // client (WindowServer) freed a BO mid-flush and the walk dereferenced its NULL descriptor (panic 2026-10-20)
            if (__atomic_load_n(&gBosFlush, __ATOMIC_ACQUIRE) != 0 ||
                __atomic_load_n(&pendFenceSeq, __ATOMIC_ACQUIRE) != 0) {
                IOLockLock(lock);
                flushBos();
                const uint64_t curPendSeq = __atomic_load_n(&pendFenceSeq, __ATOMIC_ACQUIRE);
                if (curPendSeq && owner->clientSeqDone(vmid, curPendSeq)) {
                    Bo *fb = findBo(pendFenceHandle);
                    if (fb && fb->kva && pendFenceOffset + 8 <= fb->size)
                        bcopy(&curPendSeq, fb->kva + pendFenceOffset, 8);
                    __atomic_store_n(&pendFenceSeq, 0ull, __ATOMIC_RELEASE);
                }
                IOLockUnlock(lock);
            }
        }
        a->scalarOutput[0] = !done;
        a->scalarOutput[1] = retired;
        a->scalarOutput[2] = em;
        return kIOReturnSuccess;
    }
    a->scalarOutput[0] = 0;   // not busy: E1 retires every submission at once
    a->scalarOutput[1] = em;
    a->scalarOutput[2] = em;
    return kIOReturnSuccess;
}

// ---- Build 54: EC Battery/AC Vtable Bridge & Safe AMD Zen 5 P-State Power Management ---------------------
//
// Root cause of earlier build 54 boot hang (400 MHz CPU lock):
//   Writing MSR 0xC00102B1 = 1 (CPPC_ENABLE) disables the hardware P-State / Precision Boost 2 controller and puts
//   the SMU into CPPC mode. Because macOS never negotiates ACPI \_SB._OSC Autonomous CPPC with the platform firmware
//   (SSDQ.aml), the SMU runs in Non-Autonomous (Guided) CPPC mode where it ignores EPP and clamps core frequency to
//   DesPerf (bits [23:16] of MSR 0xC00102B3). Writing DesPerf = 0 immediately clamped all 20 threads to LowestPerf
//   (~400 MHz) during boot.
//
// Safe architecture:
//   1. NEVER set MSR 0xC00102B1 (CPPC_ENABLE). If warm-reset ever leaves CPPC_ENABLE=1 with DesPerf<0x80, self-heal
//      DesPerf to 0xFF and clear CPPC_ENABLE.
//   2. Boot default is mode 0 (Native read-only telemetry: zero MSR writes at boot; hardware stays in P0 + SMU
//      Precision Boost 2 up to 5.0 GHz + hardware C1/CC6 idle clock gating).
//   3. Active scaling modes (mode 1=AutoDynamic, 2=PowerSave, 3=Performance) use ONLY the BIOS _PSS Hardware P-State
//      registers (MSR 0xC0010062 PStateCtl in {0=P0 2000MHz, 1=P1 1800MHz, 2=P2 1600MHz} and MSR 0xC0010015 bit 25
//      CpbDis for 5.0 GHz Turbo Boost), matching AMDRyzenCPUPowerManagement. Hardware floor is 1600 MHz (P2).
//   4. AC Adapter (_PSR) fix requires ZERO EFI SSDT modifications: we hook evaluateInteger (vtable slots 282 & 284)
//      on the single \_SB.ACAD (ACPI0003) IOACPIPlatformDevice instance in RAM to return EC0.ACIN (0xFEEC2330 bit 6)
//      directly without executing the buggy BIOS \_SB.ACAD._PSR -> \_SB.ALIB AML method.

static constexpr uint64_t kPhxEramPhys = 0xFEEC2300ull;
static constexpr uint32_t kPhxEramLen  = 0x100u;
static constexpr uint32_t kPhxMaxCpus  = 64u;
static bool gTongfangEcEnabled = false;
static volatile uint32_t gPhxNominalP0Mhz = 2000u;
static_assert(kIOACPIMessageDeviceNotification == 0xe0028010u, "IOACPITypes.h kIOACPIMessageDeviceNotification");

struct PhxCpuCoreTelemetry {
    uint64_t prevMperf, prevAperf, prevTsc;
    uint64_t cap1, cppcReq, cppcEn, hwcr, pstat, pctl, psCur;
    uint32_t aperfMhz, effMhz, fidMhz, minMhz, peakMhz, c0Permil;
    uint32_t apicId;
    uint32_t cppcWant;
    uint8_t  present, lowestPerf, nominalPerf, highestPerf;
};

static PhxCpuCoreTelemetry gPhxCpu[kPhxMaxCpus];
static volatile SInt32 gPhxCpuCount;
static int gPhxCpuMode = 0;          // 0=Native(read-only,boot default), 1=AutoDynamic(P0/P1/P2+Boost), 2=PowerSave, 3=Performance
static int gPhxCpuEppOverride = -1;  // reserved for sysctl compatibility
static volatile int gPhxCppcOn = 0;  // set only by a root write of debug.phxcppc_enable=1
static volatile int gPhxCppcMhz = 0; // 0 = each core's highest perf
static volatile int gPhxCppcEpp = -1; // CPPC_REQ bits 31:24; -1 = follow the EC Fn+X mode (FTVL, ERAM 0x3F)
static volatile int gPhxEcThm = -1;   // last FTVL read before each sample: 0 quiet, 1 balanced, 2 performance
static volatile int gPhxCppcBoostEpp = -1;
static volatile uint64_t gBoostUntilAbs = 0;
static constexpr uint32_t kBoostRingCap = 64u;
struct PhxBoostFrameSample {
    uint64_t tsAbs;
    uint32_t waitUs;
    uint8_t tripleHit;
};
static PhxBoostFrameSample gBoostRing[kBoostRingCap];
static uint32_t gBoostRingNext = 0;
static uint32_t gBoostRingCount = 0;
static bool gPhxRdvApplied = false;
static bool gPhxPstateApplied = false;
static int gPhxAppliedCppcOn = -1;
static int gPhxAppliedCppcMhz = 0;
static uint32_t gPhxAppliedCppcEpp = 0xFFFFFFFFu;
static int gPhxAppliedCpuMode = -1;
static bool gPhxCppcForceWrite = false;
static thread_call_t gBoostApplyCall = nullptr;
static thread_call_t gBoostExpireCall = nullptr;

static int phxDvfsEffectiveMode(void) {
    const int ecThm = gPhxEcThm;
    if (ecThm >= 0 && ecThm <= 2)
        return ecThm;
    const int cpuMode = gPhxCpuMode;
    if (cpuMode == 3)
        return 2;
    if (cpuMode == 2)
        return 0;
    return 1;
}

static int phxDvfsActiveTier(void) {
    if (__atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) == 0)
        return __atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) ? 1 : 0;
    if (__atomic_load_n(&gDvfsTier3Active, __ATOMIC_ACQUIRE) != 0)
        return 3;
    if (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0) {
        const int uiTier = __atomic_load_n(&gDvfsUiTier, __ATOMIC_ACQUIRE);
        if (uiTier >= 1 && uiTier <= 2)
            return uiTier;
    }
    return 0;
}

static int phxDvfsTargetGfxMin(int activeTier, int ecMode) {
    static constexpr int kDvfsGfxMin[4][3] = {
        { 600, 600, 600 },
        { 1400, 1600, 1600 },
        { 1600, 2000, 2000 },
        { 1400, 1800, 2000 }
    };
    const int clampedTier = (activeTier >= 0 && activeTier <= 3) ? activeTier : 0;
    const int clampedMode = (ecMode >= 0 && ecMode <= 2) ? ecMode : 1;
    return kDvfsGfxMin[clampedTier][clampedMode];
}

static int phxDvfsTargetGfxMax(int activeTier, int ecMode) {
    static constexpr int kDvfsGfxMax[4][3] = {
        { 2900, 2900, 2900 },
        { 2900, 2900, 2900 },
        { 2900, 2900, 2900 },
        { 2000, 2400, 2900 }
    };
    const int clampedTier = (activeTier >= 0 && activeTier <= 3) ? activeTier : 0;
    const int clampedMode = (ecMode >= 0 && ecMode <= 2) ? ecMode : 1;
    return kDvfsGfxMax[clampedTier][clampedMode];
}

static void phxDvfsRecordTierTransition(void) {
    const int activeTier = phxDvfsActiveTier();
    const int prevTier = __atomic_exchange_n(&gDvfsLastRecordedTier, activeTier, __ATOMIC_ACQ_REL);
    if (activeTier != prevTier && activeTier >= 0 && activeTier <= 3)
        OSAddAtomic64(1, &gDvfsTierHits[activeTier]);
}

static bool phxBoostFeatureEnabled(void) {
    return __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) != 0 ||
           __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE) > 0 ||
           __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE) >= 0;
}

static uint32_t phxCppcEppNow(void) {
    const int manualEpp = gPhxCppcEpp;
    if (manualEpp >= 0)
        return static_cast<uint32_t>(manualEpp) & 0xFFu;
    if (__atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) != 0) {
        static constexpr uint32_t kDvfsCppcEpp[4][3] = {
            { 192u, 128u, 64u },
            { 96u, 64u, 64u },
            { 96u, 64u, 32u },
            { 128u, 64u, 32u }
        };
        const int activeTier = phxDvfsActiveTier();
        const int ecMode = phxDvfsEffectiveMode();
        return kDvfsCppcEpp[activeTier][ecMode];
    }
    const int ecThm = gPhxEcThm;
    if (ecThm == 2) return 0x00u;
    if (ecThm == 1) {
        const int boostEpp = __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE);
        if (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) && boostEpp >= 0)
            return static_cast<uint32_t>(boostEpp) & 0xFFu;
        return 0x80u;
    }
    if (ecThm == 0) return 0xC0u;
    const int cpuMode = gPhxCpuMode;
    return (cpuMode == 3) ? 0x00u : (cpuMode == 2) ? 0xC0u : 0x80u;
}
static volatile SInt32 gPhxCppcWrites, gPhxCppcFails, gPhxCppcBadCap;
static uint64_t gPhxLastSampleAbs;
static IOMemoryDescriptor *gEramDesc;
static IOMemoryMap *gEramMap;
static const volatile uint8_t *gEramPtr;
static IOService *gAcadService;      // ACPI0003 (\_SB.ACAD)
static IOService *gLcbtService;      // PNP0C0A  (\_SB.LCBT)
static thread_call_t gPowerThreadCall;
static IOLock *gPowerLock;
static volatile UInt32 gPowerRunning;
static volatile UInt32 gPowerPaused;
static uint32_t gPowerTicks;
static uint8_t gLastAcin = 0xFF, gLastBacg = 0xFF, gLastDischarging = 0xFF;
static uint16_t gLastBrm = 0xFFFF;
static IOReturn gLastPsrRc = -1;
static uint32_t gLastPsrVal = 0;
static uint32_t gAcpiNotifiesSent = 0;
static volatile UInt32 gPsrHookHits = 0;

using AcadEvalInt32Fn = IOReturn (*)(IOService *, const char *, uint32_t *, void *, uint32_t, uint32_t);
using AcadEvalInt64Fn = IOReturn (*)(IOService *, const char *, uint64_t *, void *, uint32_t, uint32_t);
static void *const *gOrigAcadVptr;
static void *gAcadCustomZtv[340];
static AcadEvalInt32Fn gOrigAcadEvalInt32;
static AcadEvalInt64Fn gOrigAcadEvalInt64;
static bool gAcadHooked;

static IOReturn phxAcadEvalInt32(IOService *self, const char *objectName, uint32_t *resultInt32,
                                 void *params, uint32_t paramCount, uint32_t options) {
    if (objectName && objectName[0] == '_' && objectName[1] == 'P' &&
        objectName[2] == 'S' && objectName[3] == 'R' && objectName[4] == '\0' &&
        resultInt32 && gEramPtr) {
        const uint32_t acin = (gEramPtr[0x30] >> 6) & 1u;
        *resultInt32 = acin;
        gLastPsrRc = kIOReturnSuccess;
        gLastPsrVal = acin;
        OSIncrementAtomic(&gPsrHookHits);
        return kIOReturnSuccess;
    }
    return gOrigAcadEvalInt32 ? gOrigAcadEvalInt32(self, objectName, resultInt32, params, paramCount, options)
                              : kIOReturnUnsupported;
}

static IOReturn phxAcadEvalInt64(IOService *self, const char *objectName, uint64_t *resultInt64,
                                 void *params, uint32_t paramCount, uint32_t options) {
    if (objectName && objectName[0] == '_' && objectName[1] == 'P' &&
        objectName[2] == 'S' && objectName[3] == 'R' && objectName[4] == '\0' &&
        resultInt64 && gEramPtr) {
        const uint32_t acin = (gEramPtr[0x30] >> 6) & 1u;
        *resultInt64 = acin;
        gLastPsrRc = kIOReturnSuccess;
        gLastPsrVal = acin;
        OSIncrementAtomic(&gPsrHookHits);
        return kIOReturnSuccess;
    }
    return gOrigAcadEvalInt64 ? gOrigAcadEvalInt64(self, objectName, resultInt64, params, paramCount, options)
                              : kIOReturnUnsupported;
}

static void phxInstallAcadHook(IOService *acad) {
    if (!gTongfangEcEnabled || !acad || gAcadHooked)
        return;
    void *const *origVptr = *reinterpret_cast<void *const *const *>(acad);
    if (!origVptr || origVptr == &gAcadCustomZtv[2])
        return;
    if (origVptr[-2] != nullptr || !origVptr[282] || !origVptr[284])
        return;
    for (int i = -2; i < 337; i++)
        gAcadCustomZtv[i + 2] = const_cast<void *>(origVptr[i]);
    gOrigAcadVptr      = origVptr;
    gOrigAcadEvalInt32 = reinterpret_cast<AcadEvalInt32Fn>(origVptr[282]); // 0x8d0: evaluateInteger(const char*, UInt32*, ...)
    gOrigAcadEvalInt64 = reinterpret_cast<AcadEvalInt64Fn>(origVptr[284]); // 0x8e0: evaluateInteger(const char*, UInt64*, ...)
    gAcadCustomZtv[2 + 282] = reinterpret_cast<void *>(&phxAcadEvalInt32);
    gAcadCustomZtv[2 + 284] = reinterpret_cast<void *>(&phxAcadEvalInt64);
    __atomic_store_n(reinterpret_cast<void ***>(acad), &gAcadCustomZtv[2], __ATOMIC_RELEASE);
    gAcadHooked = true;
}

static void phxRemoveAcadHook(void) {
    if (gAcadHooked && gAcadService && gOrigAcadVptr) {
        __atomic_store_n(reinterpret_cast<void *const **>(gAcadService), gOrigAcadVptr, __ATOMIC_RELEASE);
    }
    gAcadHooked = false;
}

// build 56: the firmware's AC/DC notice to the SMU. BIOS \_SB.ACAD._PSR calls \_SB.ALIB(1, {3, 0, ACST}); A026 -> A011
// sends SMU message 0x11 ("max performance", ACST 0 = AC) or 0x12 ("power saving", ACST 1 = DC). Since build 54 the
// hook above answers _PSR from the EC and that AML never runs, so nothing has told the SMU which one it is.
// Manual only for now (sudo sysctl debug.phxalib=0|1); the call runs on its own thread, the AML may wait on the SMU.
static thread_call_t gAlibCall;
static volatile SInt32 gAlibWant = -1;
static uint32_t gAlibCalls;

static const char *phxAcpiObjDesc(OSObject *o, char *buf, size_t len) {
    if (!o) { snprintf(buf, len, "none"); return buf; }
    if (OSNumber *n = OSDynamicCast(OSNumber, o)) { snprintf(buf, len, "%llu", n->unsigned64BitValue()); return buf; }
    snprintf(buf, len, "%s", o->getMetaClass()->getClassName());
    return buf;
}

// build 57: build 56 asked the ACAD device for "\_SB.ALIB" and "^ALIB"; both came back kIOReturnBadArgument in 4-7 us, the
// AML never ran. Each way is now tried and reported on its own: 3 = ACAD _STA (does evaluateObject work at all), 0/1 = "ALIB"
// on the \_SB device itself (the parent of ACAD in the ACPI plane), 2 = the firmware's own ACAD _PSR through evaluateObject
// (the hook only answers evaluateInteger), which calls ALIB(1) itself when the power source differs from what it remembers.
// build 58: Fn+X under Windows: EC _Q16 -> EC0.THMM(FTVL) -> three ALIB(0x0C) power-limit calls (2 = performance 28/45/35 W,
// 1 = balanced 15/30/25 W). The EC query never reaches macOS, so the SMU keeps whatever the firmware set at boot.
static IOACPIPlatformDevice *phxAsAcpi(IORegistryEntry *e);
static IOService *phxFindAcpiHid(const char *hid);
static void phxThmmCall(uint32_t mode) {
    if (!gTongfangEcEnabled) {
        snprintf(gAlibStatus, sizeof(gAlibStatus), "THMM(%u) disabled (requires -phxtongfangec)", mode);
        return;
    }
    IOService *ec = phxFindAcpiHid("PNP0C09");
    IOACPIPlatformDevice *acpi = ec ? phxAsAcpi(ec) : nullptr;
    if (!acpi) {
        snprintf(gAlibStatus, sizeof(gAlibStatus), "THMM(%u) not run: no PNP0C09 IOACPIPlatformDevice", mode);
        OSSafeReleaseNULL(ec);
        return;
    }
    OSNumber *arg = OSNumber::withNumber(static_cast<unsigned long long>(mode), 32);
    IOReturn rc = kIOReturnNoMemory;
    OSObject *result = nullptr;
    uint64_t t0 = mach_absolute_time(), ns = 0;
    if (arg) {
        OSObject *params[1] = { arg };
        rc = acpi->evaluateObject("THMM", &result, params, 1, 0);
    }
    absolutetime_to_nanoseconds(mach_absolute_time() - t0, &ns);
    OSSafeReleaseNULL(result);
    OSSafeReleaseNULL(arg);
    ec->release();
    gAlibCalls++;
    snprintf(gAlibStatus, sizeof(gAlibStatus), "call %u: EC0.THMM(%u) (%s) -> 0x%x in %llu us", gAlibCalls, mode,
             mode == 2 ? "performance 28/45/35 W" : "balanced 15/30/25 W", rc, ns / 1000ull);
    IOLog("PhxBringup: build 58 %s\n", gAlibStatus);
}

// metaCast by name: OSDynamicCast(IOACPIPlatformDevice) would import IOACPIFamily's metaClass, a library this kext does not list
static IOACPIPlatformDevice *phxAsAcpi(IORegistryEntry *e) {
    return (e && e->metaCast("IOACPIPlatformDevice")) ? static_cast<IOACPIPlatformDevice *>(e) : nullptr;
}

static void phxAlibEntry(thread_call_param_t, thread_call_param_t) {
    const int v = gAlibWant;
    if (v < 0 || v > 5)
        return;
    if (v >= 4) { phxThmmCall(v == 4 ? 2 : 1); return; }
    IOService *dev = nullptr;
    if (gPowerLock) IOLockLock(gPowerLock);
    if (gPowerRunning && gAcadService) { dev = gAcadService; dev->retain(); }
    if (gPowerLock) IOLockUnlock(gPowerLock);
    if (!dev) {
        snprintf(gAlibStatus, sizeof(gAlibStatus), "mode %d not run: no ACPI0003 device yet", v);
        return;
    }
    IOACPIPlatformDevice *target = nullptr;
    const char *what = "?";
    if (v >= 2) {
        target = phxAsAcpi(dev);
        what = v == 2 ? "ACAD._PSR" : "ACAD._STA";
    } else {
        const IORegistryPlane *plane = IORegistryEntry::getPlane("IOACPIPlane");
        IORegistryEntry *par = plane ? dev->getParentEntry(plane) : nullptr;
        target = phxAsAcpi(par);
        what = "_SB.ALIB";
        if (target) { const char *nm = target->getName(plane); if (!nm || nm[0] != '_' || nm[1] != 'S' || nm[2] != 'B' || nm[3] != '\0') target = nullptr; }
    }
    if (!target) {
        snprintf(gAlibStatus, sizeof(gAlibStatus), "mode %d not run: no IOACPIPlatformDevice for %s", v, what);
        dev->release();
        return;
    }
    target->retain();
    IOReturn rc = kIOReturnNoMemory;
    OSObject *result = nullptr;
    uint64_t t0 = mach_absolute_time(), ns = 0;
    if (v >= 2) {
        rc = target->evaluateObject(v == 2 ? "_PSR" : "_STA", &result, nullptr, 0, 0);
    } else {
        const uint8_t arg[3] = { 0x03, 0x00, static_cast<uint8_t>(v) };
        OSNumber *fn = OSNumber::withNumber(1ull, 32);
        OSData *buf = OSData::withBytes(arg, sizeof(arg));
        if (fn && buf) {
            OSObject *params[2] = { fn, buf };
            rc = target->evaluateObject("ALIB", &result, params, 2, 0);
        }
        OSSafeReleaseNULL(fn);
        OSSafeReleaseNULL(buf);
    }
    absolutetime_to_nanoseconds(mach_absolute_time() - t0, &ns);
    char rb[48];
    phxAcpiObjDesc(result, rb, sizeof(rb));
    OSSafeReleaseNULL(result);
    target->release();
    dev->release();
    gAlibCalls++;
    static const char *const kWhy[4] = { "AC, SMU 0x11 max performance", "DC, SMU 0x12 power saving",
                                         "firmware _PSR, sends ALIB(1) itself on a change", "probe" };
    snprintf(gAlibStatus, sizeof(gAlibStatus), "call %u: mode %d (%s) %s -> 0x%x result %s in %llu us", gAlibCalls, v,
             kWhy[v], what, rc, rb, ns / 1000ull);
    IOLog("PhxBringup: build 58 %s\n", gAlibStatus);
}

// build 58: the SMU PM table, the way RyzenAdj reads it on Strix Point: PSMU 0x6 table version, 0x66 its DRAM address
// (arg1:arg0), 0x65 copy the live values there. Read only: no limit is changed.
static constexpr uint32_t kPmMax = 0x1000u;
static uint8_t gPmBuf[kPmMax];
static uint32_t gPmVer, gPmSize, gPmCopies;
static uint64_t gPmAddr;
static IOMemoryDescriptor *gPmDesc;
static IOMemoryMap *gPmMap;
static IOLock *gPmLock;

static uint32_t phxPmSizeFor(uint32_t ver) {
    switch (ver) {
    case 0x5D0008: case 0x5D0009: case 0x5D000B: return 0xD54u;
    default: return 0;
    }
}

static int phxPmRefresh(void) {
    PhxBringup *b = gBringup;
    if (!b) { snprintf(gPmStatus, sizeof(gPmStatus), "no PhxBringup"); return ENXIO; }
    uint32_t a[6], r = 0;
    if (!gPmVer) {
        uint32_t t[6] = { 0x47, 0, 0, 0, 0, 0 };
        if (b->psmuMessage(0x1, t, &r) != kIOReturnSuccess || r != 0x1) {
            snprintf(gPmStatus, sizeof(gPmStatus), "PSMU test message: response 0x%x", r); return EIO; }
        for (uint32_t &x : a) x = 0;
        if (b->psmuMessage(0x6, a, &r) != kIOReturnSuccess || r != 0x1 || !a[0]) {
            snprintf(gPmStatus, sizeof(gPmStatus), "table version: response 0x%x arg0 0x%x", r, a[0]); return EIO; }
        const uint32_t ver = a[0], size = phxPmSizeFor(ver);
        if (!size) { snprintf(gPmStatus, sizeof(gPmStatus), "table version 0x%x is not one this build knows", ver); return ENOTSUP; }
        for (uint32_t &x : a) x = 0;
        if (b->psmuMessage(0x66, a, &r) != kIOReturnSuccess || r != 0x1) {
            snprintf(gPmStatus, sizeof(gPmStatus), "table address: response 0x%x", r); return EIO; }
        const uint64_t addr = (static_cast<uint64_t>(a[1]) << 32) | a[0];
        if (!addr || (addr & 0x3) || addr > 0x0000FFFFFFFFFFFFull) {
            snprintf(gPmStatus, sizeof(gPmStatus), "table address 0x%llx refused", addr); return EIO; }
        const uint64_t page = addr & ~0xFFFull, len = ((addr + size + 0xFFF) & ~0xFFFull) - page;
        IOMemoryDescriptor *d = IOMemoryDescriptor::withPhysicalAddress(page, len, kIODirectionIn);
        IOMemoryMap *m = d ? d->map(kIOMapReadOnly) : nullptr;
        if (!m) { OSSafeReleaseNULL(d); snprintf(gPmStatus, sizeof(gPmStatus), "map of 0x%llx failed", addr); return ENOMEM; }
        gPmDesc = d; gPmMap = m; gPmAddr = addr; gPmSize = size; gPmVer = ver;
    }
    r = 0;
    for (int tries = 0; tries < 3; tries++) {
        for (uint32_t &x : a) x = 0;
        if (b->psmuMessage(0x65, a, &r) != kIOReturnSuccess) break;
        if (r != 0xFD) break;                       // 0xFD: rejected, prerequisite (RyzenAdj retries after 10 / 100 ms)
        IOSleep(tries ? 100 : 10);
    }
    if (r != 0x1) { snprintf(gPmStatus, sizeof(gPmStatus), "transfer table: response 0x%x", r); return EIO; }
    const volatile uint8_t *src = reinterpret_cast<const volatile uint8_t *>(gPmMap->getVirtualAddress()) + (gPmAddr & 0xFFFull);
    for (uint32_t o = 0; o < gPmSize; o += 64)      // the SMU wrote DRAM behind the caches
        __asm__ __volatile__("clflush (%0)" : : "r"(src + o) : "memory");
    __asm__ __volatile__("mfence" : : : "memory");
    for (uint32_t o = 0; o < gPmSize; o++)
        gPmBuf[o] = src[o];
    gPmCopies++;
    snprintf(gPmStatus, sizeof(gPmStatus), "copy %u: version 0x%x, 0x%x bytes at 0x%llx", gPmCopies, gPmVer, gPmSize, gPmAddr);
    return 0;
}

static int phxpm_sysctl SYSCTL_HANDLER_ARGS {
    int val = static_cast<int>(gPmCopies);
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (!gPmLock)
        return ENXIO;
    IOLockLock(gPmLock);
    err = phxPmRefresh();
    IOLockUnlock(gPmLock);
    return err;
}

static int phxpm_table_sysctl SYSCTL_HANDLER_ARGS {
    if (!gPmLock)
        return ENXIO;
    static uint8_t out[12 + kPmMax];
    IOLockLock(gPmLock);
    const uint32_t hdr[3] = { gPmVer, gPmSize, gPmCopies };
    memcpy(out, hdr, sizeof(hdr));
    memcpy(out + 12, gPmBuf, gPmSize);
    const size_t n = 12 + gPmSize;
    IOLockUnlock(gPmLock);
    return SYSCTL_OUT(req, out, n);
}

// build 59: the GFX clock. Linux smu_v14_0_0_set_soft_freq_limited_range: SetSoftMaxGfxClk (0x1B) with the MHz as the argument.
// The PM table showed the GFX at 2900 MHz / 1.11 V on an idle desktop, the APU at its 35 W slow limit and the CPU held at base.
static int gGfxMax;
static int phxsmu_features_sysctl SYSCTL_HANDLER_ARGS {
    PhxBringup *b = gBringup;
    if (!b) return ENXIO;
    uint32_t r0 = 0, lo = 0, r1 = 0, hi = 0;
    if (b->smuMessage(0x12, 0, &r0, &lo) != kIOReturnSuccess || r0 != 1) return EIO;
    if (b->smuMessage(0x12, 1, &r1, &hi) != kIOReturnSuccess || r1 != 1) return EIO;
    uint64_t v = (static_cast<uint64_t>(hi) << 32) | lo;
    return SYSCTL_OUT(req, &v, sizeof(v));
}

// build 60: GFX clock governor. The PMFW's own GFX DPM sees the command processor's fetcher as always busy (CPF_BUSY and
// GUI_ACTIVE stay 1 on an idle desktop, optimization96), so it runs the GFX at 2900 MHz / ~17 W and the APU at its power
// limit. Until that is fixed at the bring-up, the cap follows the real load: every tick samples whether a GFX or compute
// submission is still running (its fence not yet signalled); the share of busy ticks over the last ten picks the cap.
// Up fast (8/10 busy: top; 5/10: two steps, then a 30 ms hold), down slowly (one step after 300 ms at 2/10 or less).
static const uint32_t kGovMhz[] = {800, 1100, 1500, 2000, 2500, 2900};
static constexpr int kGovTop = 5;
static thread_call_t gGovCall;
static IOLock *gGovLock;
static volatile UInt32 gGovRunning;
static volatile UInt32 gGovPaused;
static int gGovOn = 0;   // build 61: off by default; optimization97 fixed the always-busy CPF, so the PMFW DPM works
static int gGovLevel = -1;
static uint32_t gGovHist, gGovLow, gGovHold, gGovIdle, gGovTicks;
static uint64_t gGovSamples, gGovBusy, gGovChanges, gGovFails, gGovAtLevel[6];

static IOReturn phxGfxCap(PhxBringup *b, uint32_t mhz) {
    uint32_t r = 0, after = 0;
    IOReturn rc = b->smuMessage(0x1B, mhz, &r, &after);
    if (rc == kIOReturnSuccess && r != 1)
        rc = kIOReturnError;
    return rc;
}

static bool phxGovSet(PhxBringup *b, int level) {
    if (phxGfxCap(b, kGovMhz[level]) != kIOReturnSuccess) {
        gGovFails++;
        return false;
    }
    if (level != gGovLevel)
        gGovChanges++;
    gGovLevel = level;
    return true;
}

static void phxGovReset(void) {
    gGovLevel = -1;
    gGovHist = gGovLow = gGovHold = gGovIdle = 0;
}

static void phxGovEntry(thread_call_param_t, thread_call_param_t) {
    if (!gGovRunning || gGovPaused || !gGovLock)
        return;
    IOLockLock(gGovLock);
    if (!gGovRunning || gGovPaused) {
        IOLockUnlock(gGovLock);
        return;
    }
    uint32_t periodMs = 100;
    PhxBringup *b = gBringup;
    if (gGovRunning && b && gGovOn && b->gpuReady() && !b->isSuspended()) {
        periodMs = 10;
        const bool busy = b->gpuBusyGfxCompute();
        gGovSamples++;
        if (busy)
            gGovBusy++;
        gGovHist = ((gGovHist << 1) | (busy ? 1u : 0u)) & 0x3FFu;
        int n = 0;
        for (uint32_t h = gGovHist; h; h &= h - 1)
            n++;
        int want = gGovLevel < 0 ? 2 : gGovLevel;
        if (gGovHold)
            gGovHold--;
        if (n >= 8) {
            want = kGovTop;
            gGovLow = 0;
        } else if (n >= 5) {
            if (!gGovHold && want < kGovTop) {
                want = want + 2 > kGovTop ? kGovTop : want + 2;
                gGovHold = 3;
            }
            gGovLow = 0;
        } else if (n <= 2) {
            if (++gGovLow >= 30) {
                gGovLow = 0;
                if (want > 0)
                    want--;
            }
        } else {
            gGovLow = 0;
        }
        // re-send the current cap every ~5 s as well: the PMFW may have dropped it (sleep, a reset of its limits)
        if (want != gGovLevel || ++gGovTicks >= 500) {
            gGovTicks = 0;
            phxGovSet(b, want);
        }
        if (gGovLevel >= 0)
            gGovAtLevel[gGovLevel]++;
        gGovIdle = n ? 0 : gGovIdle + 1;
        if (gGovLevel == 0 && gGovIdle >= 200)
            periodMs = 50;   // idle at the floor for 2 s: sample less often, the first busy tick goes back to 10 ms
        snprintf(gGovStatus, sizeof(gGovStatus),
                 "on | cap %u MHz | busy %d/10 | ticks %llu busy %llu | changes %llu fails %llu | at 800..2900: %llu %llu %llu %llu %llu %llu",
                 gGovLevel >= 0 ? kGovMhz[gGovLevel] : 0u, n, gGovSamples, gGovBusy, gGovChanges, gGovFails,
                 gGovAtLevel[0], gGovAtLevel[1], gGovAtLevel[2], gGovAtLevel[3], gGovAtLevel[4], gGovAtLevel[5]);
    } else if (!gGovOn) {
        snprintf(gGovStatus, sizeof(gGovStatus), "off | changes %llu fails %llu", gGovChanges, gGovFails);
    }
    if (gGovRunning && !gGovPaused && gGovCall != nullptr) {
        uint64_t deadline = 0;
        clock_interval_to_deadline(periodMs, kMillisecondScale, &deadline);
        thread_call_enter_delayed(gGovCall, deadline);
    }
    IOLockUnlock(gGovLock);
}

static void phxGovStart(void) {
    if (gGovRunning)
        return;
    if (!gGovLock)
        gGovLock = IOLockAlloc();
    if (!gGovLock)
        return;
    gGovCall = thread_call_allocate(phxGovEntry, nullptr);
    if (!gGovCall)
        return;
    phxGovReset();
    gGovPaused = 0;
    gGovRunning = 1;
    uint64_t deadline = 0;
    clock_interval_to_deadline(1000, kMillisecondScale, &deadline);
    thread_call_enter_delayed(gGovCall, deadline);
    IOLog("PhxBringup: build 61 GFX clock governor scheduled (off until debug.phxgfx_gov=1)\n");
}

static void phxGovStop(void) {
    if (!gGovRunning && !gGovLock)
        return;
    thread_call_t govCall = nullptr;
    if (gGovLock) {
        IOLockLock(gGovLock);
        gGovRunning = 0;
        gGovPaused = 1;
        govCall = gGovCall;
        gGovCall = nullptr;
        IOLockUnlock(gGovLock);
    } else {
        gGovRunning = 0;
        gGovPaused = 1;
        govCall = gGovCall;
        gGovCall = nullptr;
    }
    if (govCall) {
        thread_call_cancel_wait(govCall);
        thread_call_free(govCall);
    }
    if (gGovLock) {
        IOLockLock(gGovLock);
        if (gGovOn && gGovLevel >= 0 && gBringup)
            phxGfxCap(gBringup, 2900u);
        else if (!gGovOn && gGfxMax == 0 && gBringup && !gBringup->isSuspended()) {
            const int curAutoMax = __atomic_load_n(&gDvfsGfxMaxCur, __ATOMIC_ACQUIRE);
            if (curAutoMax != 0 && curAutoMax != 2900)
                phxGfxCap(gBringup, 2900u);
        }
        __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
        phxGovReset();
        IOLockUnlock(gGovLock);
    }
}

static int phxgfx_gov_sysctl SYSCTL_HANDLER_ARGS {
    int val = gGovOn;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val != 0 && val != 1)
        return EINVAL;
    if (!gGovLock)
        return ENXIO;
    IOLockLock(gGovLock);
    const bool was = gGovOn;
    gGovOn = val;
    phxGovReset();
    if (was && !val && gBringup) {
        phxGfxCap(gBringup, 2900u);
        __atomic_store_n(&gDvfsGfxMaxCur, 2900, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
    }
    if (val) {
        gGfxMax = 0;
        __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
    }
    IOLockUnlock(gGovLock);
    return 0;
}

static int phxgfx_max_sysctl SYSCTL_HANDLER_ARGS {
    int val = gGfxMax;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val != 0 && (val < 400 || val > 2900))
        return EINVAL;
    PhxBringup *b = gBringup;
    if (!b) return ENXIO;
    if (gGovLock)
        IOLockLock(gGovLock);
    gGovOn = 0;   // a manual cap wins until debug.phxgfx_gov=1
    phxGovReset();
    __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
    const uint32_t mhz = val ? static_cast<uint32_t>(val) : 2900u;
    uint32_t r = 0, after = 0;
    IOReturn rc = b->smuMessage(0x1B, mhz, &r, &after);
    const bool smuOk = (rc == kIOReturnSuccess && r == 1u);
    if (smuOk) {
        gGfxMax = val;
        if (val == 0)
            __atomic_store_n(&gDvfsGfxMaxCur, 2900, __ATOMIC_RELEASE);
    }
    if (gGovLock)
        IOLockUnlock(gGovLock);
    snprintf(gGfxStatus, sizeof(gGfxStatus), "SetSoftMaxGfxClk %u MHz -> IOReturn 0x%x, response 0x%x, arg 0x%x", mhz, rc, r, after);
    IOLog("PhxBringup: build 60 %s (governor off)\n", gGfxStatus);
    if (!smuOk)
        return EIO;
    if (val == 0 && __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) != 0 &&
        __atomic_load_n(&gDvfsTier3Active, __ATOMIC_ACQUIRE) != 0)
        phxBoostSyncGfxMin();
    return 0;
}

static void phxBoostSyncGfxMin(void) {
    if (!gPowerRunning || gPowerPaused || !gGfxMinLock)
        return;
    PhxBringup *bringup = gBringup;
    if (!bringup || !bringup->gpuReady() || bringup->isSuspended())
        return;
    IOLockLock(gGfxMinLock);
    if (!gPowerRunning || gPowerPaused || gGfxMinPaused || bringup->isSuspended()) {
        IOLockUnlock(gGfxMinLock);
        return;
    }
    const int manualMhz = __atomic_load_n(&gGfxMinManual, __ATOMIC_ACQUIRE);
    if (manualMhz != 0) {
        if (__atomic_load_n(&gBoostGfxCur, __ATOMIC_ACQUIRE) != manualMhz &&
            !__atomic_load_n(&gBoostGfxDisabled, __ATOMIC_ACQUIRE)) {
            uint32_t smuResp = 0;
            uint32_t smuArgAfter = 0;
            const IOReturn smuRc = bringup->smuMessage(PHX_PPSMC_SetSoftMinGfxclk,
                                                       static_cast<uint32_t>(manualMhz),
                                                       &smuResp, &smuArgAfter);
            if (smuRc == kIOReturnSuccess && smuResp == 1u) {
                __atomic_store_n(&gBoostGfxCur, manualMhz, __ATOMIC_RELEASE);
            } else {
                const int errCode = (smuRc != kIOReturnSuccess) ? static_cast<int>(smuRc)
                                                                 : static_cast<int>(smuResp ? smuResp : 0xFFu);
                __atomic_store_n(&gBoostGfxErr, errCode, __ATOMIC_RELEASE);
                __atomic_store_n(&gBoostGfxDisabled, 1, __ATOMIC_RELEASE);
                if (!gBoostGfxLoggedErr) {
                    gBoostGfxLoggedErr = 1;
                    IOLog("PhxBringup: SetSoftMinGfxclk(%d MHz) failed (rc=0x%x resp=0x%x arg=0x%x); auto 0x09 disabled\n",
                          manualMhz, smuRc, smuResp, smuArgAfter);
                }
            }
        }
        IOLockUnlock(gGfxMinLock);
    } else if (__atomic_load_n(&gBoostGfxDisabled, __ATOMIC_ACQUIRE)) {
        IOLockUnlock(gGfxMinLock);
    } else {
        const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
        const int currentMhz = __atomic_load_n(&gBoostGfxCur, __ATOMIC_ACQUIRE);
        int wantMhz = 0;
        if (dvfsAuto != 0) {
            const int activeTier = phxDvfsActiveTier();
            const int ecMode = phxDvfsEffectiveMode();
            int tierMin = phxDvfsTargetGfxMin(activeTier, ecMode);
            const int boostTarget = __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE);
            if (boostTarget != 1600 && (activeTier == 1 || activeTier == 2))
                tierMin = (boostTarget >= 600) ? boostTarget : 600;
            if (tierMin > 600) {
                wantMhz = tierMin;
            } else if (currentMhz > 600) {
                wantMhz = 600;
            }
        } else {
            const int boostTarget = __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE);
            const bool boostOn = __atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0;
            if (boostOn && boostTarget >= 600) {
                wantMhz = boostTarget;
            } else if (currentMhz > 600) {
                wantMhz = 600;
            }
        }
        if (wantMhz != 0 && wantMhz != currentMhz) {
            uint32_t smuResp = 0;
            uint32_t smuArgAfter = 0;
            const IOReturn smuRc = bringup->smuMessage(PHX_PPSMC_SetSoftMinGfxclk,
                                                       static_cast<uint32_t>(wantMhz),
                                                       &smuResp, &smuArgAfter);
            if (smuRc == kIOReturnSuccess && smuResp == 1u) {
                __atomic_store_n(&gBoostGfxCur, wantMhz, __ATOMIC_RELEASE);
            } else {
                const int errCode = (smuRc != kIOReturnSuccess) ? static_cast<int>(smuRc)
                                                                 : static_cast<int>(smuResp ? smuResp : 0xFFu);
                __atomic_store_n(&gBoostGfxErr, errCode, __ATOMIC_RELEASE);
                __atomic_store_n(&gBoostGfxDisabled, 1, __ATOMIC_RELEASE);
                if (!gBoostGfxLoggedErr) {
                    gBoostGfxLoggedErr = 1;
                    IOLog("PhxBringup: SetSoftMinGfxclk(%d MHz) failed (rc=0x%x resp=0x%x arg=0x%x); auto 0x09 disabled\n",
                          wantMhz, smuRc, smuResp, smuArgAfter);
                }
            }
        }
        IOLockUnlock(gGfxMinLock);
    }
    if (!gGovLock || gPowerPaused || gGovPaused || bringup->isSuspended())
        return;
    IOLockLock(gGovLock);
    if (gPowerRunning && !gPowerPaused && !gGovPaused && !bringup->isSuspended()) {
        if (gGovOn != 0 || gGfxMax != 0) {
            __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
        } else {
            const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
            const int activeTier = phxDvfsActiveTier();
            const int ecMode = phxDvfsEffectiveMode();
            const int wantMaxMhz = (dvfsAuto != 0) ? phxDvfsTargetGfxMax(activeTier, ecMode) : 2900;
            const int curAutoMax = __atomic_load_n(&gDvfsGfxMaxCur, __ATOMIC_ACQUIRE);
            const int needRestore = __atomic_load_n(&gDvfsGfxMaxNeedRestore, __ATOMIC_ACQUIRE);
            const bool needSendMax = (wantMaxMhz < 2900 && wantMaxMhz != curAutoMax) ||
                                     (wantMaxMhz == 2900 && (needRestore != 0 || (curAutoMax != 0 && curAutoMax != 2900)));
            if (needSendMax) {
                if (phxGfxCap(bringup, static_cast<uint32_t>(wantMaxMhz)) == kIOReturnSuccess) {
                    __atomic_store_n(&gDvfsGfxMaxCur, wantMaxMhz, __ATOMIC_RELEASE);
                    __atomic_store_n(&gDvfsGfxMaxNeedRestore, 0, __ATOMIC_RELEASE);
                }
            }
        }
    }
    IOLockUnlock(gGovLock);
}

static int phxgfx_min_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gGfxMinManual, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal != 0 && (reqVal < 600 || reqVal > 2900))
        return EINVAL;
    PhxBringup *bringup = gBringup;
    if (!bringup)
        return ENXIO;
    if (bringup->isSuspended())
        return EAGAIN;
    const uint32_t targetMhz = reqVal ? static_cast<uint32_t>(reqVal) : 600u;
    uint32_t smuResp = 0;
    uint32_t smuArgAfter = 0;
    if (gGfxMinLock)
        IOLockLock(gGfxMinLock);
    const IOReturn smuRc = bringup->smuMessage(PHX_PPSMC_SetSoftMinGfxclk, targetMhz, &smuResp, &smuArgAfter);
    if (smuRc != kIOReturnSuccess || smuResp != 1u) {
        const int errCode = (smuRc != kIOReturnSuccess) ? static_cast<int>(smuRc)
                                                         : static_cast<int>(smuResp ? smuResp : 0xFFu);
        __atomic_store_n(&gBoostGfxErr, errCode, __ATOMIC_RELEASE);
        if (gGfxMinLock)
            IOLockUnlock(gGfxMinLock);
        IOLog("PhxBringup: manual SetSoftMinGfxclk(%u MHz) failed (rc=0x%x resp=0x%x arg=0x%x)\n",
              targetMhz, smuRc, smuResp, smuArgAfter);
        return EIO;
    }
    __atomic_store_n(&gGfxMinManual, reqVal, __ATOMIC_RELEASE);
    __atomic_store_n(&gBoostGfxCur, static_cast<int>(targetMhz), __ATOMIC_RELEASE);
    __atomic_store_n(&gBoostGfxErr, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&gBoostGfxDisabled, 0, __ATOMIC_RELEASE);
    gBoostGfxLoggedErr = 0;
    if (gGfxMinLock)
        IOLockUnlock(gGfxMinLock);
    if (reqVal == 0 && (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0 ||
                        __atomic_load_n(&gDvfsTier3Active, __ATOMIC_ACQUIRE) != 0))
        phxBoostSchedule();
    return 0;
}

static int phxboost_gfx_min_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal != 0 && (reqVal < 600 || reqVal > 2900))
        return EINVAL;
    __atomic_store_n(&gBoostGfxMin, reqVal, __ATOMIC_RELEASE);
    if (reqVal == 0 && __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) == 0 &&
        __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE) < 0) {
        if (gPowerLock) {
            IOLockLock(gPowerLock);
            __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
            if (gBoostExpireCall)
                thread_call_cancel(gBoostExpireCall);
            IOLockUnlock(gPowerLock);
        } else {
            __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
        }
        phxDvfsRecordTierTransition();
    }
    phxBoostSyncGfxMin();
    return 0;
}

static int phxboost_min_frames_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBoostMinFrames, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 3 || reqVal > 30)
        return EINVAL;
    __atomic_store_n(&gBoostMinFrames, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phxboost_min_wait_us_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBoostMinWaitUs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 0 || reqVal > 20000)
        return EINVAL;
    __atomic_store_n(&gBoostMinWaitUs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phxboost_hold_ms_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBoostHoldMs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 100 || reqVal > 3000)
        return EINVAL;
    __atomic_store_n(&gBoostHoldMs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phxboost_filter_sysctl SYSCTL_HANDLER_ARGS {
    char outBuf[256];
    const int activeNow = __atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE);
    const int gfxMinCfg = __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE);
    const int gfxCurMhz = __atomic_load_n(&gBoostGfxCur, __ATOMIC_ACQUIRE);
    const int boostEppCfg = __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE);
    const int minFramesCfg = __atomic_load_n(&gBoostMinFrames, __ATOMIC_ACQUIRE);
    const int minWaitUsCfg = __atomic_load_n(&gBoostMinWaitUs, __ATOMIC_ACQUIRE);
    const int holdMsCfg = __atomic_load_n(&gBoostHoldMs, __ATOMIC_ACQUIRE);
    const SInt64 filteredFps = __atomic_load_n(&gBoostFilteredFps, __ATOMIC_RELAXED);
    const SInt64 filteredWait = __atomic_load_n(&gBoostFilteredWait, __ATOMIC_RELAXED);
    const SInt64 pressureHits = __atomic_load_n(&gBoostPressureHits, __ATOMIC_RELAXED);
    int outLen = snprintf(
        outBuf, sizeof(outBuf),
        "build=%u active=%d gfx_min=%d gfx_cur=%d boost_epp=%d min_frames=%d min_wait_us=%d hold_ms=%d "
        "filtered_fps=%lld filtered_wait=%lld pressure_hits=%lld",
        PHX_KEXT_BUILD, activeNow, gfxMinCfg, gfxCurMhz, boostEppCfg,
        minFramesCfg, minWaitUsCfg, holdMsCfg,
        static_cast<long long>(filteredFps), static_cast<long long>(filteredWait),
        static_cast<long long>(pressureHits));
    if (outLen < 0)
        outLen = 0;
    if (outLen >= static_cast<int>(sizeof(outBuf)))
        outLen = static_cast<int>(sizeof(outBuf)) - 1;
    return SYSCTL_OUT(req, outBuf, static_cast<size_t>(outLen) + 1u);
}

static int phx_dvfs_status_sysctl SYSCTL_HANDLER_ARGS {
    char outBuf[320];
    const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
    const int activeTier = phxDvfsActiveTier();
    const int ecThm = gPhxEcThm;
    const int manualMin = __atomic_load_n(&gGfxMinManual, __ATOMIC_ACQUIRE);
    const int curMin = __atomic_load_n(&gBoostGfxCur, __ATOMIC_ACQUIRE);
    const int gfxMinShown = (manualMin > 0) ? manualMin : ((curMin > 0) ? curMin : 600);
    const int curAutoMax = __atomic_load_n(&gDvfsGfxMaxCur, __ATOMIC_ACQUIRE);
    int gfxMaxShown = 2900;
    if (gGfxMax > 0)
        gfxMaxShown = gGfxMax;
    else if (gGovOn != 0 && gGovLevel >= 0 && gGovLevel <= kGovTop)
        gfxMaxShown = static_cast<int>(kGovMhz[gGovLevel]);
    else if (curAutoMax > 0)
        gfxMaxShown = curAutoMax;
    const uint32_t eppNow = phxCppcEppNow();
    const uint32_t wsDwEma = __atomic_load_n(&gDvfsWsDwEma, __ATOMIC_ACQUIRE);
    const int tier2WaitUsCfg = __atomic_load_n(&gDvfsTier2WaitUs, __ATOMIC_ACQUIRE);
    const int tier2DwCfg = __atomic_load_n(&gDvfsTier2Dw, __ATOMIC_ACQUIRE);
    const SInt64 hitTier0 = __atomic_load_n(&gDvfsTierHits[0], __ATOMIC_RELAXED);
    const SInt64 hitTier1 = __atomic_load_n(&gDvfsTierHits[1], __ATOMIC_RELAXED);
    const SInt64 hitTier2 = __atomic_load_n(&gDvfsTierHits[2], __ATOMIC_RELAXED);
    const SInt64 hitTier3 = __atomic_load_n(&gDvfsTierHits[3], __ATOMIC_RELAXED);
    const SInt64 bar0Skips = __atomic_load_n(&gVcnBar0Skips, __ATOMIC_RELAXED);
    int outLen = snprintf(
        outBuf, sizeof(outBuf),
        "build=%u auto=%d tier=%d ec_thm=%d gfx_min=%d gfx_max=%d epp=%u ws_dw_ema=%u "
        "t2_wait_us=%d t2_dw=%d t0=%lld t1=%lld t2=%lld t3=%lld vcn_bar0_skips=%lld",
        PHX_KEXT_BUILD, dvfsAuto, activeTier, ecThm, gfxMinShown, gfxMaxShown,
        eppNow, wsDwEma, tier2WaitUsCfg, tier2DwCfg,
        static_cast<long long>(hitTier0), static_cast<long long>(hitTier1),
        static_cast<long long>(hitTier2), static_cast<long long>(hitTier3),
        static_cast<long long>(bar0Skips));
    if (outLen < 0)
        outLen = 0;
    if (outLen >= static_cast<int>(sizeof(outBuf)))
        outLen = static_cast<int>(sizeof(outBuf)) - 1;
    return SYSCTL_OUT(req, outBuf, static_cast<size_t>(outLen) + 1u);
}

static int phx_dvfs_t2_wait_us_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gDvfsTier2WaitUs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 500 || reqVal > 20000)
        return EINVAL;
    __atomic_store_n(&gDvfsTier2WaitUs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_dvfs_t2_dw_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gDvfsTier2Dw, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 200 || reqVal > 65536)
        return EINVAL;
    __atomic_store_n(&gDvfsTier2Dw, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_bg_inflight_cap_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBgInflightCap, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 0 || reqVal > 63)
        return EINVAL;
    __atomic_store_n(&gBgInflightCap, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_wait_spin_us_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gWaitSpinUs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 0 || reqVal > 10000)
        return EINVAL;
    __atomic_store_n(&gWaitSpinUs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_wait_sleep_us_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gWaitSleepUs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 0 || reqVal > 10000)
        return EINVAL;
    __atomic_store_n(&gWaitSleepUs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_bo_nc_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBoNcEnable, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal != 0 && reqVal != 1)
        return EINVAL;
    __atomic_store_n(&gBoNcEnable, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_wb_fence_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gWbFenceEnable, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal != 0 && reqVal != 1)
        return EINVAL;
    __atomic_store_n(&gWbFenceEnable, reqVal, __ATOMIC_RELEASE);
    if (PhxBringup *bringup = gBringup)
        bringup->applyWbFencePolicy();
    return 0;
}

static int phx_wb_fence_status_sysctl SYSCTL_HANDLER_ARGS {
    if (PhxBringup *bringup = gBringup)
        return bringup->wbFenceStatusDump(req);
    const char fallbackMsg[] = "offline";
    return SYSCTL_OUT(req, fallbackMsg, sizeof(fallbackMsg));
}

static int phx_vbl_gate_us_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gVblGateUs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 0 || reqVal > 20000)
        return EINVAL;
    __atomic_store_n(&gVblGateUs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phx_bg_hard_ms_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gBgHardMs, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal < 1 || reqVal > 50)
        return EINVAL;
    __atomic_store_n(&gBgHardMs, reqVal, __ATOMIC_RELEASE);
    return 0;
}

static int phxalib_sysctl SYSCTL_HANDLER_ARGS {
    int val = gAlibWant;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val < 0 || val > 5)
        return EINVAL;
    IOLock *powerLock = gPowerLock;
    if (!powerLock)
        return ENXIO;
    IOLockLock(powerLock);
    if (!gPowerRunning || gPowerPaused || gAlibCall == nullptr) {
        IOLockUnlock(powerLock);
        return ENXIO;
    }
    gAlibWant = val;
    thread_call_enter(gAlibCall);
    IOLockUnlock(powerLock);
    return 0;
}

static inline uint64_t phxRdmsr(uint32_t msr) {
    uint32_t lo = 0, hi = 0;
    __asm__ __volatile__("rdmsr" : "=a"(lo), "=d"(hi) : "c"(msr));
    return (static_cast<uint64_t>(hi) << 32) | lo;
}

static inline void phxWrmsr(uint32_t msr, uint64_t val) {
    uint32_t lo = static_cast<uint32_t>(val);
    uint32_t hi = static_cast<uint32_t>(val >> 32);
    __asm__ __volatile__("wrmsr" : : "c"(msr), "a"(lo), "d"(hi));
}

static inline uint64_t phxRdtsc(void) {
    uint32_t lo = 0, hi = 0;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi));
    return (static_cast<uint64_t>(hi) << 32) | lo;
}

static uint32_t phxReadCpuFamily(void) {
    uint32_t eaxVal = 1u;
    uint32_t ebxVal = 0u;
    uint32_t ecxVal = 0u;
    uint32_t edxVal = 0u;
    __asm__ __volatile__("cpuid" : "+a"(eaxVal), "=b"(ebxVal), "+c"(ecxVal), "=d"(edxVal));
    const uint32_t baseFamily = (eaxVal >> 8) & 0xFu;
    const uint32_t extFamily = (eaxVal >> 20) & 0xFFu;
    return (baseFamily == 0xFu) ? (baseFamily + extFamily) : baseFamily;
}

static uint32_t phxDecodePstateMhz(uint32_t cpuFamily, uint64_t pstateVal) {
    uint32_t decodedMhz = 0u;
    if (cpuFamily >= 0x1Au) {
        const uint32_t cpuFid = static_cast<uint32_t>(pstateVal & 0xFFFu);
        if (cpuFid > 0x0Fu)
            decodedMhz = cpuFid * 5u;
    } else if (cpuFamily >= 0x17u) {
        const uint32_t cpuFid = static_cast<uint32_t>(pstateVal & 0xFFu);
        const uint32_t cpuDfs = static_cast<uint32_t>((pstateVal >> 8) & 0x3Fu);
        if (cpuFid > 0x0Fu && cpuDfs > 0u)
            decodedMhz = (cpuFid * 200u) / cpuDfs;
    }
    return decodedMhz;
}

static uint32_t phxDetectNominalP0Mhz(uint32_t cpuFamily) {
    const uint64_t p0Def = phxRdmsr(0xC0010064u);
    uint32_t nominalMhz = 0u;
    if (p0Def & (1ull << 63))
        nominalMhz = phxDecodePstateMhz(cpuFamily, p0Def);
    if (nominalMhz < 400u || nominalMhz > 6500u)
        nominalMhz = 2000u;
    return nominalMhz;
}

static uint32_t phxDetectLogicalCpuCount(void) {
    uint32_t maxExt = 0x80000000u;
    uint32_t ebxVal = 0u;
    uint32_t ecxVal = 0u;
    uint32_t edxVal = 0u;
    __asm__ __volatile__("cpuid" : "+a"(maxExt), "=b"(ebxVal), "=c"(ecxVal), "=d"(edxVal));
    if (maxExt >= 0x80000008u) {
        uint32_t eaxLeaf = 0x80000008u;
        ebxVal = 0u;
        ecxVal = 0u;
        edxVal = 0u;
        __asm__ __volatile__("cpuid" : "+a"(eaxLeaf), "=b"(ebxVal), "=c"(ecxVal), "=d"(edxVal));
        const uint32_t logicalCount = (ecxVal & 0xFFu) + 1u;
        if (logicalCount > 0u && logicalCount <= kPhxMaxCpus)
            return logicalCount;
    }
    return 1u;
}

struct PhxRendezvousArg {
    bool applyPstate;
    bool restoreDefault;
    int curCppcOn;
    int curCppcMhz;
    uint32_t curCppcEpp;
    int curCpuMode;
    uint8_t acin;
    bool forceWriteCppc;
};

static void phxCpuRendezvousCb(void *opaque) {
    const PhxRendezvousArg *arg = static_cast<const PhxRendezvousArg *>(opaque);
    if (!arg)
        return;
    const int cid = cpu_number();
    if (cid < 0 || static_cast<uint32_t>(cid) >= kPhxMaxCpus)
        return;
    PhxCpuCoreTelemetry &c = gPhxCpu[cid];
    if (!c.present) {
        c.present = 1;
        OSIncrementAtomic(&gPhxCpuCount);
    }
    {
        uint32_t eax = 1u, ebx = 0u, ecx = 0u, edx = 0u;
        __asm__ __volatile__("cpuid" : "+a"(eax), "=b"(ebx), "+c"(ecx), "=d"(edx));
        c.apicId = ebx >> 24;
    }
    const uint32_t cpuFamily = phxReadCpuFamily();
    const uint32_t nominalMhz = phxDetectNominalP0Mhz(cpuFamily);
    if (cid == 0)
        __atomic_store_n(&gPhxNominalP0Mhz, nominalMhz, __ATOMIC_RELEASE);

    const uint64_t cap1  = phxRdmsr(0xC00102B0u);
    const uint64_t mperf = phxRdmsr(0x000000E7u);
    const uint64_t aperf = phxRdmsr(0x000000E8u);
    const uint64_t tsc   = phxRdtsc();
    const uint64_t pstat = phxRdmsr(0xC0010293u);
    uint64_t cppcEn      = phxRdmsr(0xC00102B1u);
    uint64_t cppcReq     = phxRdmsr(0xC00102B3u);

    if (arg->curCppcOn) {
        const uint32_t hiP  = static_cast<uint32_t>((cap1 >> 24) & 0xFFu);
        const uint32_t nomP = static_cast<uint32_t>((cap1 >> 16) & 0xFFu);
        const uint32_t lnlP = static_cast<uint32_t>((cap1 >> 8) & 0xFFu);
        if (hiP >= 0x40u && nomP >= 0x10u && lnlP != 0u && lnlP <= nomP && nomP <= hiP) {
            uint32_t des = hiP;
            const int mhz = arg->curCppcMhz;
            if (mhz < 0) {
                des = 0u;
            } else if (mhz > 0) {
                des = (static_cast<uint32_t>(mhz) * nomP + (nominalMhz / 2u)) / nominalMhz;
                if (des < lnlP) des = lnlP;
                if (des > hiP) des = hiP;
            }
            const uint64_t want = (static_cast<uint64_t>(arg->curCppcEpp) << 24) |
                                  (static_cast<uint64_t>(des) << 16) | (static_cast<uint64_t>(lnlP) << 8) | hiP;
            c.cppcWant = static_cast<uint32_t>(want);
            if (arg->forceWriteCppc || !(cppcEn & 1ull) || (cppcReq & 0xFFFFFFFFull) != want) {
                phxWrmsr(0xC00102B3u, want);
                if (!(cppcEn & 1ull))
                    phxWrmsr(0xC00102B1u, 1ull);
                phxWrmsr(0xC00102B3u, want);
                cppcEn  = phxRdmsr(0xC00102B1u);
                cppcReq = phxRdmsr(0xC00102B3u);
                OSIncrementAtomic(((cppcEn & 1ull) && (cppcReq & 0xFFFFFFFFull) == want) ? &gPhxCppcWrites : &gPhxCppcFails);
            }
        } else {
            c.cppcWant = 0u;
            OSIncrementAtomic(&gPhxCppcBadCap);
        }
    } else if ((cppcEn & 1ull) && (((cppcReq >> 16) & 0xFFu) < 0x80u)) {
        // Self-healing guard: if warm-reboot ever inherited CPPC_ENABLE=1 with DesPerf < 0x80, un-throttle immediately
        phxWrmsr(0xC00102B3u, 0x00FF80FFull);
        phxWrmsr(0xC00102B1u, 0ull);
        cppcEn  = phxRdmsr(0xC00102B1u);
        cppcReq = phxRdmsr(0xC00102B3u);
    }

    c.cap1        = cap1;
    c.cppcEn      = cppcEn;
    c.cppcReq     = cppcReq;
    c.lowestPerf  = static_cast<uint8_t>(cap1 & 0xFFu);
    c.nominalPerf = static_cast<uint8_t>((cap1 >> 16) & 0xFFu);
    c.highestPerf = static_cast<uint8_t>((cap1 >> 24) & 0xFFu);
    c.pstat       = pstat;
    c.fidMhz      = phxDecodePstateMhz(cpuFamily, pstat);

    const uint64_t dm = mperf - c.prevMperf;
    const uint64_t da = aperf - c.prevAperf;
    const uint64_t dt = tsc   - c.prevTsc;
    if (c.prevTsc != 0 && dt > 10000ull) {
        uint64_t permil = (dm * 1000ull) / dt;
        if (permil > 1000ull) permil = 1000ull;
        c.c0Permil = static_cast<uint32_t>(permil);
        uint64_t eff = (da * static_cast<uint64_t>(nominalMhz)) / dt;
        if (eff > 6500ull) eff = 6500ull;
        c.effMhz = static_cast<uint32_t>(eff);
    }
    if (c.prevMperf != 0 && dm > 1000ull) {
        uint64_t mhz = (da * static_cast<uint64_t>(nominalMhz)) / dm;
        if (mhz > 6500ull) mhz = 6500ull;
        c.aperfMhz = static_cast<uint32_t>(mhz);
        if (c.aperfMhz > c.peakMhz)
            c.peakMhz = c.aperfMhz;
        if (c.aperfMhz >= 200u && (c.minMhz == 0 || c.aperfMhz < c.minMhz))
            c.minMhz = c.aperfMhz;
    } else if (c.aperfMhz == 0) {
        c.aperfMhz = c.fidMhz ? c.fidMhz : nominalMhz;
    }
    c.prevMperf = mperf;
    c.prevAperf = aperf;
    c.prevTsc   = tsc;

    uint64_t hwcr = phxRdmsr(0xC0010015u);
    if (arg->curCppcOn) {
        if (hwcr & (1ull << 25)) {
            phxWrmsr(0xC0010015u, hwcr & ~(1ull << 25));
            hwcr = phxRdmsr(0xC0010015u);
        }
    } else if (arg->restoreDefault) {
        if (hwcr & (1ull << 25)) {
            phxWrmsr(0xC0010015u, hwcr & ~(1ull << 25));
            hwcr = phxRdmsr(0xC0010015u);
        }
        phxWrmsr(0xC0010062u, 0ull);
    } else if (arg->applyPstate && arg->curCpuMode >= 1 && arg->curCpuMode <= 3) {
        uint64_t targetPstate = 0ull; // 0=P0(2000MHz), 1=P1(1800MHz), 2=P2(1600MHz)
        bool disableBoost = false;
        if (arg->curCpuMode == 3) {
            // Mode 3 (Performance): all cores P0 + Turbo Boost ON (up to 5.0 GHz)
            targetPstate = 0ull;
            disableBoost = false;
        } else if (arg->curCpuMode == 2) {
            // Mode 2 (PowerSave): Turbo Boost OFF, step between P1 (1800MHz) and P2 (1600MHz)
            disableBoost = true;
            targetPstate = (c.c0Permil >= 150u) ? 1ull : 2ull;
        } else {
            // Mode 1 (AutoDynamic): per-core load-driven P-State & Turbo stepping
            if (arg->acin) {
                if (c.c0Permil >= 60u) {
                    targetPstate = 0ull;
                    disableBoost = false;
                } else if (c.c0Permil >= 20u) {
                    targetPstate = 1ull;
                    disableBoost = true;
                } else {
                    targetPstate = 2ull;
                    disableBoost = true;
                }
            } else {
                if (c.c0Permil >= 250u) {
                    targetPstate = 0ull;
                    disableBoost = false;
                } else if (c.c0Permil >= 100u) {
                    targetPstate = 0ull;
                    disableBoost = true;
                } else if (c.c0Permil >= 25u) {
                    targetPstate = 1ull;
                    disableBoost = true;
                } else {
                    targetPstate = 2ull;
                    disableBoost = true;
                }
            }
        }
        const uint64_t wantHwcr = disableBoost ? (hwcr | (1ull << 25)) : (hwcr & ~(1ull << 25));
        if (wantHwcr != hwcr) {
            phxWrmsr(0xC0010015u, wantHwcr);
            hwcr = phxRdmsr(0xC0010015u);
        }
        if (phxRdmsr(0xC0010062u) != targetPstate)
            phxWrmsr(0xC0010062u, targetPstate);
    }
    c.hwcr  = hwcr;
    c.pctl  = phxRdmsr(0xC0010062u) & 7ull;
    c.psCur = phxRdmsr(0xC0010063u) & 7ull;
}

static void phxCpuSampleAndApply(bool applyPstate, bool restoreDefault = false, bool forceRdv = false) {
    const uint8_t acin = (gLastAcin == 1) ? 1 : 0;
    if (gEramPtr) {
        const int rawThm = gEramPtr[0x3F];
        gPhxEcThm = (rawThm >= 0 && rawThm <= 2) ? rawThm : -1;
    }
    const int curCppcOn = gPhxCppcOn;
    const int curCppcMhz = gPhxCppcMhz;
    const uint32_t curCppcEpp = phxCppcEppNow();
    const int curCpuMode = gPhxCpuMode;
    const bool pstateNeedsApply = (curCppcOn == 0) && applyPstate &&
                                  (!gPhxPstateApplied || curCpuMode != gPhxAppliedCpuMode ||
                                   curCpuMode == 1 || curCpuMode == 2);
    const bool forceWriteCppc = (curCppcOn != 0) && gPhxCppcForceWrite;
    const bool needRdv = forceRdv || forceWriteCppc || restoreDefault || !gPhxRdvApplied ||
                         (curCppcOn != gPhxAppliedCppcOn) ||
                         (curCppcOn != 0 && (curCppcMhz != gPhxAppliedCppcMhz || curCppcEpp != gPhxAppliedCppcEpp)) ||
                         pstateNeedsApply;
    if (!needRdv)
        return;
    PhxRendezvousArg arg{
        applyPstate,
        restoreDefault,
        curCppcOn,
        curCppcMhz,
        curCppcEpp,
        curCpuMode,
        acin,
        forceWriteCppc
    };
    mp_rendezvous_no_intrs(phxCpuRendezvousCb, &arg);
    OSAddAtomic64(1, &gPhxCppcRdvCount);
    gPhxLastSampleAbs = mach_absolute_time();
    gPhxRdvApplied = true;
    gPhxAppliedCppcOn = curCppcOn;
    gPhxAppliedCppcMhz = curCppcMhz;
    gPhxAppliedCppcEpp = curCppcEpp;
    if (forceWriteCppc)
        gPhxCppcForceWrite = false;
    if (applyPstate || restoreDefault || curCpuMode == 0) {
        gPhxPstateApplied = true;
        gPhxAppliedCpuMode = curCpuMode;
    }
}

static IOService *phxFindAcpiHid(const char *hid) {
    OSDictionary *dict = IOService::nameMatching(hid);
    if (!dict)
        return nullptr;
    OSIterator *it = IOService::getMatchingServices(dict);
    dict->release();
    if (!it)
        return nullptr;
    IOService *svc = OSDynamicCast(IOService, it->getNextObject());
    if (svc)
        svc->retain();
    it->release();
    return svc;
}

static IOReturn phxEvalAcpiInt(IOService *dev, const char *method, uint32_t *outVal) {
    if (!dev || !method || !outVal)
        return kIOReturnBadArgument;
    void *const *vtbl = *reinterpret_cast<void *const *const *>(dev);
    AcadEvalInt32Fn fn = reinterpret_cast<AcadEvalInt32Fn>(vtbl[0x8d0 / sizeof(void *)]);
    return fn(dev, method, outVal, nullptr, 0, 0);
}

static bool phxBoostExpireCheckLocked(void) {
    if (!__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE))
        return false;
    const uint64_t nowAbs = mach_absolute_time();
    const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
    const int curUiTier = __atomic_load_n(&gDvfsUiTier, __ATOMIC_ACQUIRE);
    const uint64_t untilAbs = __atomic_load_n(&gBoostUntilAbs, __ATOMIC_ACQUIRE);
    if (dvfsAuto != 0 && curUiTier == 2) {
        const uint64_t tier2UntilAbs = __atomic_load_n(&gDvfsTier2UntilAbs, __ATOMIC_ACQUIRE);
        if (nowAbs < tier2UntilAbs) {
            if (gBoostExpireCall != nullptr)
                thread_call_enter_delayed(gBoostExpireCall, tier2UntilAbs);
            return false;
        }
        if (nowAbs < untilAbs) {
            __atomic_store_n(&gDvfsUiTier, 1, __ATOMIC_SEQ_CST);
            const uint64_t latestTier2Abs = __atomic_load_n(&gDvfsTier2UntilAbs, __ATOMIC_SEQ_CST);
            if (latestTier2Abs > nowAbs) {
                __atomic_store_n(&gDvfsUiTier, 2, __ATOMIC_SEQ_CST);
                if (gBoostExpireCall != nullptr)
                    thread_call_enter_delayed(gBoostExpireCall, latestTier2Abs);
                return false;
            }
            phxDvfsRecordTierTransition();
            if (gBoostExpireCall != nullptr)
                thread_call_enter_delayed(gBoostExpireCall, untilAbs);
            return true;
        }
    }
    if (nowAbs < untilAbs) {
        if (gBoostExpireCall != nullptr)
            thread_call_enter_delayed(gBoostExpireCall, untilAbs);
        return false;
    }
    __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&gBoostActive, 0, __ATOMIC_SEQ_CST);
    const uint64_t latestUntilAbs = __atomic_load_n(&gBoostUntilAbs, __ATOMIC_SEQ_CST);
    if (latestUntilAbs > nowAbs && phxBoostFeatureEnabled()) {
        const uint64_t latestTier2Abs = __atomic_load_n(&gDvfsTier2UntilAbs, __ATOMIC_SEQ_CST);
        const int restoreTier = (dvfsAuto != 0 && latestTier2Abs > nowAbs) ? 2 : 1;
        __atomic_store_n(&gDvfsUiTier, restoreTier, __ATOMIC_SEQ_CST);
        int expectedInactive = 0;
        if (__atomic_compare_exchange_n(&gBoostActive, &expectedInactive, 1, false,
                                        __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) {
            if (gBoostExpireCall != nullptr)
                thread_call_enter_delayed(gBoostExpireCall, (restoreTier == 2 && latestTier2Abs < latestUntilAbs) ? latestTier2Abs : latestUntilAbs);
        }
        phxDvfsRecordTierTransition();
        return false;
    }
    __atomic_store_n(&gDvfsWsDwEma, 0u, __ATOMIC_RELEASE);
    phxDvfsRecordTierTransition();
    return true;
}

static void phxPollEcAndNotify(bool forceNotify, bool forceRdv = false) {
    if (!gTongfangEcEnabled || !gEramPtr) {
        if (phxBoostExpireCheckLocked())
            phxBoostScheduleLocked();
        phxCpuSampleAndApply(gPhxCpuMode >= 1, false, forceRdv);
        return;
    }
    if (!gAcadService) gAcadService = phxFindAcpiHid("ACPI0003");
    if (!gLcbtService) gLcbtService = phxFindAcpiHid("PNP0C0A");
    if (gAcadService && !gAcadHooked)
        phxInstallAcadHook(gAcadService);

    const uint8_t r30  = gEramPtr[0x30];
    const uint8_t r80  = gEramPtr[0x80];
    const uint8_t acin = (r30 >> 6) & 1u;
    const uint8_t bacg = (r80 >> 2) & 1u;
    const uint16_t brm = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x83]) | (static_cast<uint32_t>(gEramPtr[0x84]) << 8));
    const uint16_t bcr = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x8A]) | (static_cast<uint32_t>(gEramPtr[0x8B]) << 8));
    const uint8_t discharging = (bcr & 0x8000u) ? 1u : 0u;

    const bool acChanged = (acin != gLastAcin);
    const bool stateChanged = acChanged || (bacg != gLastBacg) || (discharging != gLastDischarging) ||
                              (brm != gLastBrm && (gPowerTicks % 5 == 0));
    gLastAcin        = acin;
    gLastBacg        = bacg;
    gLastDischarging = discharging;
    gLastBrm         = brm;

    if (forceNotify || stateChanged || gPowerTicks <= 10 || gLastPsrRc != kIOReturnSuccess || gLastPsrVal != acin) {
        if (gAcadService && gAcadHooked) {
            uint32_t psr = 0;
            gLastPsrRc = phxEvalAcpiInt(gAcadService, "_PSR", &psr);
            if (gLastPsrRc == kIOReturnSuccess)
                gLastPsrVal = psr;
            gAcadService->messageClients(kIOACPIMessageDeviceNotification, reinterpret_cast<void *>(0x80));
        }
        if (gLcbtService) {
            gLcbtService->messageClients(kIOACPIMessageDeviceNotification, reinterpret_cast<void *>(0x80));
        }
        gAcpiNotifiesSent++;
    }

    if (phxBoostExpireCheckLocked())
        phxBoostScheduleLocked();

    // Sample telemetry on every tick; only write P-State MSRs when user enabled mode >= 1
    phxCpuSampleAndApply(gPhxCpuMode >= 1, false, forceRdv);
}

static void phxBoostApplyEntry(thread_call_param_t, thread_call_param_t) {
    if (!gPowerRunning || gPowerPaused || !gPowerLock)
        return;
    IOLockLock(gPowerLock);
    if (gPowerRunning && !gPowerPaused) {
        if (gPhxCppcOn)
            phxCpuSampleAndApply(false, false);
        if (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) && gBoostExpireCall != nullptr) {
            const uint64_t untilAbs = __atomic_load_n(&gBoostUntilAbs, __ATOMIC_ACQUIRE);
            uint64_t nextDeadline = untilAbs;
            if (__atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) != 0 &&
                __atomic_load_n(&gDvfsUiTier, __ATOMIC_ACQUIRE) == 2) {
                const uint64_t tier2UntilAbs = __atomic_load_n(&gDvfsTier2UntilAbs, __ATOMIC_ACQUIRE);
                if (tier2UntilAbs != 0ull && tier2UntilAbs < nextDeadline)
                    nextDeadline = tier2UntilAbs;
            }
            thread_call_enter_delayed(gBoostExpireCall, nextDeadline);
        }
    }
    IOLockUnlock(gPowerLock);
    phxBoostSyncGfxMin();
}

static void phxBoostExpireEntry(thread_call_param_t, thread_call_param_t) {
    if (!gPowerRunning || gPowerPaused || !gPowerLock)
        return;
    bool expiredNow = false;
    IOLockLock(gPowerLock);
    if (gPowerRunning && !gPowerPaused) {
        expiredNow = phxBoostExpireCheckLocked();
        if (expiredNow && gPhxCppcOn)
            phxCpuSampleAndApply(false, false);
    }
    IOLockUnlock(gPowerLock);
    if (expiredNow)
        phxBoostSyncGfxMin();
}

static void phxBoostScheduleLocked(void) {
    if (gPowerRunning && !gPowerPaused && gBoostApplyCall != nullptr)
        thread_call_enter(gBoostApplyCall);
}

static void phxBoostSchedule(void) {
    IOLock *powerLock = gPowerLock;
    if (!powerLock)
        return;
    IOLockLock(powerLock);
    phxBoostScheduleLocked();
    IOLockUnlock(powerLock);
}

static bool phxBoostNoteFrameLocked(uint64_t gpuWaitUs, bool tripleHitNow) {
    if (!gPowerRunning || gPowerPaused)
        return false;
    if (!phxBoostFeatureEnabled())
        return false;
    if (__atomic_exchange_n(&gBoostRingResetPending, 0, __ATOMIC_ACQ_REL) != 0) {
        gBoostRingCount = 0u;
        gBoostRingNext = 0u;
    }
    const uint64_t nowAbs = mach_absolute_time();
    uint64_t winAbs = 0;
    nanoseconds_to_absolutetime(100ull * 1000 * 1000, &winAbs);
    const uint32_t clampedWaitUs = (gpuWaitUs > 0xFFFFFFFFull) ? 0xFFFFFFFFu : static_cast<uint32_t>(gpuWaitUs);
    gBoostRing[gBoostRingNext].tsAbs = nowAbs;
    gBoostRing[gBoostRingNext].waitUs = clampedWaitUs;
    gBoostRing[gBoostRingNext].tripleHit = tripleHitNow ? 1u : 0u;
    gBoostRingNext = (gBoostRingNext + 1u) % kBoostRingCap;
    if (gBoostRingCount < kBoostRingCap)
        gBoostRingCount++;
    const int minFramesCfg = __atomic_load_n(&gBoostMinFrames, __ATOMIC_ACQUIRE);
    const uint32_t minFrames = (minFramesCfg >= 3) ? static_cast<uint32_t>(minFramesCfg) : 3u;
    const int minWaitUsCfg = __atomic_load_n(&gBoostMinWaitUs, __ATOMIC_ACQUIRE);
    const uint32_t minWaitUs = (minWaitUsCfg > 0) ? static_cast<uint32_t>(minWaitUsCfg) : 0u;
    const int tier2WaitUsCfg = __atomic_load_n(&gDvfsTier2WaitUs, __ATOMIC_ACQUIRE);
    const uint32_t tier2WaitUs = (tier2WaitUsCfg >= 500) ? static_cast<uint32_t>(tier2WaitUsCfg) : 500u;
    const int tier2DwCfg = __atomic_load_n(&gDvfsTier2Dw, __ATOMIC_ACQUIRE);
    const uint32_t tier2Dw = (tier2DwCfg >= 200) ? static_cast<uint32_t>(tier2DwCfg) : 200u;
    uint32_t winFrames = 0;
    bool winPressure = false;
    for (uint32_t offset = 0; offset < gBoostRingCount; offset++) {
        const uint32_t slotIdx = (gBoostRingNext + kBoostRingCap - 1u - offset) % kBoostRingCap;
        const PhxBoostFrameSample &sample = gBoostRing[slotIdx];
        if (nowAbs < sample.tsAbs || (nowAbs - sample.tsAbs) >= winAbs)
            break;
        winFrames++;
        if (minWaitUs == 0u || sample.waitUs >= minWaitUs || sample.tripleHit != 0u)
            winPressure = true;
    }
    if (winFrames < minFrames) {
        OSAddAtomic64(1, &gBoostFilteredFps);
        return false;
    }
    const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
    int wantUiTier = 0;
    if (dvfsAuto != 0) {
        const uint32_t wsDwEma = __atomic_load_n(&gDvfsWsDwEma, __ATOMIC_ACQUIRE);
        const bool heavyUi = (winFrames >= minFrames) &&
                             (tripleHitNow || clampedWaitUs >= tier2WaitUs || wsDwEma >= tier2Dw);
        if (heavyUi) {
            wantUiTier = 2;
        } else {
            const bool activeAlready = (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0);
            const bool framePressure = (minWaitUs == 0u) || (clampedWaitUs >= minWaitUs) || tripleHitNow;
            if (!activeAlready && !framePressure && !winPressure) {
                OSAddAtomic64(1, &gBoostFilteredWait);
                return false;
            }
            wantUiTier = 1;
        }
    } else {
        const bool fastTrigger = (winFrames >= minFrames) && (tripleHitNow || clampedWaitUs >= tier2WaitUs);
        if (!fastTrigger) {
            const bool framePressure = (minWaitUs == 0u) || (clampedWaitUs >= minWaitUs) || tripleHitNow;
            if (!framePressure && !winPressure) {
                OSAddAtomic64(1, &gBoostFilteredWait);
                return false;
            }
        }
        wantUiTier = 1;
    }
    OSAddAtomic64(1, &gBoostPressureHits);
    const int holdMsCfg = __atomic_load_n(&gBoostHoldMs, __ATOMIC_ACQUIRE);
    const uint64_t holdMs = (holdMsCfg >= 100) ? static_cast<uint64_t>(holdMsCfg) : 100ull;
    uint64_t holdAbs = 0;
    nanoseconds_to_absolutetime(holdMs * 1000ull * 1000ull, &holdAbs);
    __atomic_store_n(&gBoostUntilAbs, nowAbs + holdAbs, __ATOMIC_SEQ_CST);
    const int prevUiTier = __atomic_load_n(&gDvfsUiTier, __ATOMIC_ACQUIRE);
    int nextUiTier = wantUiTier;
    if (dvfsAuto != 0) {
        if (wantUiTier == 2) {
            __atomic_store_n(&gDvfsTier2UntilAbs, nowAbs + holdAbs, __ATOMIC_SEQ_CST);
        } else if (prevUiTier == 2 && nowAbs < __atomic_load_n(&gDvfsTier2UntilAbs, __ATOMIC_ACQUIRE)) {
            nextUiTier = 2;
        }
    }
    __atomic_store_n(&gDvfsUiTier, nextUiTier, __ATOMIC_SEQ_CST);
    int expectedInactive = 0;
    const bool newlyActive = __atomic_compare_exchange_n(&gBoostActive, &expectedInactive, 1, false,
                                                         __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    if (newlyActive) {
        const bool cppcBoostWanted = (dvfsAuto != 0)
                                         ? (gPhxCppcOn && gPhxCppcEpp < 0 && (phxDvfsEffectiveMode() != 2 || nextUiTier >= 2))
                                         : (gPhxCppcOn && gPhxCppcEpp < 0 && gPhxEcThm == 1 &&
                                            __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE) >= 0);
        if (cppcBoostWanted)
            OSAddAtomic64(1, &gPhxCppcBoostN);
    }
    phxDvfsRecordTierTransition();
    return newlyActive || (dvfsAuto != 0 && nextUiTier != prevUiTier);
}

static void phxDvfsPollEntry(thread_call_param_t, thread_call_param_t) {
    if (!gPowerRunning || gPowerPaused || !gPowerLock) {
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
        return;
    }
    const SInt64 deltaNonWsSub = __atomic_exchange_n(&gDvfsWinNonWsSubmits, 0, __ATOMIC_ACQ_REL);
    const SInt64 deltaNonWsDw = __atomic_exchange_n(&gDvfsWinNonWsDwords, 0, __ATOMIC_ACQ_REL);
    const SInt64 deltaWsSub = __atomic_exchange_n(&gDvfsWinWsSubmits, 0, __ATOMIC_ACQ_REL);
    const SInt64 deltaWsDw = __atomic_exchange_n(&gDvfsWinWsDwords, 0, __ATOMIC_ACQ_REL);
    PhxBringup *bringup = gBringup;
    const int32_t wsPid = __atomic_load_n(&gWsPid, __ATOMIC_ACQUIRE);
    bool wsBusyNow = false;
    bool nonWsBusyNow = false;
    bool computeNonWsBusy = false;
    const bool gpuAvail = (bringup != nullptr && bringup->gpuReady() && !bringup->isSuspended());
    if (gpuAvail && wsPid > 0)
        bringup->gpuBusySplit(wsPid, &wsBusyNow, &nonWsBusyNow, &computeNonWsBusy);
    bool stateChanged = false;
    IOLockLock(gPowerLock);
    const int dvfsAuto = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
    if (!gPowerRunning || gPowerPaused || dvfsAuto == 0 || !gpuAvail) {
        if (__atomic_exchange_n(&gDvfsTier3Active, 0, __ATOMIC_ACQ_REL) != 0)
            stateChanged = true;
        gDvfsNonWsBusyMask = 0u;
        gDvfsNonWsDomMask = 0u;
        gDvfsNonWsRunTicks = 0u;
        gDvfsPollIdleTicks = 0u;
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
        if (stateChanged) {
            phxDvfsRecordTierTransition();
            if (gPowerRunning && !gPowerPaused && gPhxCppcOn)
                phxCpuSampleAndApply(false, false);
        }
        IOLockUnlock(gPowerLock);
        if (stateChanged)
            phxBoostSyncGfxMin();
        return;
    }
    const bool nonWsTickBusy = computeNonWsBusy || (nonWsBusyNow && (!wsBusyNow || deltaNonWsDw >= deltaWsDw));
    const bool nonWsTickDom = computeNonWsBusy || (nonWsBusyNow && !wsBusyNow) ||
                              (deltaNonWsSub > 0 && (deltaNonWsDw > deltaWsDw || deltaNonWsSub > deltaWsSub));
    gDvfsNonWsBusyMask = ((gDvfsNonWsBusyMask << 1u) | (nonWsTickBusy ? 1u : 0u)) & 0xFFFFFu;
    gDvfsNonWsDomMask = ((gDvfsNonWsDomMask << 1u) | (nonWsTickDom ? 1u : 0u)) & 0xFFFFFu;
    const uint32_t busyBits = static_cast<uint32_t>(__builtin_popcount(gDvfsNonWsBusyMask));
    const uint32_t domBits = static_cast<uint32_t>(__builtin_popcount(gDvfsNonWsDomMask));
    if (nonWsTickBusy || nonWsTickDom) {
        if (gDvfsNonWsRunTicks < 1000u)
            gDvfsNonWsRunTicks++;
    } else if (busyBits < 6u && domBits < 6u) {
        gDvfsNonWsRunTicks = 0u;
    }
    const uint64_t nowAbs = mach_absolute_time();
    const int holdMsCfg = __atomic_load_n(&gBoostHoldMs, __ATOMIC_ACQUIRE);
    const uint64_t holdMsVal = (holdMsCfg >= 100) ? static_cast<uint64_t>(holdMsCfg) : 100ull;
    uint64_t holdAbs = 0;
    nanoseconds_to_absolutetime(holdMsVal * 1000ull * 1000ull, &holdAbs);
    const int curTier3 = __atomic_load_n(&gDvfsTier3Active, __ATOMIC_ACQUIRE);
    if (curTier3 == 0) {
        if (gDvfsNonWsRunTicks > 20u && busyBits >= 12u && domBits >= 14u) {
            __atomic_store_n(&gDvfsTier3UntilAbs, nowAbs + holdAbs, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsTier3Active, 1, __ATOMIC_RELEASE);
            stateChanged = true;
        }
    } else {
        if (nonWsTickBusy || (busyBits >= 6u && domBits >= 8u)) {
            __atomic_store_n(&gDvfsTier3UntilAbs, nowAbs + holdAbs, __ATOMIC_RELEASE);
        } else if (nowAbs >= __atomic_load_n(&gDvfsTier3UntilAbs, __ATOMIC_ACQUIRE)) {
            __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
            stateChanged = true;
        }
    }
    if (stateChanged) {
        phxDvfsRecordTierTransition();
        if (gPhxCppcOn)
            phxCpuSampleAndApply(false, false);
    }
    const int nextTier3 = __atomic_load_n(&gDvfsTier3Active, __ATOMIC_ACQUIRE);
    if (nextTier3 != 0 || nonWsTickBusy || deltaNonWsSub > 0) {
        gDvfsPollIdleTicks = 0u;
    } else {
        gDvfsPollIdleTicks++;
    }
    if (nextTier3 == 0 && gDvfsPollIdleTicks >= 20u) {
        gDvfsNonWsBusyMask = 0u;
        gDvfsNonWsDomMask = 0u;
        gDvfsNonWsRunTicks = 0u;
        gDvfsPollIdleTicks = 0u;
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_SEQ_CST);
        if (__atomic_load_n(&gDvfsWinNonWsSubmits, __ATOMIC_SEQ_CST) > 0 && gDvfsPollCall != nullptr) {
            int expectedIdle = 0;
            if (__atomic_compare_exchange_n(&gDvfsPollArmed, &expectedIdle, 1, false,
                                            __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                uint64_t pollDeadline = 0;
                clock_interval_to_deadline(50u, kMillisecondScale, &pollDeadline);
                thread_call_enter_delayed(gDvfsPollCall, pollDeadline);
            }
        }
    } else if (gDvfsPollCall != nullptr) {
        uint64_t pollDeadline = 0;
        clock_interval_to_deadline(50u, kMillisecondScale, &pollDeadline);
        thread_call_enter_delayed(gDvfsPollCall, pollDeadline);
    }
    IOLockUnlock(gPowerLock);
    if (stateChanged)
        phxBoostSyncGfxMin();
}

static void phxDvfsNoteSubmit(bool isGfx, bool isWs, uint32_t totalDw) {
    if (isWs) {
        OSAddAtomic64(1, &gDvfsWinWsSubmits);
        OSAddAtomic64(static_cast<SInt64>(totalDw), &gDvfsWinWsDwords);
        if (isGfx) {
            const uint64_t nowAbs = mach_absolute_time();
            const uint64_t prevAbs = __atomic_exchange_n(&gDvfsLastWsGfxAbs, nowAbs, __ATOMIC_ACQ_REL);
            static uint64_t staleGapAbs = 0;
            if (staleGapAbs == 0ull)
                nanoseconds_to_absolutetime(500ull * 1000ull * 1000ull, &staleGapAbs);
            uint32_t nextEma = totalDw;
            if (prevAbs != 0ull && nowAbs >= prevAbs && (nowAbs - prevAbs) < staleGapAbs) {
                const uint32_t prevEma = __atomic_load_n(&gDvfsWsDwEma, __ATOMIC_RELAXED);
                if (prevEma != 0u)
                    nextEma = static_cast<uint32_t>((static_cast<uint64_t>(prevEma) * 3ull + static_cast<uint64_t>(totalDw)) / 4ull);
            }
            __atomic_store_n(&gDvfsWsDwEma, nextEma, __ATOMIC_RELEASE);
        }
        return;
    }
    OSAddAtomic64(1, &gDvfsWinNonWsSubmits);
    OSAddAtomic64(static_cast<SInt64>(totalDw), &gDvfsWinNonWsDwords);
    __atomic_store_n(&gDvfsLastNonWsAbs, mach_absolute_time(), __ATOMIC_RELEASE);
    if (__atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) == 0 || !gPowerRunning || gPowerPaused)
        return;
    if (__atomic_load_n(&gDvfsPollArmed, __ATOMIC_ACQUIRE) != 0)
        return;
    IOLock *powerLock = __atomic_load_n(&gPowerLock, __ATOMIC_ACQUIRE);
    if (powerLock == nullptr)
        return;
    IOLockLock(powerLock);
    if (gPowerRunning && !gPowerPaused &&
        __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) != 0 &&
        gDvfsPollCall != nullptr &&
        __atomic_load_n(&gDvfsPollArmed, __ATOMIC_ACQUIRE) == 0) {
        __atomic_store_n(&gDvfsPollArmed, 1, __ATOMIC_RELEASE);
        uint64_t pollDeadline = 0;
        clock_interval_to_deadline(50u, kMillisecondScale, &pollDeadline);
        thread_call_enter_delayed(gDvfsPollCall, pollDeadline);
    }
    IOLockUnlock(powerLock);
}

static int phx_dvfs_auto_sysctl SYSCTL_HANDLER_ARGS {
    int reqVal = __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE);
    const int sysctlErr = sysctl_handle_int(oidp, &reqVal, 0, req);
    if (sysctlErr || !req->newptr)
        return sysctlErr;
    if (reqVal != 0 && reqVal != 1)
        return EINVAL;
    if (gPowerLock)
        IOLockLock(gPowerLock);
    __atomic_store_n(&gDvfsAuto, reqVal, __ATOMIC_RELEASE);
    if (reqVal == 0) {
        __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsTier2UntilAbs, 0ull, __ATOMIC_RELEASE);
        gDvfsNonWsBusyMask = 0u;
        gDvfsNonWsDomMask = 0u;
        gDvfsNonWsRunTicks = 0u;
        gDvfsPollIdleTicks = 0u;
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
        if (gDvfsPollCall != nullptr)
            thread_call_cancel(gDvfsPollCall);
        if (__atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE) == 0 &&
            __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE) < 0) {
            __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
            if (gBoostExpireCall != nullptr)
                thread_call_cancel(gBoostExpireCall);
        } else if (__atomic_load_n(&gDvfsUiTier, __ATOMIC_ACQUIRE) > 1) {
            __atomic_store_n(&gDvfsUiTier, (__atomic_load_n(&gBoostActive, __ATOMIC_ACQUIRE) != 0) ? 1 : 0, __ATOMIC_RELEASE);
        }
    }
    phxDvfsRecordTierTransition();
    if (gPowerRunning && !gPowerPaused && gPhxCppcOn)
        phxCpuSampleAndApply(false, false);
    if (gPowerLock)
        IOLockUnlock(gPowerLock);
    phxBoostSyncGfxMin();
    return 0;
}

static void phxPowerTimerEntry(thread_call_param_t, thread_call_param_t) {
    if (!gPowerRunning || gPowerPaused || !gPowerLock)
        return;
    IOLockLock(gPowerLock);
    if (gPowerRunning && !gPowerPaused) {
        gPowerTicks++;
        phxPollEcAndNotify(false);
        if (gPowerThreadCall != nullptr) {
            uint64_t deadline = 0;
            clock_interval_to_deadline(1000, kMillisecondScale, &deadline);
            thread_call_enter_delayed(gPowerThreadCall, deadline);
        }
    }
    IOLockUnlock(gPowerLock);
    phxBoostSyncGfxMin();
}

static void phxPowerSetPaused(bool paused) {
    if (paused) {
        bool didPause = false;
        if (gPowerLock) {
            IOLockLock(gPowerLock);
            if (!gPowerPaused) {
                gPowerPaused = 1;
                didPause = true;
            }
            gBoostActive = 0;
            __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsWsDwEma, 0u, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
            gDvfsNonWsBusyMask = 0u;
            gDvfsNonWsDomMask = 0u;
            gDvfsNonWsRunTicks = 0u;
            gDvfsPollIdleTicks = 0u;
            __atomic_store_n(&gBoostRingResetPending, 1, __ATOMIC_RELEASE);
            if (gBoostApplyCall)
                thread_call_cancel(gBoostApplyCall);
            if (gBoostExpireCall)
                thread_call_cancel(gBoostExpireCall);
            if (gDvfsPollCall)
                thread_call_cancel(gDvfsPollCall);
            if (gPowerThreadCall)
                thread_call_cancel(gPowerThreadCall);
            phxDvfsRecordTierTransition();
            IOLockUnlock(gPowerLock);
        } else {
            gBoostActive = 0;
            __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsWsDwEma, 0u, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
            gPowerPaused = 1;
        }
        if (gGfxMinLock) {
            IOLockLock(gGfxMinLock);
            gGfxMinPaused = 1;
            __atomic_store_n(&gBoostGfxCur, 0, __ATOMIC_RELEASE);
            IOLockUnlock(gGfxMinLock);
        } else {
            gGfxMinPaused = 1;
            __atomic_store_n(&gBoostGfxCur, 0, __ATOMIC_RELEASE);
        }
        if (gGovLock) {
            IOLockLock(gGovLock);
            gGovPaused = 1;
            const int curAutoMax = __atomic_load_n(&gDvfsGfxMaxCur, __ATOMIC_ACQUIRE);
            if (curAutoMax != 0 && curAutoMax != 2900)
                __atomic_store_n(&gDvfsGfxMaxNeedRestore, 1, __ATOMIC_RELEASE);
            __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
            if (gGovCall)
                thread_call_cancel(gGovCall);
            IOLockUnlock(gGovLock);
        } else {
            gGovPaused = 1;
            __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
        }
        if (didPause) {
            OSIncrementAtomic(&gPowerPauseCount);
            IOLog("PhxBringup: power & gov timers paused for sleep (%d)\n", static_cast<int>(gPowerPauseCount));
        }
    } else {
        bool didResume = false;
        if (gPowerLock) {
            IOLockLock(gPowerLock);
            if (gPowerPaused) {
                gPowerPaused = 0;
                gPhxRdvApplied = false;
                gPhxPstateApplied = false;
                gPhxAppliedCppcOn = -1;
                gPhxAppliedCppcEpp = 0xFFFFFFFFu;
                gPhxCppcForceWrite = true;
                didResume = true;
                if (gPowerRunning && gPowerThreadCall) {
                    uint64_t deadline = 0;
                    clock_interval_to_deadline(2000, kMillisecondScale, &deadline);
                    thread_call_enter_delayed(gPowerThreadCall, deadline);
                }
            }
            IOLockUnlock(gPowerLock);
        } else {
            gPowerPaused = 0;
            gPhxRdvApplied = false;
            gPhxPstateApplied = false;
            gPhxAppliedCppcOn = -1;
            gPhxAppliedCppcEpp = 0xFFFFFFFFu;
            gPhxCppcForceWrite = true;
        }
        if (gGfxMinLock) {
            IOLockLock(gGfxMinLock);
            gGfxMinPaused = 0;
            __atomic_store_n(&gBoostGfxCur, 0, __ATOMIC_RELEASE);
            IOLockUnlock(gGfxMinLock);
        } else {
            gGfxMinPaused = 0;
            __atomic_store_n(&gBoostGfxCur, 0, __ATOMIC_RELEASE);
        }
        if (gGovLock) {
            IOLockLock(gGovLock);
            if (gGovPaused) {
                gGovPaused = 0;
                __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
                if (gGovRunning && gGovCall) {
                    uint64_t deadline = 0;
                    clock_interval_to_deadline(1000, kMillisecondScale, &deadline);
                    thread_call_enter_delayed(gGovCall, deadline);
                }
            }
            IOLockUnlock(gGovLock);
        } else {
            gGovPaused = 0;
            __atomic_store_n(&gDvfsGfxMaxCur, 0, __ATOMIC_RELEASE);
        }
        if (didResume) {
            OSIncrementAtomic(&gPowerResumeCount);
            IOLog("PhxBringup: power & gov timers resumed after wake (%d)\n", static_cast<int>(gPowerResumeCount));
        }
    }
}

static void phxPowerStart(void) {
    if (gPowerRunning)
        return;
    gPowerLock = IOLockAlloc();
    if (!gGfxMinLock)
        gGfxMinLock = IOLockAlloc();
    gGfxMinPaused = 0;
    int tongfangArg = 0;
    gTongfangEcEnabled = PE_parse_boot_argn("-phxtongfangec", &tongfangArg, sizeof(tongfangArg)) != 0;
    if (gTongfangEcEnabled) {
        gEramDesc = IOMemoryDescriptor::withPhysicalAddress(kPhxEramPhys, kPhxEramLen, kIODirectionIn);
        if (gEramDesc) {
            gEramMap = gEramDesc->map();
            if (gEramMap) {
                gEramPtr = reinterpret_cast<const volatile uint8_t *>(gEramMap->getVirtualAddress());
                const int initThm = gEramPtr[0x3F];
                if (initThm >= 0 && initThm <= 2)
                    gPhxEcThm = initThm;
            }
        }
    }
    gPowerPaused = 0;
    gPowerRunning = 1;
    gPhxRdvApplied = false;
    gPhxPstateApplied = false;
    gPhxAppliedCppcOn = -1;
    gPhxAppliedCppcMhz = 0;
    gPhxAppliedCppcEpp = 0xFFFFFFFFu;
    gPhxAppliedCpuMode = -1;
    gAlibCall = thread_call_allocate(phxAlibEntry, nullptr);
    gBoostApplyCall = thread_call_allocate(phxBoostApplyEntry, nullptr);
    gBoostExpireCall = thread_call_allocate(phxBoostExpireEntry, nullptr);
    gDvfsPollCall = thread_call_allocate(phxDvfsPollEntry, nullptr);
    if (!gPmLock) gPmLock = IOLockAlloc();
    gPowerThreadCall = thread_call_allocate(phxPowerTimerEntry, nullptr);
    if (gPowerThreadCall) {
        uint64_t deadline = 0;
        clock_interval_to_deadline(2000, kMillisecondScale, &deadline);
        thread_call_enter_delayed(gPowerThreadCall, deadline);
    }
    IOLog("PhxBringup: build %u power & P-State engine scheduled (tongfang_ec=%s, eram=%s)\n",
          PHX_KEXT_BUILD, gTongfangEcEnabled ? "enabled" : "disabled", gEramPtr ? "mapped" : "unmapped");
    phxGovStart();
}

static void phxPowerStop(void) {
    if (!gPowerRunning && !gPowerLock)
        return;
    thread_call_t alibCall = nullptr;
    thread_call_t boostCall = nullptr;
    thread_call_t expireCall = nullptr;
    thread_call_t dvfsPollCall = nullptr;
    thread_call_t powerCall = nullptr;
    if (gPowerLock) {
        IOLockLock(gPowerLock);
        gPowerRunning = 0;
        gPowerPaused = 1;
        __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
        alibCall = gAlibCall;
        gAlibCall = nullptr;
        boostCall = gBoostApplyCall;
        gBoostApplyCall = nullptr;
        expireCall = gBoostExpireCall;
        gBoostExpireCall = nullptr;
        dvfsPollCall = gDvfsPollCall;
        gDvfsPollCall = nullptr;
        powerCall = gPowerThreadCall;
        gPowerThreadCall = nullptr;
        IOLockUnlock(gPowerLock);
    } else {
        gPowerRunning = 0;
        gPowerPaused = 1;
        __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsTier3Active, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsPollArmed, 0, __ATOMIC_RELEASE);
        alibCall = gAlibCall;
        gAlibCall = nullptr;
        boostCall = gBoostApplyCall;
        gBoostApplyCall = nullptr;
        expireCall = gBoostExpireCall;
        gBoostExpireCall = nullptr;
        dvfsPollCall = gDvfsPollCall;
        gDvfsPollCall = nullptr;
        powerCall = gPowerThreadCall;
        gPowerThreadCall = nullptr;
    }
    phxGovStop();
    if (alibCall) {
        thread_call_cancel_wait(alibCall);
        thread_call_free(alibCall);
    }
    if (boostCall) {
        thread_call_cancel_wait(boostCall);
        thread_call_free(boostCall);
    }
    if (expireCall) {
        thread_call_cancel_wait(expireCall);
        thread_call_free(expireCall);
    }
    if (dvfsPollCall) {
        thread_call_cancel_wait(dvfsPollCall);
        thread_call_free(dvfsPollCall);
    }
    if (powerCall) {
        thread_call_cancel_wait(powerCall);
        thread_call_free(powerCall);
    }
    if (gPmLock) {
        IOLockLock(gPmLock);
        OSSafeReleaseNULL(gPmMap);
        OSSafeReleaseNULL(gPmDesc);
        gPmVer = 0;
        IOLockUnlock(gPmLock);
    }
    if (gGfxMinLock) {
        IOLockLock(gGfxMinLock);
        gGfxMinPaused = 1;
        PhxBringup *bringup = gBringup;
        if (bringup && !bringup->isSuspended() && __atomic_load_n(&gBoostGfxCur, __ATOMIC_ACQUIRE) > 600) {
            uint32_t smuResp = 0;
            uint32_t smuArgAfter = 0;
            bringup->smuMessage(PHX_PPSMC_SetSoftMinGfxclk, 600u, &smuResp, &smuArgAfter);
        }
        __atomic_store_n(&gBoostGfxCur, 0, __ATOMIC_RELEASE);
        IOLockUnlock(gGfxMinLock);
        IOLockFree(gGfxMinLock);
        gGfxMinLock = nullptr;
    }
    if (gPowerLock) {
        IOLockLock(gPowerLock);
        phxRemoveAcadHook();
        IOLockUnlock(gPowerLock);
        IOLockFree(gPowerLock);
        gPowerLock = nullptr;
    } else {
        phxRemoveAcadHook();
    }
    OSSafeReleaseNULL(gAcadService);
    OSSafeReleaseNULL(gLcbtService);
    gEramPtr = nullptr;
    gTongfangEcEnabled = false;
    OSSafeReleaseNULL(gEramMap);
    OSSafeReleaseNULL(gEramDesc);
}

static int phxcpu_mode_sysctl SYSCTL_HANDLER_ARGS {
    int val = gPhxCpuMode;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val < 0 || val > 3)
        return EINVAL;
    if (gPowerLock) IOLockLock(gPowerLock);
    const int prev = gPhxCpuMode;
    gPhxCpuMode = val;
    if (val == 0 && prev != 0)
        phxCpuSampleAndApply(false, true, true);
    else
        phxCpuSampleAndApply(val >= 1, false, true);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return 0;
}

static int phxcpu_epp_sysctl SYSCTL_HANDLER_ARGS {
    int val = gPhxCpuEppOverride;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val < -1 || val > 255)
        return EINVAL;
    if (gPowerLock) IOLockLock(gPowerLock);
    gPhxCpuEppOverride = val;
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return 0;
}

static int phxpower_sysctl SYSCTL_HANDLER_ARGS {
    if (gPowerLock) IOLockLock(gPowerLock);
    if (gPowerRunning && !gPowerPaused) {
        const bool wantFreshRdv = (req->oldptr != 0);
        uint64_t elapsedNs = 0;
        absolutetime_to_nanoseconds(mach_absolute_time() - gPhxLastSampleAbs, &elapsedNs);
        if (elapsedNs >= 50ull * 1000 * 1000) {
            if (gEramPtr)
                phxPollEcAndNotify(false, wantFreshRdv);
            else if (wantFreshRdv || !gPhxRdvApplied)
                phxCpuSampleAndApply(false, false, true);
        } else if (wantFreshRdv || !gPhxRdvApplied) {
            phxCpuSampleAndApply(false, false, true);
        }
    }

    uint8_t r30 = 0, r80 = 0, r3f = 0, ecTemp = 0;
    uint16_t bfcRaw = 0, brmRaw = 0, bdcRaw = 0, bvlMv = 0, bcrRaw = 0, cycles = 0;
    if (gEramPtr) {
        r30    = gEramPtr[0x30];
        r3f    = gEramPtr[0x3F];
        r80    = gEramPtr[0x80];
        bfcRaw = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x81]) | (static_cast<uint32_t>(gEramPtr[0x82]) << 8));
        brmRaw = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x83]) | (static_cast<uint32_t>(gEramPtr[0x84]) << 8));
        bdcRaw = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x85]) | (static_cast<uint32_t>(gEramPtr[0x86]) << 8));
        bvlMv  = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x88]) | (static_cast<uint32_t>(gEramPtr[0x89]) << 8));
        bcrRaw = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x8A]) | (static_cast<uint32_t>(gEramPtr[0x8B]) << 8));
        cycles = static_cast<uint16_t>(static_cast<uint32_t>(gEramPtr[0x8E]) | (static_cast<uint32_t>(gEramPtr[0x8F]) << 8));
        ecTemp = gEramPtr[0xFE];
    }
    const uint32_t acin = (r30 >> 6) & 1u;
    const uint32_t bacg = (r80 >> 2) & 1u;
    const bool discharging = (bcrRaw & 0x8000u) != 0;
    const uint32_t currMagRaw = discharging ? (~bcrRaw & 0x7FFFu) : bcrRaw;
    const int32_t signedMa = discharging ? -static_cast<int32_t>(currMagRaw) : static_cast<int32_t>(currMagRaw);
    const uint32_t mwatts = (currMagRaw * static_cast<uint32_t>(bvlMv)) / 1000u;
    const uint32_t pct = bfcRaw ? (static_cast<uint32_t>(brmRaw) * 100u + bfcRaw / 2u) / bfcRaw : 0u;
    const bool charging = !discharging && (currMagRaw > 0 || bacg != 0);
    const bool full = acin && !charging && pct >= 99u;

    uint32_t z5SumMhz = 0, z5EffSum = 0, z5MaxMhz = 0, z5FidMax = 0, z5C0Sum = 0, z5Cnt = 0;
    uint32_t z5cSumMhz = 0, z5cEffSum = 0, z5cMaxMhz = 0, z5cFidMax = 0, z5cC0Sum = 0, z5cCnt = 0;
    uint32_t z5First = kPhxMaxCpus, z5Last = 0;
    uint32_t z5cFirst = kPhxMaxCpus, z5cLast = 0;
    uint32_t obsMin = 0, obsMax = 0;
    uint32_t p0Cnt = 0, p1Cnt = 0, p2Cnt = 0, boostCnt = 0;
    uint32_t presentCnt = 0;
    uint32_t minHiPerf = 0xFFu;
    uint32_t maxHiPerf = 0u;
    for (uint32_t cpuIdx = 0; cpuIdx < kPhxMaxCpus; cpuIdx++) {
        const PhxCpuCoreTelemetry &coreInfo = gPhxCpu[cpuIdx];
        if (!coreInfo.present) continue;
        presentCnt++;
        if (coreInfo.highestPerf && coreInfo.highestPerf < minHiPerf) minHiPerf = coreInfo.highestPerf;
        if (coreInfo.highestPerf > maxHiPerf) maxHiPerf = coreInfo.highestPerf;
    }
    const bool isHybridTopo = (maxHiPerf > minHiPerf + 16u);
    for (uint32_t cpuIdx = 0; cpuIdx < kPhxMaxCpus; cpuIdx++) {
        const PhxCpuCoreTelemetry &coreInfo = gPhxCpu[cpuIdx];
        if (!coreInfo.present) continue;
        if (coreInfo.minMhz && (!obsMin || coreInfo.minMhz < obsMin)) obsMin = coreInfo.minMhz;
        if (coreInfo.peakMhz > obsMax) obsMax = coreInfo.peakMhz;
        if (coreInfo.pctl == 0) p0Cnt++;
        else if (coreInfo.pctl == 1) p1Cnt++;
        else p2Cnt++;
        if (!(coreInfo.hwcr & (1ull << 25))) boostCnt++;
        const bool isPerfCore = !isHybridTopo || (coreInfo.highestPerf > minHiPerf + 8u);
        if (isPerfCore) {
            if (cpuIdx < z5First) z5First = cpuIdx;
            z5Last = cpuIdx;
            z5SumMhz += coreInfo.aperfMhz;
            z5EffSum += coreInfo.effMhz;
            if (coreInfo.aperfMhz > z5MaxMhz) z5MaxMhz = coreInfo.aperfMhz;
            if (coreInfo.fidMhz > z5FidMax) z5FidMax = coreInfo.fidMhz;
            z5C0Sum += coreInfo.c0Permil;
            z5Cnt++;
        } else {
            if (cpuIdx < z5cFirst) z5cFirst = cpuIdx;
            z5cLast = cpuIdx;
            z5cSumMhz += coreInfo.aperfMhz;
            z5cEffSum += coreInfo.effMhz;
            if (coreInfo.aperfMhz > z5cMaxMhz) z5cMaxMhz = coreInfo.aperfMhz;
            if (coreInfo.fidMhz > z5cFidMax) z5cFidMax = coreInfo.fidMhz;
            z5cC0Sum += coreInfo.c0Permil;
            z5cCnt++;
        }
    }
    const uint32_t totalThreads = presentCnt ? presentCnt : phxDetectLogicalCpuCount();
    const uint32_t nomP0Mhz = __atomic_load_n(&gPhxNominalP0Mhz, __ATOMIC_ACQUIRE);
    const char *const modeNames[4] = { "native_ro", "auto_pstate", "powersave", "performance" };
    const PhxCpuCoreTelemetry &c0 = gPhxCpu[0];

    char b[1800];
    int n = 0;
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n),
                  "power: ac_in=%u state=%s pct=%u%% cap=%u/%umAh(design=%u) volt=%umV curr=%dmA(%s%u.%02uW) "
                  "cycles=%u ec_temp=%uC thm_mode=%u acad_hook=%u(hits=%u) psr_rc=0x%x psr_val=%u notifies=%u\n",
                  acin, charging ? "charging" : (full ? "charged_on_ac" : (acin ? "on_ac" : "discharging")),
                  pct, (unsigned)brmRaw, (unsigned)bfcRaw, (unsigned)bdcRaw, (unsigned)bvlMv,
                  (int)signedMa, discharging ? "-" : "+", mwatts / 1000u, (mwatts % 1000u) / 10u,
                  (unsigned)cycles, (unsigned)ecTemp, (unsigned)r3f,
                  (unsigned)gAcadHooked, (unsigned)gPsrHookHits,
                  (unsigned)gLastPsrRc, (unsigned)gLastPsrVal, (unsigned)gAcpiNotifiesSent);
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n),
                  "cpu: mode=%d(%s) p0_nom=%uMHz pstates(P0/P1/P2)=%u/%u/%u boost_cores=%u/%u cppc_en=%u range_seen=%u..%uMHz | "
                  "perf(%u..%u): c0_clk=%uMHz(max=%u,fid=%u) eff=%uMHz c0=%u.%u%% | "
                  "compact(%u..%u): c0_clk=%uMHz(max=%u,fid=%u) eff=%uMHz c0=%u.%u%%\n",
                  gPhxCpuMode, modeNames[gPhxCpuMode & 3], nomP0Mhz, p0Cnt, p1Cnt, p2Cnt, boostCnt, totalThreads,
                  (unsigned)(c0.cppcEn & 1u), obsMin, obsMax,
                  z5Cnt ? z5First : 0u, z5Cnt ? z5Last : 0u,
                  z5Cnt ? z5SumMhz / z5Cnt : 0u, z5MaxMhz, z5FidMax, z5Cnt ? z5EffSum / z5Cnt : 0u,
                  z5Cnt ? (z5C0Sum / z5Cnt) / 10u : 0u, z5Cnt ? (z5C0Sum / z5Cnt) % 10u : 0u,
                  z5cCnt ? z5cFirst : 0u, z5cCnt ? z5cLast : 0u,
                  z5cCnt ? z5cSumMhz / z5cCnt : 0u, z5cMaxMhz, z5cFidMax, z5cCnt ? z5cEffSum / z5cCnt : 0u,
                  z5cCnt ? (z5cC0Sum / z5cCnt) / 10u : 0u, z5cCnt ? (z5cC0Sum / z5cCnt) % 10u : 0u);
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), "cores_mhz:");
    for (uint32_t cpuIdx = 0; cpuIdx < kPhxMaxCpus && n < (int)sizeof(b) - 48; cpuIdx++) {
        if (!gPhxCpu[cpuIdx].present) continue;
        n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), " c%u=%u(P%llu)", cpuIdx,
                      gPhxCpu[cpuIdx].aperfMhz, (unsigned long long)gPhxCpu[cpuIdx].pctl);
    }
    n += snprintf(b + n, sizeof(b) - static_cast<size_t>(n), "\n");
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return SYSCTL_OUT(req, b, static_cast<size_t>(n) + 1);
}

static char gCppcBuf[8192];

static int phxcppc_sysctl SYSCTL_HANDLER_ARGS {
    if (gPowerLock) IOLockLock(gPowerLock);
    if (gPowerRunning && !gPowerPaused && (req->oldptr != 0 || !gPhxRdvApplied))
        phxCpuSampleAndApply(false, false, true);
    uint64_t elapsedNs = 0;
    absolutetime_to_nanoseconds(mach_absolute_time() - gPhxLastSampleAbs, &elapsedNs);
    char *const b = gCppcBuf;
    const int cap = static_cast<int>(sizeof(gCppcBuf));
    int n = snprintf(b, cap,
                     "cppc: build=%u mode=%d sample_age_ms=%llu cores_seen=%d on=%d mhz=%d epp=%d epp_now=%u ec_thm=%d cpu_mode=%d writes=%d fails=%d badcap=%d boost_epp=%d boost_on=%d boost_n=%lld | cap1=[31:24]highest [23:16]nominal [15:8]lowest_nonlinear [7:0]lowest; "
                     "req=[31:24]epp [23:16]des [15:8]min [7:0]max; cpb_dis=HWCR bit 25\n",
                     PHX_KEXT_BUILD, gPhxCpuMode, (unsigned long long)(elapsedNs / 1000000ull), (int)gPhxCpuCount,
                     (int)gPhxCppcOn, (int)gPhxCppcMhz, (int)gPhxCppcEpp, phxCppcEppNow(), (int)gPhxEcThm, gPhxCpuMode, (int)gPhxCppcWrites, (int)gPhxCppcFails, (int)gPhxCppcBadCap,
                     (int)gPhxCppcBoostEpp, (int)gBoostActive, (long long)gPhxCppcBoostN);
    for (uint32_t i = 0; i < kPhxMaxCpus && n < cap - 320; i++) {
        const PhxCpuCoreTelemetry &c = gPhxCpu[i];
        if (!c.present) continue;
        n += snprintf(b + n, static_cast<size_t>(cap - n),
                      "c%u apic=%u cap1=0x%08llx hi=%u nom=%u lnl=%u lo=%u req=0x%08llx max=%u min=%u des=%u epp=%u "
                      "en=0x%llx want=0x%08x cpb_dis=%u pstat=0x%llx fid=%u pctl=%llu pscur=%llu mhz=%u peak=%u c0=%u.%u%%\n",
                      i, c.apicId, (unsigned long long)(c.cap1 & 0xFFFFFFFFull),
                      (unsigned)((c.cap1 >> 24) & 0xFFu), (unsigned)((c.cap1 >> 16) & 0xFFu),
                      (unsigned)((c.cap1 >> 8) & 0xFFu), (unsigned)(c.cap1 & 0xFFu),
                      (unsigned long long)(c.cppcReq & 0xFFFFFFFFull),
                      (unsigned)(c.cppcReq & 0xFFu), (unsigned)((c.cppcReq >> 8) & 0xFFu),
                      (unsigned)((c.cppcReq >> 16) & 0xFFu), (unsigned)((c.cppcReq >> 24) & 0xFFu),
                      (unsigned long long)c.cppcEn, c.cppcWant, (unsigned)((c.hwcr >> 25) & 1u),
                      (unsigned long long)c.pstat, c.fidMhz, (unsigned long long)c.pctl, (unsigned long long)c.psCur,
                      c.aperfMhz, c.peakMhz, c.c0Permil / 10u, c.c0Permil % 10u);
    }
    if (n >= cap) n = cap - 1;
    const int rc = SYSCTL_OUT(req, b, static_cast<size_t>(n) + 1);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return rc;
}

static int phxcppc_enable_sysctl SYSCTL_HANDLER_ARGS {
    int val = gPhxCppcOn;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val == 0)
        return gPhxCppcOn ? EBUSY : 0;
    if (val != 1)
        return EINVAL;
    if (gPowerLock) IOLockLock(gPowerLock);
    if (!gPhxCppcOn) {
        gPhxCppcWrites = 0;
        gPhxCppcFails = 0;
        gPhxCppcBadCap = 0;
        gPhxCppcOn = 1;
        gPhxCppcForceWrite = true;
        IOLog("PhxBringup: build %u CPPC enable requested by root, mhz=%d\n", PHX_KEXT_BUILD, (int)gPhxCppcMhz);
    }
    phxCpuSampleAndApply(false, false, true);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return 0;
}

static int phxcppc_mhz_sysctl SYSCTL_HANDLER_ARGS {
    int val = gPhxCppcMhz;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val != 0 && val != -1 && (val < 400 || val > 6000))
        return EINVAL;
    if (gPowerLock) IOLockLock(gPowerLock);
    gPhxCppcMhz = val;
    if (gPhxCppcOn)
        phxCpuSampleAndApply(false, false, true);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return 0;
}

static int phxcppc_epp_sysctl SYSCTL_HANDLER_ARGS {
    int val = gPhxCppcEpp;
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val < -1 || val > 255)
        return EINVAL;
    if (gPowerLock) IOLockLock(gPowerLock);
    gPhxCppcEpp = val;
    if (gPhxCppcOn)
        phxCpuSampleAndApply(false, false, true);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    return 0;
}

static int phxcppc_boost_epp_sysctl SYSCTL_HANDLER_ARGS {
    int val = __atomic_load_n(&gPhxCppcBoostEpp, __ATOMIC_ACQUIRE);
    int err = sysctl_handle_int(oidp, &val, 0, req);
    if (err || !req->newptr)
        return err;
    if (val < -1 || val > 127)
        return EINVAL;
    bool syncGfxAfter = false;
    if (gPowerLock) IOLockLock(gPowerLock);
    __atomic_store_n(&gPhxCppcBoostEpp, val, __ATOMIC_RELEASE);
    if (val < 0 && __atomic_load_n(&gDvfsAuto, __ATOMIC_ACQUIRE) == 0 &&
        __atomic_load_n(&gBoostGfxMin, __ATOMIC_ACQUIRE) == 0) {
        __atomic_store_n(&gBoostActive, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&gDvfsUiTier, 0, __ATOMIC_RELEASE);
        if (gBoostExpireCall)
            thread_call_cancel(gBoostExpireCall);
        phxDvfsRecordTierTransition();
        syncGfxAfter = true;
    }
    if (gPhxCppcOn)
        phxCpuSampleAndApply(false, false, true);
    if (gPowerLock) IOLockUnlock(gPowerLock);
    if (syncGfxAfter)
        phxBoostSyncGfxMin();
    return 0;
}

