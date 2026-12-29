#!/bin/bash
set -u

SUDO_CMD=""
[ "$(id -u)" = 0 ] || SUDO_CMD=sudo
GPU_HOME="${STRIXARC_HOME:-${PHXBOOT_GPU_DIR:-/Users/Shared/gpu}}"
PHXCTL_BIN="${GPU_HOME}/phxctl/phxctl"
FWPLAN_BIN="${GPU_HOME}/phxctl/fwplan"
FW_DIR="${GPU_HOME}/fw"

run_phxctl() {
    ${SUDO_CMD} "${PHXCTL_BIN}" "$@"
}

die() {
    echo "STOP: $*"
    ${SUDO_CMD} killall shutdown 2>/dev/null
    exit 1
}

extract_status() {
    sed -n 's/.*status \(0x[0-9a-fA-F]*\).*/\1/p'
}

read_kprop() {
    ioreg -rc PhxBringup -d1 | sed -n "s/.*\"$1\" = \([0-9][0-9a-fA-Fx]*\).*/\1/p" | head -1
}

CHIP="${CHIP:-$(ioreg -rc PhxBringup -d1 | sed -n 's/.*"phx-chip" = "\(.*\)".*/\1/p' | head -1)}"
CHIP="${CHIP:-phoenix}"
echo "== chip: ${CHIP} =="
case "${CHIP}" in
    phoenix|strix-point|krackan) ;;
    *) echo "unknown chip ${CHIP}"; exit 1 ;;
esac

PSP_RING=0x1100000
KEXT_BUILD="$(read_kprop phx-build)"
if [ "${CHIP}" = "strix-point" ] || [ "${CHIP}" = "krackan" ]; then
    if [ -n "${KEXT_BUILD}" ] && [ "${KEXT_BUILD}" -ge 37 ] 2>/dev/null; then
        PSP_RING=0x3000000
    fi
fi
echo "== PSP ring at ${PSP_RING} =="
PSP_RESP=$((PSP_RING + 0x4000 + 864))

if ioreg -rc NMXAccel -d0 2>/dev/null | grep -q NMXAccel && [ "${BRINGUP_FORCE:-0}" != 1 ]; then
    echo "STOP: GPU is already active this boot (NMXAccel running). Reboot first"
    exit 1
fi

echo "== watchdog: reboot in 3 min unless cancelled =="
${SUDO_CMD} bash -c 'nohup shutdown -r +3 >/dev/null 2>&1 &'
run_phxctl psp destroy >/dev/null 2>&1
run_phxctl psp create "${PSP_RING}" >/dev/null

load_fw_entry() {
    run_phxctl loadfw "$@" 2>&1 | grep loadfw >> "${GPU_HOME}/fwaddr.log"
}
: > "${GPU_HOME}/fwaddr.log"

FB_MC="$(read_kprop phx-fb-mc-base)"
FB_SIZE="$(read_kprop phx-fb-size)"
FB_PHYS="$(read_kprop phx-fb-phys)"
KEXT_TMR_OFF="$(read_kprop phx-vram-tmr-off)"
KEXT_TMR_SIZE="$(read_kprop phx-vram-tmr-size)"
FB_MC_EFF="${FB_MC:-0x8000000000}"
TOC_MC=$((FB_MC_EFF + 0x04000000))
TOC_LO=$(printf '0x%x' $((TOC_MC & 0xFFFFFFFF)))
TOC_HI=$(printf '0x%x' $((TOC_MC >> 32)))

if [ "${CHIP}" = "strix-point" ] || [ "${CHIP}" = "krackan" ]; then
    FW_TOC=psp_14_0_0_toc.bin
    FW_GC=gc_11_5_0
    FW_SDMA=sdma_6_1_0.bin
    if [ "${CHIP}" = "krackan" ]; then
        FW_TOC=psp_14_0_4_toc.bin
        FW_GC=gc_11_5_2
        FW_SDMA=sdma_6_1_2.bin
    fi
    run_phxctl stage "${FW_DIR}/${FW_TOC}" 256 2304 0x0 >/dev/null
    toc_res="$(run_phxctl raw 0x20 "${TOC_LO}" "${TOC_HI}" 0x900 0 0 0)"
    [ "$(echo "${toc_res}" | extract_status)" = "0x00000000" ] || die "LOAD_TOC: ${toc_res}"
    TMR_SIZE="$(run_phxctl vram "${PSP_RESP}" 8 | awk '/vram\+/{print "0x"$6; exit}')"
    echo "LOAD_TOC ok, PSP requests TMR of ${TMR_SIZE:-?} bytes"
    if [ "${STRIX_TMR:-1}" != 0 ]; then
        [ -n "${FB_MC}" ] && [ -n "${FB_SIZE}" ] && [ -n "${FB_PHYS}" ] && [ $((FB_SIZE)) -ge $((0x20000000)) ] || \
            die "missing FB layout from PhxBringup (mc=${FB_MC} size=${FB_SIZE} phys=${FB_PHYS})"
        if [ -z "${TMR_SIZE}" ] || [ $((TMR_SIZE)) -eq 0 ] || [ $((TMR_SIZE)) -gt $((0x10000000)) ]; then
            echo "note: implausible tmr_size '${TMR_SIZE}', using 0x8900000"
            TMR_SIZE=0x8900000
        fi
        if [ -n "${KEXT_TMR_SIZE}" ] && [ $((KEXT_TMR_SIZE)) -gt $((TMR_SIZE)) ] && [ $((KEXT_TMR_SIZE)) -le $((0x10000000)) ]; then
            TMR_SIZE="${KEXT_TMR_SIZE}"
        fi
        TMR_SIZE=$(( (TMR_SIZE + 0xFFFFF) & ~0xFFFFF ))
        TMR_OFF=0
        if [ -n "${KEXT_TMR_OFF}" ] && [ $((KEXT_TMR_OFF)) -ge $((0x08000000)) ] && [ $((KEXT_TMR_OFF + TMR_SIZE)) -le $((FB_SIZE)) ]; then
            TMR_OFF=$((KEXT_TMR_OFF))
        elif [ $((FB_SIZE)) -ge $((0x40000000)) ]; then
            TMR_OFF=$((FB_SIZE - 0x20000000))
        elif [ $((FB_SIZE)) -gt $((TMR_SIZE + 0x200000)) ]; then
            TMR_OFF=$(( (FB_SIZE - 0x200000 - TMR_SIZE) & ~0x1FFFFF ))
        fi
        [ $((TMR_OFF + TMR_SIZE)) -le $((FB_SIZE)) ] && [ $((TMR_OFF)) -ge $((0x08000000)) ] || die "TMR does not fit VRAM"
        TMR_MC=$((FB_MC + TMR_OFF))
        TMR_PA=$((FB_PHYS + TMR_OFF))
        printf 'TMR: vram+0x%x size 0x%x  mc 0x%x  system pa 0x%x\n' "${TMR_OFF}" "${TMR_SIZE}" "${TMR_MC}" "${TMR_PA}"
        tmr_res="$(run_phxctl raw 0x5 \
            "$(printf '0x%x' $((TMR_MC & 0xFFFFFFFF)))" \
            "$(printf '0x%x' $((TMR_MC >> 32)))" \
            "$(printf '0x%x' "${TMR_SIZE}")" \
            0x2 \
            "$(printf '0x%x' $((TMR_PA & 0xFFFFFFFF)))" \
            "$(printf '0x%x' $((TMR_PA >> 32)))")"
        echo "SETUP_TMR: ${tmr_res}"
        [ "$(echo "${tmr_res}" | extract_status)" = "0x00000000" ] || die "SETUP_TMR refused"
        printf '%s %s %s %s\n' "${TMR_MC}" "${TMR_SIZE}" "${TMR_OFF}" "${TMR_PA}" > "${GPU_HOME}/tmr.txt"
    else
        echo "STRIX_TMR=0: skipping SETUP_TMR"
        : > "${GPU_HOME}/tmr.txt"
    fi
    echo "== load firmware (fwplan) =="
    lookup_slot() {
        case "$1" in
            2) echo 0x000000 0x100000 ;;
            1) echo 0x100000 0x100000 ;;
            4) echo 0x200000 0x100000 ;;
            8) echo 0x300000 0x80000 ;;
            71) echo 0x380000 0x40000 ;;
            72) echo 0x3C0000 0x40000 ;;
            33) echo 0x400000 0x40000 ;;
            34) echo 0x440000 0x40000 ;;
            81) echo 0x480000 0x40000 ;;
            82) echo 0x4C0000 0x40000 ;;
            68) echo 0x500000 0x100000 ;;
            69) echo 0x600000 0x100000 ;;
            20) echo 0x700000 0x20000 ;;
            21) echo 0x720000 0xE0000 ;;
            26) echo 0x800000 0x40000 ;;
            48) echo 0x840000 0x40000 ;;
            25) echo 0x880000 0x80000 ;;
            *) return 1 ;;
        esac
    }
    fw_plan="$("${FWPLAN_BIN}" "${FW_DIR}" "${FW_GC}" "${FW_SDMA}")" || { echo "fwplan failed"; exit 1; }
    while read -r fw_file fw_off fw_size fw_type; do
        case "${fw_file}" in \#*|"") continue ;; esac
        slot_pair="$(lookup_slot "${fw_type}")" || { echo "no fw_buf slot for type ${fw_type} (${fw_file})"; exit 1; }
        slot_off="${slot_pair%% *}"
        slot_cap="${slot_pair#* }"
        [ $((fw_size)) -le $((slot_cap)) ] || { echo "${fw_file} type ${fw_type}: ${fw_size} bytes exceed slot ${slot_off}"; exit 1; }
        load_fw_entry "${FW_DIR}/${fw_file}" "${fw_off}" "${fw_size}" "${fw_type}" "${slot_off}"
    done <<< "${fw_plan}"
    sed 's/^loadfw [^ ]*\/fw\//  /' "${GPU_HOME}/fwaddr.log"
    bad_cnt="$(grep -vc 'status 0x00000000' "${GPU_HOME}/fwaddr.log")"
    [ "$(wc -l < "${GPU_HOME}/fwaddr.log")" -ge 17 ] || die "only $(wc -l < "${GPU_HOME}/fwaddr.log") of 17 LOAD_IP_FW done"
    [ "${bad_cnt}" = 0 ] || echo "WARNING: ${bad_cnt} LOAD_IP_FW command(s) failed"
else
    run_phxctl stage "${FW_DIR}/psp_13_0_4_toc.bin" 256 2304 0x0 >/dev/null
    run_phxctl raw 0x20 "${TOC_LO}" "${TOC_HI}" 0x900 0 0 0 >/dev/null
    PHX_TMR_MC=$((FB_MC_EFF + 0x08000000))
    PHX_TMR_PA=$(( ${FB_PHYS:-0x6A0000000} + 0x0C000000 ))
    run_phxctl raw 0x5 \
        "$(printf '0x%x' $((PHX_TMR_MC & 0xFFFFFFFF)))" \
        "$(printf '0x%x' $((PHX_TMR_MC >> 32)))" \
        0x4000000 0x2 \
        "$(printf '0x%x' $((PHX_TMR_PA & 0xFFFFFFFF)))" \
        "$(printf '0x%x' $((PHX_TMR_PA >> 32)))" >/dev/null
    echo "== load firmware =="
    load_fw_entry "${FW_DIR}/gc_11_0_1_pfp.bin" 256 263168 2 0x000000
    load_fw_entry "${FW_DIR}/gc_11_0_1_me.bin"  256 263168 1 0x100000
    load_fw_entry "${FW_DIR}/gc_11_0_1_mec.bin" 256 267008 4 0x200000
    load_fw_entry "${FW_DIR}/sdma_6_0_1.bin"    256 17408 71 0x380000
    load_fw_entry "${FW_DIR}/sdma_6_0_1.bin"    17664 16896 72 0x3C0000
    load_fw_entry "${FW_DIR}/gc_11_0_1_mes_2.bin" 256 135648 33 0x400000
    load_fw_entry "${FW_DIR}/gc_11_0_1_mes_2.bin" 135904 131072 34 0x440000
    load_fw_entry "${FW_DIR}/gc_11_0_1_mes1.bin" 256 104272 81 0x480000
    load_fw_entry "${FW_DIR}/gc_11_0_1_mes1.bin" 104528 131072 82 0x4C0000
    load_fw_entry "${FW_DIR}/gc_11_0_1_imu.bin" 256 66048 68 0x500000
    load_fw_entry "${FW_DIR}/gc_11_0_1_imu.bin" 66304 66048 69 0x600000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 25344 2560 20 0x700000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 27904 21104 21 0x720000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 49008 66048 26 0x800000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 115056 33280 48 0x840000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 148336 8704 25 0x880000
    load_fw_entry "${FW_DIR}/gc_11_0_1_rlc.bin" 256 25088 8 0x300000
fi

echo "== AUTOLOAD_RLC =="
run_phxctl autoload
echo "== SMU 0x3, 0x2, EnableGfxImu(param=1) =="
run_phxctl smu 0x3 0 | tail -1
run_phxctl smu 0x2 0 | tail -1
run_phxctl smu 0x16 1 | tail -1

regval() {
    local target=$(($2)) reg_key="" reg_val="" reg_rest=""
    while read -r reg_key reg_val reg_rest; do
        reg_key=${reg_key%:}
        [ -z "${reg_rest:-}" ] || continue
        case "${reg_key}" in 0x*|0X*) ;; *) continue ;; esac
        case "${reg_key#0[xX]}" in ""|*[!0-9a-fA-F]*) continue ;; esac
        case "${reg_val}" in 0x*|0X*) ;; *) continue ;; esac
        case "${reg_val#0[xX]}" in ""|*[!0-9a-fA-F]*) continue ;; esac
        if [ $((reg_key)) -eq "${target}" ]; then
            printf '%s\n' "${reg_val}"
            return 0
        fi
    done <<< "$1"
    return 1
}

regs_ready() {
    local reg_key="" reg_val="" reg_rest="" r_ee7e="" r_21a0="" r_2004="" r_263e=""
    while read -r reg_key reg_val reg_rest; do
        reg_key=${reg_key%:}
        [ -z "${reg_rest:-}" ] || continue
        case "${reg_key}" in 0x*|0X*) ;; *) continue ;; esac
        case "${reg_key#0[xX]}" in ""|*[!0-9a-fA-F]*) continue ;; esac
        case "${reg_val}" in 0x*|0X*) ;; *) continue ;; esac
        case "${reg_val#0[xX]}" in ""|*[!0-9a-fA-F]*) continue ;; esac
        case $((reg_key)) in
            $((0xee7e))) r_ee7e="${reg_val}" ;;
            $((0x21a0))) r_21a0="${reg_val}" ;;
            $((0x2004))) r_2004="${reg_val}" ;;
            $((0x263e))) r_263e="${reg_val}" ;;
        esac
    done <<< "$1"
    [ -n "${r_2004}" ] && [ $((r_2004)) -ne 0 ] && [ $((r_2004)) -ne $((0xffffffff)) ] \
    && [ -n "${r_263e}" ] && [ $((r_263e)) -ne 0 ] && [ $((r_263e)) -ne $((0xffffffff)) ] \
    && [ -n "${r_ee7e}" ] && [ $((r_ee7e)) -ne 0 ] && [ $((r_ee7e)) -ne $((0xffffffff)) ] \
    && [ -n "${r_21a0}" ] && [ $((r_21a0)) -eq 0 ]
}

sleep 0.1
regs_out=""
poll_t0="${SECONDS}"
for poll_idx in $(seq 1 38); do
    regs_out="$(run_phxctl regs 0xee7e 0x21a0 0x2004 0x263e 2>/dev/null)"
    regs_ready "${regs_out}" && break
    [ $((SECONDS - poll_t0)) -ge 3 ] && break
    [ "${poll_idx}" -lt 38 ] && sleep 0.05
done
printf '%s\n' "${regs_out}"

if [ "${CHIP}" = "strix-point" ] || [ "${CHIP}" = "krackan" ]; then
    ic_out="$(run_phxctl regs 0xf840 0xf841 0xf844 0xf845 0xf84c 0xf84d 2>/dev/null)"
    read_ic_val() {
        local found_val
        found_val="$(regval "${ic_out}" "$1")"
        printf '%s\n' "${found_val:-0x0}"
    }
    read -r TMR_MC TMR_SIZE _unused_off TMR_PA < "${GPU_HOME}/tmr.txt" 2>/dev/null || TMR_MC=""
    for eng_spec in PFP:0xf840 ME:0xf844 MEC:0xf84c; do
        eng_name="${eng_spec%%:*}"
        eng_reg="${eng_spec#*:}"
        lo_val="$(read_ic_val "${eng_reg}")"
        hi_val="$(read_ic_val "$(printf '0x%x' $((eng_reg + 1)))")"
        ic_addr=$(( (hi_val << 32) | (lo_val & 0xFFFFF000) ))
        loc_msg="(no TMR set up)"
        if [ -n "${TMR_MC}" ]; then
            loc_msg="OUTSIDE TMR"
            [ "${ic_addr}" -ge $((TMR_MC)) ] && [ "${ic_addr}" -lt $((TMR_MC + TMR_SIZE)) ] && loc_msg="inside TMR (MC)"
            [ -n "${TMR_PA:-}" ] && [ "${ic_addr}" -ge $((TMR_PA)) ] && [ "${ic_addr}" -lt $((TMR_PA + TMR_SIZE)) ] && loc_msg="inside TMR (system pa)"
        fi
        printf '%s IC base 0x%x %s\n' "${eng_name}" "${ic_addr}" "${loc_msg}"
    done
fi
${SUDO_CMD} killall shutdown 2>/dev/null
echo "watchdog cancelled rc=$?"
