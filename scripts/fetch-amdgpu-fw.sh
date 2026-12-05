#!/bin/bash
set -euo pipefail

CHECK_ONLY=0
OUT_DIR="${STRIXARC_HOME:-/Users/Shared/gpu}/fw"
FW_REV="${FW_REV:-20260916}"
PRIMARY_BASE_URL="${FW_PRIMARY_URL:-https://gitlab.com/kernel-firmware/linux-firmware/-/raw/${FW_REV}/amdgpu}"
FALLBACK_BASE_URL="${FW_FALLBACK_URL:-https://git.kernel.org/pub/scm/linux/kernel/git/firmware/linux-firmware.git/plain/amdgpu}"

while [ "$#" -gt 0 ]; do
    case "$1" in
        --check-only|--verify-only)
            CHECK_ONLY=1
            shift
            ;;
        --dest)
            OUT_DIR="$2"
            shift 2
            ;;
        --rev)
            FW_REV="$2"
            PRIMARY_BASE_URL="https://gitlab.com/kernel-firmware/linux-firmware/-/raw/${FW_REV}/amdgpu"
            shift 2
            ;;
        --help|-h)
            echo "Usage: $0 [--check-only] [--dest DIR] [--rev TAG_OR_SHA] [output_dir]"
            exit 0
            ;;
        *)
            OUT_DIR="$1"
            shift
            ;;
    esac
done

FW_MANIFEST=(
    "gc_11_5_0_imu.bin:469add57cafead90ab1953d6039cd8e39bc50dfd78aa5fd78f019ccf66a0af41"
    "gc_11_5_0_me.bin:338019a1fcdab39729e3f492ffc9f5970c2c81b12c8a4f431494ca28cfdadedf"
    "gc_11_5_0_mec.bin:5e022bae6638967d82e2b1077e3024f52bc83b3cb850aa31fba51469c7517c4c"
    "gc_11_5_0_mes1.bin:c0ae823eb2f3801ba4f0115ff79711ed90a21e224a1f6b430b65ff5496f4225f"
    "gc_11_5_0_mes_2.bin:01fc7ba18a4d9d7e44dafc46d8c82a8573639d623e6eef1405b15f110fe3c7ec"
    "gc_11_5_0_pfp.bin:82ccf0265d841351183b011a79422799431f0c11f6d11165d64d7dfe404bda31"
    "gc_11_5_0_rlc.bin:0dc8b6ef5530a4a53938c8baa0d49cd458607d95233237859fa98d44feb3e985"
    "psp_14_0_0_toc.bin:da82e510ba90b3939656ecd2092870e5eef1c1b71ad2a4b776bc9e57bae1f05f"
    "sdma_6_1_0.bin:85f9f3714de68eee74cdf4852d709bc36a5c73a00e943b707bc2ce10d6b7bab4"
    "vcn_4_0_5.bin:0317ff9e75c9feefaf7511913347522fd5e0543654b58ad48cf696e389178560"
    # Krackan Point (Radeon 840M/860M, GC 11.5.2) - the chip this fork targets.
    # Hashes taken from the blobs shipped by linux-firmware 20260916 via the
    # local /lib/firmware/amdgpu package, decompressed from .xz.
    "gc_11_5_2_imu.bin:fb684842839c61a0706a19df8e15eb8afc17e20c14267eb71e7d7d824c180acf"
    "gc_11_5_2_me.bin:cab2999186d26c0e9a3d46b5a43d2854d88be880cb764c096ad2b43038566384"
    "gc_11_5_2_mec.bin:9691d7bff5d2c933d8eecb7d171635612a76a2dd1441cffcd65a8a02bdb5a2c5"
    "gc_11_5_2_mes1.bin:b1bae04df479014e601c8a67ea17befd81ab67fd9300aa604085172ef816b9e8"
    "gc_11_5_2_mes_2.bin:7b2d6c90a29308d6c7f4df5a990a39ca2863983af77b7df0c6a8c4ec8e7b476e"
    "gc_11_5_2_pfp.bin:baee1456dd1800cdaedd4998c2dd7d76cdc0cf0ec928679fe67b02485905ea2c"
    "gc_11_5_2_rlc.bin:c9ad70b8ac309257cb8929bb6b4efa6b551ec1e5229d7a419332a9797f31fc9e"
    "psp_14_0_4_toc.bin:bbb69c7d83f4400abdd644a9f16238ed0d35d453a2fcf57796ae70e1cd258d7d"
    "sdma_6_1_2.bin:5947d78eb308a3f6a62d772c5a6493b21439c73eac139f9c22f080f660b4f4f3"
)

compute_sha256() {
    # shasum ships with macOS; Linux has sha256sum and busybox has neither name
    # consistently. Try each so the script runs on both sides of the port.
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{print $1}'
    elif command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        openssl dgst -sha256 "$1" | awk '{print $NF}'
    fi
}

fetch_one_blob() {
    local fw_name="$1"
    local tmp_path="$2"
    local primary_url="${PRIMARY_BASE_URL}/${fw_name}"
    local fallback_url="${FALLBACK_BASE_URL}/${fw_name}?id=${FW_REV}"
    if curl -fsSL --retry 3 "${primary_url}" -o "${tmp_path}"; then
        return 0
    fi
    curl -fsSL --retry 3 "${fallback_url}" -o "${tmp_path}"
}

if [ "${CHECK_ONLY}" -eq 0 ]; then
    mkdir -p "${OUT_DIR}"
fi

fail_cnt=0
pass_cnt=0
for entry in "${FW_MANIFEST[@]}"; do
    fw_name="${entry%%:*}"
    expect_sha="${entry#*:}"
    dst_path="${OUT_DIR}/${fw_name}"
    if [ "${CHECK_ONLY}" -eq 0 ]; then
        need_fetch=1
        if [ -f "${dst_path}" ] && [ "$(compute_sha256 "${dst_path}")" = "${expect_sha}" ]; then
            need_fetch=0
        fi
        if [ "${need_fetch}" -eq 1 ]; then
            tmp_path="${dst_path}.tmp.$$"
            if ! fetch_one_blob "${fw_name}" "${tmp_path}"; then
                echo "FAIL ${fw_name}: download failed from primary and fallback mirrors (rev=${FW_REV})" >&2
                if [ -e "${tmp_path}" ]; then
                    mkdir -p "${HOME}/.Trash"
                    mv -f "${tmp_path}" "${HOME}/.Trash/${fw_name}.partial.$$" 2>/dev/null || true
                fi
                fail_cnt=$((fail_cnt + 1))
                continue
            fi
            got_sha="$(compute_sha256 "${tmp_path}")"
            if [ "${got_sha}" != "${expect_sha}" ]; then
                echo "FAIL ${fw_name}: expected ${expect_sha}, got ${got_sha}" >&2
                mkdir -p "${HOME}/.Trash"
                mv -f "${tmp_path}" "${HOME}/.Trash/${fw_name}.bad.$$" 2>/dev/null || true
                fail_cnt=$((fail_cnt + 1))
                continue
            fi
            mv -f "${tmp_path}" "${dst_path}"
            chmod 644 "${dst_path}"
        fi
    fi
    if [ ! -f "${dst_path}" ]; then
        echo "MISSING ${dst_path}" >&2
        fail_cnt=$((fail_cnt + 1))
        continue
    fi
    actual_sha="$(compute_sha256 "${dst_path}")"
    if [ "${actual_sha}" != "${expect_sha}" ]; then
        echo "MISMATCH ${fw_name}: expected ${expect_sha}, got ${actual_sha}" >&2
        fail_cnt=$((fail_cnt + 1))
    else
        echo "OK ${fw_name} (${actual_sha})"
        pass_cnt=$((pass_cnt + 1))
    fi
done

echo "verified ${pass_cnt}/${#FW_MANIFEST[@]} firmware files in ${OUT_DIR} (rev=${FW_REV})"
[ "${fail_cnt}" -eq 0 ]
