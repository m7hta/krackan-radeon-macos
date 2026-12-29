#!/usr/bin/env python3
import argparse
import datetime
import os
import pathlib
import platform
import re
import shutil
import subprocess
import sys


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
GPU_HOME = pathlib.Path("/Users/Shared/gpu")
BACKUP_ROOT = pathlib.Path("/Users/Shared/gpu_backup")
FIRST_ARCHIVE = BACKUP_ROOT / "first_archive"
PHXGPU_DST = pathlib.Path("/System/Library/CoreServices/CoreTypes.bundle/Contents/Library/PhxGPU")
GPUBUNDLES_DIR = pathlib.Path("/Library/GPUBundles")
VIDEO_PLUGINS_DIR = pathlib.Path("/Library/Video/Plug-Ins")
EXTENSIONS_DIR = pathlib.Path("/Library/Extensions")
LIBEXEC_DIR = pathlib.Path("/usr/local/libexec")
LAUNCH_DAEMONS_DIR = pathlib.Path("/Library/LaunchDaemons")
LAUNCH_AGENTS_DIR = pathlib.Path("/Library/LaunchAgents")

CORE_DAEMON_PLISTS = (
    "local.phxboot.plist",
    "local.phxwake.plist",
    "local.phxgcg.plist",
)
HDMI_DAEMON_PLIST = "org.strixarc.phxhdmid.plist"
ICON_AGENT_PLIST = "local.iconwarmup.plist"
SUPPORTED_GPU_IDS = ("150e", "1900", "1114")

KMUTIL_AUX_CMD = (
    "/usr/bin/kmutil",
    "create",
    "-n",
    "aux",
    "--boot-path",
    "/System/Library/KernelCollections/BootKernelExtensions.kc",
    "--system-path",
    "/System/Library/KernelCollections/SystemKernelExtensions.kc",
    "--aux-path",
    "/Library/KernelCollections/AuxiliaryKernelExtensions.kc",
    "--allow-missing-kdk",
    "-z",
)


def run_cmd(cmd_args, dry_run=False, capture=True):
    if dry_run:
        print(f"[dry-run] exec: {' '.join(str(item) for item in cmd_args)}")
        return 0, "", ""
    try:
        proc = subprocess.run(
            [str(item) for item in cmd_args],
            stdout=subprocess.PIPE if capture else None,
            stderr=subprocess.PIPE if capture else None,
            text=True,
            check=False,
        )
        return proc.returncode, proc.stdout or "", proc.stderr or ""
    except OSError as exc:
        return 127, "", str(exc)


def read_cmd_stdout(cmd_args):
    try:
        proc = subprocess.run(
            [str(item) for item in cmd_args],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        return proc.returncode, proc.stdout or "", proc.stderr or ""
    except OSError as exc:
        return 127, "", str(exc)


def detect_host_environment():
    ret_ver, ver_out, _ver_err = read_cmd_stdout(["/usr/bin/sw_vers", "-productVersion"])
    macos_version = ver_out.strip() if ret_ver == 0 else "unknown"
    arch_name = platform.machine()
    ret_args, args_out, _args_err = read_cmd_stdout(["/usr/sbin/sysctl", "-n", "kern.bootargs"])
    boot_args = args_out.strip() if ret_args == 0 else ""
    ret_csr, csr_out, _csr_err = read_cmd_stdout(["/usr/bin/csrutil", "status"])
    sip_status = csr_out.strip().splitlines()[0] if ret_csr == 0 and csr_out.strip() else "unknown"

    ret_pci, pci_out, _pci_err = read_cmd_stdout(["/usr/sbin/ioreg", "-r", "-c", "IOPCIDevice", "-d1"])
    detected_gpus = []
    if ret_pci == 0:
        blocks = pci_out.split("+-o ")
        for block_text in blocks:
            if "<02100000>" not in block_text.lower() and "vendor-id" not in block_text.lower():
                continue
            vendor_match = re.search(r'"vendor-id"\s*=\s*<([0-9a-fA-F]{4})', block_text)
            dev_match = re.search(r'"device-id"\s*=\s*<([0-9a-fA-F]{4})', block_text)
            if not vendor_match or not dev_match:
                continue
            vendor_le = vendor_match.group(1).lower()
            dev_le = dev_match.group(1).lower()
            vendor_id = vendor_le[2:4] + vendor_le[0:2]
            device_id = dev_le[2:4] + dev_le[0:2]
            if vendor_id == "1002" and device_id in SUPPORTED_GPU_IDS:
                pair_text = f"1002:{device_id.upper()}"
                if pair_text not in detected_gpus:
                    detected_gpus.append(pair_text)

    ret_pb, pb_out, _pb_err = read_cmd_stdout(["/usr/sbin/ioreg", "-rc", "PhxBringup", "-d1"])
    phxbringup_loaded = ret_pb == 0 and '"phx-build"' in pb_out
    chip_match = re.search(r'"phx-chip"\s*=\s*"([^"]+)"', pb_out)
    phx_chip = chip_match.group(1) if chip_match else ""

    ret_fb, fb_out, _fb_err = read_cmd_stdout(["/usr/sbin/ioreg", "-rc", "PhxAMDFB", "-d0"])
    phxamdfb_loaded = ret_fb == 0 and "PhxAMDFB" in fb_out

    ret_nmx, nmx_out, _nmx_err = read_cmd_stdout(["/usr/sbin/ioreg", "-rc", "NMXAccel", "-d0"])
    nmxaccel_loaded = ret_nmx == 0 and "NMXAccel" in nmx_out

    ret_nv, nv_out, _nv_err = read_cmd_stdout(["/usr/sbin/nvram", "phxfb-boot"])
    nvram_phxfb = nv_out.strip() if ret_nv == 0 else "unset"

    return {
        "macos_version": macos_version,
        "arch": arch_name,
        "boot_args": boot_args,
        "has_phxdebug": bool(re.search(r"(^|\s)phxdebug=1(\s|$)", boot_args)),
        "sip_status": sip_status,
        "detected_gpus": detected_gpus,
        "phxbringup_loaded": phxbringup_loaded,
        "phx_chip": phx_chip,
        "phxamdfb_loaded": phxamdfb_loaded,
        "nmxaccel_loaded": nmxaccel_loaded,
        "nvram_phxfb": nvram_phxfb,
    }


def make_trash_bucket(prefix_name, dry_run=False):
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    trash_base = pathlib.Path(os.path.expanduser("~/.Trash"))
    bucket_dir = trash_base / f"{prefix_name}_{stamp}_{os.getpid()}"
    if dry_run:
        print(f"[dry-run] mkdir {bucket_dir}")
    else:
        bucket_dir.mkdir(parents=True, exist_ok=True)
    return bucket_dir


def move_to_trash(target_path, bucket_dir, dry_run=False):
    target = pathlib.Path(target_path)
    if not target.exists() and not target.is_symlink():
        return False
    safe_name = target.as_posix().lstrip("/").replace("/", "__")
    dst_path = bucket_dir / safe_name
    if dry_run:
        print(f"[dry-run] mv {target} -> {dst_path}")
        return True
    shutil.move(str(target), str(dst_path))
    return True


def copy_item_replace(src_path, dst_path, bucket_dir, dry_run=False):
    src = pathlib.Path(src_path)
    dst = pathlib.Path(dst_path)
    if not src.exists() and not src.is_symlink():
        return False
    if dry_run:
        print(f"[dry-run] install {src} -> {dst}")
        return True
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() or dst.is_symlink():
        move_to_trash(dst, bucket_dir, dry_run=False)
    if src.is_symlink():
        os.symlink(os.readlink(str(src)), str(dst))
    elif src.is_dir():
        shutil.copytree(str(src), str(dst), symlinks=True)
    else:
        shutil.copy2(str(src), str(dst))
    return True


def set_symlink(link_path, target_path, bucket_dir, dry_run=False):
    link = pathlib.Path(link_path)
    if dry_run:
        print(f"[dry-run] ln -s {target_path} {link}")
        return
    link.parent.mkdir(parents=True, exist_ok=True)
    if link.exists() or link.is_symlink():
        move_to_trash(link, bucket_dir, dry_run=False)
    os.symlink(str(target_path), str(link))


def resolve_pkg_root(pkg_root_arg):
    if pkg_root_arg:
        return pathlib.Path(pkg_root_arg).resolve()
    for candidate in (REPO_ROOT / "dist", REPO_ROOT):
        if (candidate / "kexts").is_dir() or (candidate / "PhxGPU").is_dir():
            return candidate
    return REPO_ROOT


def find_first_existing(candidates):
    for candidate in candidates:
        path_obj = pathlib.Path(candidate)
        if path_obj.exists():
            return path_obj
    return None


def backup_first_archive(dry_run=False):
    if FIRST_ARCHIVE.exists():
        print(f"[backup] immutable first_archive already exists at {FIRST_ARCHIVE}; skipping overwrite")
        return
    backup_targets = (
        EXTENSIONS_DIR / "PhxAccel.kext",
        EXTENSIONS_DIR / "StrixAMDFB.kext",
        GPUBUNDLES_DIR,
        GPU_HOME,
        VIDEO_PLUGINS_DIR / "StrixVCNDecoder.bundle",
        VIDEO_PLUGINS_DIR / "StrixVCNEncoder.bundle",
        LAUNCH_DAEMONS_DIR / "local.phxboot.plist",
        LAUNCH_DAEMONS_DIR / "local.phxwake.plist",
        LAUNCH_DAEMONS_DIR / "local.phxgcg.plist",
        LAUNCH_DAEMONS_DIR / HDMI_DAEMON_PLIST,
        LAUNCH_AGENTS_DIR / ICON_AGENT_PLIST,
    )
    if dry_run:
        print(f"[dry-run] create immutable backup at {FIRST_ARCHIVE}")
    else:
        FIRST_ARCHIVE.mkdir(parents=True, exist_ok=True)
    for item_path in backup_targets:
        if not item_path.exists() and not item_path.is_symlink():
            continue
        rel_part = item_path.as_posix().lstrip("/")
        archive_dst = FIRST_ARCHIVE / rel_part
        if dry_run:
            print(f"[dry-run] archive {item_path} -> {archive_dst}")
            continue
        archive_dst.parent.mkdir(parents=True, exist_ok=True)
        if item_path.is_symlink():
            os.symlink(os.readlink(str(item_path)), str(archive_dst))
        elif item_path.is_dir():
            shutil.copytree(str(item_path), str(archive_dst), symlinks=True)
        else:
            shutil.copy2(str(item_path), str(archive_dst))
    print(f"[backup] first_archive prepared at {FIRST_ARCHIVE}")


def print_opencore_checklist(include_tongfang_note, include_krackan_note=False):
    print("")
    print("== Required OpenCore EFI Checklist ==")
    print("  1. Add PhxBringup.kext (from kexts/PhxBringup.kext or efi-add/PhxBringup.kext) to EFI/OC/Kexts and config.plist Kernel->Add")
    print("  2. Ensure Lilu.kext and AMFIPass.kext are loaded before GPU bring-up")
    print("  3. Set NVRAM->Add->7C436110-AB2A-4BBB-A880-FE41995C9F82->boot-args to include:")
    print("       phxdebug=1 -amfipassbeta ipc_control_port_options=0")
    print("     (phxdebug=1 is MANDATORY for userspace firmware staging and bring-up)")
    if include_krackan_note:
        print("     Krackan Point (1002:1114) is not hardware-verified yet: also add -phxexperimental or PhxBringup will refuse to attach")
    print("  4. Set Misc->Security->SecureBootModel = Disabled")
    print("  5. Set NVRAM csr-active-config = 0x87F (7F080000) to permit third-party AuxKC kexts")
    if include_tongfang_note:
        print("  6. TongFang EC note: only add -phxtongfangec on verified TongFang/Insyde boards that need EC backlight/fan queries; leave unset on all other laptops and Mini PCs")


def cmd_status(_parsed_args):
    env_info = detect_host_environment()
    fw_dir = GPU_HOME / "fw"
    fw_bins = sorted(fw_dir.glob("*.bin")) if fw_dir.is_dir() else []
    print("== Strix Point Radeon macOS GPU Stack Status ==")
    print(f"macOS version      : {env_info['macos_version']} ({env_info['arch']})")
    print(f"Detected AMD GPU   : {', '.join(env_info['detected_gpus']) if env_info['detected_gpus'] else 'none matched (1002:150E / 1002:1900 / 1002:1114)'}")
    print(f"SIP status         : {env_info['sip_status']}")
    print(f"boot-args          : {env_info['boot_args'] or '(empty)'}")
    print(f"phxdebug=1 active  : {'yes' if env_info['has_phxdebug'] else 'no'}")
    print(f"PhxBringup loaded  : {'yes (' + env_info['phx_chip'] + ')' if env_info['phxbringup_loaded'] else 'no'}")
    print(f"PhxAMDFB active    : {'yes' if env_info['phxamdfb_loaded'] else 'no'}")
    print(f"NMXAccel active    : {'yes' if env_info['nmxaccel_loaded'] else 'no'}")
    print(f"NVRAM phxfb-boot   : {env_info['nvram_phxfb']}")
    print(f"PhxAccel.kext      : {'installed' if (EXTENSIONS_DIR / 'PhxAccel.kext').is_dir() else 'missing'}")
    print(f"StrixAMDFB.kext    : {'installed' if (EXTENSIONS_DIR / 'StrixAMDFB.kext').is_dir() else 'missing'}")
    print(f"NVMTLDriver.bundle : {'present' if (GPUBUNDLES_DIR / 'NVMTLDriver.bundle').exists() else 'missing'}")
    print(f"StrixVCNDecoder    : {'present' if (VIDEO_PLUGINS_DIR / 'StrixVCNDecoder.bundle').exists() else 'missing'}")
    print(f"StrixVCNEncoder    : {'present' if (VIDEO_PLUGINS_DIR / 'StrixVCNEncoder.bundle').exists() else 'missing'}")
    print(f"RADV VCN encode    : {'enabled' if (PHXGPU_DST / 'nvmtl' / 'radv_vcn_encode.enabled').exists() else 'missing'}")
    print(f"Firmware blobs     : {len(fw_bins)} .bin files in {fw_dir}")
    print(f"first_archive      : {'present' if FIRST_ARCHIVE.exists() else 'not created'}")
    for plist_name in CORE_DAEMON_PLISTS + (HDMI_DAEMON_PLIST,):
        plist_state = "installed" if (LAUNCH_DAEMONS_DIR / plist_name).is_file() else "not installed"
        print(f"LaunchDaemon       : {plist_name} ({plist_state})")
    icon_state = "installed" if (LAUNCH_AGENTS_DIR / ICON_AGENT_PLIST).is_file() else "not installed"
    print(f"LaunchAgent        : {ICON_AGENT_PLIST} ({icon_state})")
    return 0


def cmd_install(parsed_args):
    dry_run = parsed_args.dry_run
    pkg_root = resolve_pkg_root(parsed_args.pkg_root)
    env_info = detect_host_environment()

    print(f"== Strix Point Radeon macOS Installer (pkg_root={pkg_root}, dry_run={dry_run}) ==")
    if not dry_run and os.geteuid() != 0:
        print("ERROR: install requires root privileges (run with sudo)", file=sys.stderr)
        return 1
    if env_info["arch"] != "x86_64":
        print(f"ERROR: unsupported architecture {env_info['arch']} (x86_64 required)", file=sys.stderr)
        return 1
    if not env_info["macos_version"].startswith("26."):
        print(f"WARN: detected macOS {env_info['macos_version']}; this stack targets macOS 26 (Tahoe)")
    if not env_info["detected_gpus"]:
        print("WARN: no Radeon 880M/890M (1002:150E), 780M (1002:1900) or 840M/860M (1002:1114) PCI device detected")
    if "enabled" in env_info["sip_status"].lower():
        print("WARN: SIP appears enabled; loading custom AuxKC kexts requires csr-active-config=0x87F")
    if not env_info["phxbringup_loaded"] or not env_info["has_phxdebug"]:
        print("WARN: PhxBringup is not loaded or phxdebug=1 is missing in current boot-args")
        if not parsed_args.force_stage and not dry_run:
            print("ERROR: load PhxBringup.kext with phxdebug=1 in OpenCore first, or pass --force-stage to deploy ahead of reboot", file=sys.stderr)
            return 1

    bucket_dir = make_trash_bucket("strix_gpu_install_replaced", dry_run=dry_run)
    backup_first_archive(dry_run=dry_run)

    fw_script = REPO_ROOT / "scripts" / "fetch-amdgpu-fw.sh"
    fw_dst = GPU_HOME / "fw"
    if not parsed_args.skip_firmware:
        if parsed_args.offline_fw:
            offline_dir = pathlib.Path(parsed_args.offline_fw).resolve()
            if not offline_dir.is_dir():
                print(f"ERROR: offline firmware directory not found: {offline_dir}", file=sys.stderr)
                return 1
            if dry_run:
                print(f"[dry-run] copy offline firmware *.bin from {offline_dir} -> {fw_dst}")
            else:
                fw_dst.mkdir(parents=True, exist_ok=True)
                for blob_file in sorted(offline_dir.glob("*.bin")):
                    shutil.copy2(str(blob_file), str(fw_dst / blob_file.name))
                    os.chmod(str(fw_dst / blob_file.name), 0o644)
            rc_fw, out_fw, err_fw = run_cmd(["/bin/bash", str(fw_script), "--check-only", "--dest", str(fw_dst)], dry_run=dry_run)
        else:
            rc_fw, out_fw, err_fw = run_cmd(["/bin/bash", str(fw_script), "--dest", str(fw_dst)], dry_run=dry_run)
        if out_fw:
            print(out_fw.rstrip())
        if rc_fw != 0:
            print(f"ERROR: firmware step failed: {err_fw.strip()}", file=sys.stderr)
            return 1

    phxgpu_src = find_first_existing((pkg_root / "PhxGPU", pkg_root / "gpubundles" / "PhxGPU"))
    if phxgpu_src:
        copy_item_replace(phxgpu_src, PHXGPU_DST, bucket_dir, dry_run=dry_run)
    else:
        print("WARN: prebuilt PhxGPU/ bundle directory not found in pkg_root; deploying individual runtime files where available")
        if not dry_run:
            (PHXGPU_DST / "nvmtl").mkdir(parents=True, exist_ok=True)

    libvcnvt_src = find_first_existing((
        pkg_root / "userspace" / "libvcnvt.dylib",
        pkg_root / "PhxGPU" / "nvmtl" / "libvcnvt.dylib",
    ))
    if libvcnvt_src:
        copy_item_replace(libvcnvt_src, PHXGPU_DST / "nvmtl" / "libvcnvt.dylib", bucket_dir, dry_run=dry_run)

    icd_src = find_first_existing((
        pkg_root / "config" / "radeon_icd.json",
        REPO_ROOT / "config" / "radeon_icd.json",
    ))
    if icd_src:
        copy_item_replace(icd_src, PHXGPU_DST / "nvmtl" / "radeon_icd.json", bucket_dir, dry_run=dry_run)

    set_symlink(GPUBUNDLES_DIR / "NVMTLDriver.bundle", PHXGPU_DST / "NVMTLDriver.bundle", bucket_dir, dry_run=dry_run)
    set_symlink(GPUBUNDLES_DIR / "nvmtl", PHXGPU_DST / "nvmtl", bucket_dir, dry_run=dry_run)

    allow_src = find_first_existing((
        pkg_root / "config" / "nvmtl-allow.txt",
        REPO_ROOT / "config" / "nvmtl-allow.txt",
    ))
    if allow_src:
        copy_item_replace(allow_src, GPUBUNDLES_DIR / "nvmtl-allow.txt", bucket_dir, dry_run=dry_run)

    vcn_bundle_src = find_first_existing((
        pkg_root / "StrixVCNDecoder.bundle",
        pkg_root / "PhxGPU" / "nvmtl" / "StrixVCNDecoder.bundle",
        pkg_root / "userspace" / "StrixVCNDecoder.bundle",
    ))
    if vcn_bundle_src:
        copy_item_replace(vcn_bundle_src, PHXGPU_DST / "nvmtl" / "StrixVCNDecoder.bundle", bucket_dir, dry_run=dry_run)
        copy_item_replace(vcn_bundle_src, VIDEO_PLUGINS_DIR / "StrixVCNDecoder.bundle", bucket_dir, dry_run=dry_run)
    else:
        print("WARN: StrixVCNDecoder.bundle not found in pkg_root; VideoToolbox VCN plugin skipped")

    vcn_enc_src = find_first_existing((
        pkg_root / "StrixVCNEncoder.bundle",
        pkg_root / "PhxGPU" / "nvmtl" / "StrixVCNEncoder.bundle",
        pkg_root / "userspace" / "StrixVCNEncoder.bundle",
    ))
    if vcn_enc_src:
        copy_item_replace(vcn_enc_src, PHXGPU_DST / "nvmtl" / "StrixVCNEncoder.bundle", bucket_dir, dry_run=dry_run)
        copy_item_replace(vcn_enc_src, VIDEO_PLUGINS_DIR / "StrixVCNEncoder.bundle", bucket_dir, dry_run=dry_run)
        enc_flag_path = PHXGPU_DST / "nvmtl" / "radv_vcn_encode.enabled"
        if dry_run:
            print(f"[dry-run] touch {enc_flag_path}")
        else:
            enc_flag_path.parent.mkdir(parents=True, exist_ok=True)
            enc_flag_path.touch()
    else:
        print("WARN: StrixVCNEncoder.bundle not found in pkg_root; VideoToolbox VCN encoder plugin skipped")

    for script_name in ("phxboot.sh", "phxwake.sh", "bringup5.sh", "full.sh", "fetch-amdgpu-fw.sh", "generate-display-override.py"):
        script_src = REPO_ROOT / "scripts" / script_name
        if script_src.is_file():
            copy_item_replace(script_src, GPU_HOME / script_name, bucket_dir, dry_run=dry_run)
            if not dry_run:
                os.chmod(str(GPU_HOME / script_name), 0o755)

    copy_item_replace(REPO_ROOT / "scripts" / "phxgcg.sh", GPU_HOME / "phxgcg" / "phxgcg.sh", bucket_dir, dry_run=dry_run)
    if not dry_run:
        os.chmod(str(GPU_HOME / "phxgcg" / "phxgcg.sh"), 0o755)

    user_bin_map = (
        ("phxctl", GPU_HOME / "phxctl" / "phxctl", 0o755),
        ("fwplan", GPU_HOME / "phxctl" / "fwplan", 0o755),
        ("mesboot", GPU_HOME / "phxctl" / "mesboot", 0o755),
        ("phxwake_fast", GPU_HOME / "phxctl" / "phxwake_fast", 0o755),
        ("phxhdmi", GPU_HOME / "phxctl" / "phxhdmi", 0o755),
        ("regdump96", GPU_HOME / "phxgcg" / "regdump96", 0o755),
        ("vcn_settle", GPU_HOME / "vcn_settle", 0o755),
        ("phxwaked", LIBEXEC_DIR / "phxwaked", 0o755),
    )
    for bin_name, dst_bin, perm_mode in user_bin_map:
        bin_src = find_first_existing((
            pkg_root / "userspace" / bin_name,
            pkg_root / "bin" / bin_name,
            pkg_root / bin_name,
        ))
        if bin_src:
            copy_item_replace(bin_src, dst_bin, bucket_dir, dry_run=dry_run)
            if not dry_run:
                os.chmod(str(dst_bin), perm_mode)
        else:
            print(f"WARN: userspace binary {bin_name} not found in pkg_root")

    if parsed_args.with_icon_warmup:
        icon_src = find_first_existing((
            pkg_root / "userspace" / "icon_warmup",
            pkg_root / "bin" / "icon_warmup",
        ))
        if icon_src:
            copy_item_replace(icon_src, LIBEXEC_DIR / "icon_warmup", bucket_dir, dry_run=dry_run)
            if not dry_run:
                os.chmod(str(LIBEXEC_DIR / "icon_warmup"), 0o755)

    ffmpeg_src = find_first_existing((pkg_root / "ffmpeg", pkg_root / "gpu" / "ffmpeg"))
    if ffmpeg_src:
        copy_item_replace(ffmpeg_src, GPU_HOME / "ffmpeg", bucket_dir, dry_run=dry_run)
    vkshim_src = find_first_existing((pkg_root / "userspace" / "libvulkan.dylib",))
    if vkshim_src:
        copy_item_replace(vkshim_src, GPU_HOME / "ffmpeg" / "lib" / "libvulkan.dylib", bucket_dir, dry_run=dry_run)

    flag_names = ["phxboot-m2", "phxboot-vcn", "phxboot-gpucopy", "phxboot-apps"]
    if parsed_args.with_hdmi:
        flag_names.append("phxhdmi-on")
    for flag_name in flag_names:
        flag_path = GPU_HOME / flag_name
        if dry_run:
            print(f"[dry-run] touch {flag_path}")
        else:
            flag_path.parent.mkdir(parents=True, exist_ok=True)
            flag_path.touch()

    installed_kexts = []
    for kext_name in ("PhxAccel.kext", "StrixAMDFB.kext"):
        kext_src = find_first_existing((
            pkg_root / "kexts" / kext_name,
            pkg_root / kext_name,
        ))
        if kext_src:
            dst_kext = EXTENSIONS_DIR / kext_name
            copy_item_replace(kext_src, dst_kext, bucket_dir, dry_run=dry_run)
            run_cmd(["/usr/sbin/chown", "-R", "root:wheel", str(dst_kext)], dry_run=dry_run)
            run_cmd(["/bin/chmod", "-R", "755", str(dst_kext)], dry_run=dry_run)
            installed_kexts.append(kext_name)
        else:
            print(f"WARN: {kext_name} not found in pkg_root")

    if installed_kexts:
        rc_km, out_km, err_km = run_cmd(KMUTIL_AUX_CMD, dry_run=dry_run)
        if out_km:
            print(out_km.rstrip())
        if rc_km != 0:
            print(f"ERROR: kmutil AuxKC rebuild failed: {err_km.strip()}", file=sys.stderr)
            return 1

    for plist_name in CORE_DAEMON_PLISTS:
        plist_src = REPO_ROOT / "launchd" / plist_name
        plist_dst = LAUNCH_DAEMONS_DIR / plist_name
        copy_item_replace(plist_src, plist_dst, bucket_dir, dry_run=dry_run)
        run_cmd(["/usr/sbin/chown", "root:wheel", str(plist_dst)], dry_run=dry_run)
        run_cmd(["/bin/chmod", "644", str(plist_dst)], dry_run=dry_run)

    if parsed_args.with_hdmi:
        hdmi_plist_src = REPO_ROOT / "launchd" / "optional" / HDMI_DAEMON_PLIST
        hdmi_plist_dst = LAUNCH_DAEMONS_DIR / HDMI_DAEMON_PLIST
        copy_item_replace(hdmi_plist_src, hdmi_plist_dst, bucket_dir, dry_run=dry_run)
        run_cmd(["/usr/sbin/chown", "root:wheel", str(hdmi_plist_dst)], dry_run=dry_run)
        run_cmd(["/bin/chmod", "644", str(hdmi_plist_dst)], dry_run=dry_run)

    if parsed_args.with_icon_warmup:
        icon_plist_src = REPO_ROOT / "launchd" / "optional" / ICON_AGENT_PLIST
        icon_plist_dst = LAUNCH_AGENTS_DIR / ICON_AGENT_PLIST
        copy_item_replace(icon_plist_src, icon_plist_dst, bucket_dir, dry_run=dry_run)
        run_cmd(["/usr/sbin/chown", "root:wheel", str(icon_plist_dst)], dry_run=dry_run)
        run_cmd(["/bin/chmod", "644", str(icon_plist_dst)], dry_run=dry_run)

    run_cmd(["/usr/sbin/nvram", "phxfb-boot=1"], dry_run=dry_run)
    run_cmd(["/usr/sbin/nvram", "IONVRAM-FORCESYNCNOW-PROPERTY=phxfb-boot"], dry_run=dry_run)
    krackan_detected = any(gpu_id.lower() == "1002:1114" for gpu_id in env_info["detected_gpus"]) or env_info["phx_chip"] == "krackan"
    print_opencore_checklist(parsed_args.with_tongfang_ec_note, include_krackan_note=krackan_detected)
    print("")
    print("Install step complete. Verify your OpenCore EFI items above, then reboot.")
    return 0


def cmd_uninstall(parsed_args):
    dry_run = parsed_args.dry_run
    print(f"== Strix Point Radeon macOS Uninstaller (dry_run={dry_run}, restore_archive={parsed_args.restore_archive}) ==")
    if not dry_run and os.geteuid() != 0:
        print("ERROR: uninstall requires root privileges (run with sudo)", file=sys.stderr)
        return 1

    bucket_dir = make_trash_bucket("strix_gpu_uninstall", dry_run=dry_run)
    remove_targets = (
        LAUNCH_DAEMONS_DIR / "local.phxboot.plist",
        LAUNCH_DAEMONS_DIR / "local.phxwake.plist",
        LAUNCH_DAEMONS_DIR / "local.phxgcg.plist",
        LAUNCH_DAEMONS_DIR / HDMI_DAEMON_PLIST,
        LAUNCH_AGENTS_DIR / ICON_AGENT_PLIST,
        EXTENSIONS_DIR / "PhxAccel.kext",
        EXTENSIONS_DIR / "StrixAMDFB.kext",
        GPUBUNDLES_DIR / "NVMTLDriver.bundle",
        GPUBUNDLES_DIR / "nvmtl",
        GPUBUNDLES_DIR / "nvmtl-allow.txt",
        PHXGPU_DST,
        VIDEO_PLUGINS_DIR / "StrixVCNDecoder.bundle",
        VIDEO_PLUGINS_DIR / "StrixVCNEncoder.bundle",
        LIBEXEC_DIR / "phxwaked",
        LIBEXEC_DIR / "icon_warmup",
        GPU_HOME,
    )
    for target_path in remove_targets:
        if move_to_trash(target_path, bucket_dir, dry_run=dry_run):
            print(f"[trash] moved {target_path}")

    if parsed_args.restore_archive:
        if not FIRST_ARCHIVE.is_dir():
            print(f"WARN: first_archive not found at {FIRST_ARCHIVE}; skipping restore")
        else:
            for top_rel in (
                "Library/Extensions/PhxAccel.kext",
                "Library/Extensions/StrixAMDFB.kext",
                "Library/GPUBundles",
                "Users/Shared/gpu",
                "Library/Video/Plug-Ins/StrixVCNDecoder.bundle",
                "Library/Video/Plug-Ins/StrixVCNEncoder.bundle",
                "Library/LaunchDaemons/local.phxboot.plist",
                "Library/LaunchDaemons/local.phxwake.plist",
                "Library/LaunchDaemons/local.phxgcg.plist",
                f"Library/LaunchDaemons/{HDMI_DAEMON_PLIST}",
                f"Library/LaunchAgents/{ICON_AGENT_PLIST}",
            ):
                src_archived = FIRST_ARCHIVE / top_rel
                dst_live = pathlib.Path("/") / top_rel
                if src_archived.exists() or src_archived.is_symlink():
                    copy_item_replace(src_archived, dst_live, bucket_dir, dry_run=dry_run)
                    print(f"[restore] restored {dst_live}")

    run_cmd(["/usr/sbin/nvram", "-d", "phxfb-boot"], dry_run=dry_run)
    rc_km, out_km, err_km = run_cmd(KMUTIL_AUX_CMD, dry_run=dry_run)
    if out_km:
        print(out_km.rstrip())
    if rc_km != 0:
        print(f"ERROR: kmutil clean AuxKC rebuild failed: {err_km.strip()}", file=sys.stderr)
        return 1
    print(f"Uninstall complete. Removed items were safely moved to {bucket_dir}. Reboot to apply.")
    return 0


def build_arg_parser():
    parser = argparse.ArgumentParser(
        prog="install_gpu.py",
        description="Idempotent installer and status tool for Strix Point Radeon 880M/890M macOS GPU stack.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    subparsers.add_parser("status", help="Inspect current macOS GPU stack state (read-only)")

    install_parser = subparsers.add_parser("install", help="Install kexts, firmware, userspace tools, and LaunchDaemons")
    install_parser.add_argument("--dry-run", action="store_true", help="Print planned actions without modifying the system")
    install_parser.add_argument("--pkg-root", default="", help="Path to prebuilt release bundle or dist directory")
    install_parser.add_argument("--with-hdmi", action="store_true", help="Enable optional phxhdmi external HDMI daemon and flag")
    install_parser.add_argument("--with-icon-warmup", action="store_true", help="Install optional icon_warmup LaunchAgent")
    install_parser.add_argument("--with-tongfang-ec-note", action="store_true", help="Include TongFang EC boot-arg reminder in OpenCore checklist")
    install_parser.add_argument("--skip-firmware", action="store_true", help="Skip downloading or copying AMD GPU firmware")
    install_parser.add_argument("--offline-fw", default="", help="Directory containing pre-downloaded AMD GPU .bin blobs")
    install_parser.add_argument("--force-stage", action="store_true", help="Deploy files even if PhxBringup/phxdebug=1 is not yet active")

    uninstall_parser = subparsers.add_parser("uninstall", help="Safely move installed GPU stack to ~/.Trash and rebuild AuxKC")
    uninstall_parser.add_argument("--dry-run", action="store_true", help="Print planned uninstall actions without modifying the system")
    uninstall_parser.add_argument("--restore-archive", action="store_true", help="Restore backed-up files from /Users/Shared/gpu_backup/first_archive")
    return parser


def main():
    parser = build_arg_parser()
    parsed_args = parser.parse_args()
    if parsed_args.command == "status":
        return cmd_status(parsed_args)
    if parsed_args.command == "install":
        return cmd_install(parsed_args)
    if parsed_args.command == "uninstall":
        return cmd_uninstall(parsed_args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
