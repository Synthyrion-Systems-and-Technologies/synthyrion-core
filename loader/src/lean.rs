// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The LEAN RELEASE LOADER (RELEASE-BOOT-1, KERNEL-CORE-1): boot, self-test, show the verdict, idle.
//!
//! Owner RELEASE-BOOT-1 (2026-10-30): "Self-test, show verdict, idle". The release image boots, runs the boot self-test and the
//! syscall-gate checks, prints PASS or FAIL on the serial port and the firmware text console, then idles. No desktop, no network, no
//! storage, no drivers, no demo task. KERNEL-CORE-1: the release is the core four plus the UEFI start-up plus the gate.
//!
//! WHAT LINKS: this binary is the `boot_uefi_lean` bin of the `boot_uefi` package and is built with
//! `--no-default-features --features release_lean`. In that configuration the package's only dependencies are the kernel core
//! (microkernel, synthyrion_caps, synthyrion_abi and their closure), the reviewed start-up set (synthyrion_hal with its `drivers` feature OFF,
//! synthyrion_hal_arch, synthyrion_heap, synthyrion_pci, synthyrion_tpm) and `synthyrion_font` (the verdict banner's glyphs) and `synthyrion_gatecases` (the table-driven gate test). It also links `synthyrion_gatecases` (the table-driven gate test). Every other crate
//! the full loader (`main.rs`) links is behind the `platform` feature, which is OFF here. `release_lean_gate.py` proves it from
//! `cargo tree` and convicts a planted extra crate.
//!
//! WHAT IT RUNS (each scene is the SAME file the full loader's proof images run; none is copied):
//!   * `bootarm_scene`  the armed boot of the root task (the boot self-test: memory facts, root task, domain isolation, refusals)
//!   * `gate_scene`     a ring-3 program calls the kernel gate (the syscall-gate checks, ~60 lines of PASS/FAIL)
//!   * `gate_table`     every Wired row of the ABI table is called from ring 3 with the refusals its capability text implies
//!   * `ring_scene`     the submission/completion ring driven from ring 3
//!   * `bootinfo_scene` the root task reads its boot information from a read-only page
//!
//! The verdict is `SYNTHYRION RELEASE SELFTEST PASS` or `... FAIL <names of the scenes that failed>`. It goes to COM1 and to the firmware
//! text console. The firmware console (`ConOut`) is written once BEFORE ExitBootServices ("running; result follows"). AFTER it the
//! firmware's console memory belongs to the self-test (a call through the kept `OutputString` pointer jumped to 0xB0000 in the first QEMU
//! run), so the verdict is drawn straight into the GOP framebuffer, which is device memory and stays valid (`fbverdict.rs`, text from
//! `synthyrion_font`). The serial line is the authoritative one.
//!
//! The capability secret of each scene kernel is mixed with the TSC, as `boot_secret` does in the full loader: these kernels authenticate
//! capabilities between kernel-resident code only (no domain, task or message can present one), so it is not a key.
#![no_std]
#![no_main]
#![deny(unsafe_code)]
// The scenes are shared files that carry code for their plants and for the full loader's other callers; the lean loader runs only `run` of each.
#![allow(dead_code, unused_imports)]

extern crate alloc;

use core::fmt::Write;

use synthyrion_hal::kalloc::{total_for, KAlloc, X86Irq};
use synthyrion_hal::Serial;
use microkernel::Kernel;

/// The arena. The scenes build a handful of kernels and format their report lines; 32 MiB is the full loader's own default size.
const HEAP_BYTES: usize = 32 * 1024 * 1024;
#[global_allocator]
static HEAP: KAlloc<{ total_for(HEAP_BYTES) }, X86Irq> = KAlloc::new();

#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    // SAFETY: COM1 is the debug UART, initialised before anything here can panic.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("\nSYNTHYRION RELEASE SELFTEST FAIL (panic: boot halted)\n");
    loop {
        core::hint::spin_loop();
    }
}

// The firmware exit and the memory map it leaves: the SAME file the full loader uses. (Every `mod` of this root carries an explicit `#[path]`: `lean.rs` is a bin root named in Cargo.toml, and the Forge's module-wiring review only knows main.rs / lib.rs as roots and does not judge `#[path]` declarations.)
#[path = "fwexit.rs"]
mod fwexit;
#[allow(unused_imports)]
pub(crate) use fwexit::*;

/// BOOT-SAFETY (12z): the one slot the scenes build their kernel into (never a local: a `Kernel` is about 51 KB). Single-threaded boot, borrows strictly sequential.
static mut KERNEL: Option<Kernel> = None;

#[allow(unsafe_code)]
pub(crate) fn boot_kernel_slot() -> &'static mut Option<Kernel> {
    // SAFETY: boot is single-threaded; each scene takes the borrow, finishes with it, and only then does the next scene ask again (the same contract as `main.rs`).
    unsafe { &mut *core::ptr::addr_of_mut!(KERNEL) }
}

#[allow(unsafe_code)]
#[path = "goplocate.rs"]
mod goplocate;
#[allow(unsafe_code)]
#[path = "fbverdict.rs"]
mod fbverdict;
#[allow(unsafe_code)]
#[path = "gatestack.rs"]
mod gatestack;
// The measured kernel-stack check the gate, ring and boot-information scenes print (F28a); it is shared with the full loader and uses `gatestack`. Without this line the lean loader does not compile.
#[path = "gate_kstack.rs"]
mod gate_kstack;
// F6/F7 gap U4b: the object-memory window and the real-memory scene kernel the ring-3 scenes below are built on.
#[allow(unsafe_code)]
#[path = "objwin.rs"]
mod objwin;
#[path = "bootres.rs"]
mod bootres;
#[path = "scene_mem.rs"]
mod scene_mem;
// F7 3b-3b-3: objwin attaches the table window through this module (two confined unsafe sites, rows in unsafe_confinement.rs); the lean image builds objwin, so it builds tablewin too.
#[allow(unsafe_code)]
#[path = "tablewin.rs"]
mod tablewin;
#[allow(unsafe_code)]
#[path = "bootarm_scene.rs"]
mod bootarm_scene;
// CTX-FPU-1: the gate scenes' per-task x87/SSE file (`gate_scene.rs` and `gate_table.rs` name `crate::fpuctx`); without it this bin root did not compile once CTX-FPU-1 landed.
#[path = "fpuctx.rs"]
mod fpuctx;
#[allow(unsafe_code)]
#[path = "gate_scene.rs"]
mod gate_scene;
#[allow(unsafe_code)]
#[path = "gate_table.rs"]
mod gate_table;
#[allow(unsafe_code)]
#[path = "ring_scene.rs"]
mod ring_scene;
#[allow(unsafe_code)]
#[path = "bootinfo_scene.rs"]
mod bootinfo_scene;

/// A per-boot 64-byte capability secret for a scene kernel (CRYPTO-CONSTKEY-ZERO-1): hardware entropy (RDSEED, else RDRAND) when the CPU has it; otherwise HMAC-SHA-512 keyed by the scene's tag over
/// three TSC readings (varies per boot, NOT entropy, not a security boundary). These kernels authenticate only kernel-resident code. No part of it is an image constant.
fn scene_secret(tag: [u8; 32]) -> [u8; 64] {
    let mut s = [0u8; 64];
    if synthyrion_hal::hw_entropy(&mut s, 8) {
        return s;
    }
    let mut t = [0u8; 24];
    for k in 0..3 {
        t[k * 8..k * 8 + 8].copy_from_slice(&synthyrion_hal::tsc().to_le_bytes());
    }
    synthyrion_kcrypto::hmac_sha512(&tag, &t)
}

/// The per-boot authority of the gate-table scene's worlds (see `gate_table.rs`).
fn scene_secret64() -> [u8; 64] {
    scene_secret(*b"synthyrion.release.gatetable.v1\0")
}

/// EFI_SYSTEM_TABLE.ConOut @64 -> EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL.OutputString @8 (fixed by the UEFI specification).
/// Writes `s` to the firmware text console, one UCS-2 chunk at a time. A null table or console is a no-op. BEFORE ExitBootServices ONLY: afterwards the console memory is
/// reused by the self-test (see `fbverdict.rs`), and the verdict goes to the framebuffer instead.
///
/// # Safety
/// `con_out` must be 0 or the `ConOut` pointer of the live system table this image was entered with, and boot services must not yet have been exited.
#[allow(unsafe_code)]
unsafe fn con_write(con_out: usize, s: &str) {
    if con_out == 0 {
        return;
    }
    type OutputString = extern "efiapi" fn(*mut core::ffi::c_void, *const u16) -> usize;
    let f_ptr = *((con_out + 8) as *const usize);
    if f_ptr == 0 {
        return;
    }
    let f: OutputString = core::mem::transmute(f_ptr);
    let mut buf = [0u16; 128];
    let mut n = 0usize;
    for b in s.bytes() {
        // ASCII only; "\n" becomes CR LF as the firmware console expects
        if b == b'\n' {
            if n + 2 >= buf.len() - 1 {
                buf[n] = 0;
                f(con_out as *mut core::ffi::c_void, buf.as_ptr());
                n = 0;
            }
            buf[n] = 13;
            buf[n + 1] = 10;
            n += 2;
        } else {
            if n + 1 >= buf.len() - 1 {
                buf[n] = 0;
                f(con_out as *mut core::ffi::c_void, buf.as_ptr());
                n = 0;
            }
            buf[n] = if b < 0x80 { b as u16 } else { b'?' as u16 };
            n += 1;
        }
    }
    buf[n] = 0;
    f(con_out as *mut core::ffi::c_void, buf.as_ptr());
}

/// UEFI entry. Never returns: it idles after the verdict.
#[allow(unsafe_code)] // entry attribute + ring-0 Serial construction + the firmware calls (`exit_uefi`, ConOut)
#[allow(clippy::not_unsafe_ptr_arg_deref)]
#[no_mangle]
pub extern "efiapi" fn efi_main(image: *mut core::ffi::c_void, systab: *mut core::ffi::c_void) -> usize {
    // SAFETY: under UEFI we run at ring 0 and COM1 (0x3F8) is the standard 16550 debug port; both obligations of `Serial::new` are met at boot.
    let mut com1 = unsafe { Serial::new(Serial::COM1) };
    com1.init();
    com1.write_str("\nSYNTHYRION release image: boot, self-test, verdict, idle\n");

    // the firmware console pointer, kept from before ExitBootServices
    // SAFETY: `systab` is the live system table this image was entered with; ConOut is the pointer at byte offset 64.
    let con_out = if systab.is_null() { 0 } else { unsafe { *((systab as *const u8).add(64) as *const usize) } };
    // SAFETY: boot services are live; `con_out` came from the system table.
    unsafe { con_write(con_out, "SYNTHYRION release image: running the boot self-test and the syscall-gate checks.\nThe verdict follows on this screen (top-left banner) and on COM1.\n") };
    // the framebuffer the verdict is drawn into after the exit: located now, copied, never asked of the firmware again
    // SAFETY: `systab` is the live system table and boot services are not yet exited.
    let fb = unsafe { fbverdict::locate(systab) };
    let _ = writeln!(com1, "boot: firmware framebuffer for the verdict: {}", if fb.is_some() { "found" } else { "NONE (serial only)" });

    // SAFETY: called once with the real image handle and system table; it reads the ABI tables and makes the two documented firmware calls.
    let exit = unsafe { exit_uefi(image, systab) };
    let standalone = exit.is_ok();
    match exit {
        Ok(n) => {
            let _ = writeln!(com1, "boot: ExitBootServices OK on attempt {n} of 8 (standalone)");
            // SAFETY: immediately after `exit_uefi` returned Ok, once, before anything dereferences a page-table frame.
            let n = unsafe { record_usable_ram_ranges() };
            let _ = writeln!(com1, "boot: usable-RAM map recorded, {n} range(s)");
        }
        Err((n, st)) => {
            let _ = writeln!(com1, "boot: ExitBootServices FAILED after {n} attempt(s), last status 0x{st:x}");
        }
    }

    // THE SELF-TEST. A scene that cannot run (boot services not exited) counts as FAIL, never as a pass.
    let mut failed: [&str; 5] = [""; 5];
    let mut nfail = 0usize;
    let mut record = |name: &'static str, ok: bool, com1: &mut Serial| {
        // a line per scene, so a later scene that halts the machine still leaves this verdict on the wire
        let _ = writeln!(com1, "SYNTHYRION RELEASE SELFTEST SCENE {name} {}", if ok { "PASS" } else { "FAIL" });
        if !ok && nfail < failed.len() {
            failed[nfail] = name;
            nfail += 1;
        }
    };
    if standalone {
        record("gate_table", gate_table::run(&mut com1), &mut com1);
        record("bootarm", bootarm_scene::run(&mut com1, scene_secret(*b"synthyrion.release.bootarm.v1\0\0\0")), &mut com1);
        record("gate", gate_scene::run(&mut com1, scene_secret(*b"synthyrion.release.gate.v1\0\0\0\0\0\0")), &mut com1);
        record("ring", ring_scene::run(&mut com1, scene_secret(*b"synthyrion.release.ring.v1\0\0\0\0\0\0")), &mut com1);
        record("bootinfo", bootinfo_scene::run(&mut com1, scene_secret(*b"synthyrion.release.bootinfo.v1\0\0")), &mut com1);
    } else {
        record("exit_boot_services", false, &mut com1);
    }

    // THE VERDICT: COM1 and the firmware text console.
    let mut line = alloc::string::String::new();
    if nfail == 0 {
        line.push_str("SYNTHYRION RELEASE SELFTEST PASS\n");
    } else {
        line.push_str("SYNTHYRION RELEASE SELFTEST FAIL");
        for n in failed.iter().take(nfail) {
            line.push(' ');
            line.push_str(n);
        }
        line.push('\n');
    }
    com1.write_str(&line);
    if let Some(fb) = fb {
        fb.banner(&[line.trim_end(), "BOOT SELF-TEST AND SYSCALL-GATE CHECKS", "IDLE"], nfail == 0);
        com1.write_str("verdict drawn on the framebuffer\n");
    }
    com1.write_str("SYNTHYRION RELEASE IDLE\n");

    // IDLE.
    loop {
        synthyrion_hal::halt();
    }
}
