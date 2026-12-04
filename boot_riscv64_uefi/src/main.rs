// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS RISC-V 64 UEFI loader (F25d, owner ruling UEFI-ONLY-1).
//!
//! EDK2 (RISC-V) starts this PE32+ application on QEMU `virt` after OpenSBI. It does only what a loader must:
//!
//! 1. place the kernel (`boot_riscv64`, a flat binary linked at 0x8020_0000, embedded here) at that address with `AllocatePages(AllocateAddress)` -- the page range the kernel's
//!    stack, heap and tables occupy is claimed too, so the firmware cannot hand it to anything else;
//! 2. find the device tree in the firmware's configuration table (EFI_DTB_TABLE_GUID) and the boot hart id through the RISCV_EFI_BOOT_PROTOCOL;
//! 3. `ExitBootServices` (retrying with a fresh memory-map key as the specification requires);
//! 4. `fence.i`, mask interrupts, turn paging off (`satp = 0`), and jump to the kernel's entry in S-mode with `a0` = the boot hart id, `a1` = the device tree and `a2` =
//!    [`LOADER_MAGIC`], which the kernel reports as its boot path.
//!
//! WHERE THE FACTS COME FROM: the UEFI specification (SystemTable at +96 BootServices, +104/+112 configuration table; BootServices AllocatePages +40, GetMemoryMap +56,
//! ExitBootServices +232, LocateProtocol +320; configuration-table entries are a 16-byte GUID and an 8-byte pointer; the RISC-V platform chapter: RISCV_EFI_BOOT_PROTOCOL
//! `GetBootHartId` at +8, the loader enters the OS in S-mode with a0 = hart id and a1 = device tree) and the RISC-V Privileged specification. Nothing is ported.
//!
//! POSITION INDEPENDENCE BY CONSTRUCTION. The PE carries no relocation fix-ups, so this code must run wherever the firmware loads it: it reaches every symbol with `auipc`-relative
//! addressing and keeps no pointer to a static inside a static. `mkpe.rs` checks that on the linked ELF (`--emit-relocs`) and refuses to write the PE if any absolute relocation is there.
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item (firmware ABI walks, MMIO, CSRs), like the other boot roots.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

use core::arch::asm;
use core::ffi::c_void;

// The kernel, flat binary linked at KERNEL_BASE (`llvm-objcopy -O binary boot_riscv64`). Empty when the loader was built without `SYNTHYRION_RV64_IMAGE` (see `build.rs`): the loader
// then refuses to boot. Reached through two symbols so the code needs no pointer to a static.
#[allow(unsafe_code)] // `.incbin` of the kernel image can only be written in assembly
mod kernel_blob {
    core::arch::global_asm!(
        concat!(
            ".section .rodata.kernel, \"a\"\n.balign 16\n.global rv_kernel_start\nrv_kernel_start:\n.incbin \"",
            env!("SYNTHYRION_RV64_KERNEL_BIN"),
            "\"\n.global rv_kernel_end\nrv_kernel_end:\n.balign 16\n"
        )
    );
}
extern "C" {
    static rv_kernel_start: u8;
    static rv_kernel_end: u8;
}

/// Where the kernel is linked and entered (`boot_riscv64/link.ld`).
const KERNEL_BASE: u64 = 0x8020_0000;
/// The kernel's whole footprint after its base: image + SMP stacks + 512 KiB stack + 32 MiB heap (link.ld), rounded up.
const FOOTPRINT: usize = 40 * 1024 * 1024;
/// What the kernel sees in a2 when this loader started it ("SYNTHYRIONUEFI").
const LOADER_MAGIC: u64 = 0x5359_4E54_5545_4649;
/// EFI_DTB_TABLE_GUID b1b621d5-f19c-41a5-830b-d9152c69aae0, in its in-memory (mixed-endian) byte order.
const DTB_GUID: [u8; 16] = [0xd5, 0x21, 0xb6, 0xb1, 0x9c, 0xf1, 0xa5, 0x41, 0x83, 0x0b, 0xd9, 0x15, 0x2c, 0x69, 0xaa, 0xe0];
/// RISCV_EFI_BOOT_PROTOCOL_GUID ccd15fec-6f73-4eec-8395-3e69e4b940bf, in its in-memory byte order.
const RISCV_BOOT_GUID: [u8; 16] = [0xec, 0x5f, 0xd1, 0xcc, 0x73, 0x6f, 0xec, 0x4e, 0x83, 0x95, 0x3e, 0x69, 0xe4, 0xb9, 0x40, 0xbf];

// ───────────────────────────── ns16550 (QEMU virt) ─────────────────────────────
const UART: usize = 0x1000_0000;

#[allow(unsafe_code)]
fn putc(b: u8) {
    // SAFETY: the QEMU virt ns16550 transmit and line-status registers; the status register is polled so the FIFO is never overrun. The firmware leaves device memory reachable.
    unsafe {
        while core::ptr::read_volatile((UART + 5) as *const u8) & (1 << 5) == 0 {}
        core::ptr::write_volatile(UART as *mut u8, b);
    }
}

fn puts(s: &str) {
    for b in s.bytes() {
        if b == b'\n' {
            putc(b'\r');
        }
        putc(b);
    }
}

fn put_hex(v: u64) {
    puts("0x");
    for i in (0..16).rev() {
        let n = ((v >> (i * 4)) & 0xf) as u8;
        putc(b"0123456789abcdef"[n as usize]);
    }
}

/// Stop for good (wait-for-interrupt in a loop).
fn halt() -> ! {
    loop {
        #[allow(unsafe_code)]
        // SAFETY: wfi is a hint instruction.
        unsafe {
            asm!("wfi", options(nomem, nostack));
        }
    }
}

#[panic_handler]
fn panic(_i: &core::panic::PanicInfo) -> ! {
    puts("\nRV64-UEFI-LOADER PANIC\n");
    halt()
}

type AllocatePages = extern "C" fn(u32, u32, usize, *mut u64) -> usize;
type GetMemoryMap = extern "C" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize;
type ExitBootServices = extern "C" fn(*mut c_void, usize) -> usize;
type LocateProtocol = extern "C" fn(*const u8, *const c_void, *mut usize) -> usize;
type GetBootHartId = extern "C" fn(usize, *mut usize) -> usize;

/// Room for the firmware's memory map (a QEMU virt map is a few KiB).
const MAP_BYTES: usize = 65536;
static mut MAP: [u8; MAP_BYTES] = [0; MAP_BYTES];

#[allow(unsafe_code)]
fn rd_ptr(base: *const u8, off: usize) -> usize {
    // SAFETY: the caller passes a pointer into a firmware table of the documented layout and an offset inside it.
    unsafe { (base.add(off) as *const usize).read_unaligned() }
}

/// Print the firmware memory map (type, physical start, pages) so a failed claim can be read off the log.
#[allow(unsafe_code)]
fn dump_map(get_map: GetMemoryMap) -> u64 {
    let mut size = MAP_BYTES;
    let (mut key, mut dsz, mut dver) = (0usize, 0usize, 0u32);
    let st = get_map(&mut size, core::ptr::addr_of_mut!(MAP).cast::<u8>(), &mut key, &mut dsz, &mut dver);
    if st != 0 || dsz == 0 {
        puts("RV64-UEFI-LOADER memmap unavailable\n");
        return 0;
    }
    let mut top = 0u64;
    for i in 0..size / dsz {
        // SAFETY: descriptors are `dsz` bytes apart inside the buffer GetMemoryMap just filled: type u32 at +0, physical start u64 at +8, page count u64 at +24.
        let (t, pa, np) = unsafe {
            let d = (core::ptr::addr_of!(MAP).cast::<u8>()).add(i * dsz);
            ((d as *const u32).read_unaligned(), (d.add(8) as *const u64).read_unaligned(), (d.add(24) as *const u64).read_unaligned())
        };
        puts("  MM type=");
        put_hex(u64::from(t));
        puts(" start=");
        put_hex(pa);
        puts(" pages=");
        put_hex(np);
        puts("\n");
        // the top of RAM: the end of the highest descriptor that is memory (types 0..=10; 11 and 12 are memory-mapped I/O)
        if t <= 10 && pa + np * 4096 > top {
            top = pa + np * 4096;
        }
    }
    top
}

/// True when `addr` holds a flattened device tree header the loader is willing to hand to the kernel: the magic (0xd00dfeed), a plausible total size, a version of at least 16 whose
/// last-compatible version is at most 17 (devicetree specification), the structure and strings blocks inside the blob, and the first structure token a node start.
#[allow(unsafe_code)]
fn valid_fdt(addr: u64) -> bool {
    let rd = |off: u64| -> u32 {
        // SAFETY: a 4-byte read inside RAM the firmware identity-maps; `addr` is page- or 2 MiB-aligned and the offsets are the fixed header fields.
        unsafe { u32::from_be(((addr + off) as *const u32).read_volatile()) }
    };
    let total = rd(4);
    let (off_struct, off_strings, version, last_comp) = (rd(8), rd(12), rd(20), rd(24));
    rd(0) == 0xd00d_feed
        && (0x48..=0x10_0000).contains(&total)
        && version >= 16
        && last_comp <= 17
        && off_struct < total
        && off_strings < total
        && rd(u64::from(off_struct)) == 1
}

/// The device-tree address: the configuration table first (the standard way, EFI_DTB_TABLE_GUID); then, when this firmware does not publish it there, the places it is measured to be.
/// `ram_top` is the end of RAM from the firmware's memory map. Returns (address, how it was found), or (0, "none").
///
/// MEASURED on QEMU 11.0.50 with its `edk2-riscv-code.fd`: the configuration table holds nine entries and none is the device tree. QEMU puts the blob at the top of RAM rounded down
/// to 2 MiB (0x8FE00000 for 256 MiB), OpenSBI hands that address to EDK2, EDK2's PEI copies it into a boot-services-data allocation (0x83FEE000, 8 KiB) and the DXE phase then reuses
/// the original pages, so by the time the loader runs the original is overwritten. So the fallbacks are, in order: the top-of-RAM position (valid-header check decides), then a page-by-
/// page search of RAM for a block that passes [`valid_fdt`]. A real board's firmware that follows the specification takes the first branch and never reaches the others.
#[allow(unsafe_code)]
fn find_dtb(st: *const u8, ram_top: u64) -> (u64, &'static str) {
    let n = rd_ptr(st, 104);
    let tab = rd_ptr(st, 112) as *const u8;
    for i in 0..n.min(256) {
        // SAFETY: entries are 24 bytes (16-byte GUID, 8-byte pointer) inside the firmware's configuration-table array of `n` entries.
        let (guid, ptr) = unsafe {
            let e = tab.add(i * 24);
            let mut g = [0u8; 16];
            for (k, b) in g.iter_mut().enumerate() {
                *b = e.add(k).read();
            }
            (g, (e.add(16) as *const usize).read_unaligned())
        };
        if guid == DTB_GUID {
            return (ptr as u64, "configuration table");
        }
    }
    let top_slot = (ram_top & !0x1f_ffff).wrapping_sub(0x20_0000);
    if top_slot != 0 && top_slot < ram_top && valid_fdt(top_slot) {
        return (top_slot, "top of RAM (QEMU placement)");
    }
    let mut pg = 0x8020_0000u64;
    while pg < ram_top {
        if valid_fdt(pg) {
            return (pg, "page search of RAM (EDK2's copy)");
        }
        pg += 0x1000;
    }
    (0, "none")
}

/// The boot hart id through RISCV_EFI_BOOT_PROTOCOL.GetBootHartId, or `None` when the firmware does not publish the protocol.
#[allow(unsafe_code)]
fn boot_hart_id(bs: *const u8) -> Option<u64> {
    let mut iface = 0usize;
    // SAFETY: LocateProtocol is BootServices +320 (UEFI specification); the GUID lives in this image's read-only data.
    let locate: LocateProtocol = unsafe { core::mem::transmute::<usize, LocateProtocol>(rd_ptr(bs, 320)) };
    if locate(RISCV_BOOT_GUID.as_ptr(), core::ptr::null(), &mut iface) != 0 || iface == 0 {
        return None;
    }
    // SAFETY: the protocol is { Revision u64, GetBootHartId fn } (RISC-V platform chapter): the function pointer sits at +8 and takes (This, *mut UINTN).
    let get: GetBootHartId = unsafe { core::mem::transmute::<usize, GetBootHartId>(rd_ptr(iface as *const u8, 8)) };
    let mut id = 0usize;
    if get(iface, &mut id) != 0 {
        return None;
    }
    Some(id as u64)
}

#[no_mangle]
#[allow(unsafe_code)]
#[link_section = ".text.efi_main"]
pub extern "C" fn efi_main(image: *mut c_void, st: *mut c_void) -> usize {
    // The two symbols delimit the embedded kernel blob (see kernel_blob); only their addresses are taken.
    let (kstart, kend) = (core::ptr::addr_of!(rv_kernel_start), core::ptr::addr_of!(rv_kernel_end));
    let klen = kend as usize - kstart as usize;
    if klen == 0 {
        // A build made without a kernel must never start anything: say so and stop.
        puts("RV64-UEFI-LOADER REFUSED: no kernel image embedded (built without SYNTHYRION_RV64_IMAGE)\n");
        halt();
    }
    puts("\nRV64-UEFI-LOADER start\n");
    let st = st as *const u8;
    let bs = rd_ptr(st, 96) as *const u8;
    // SAFETY: BootServices function pointers at the offsets the UEFI specification fixes; `bs` came from the system table the firmware passed.
    let (alloc_pages, get_map, exit_bs): (AllocatePages, GetMemoryMap, ExitBootServices) = unsafe {
        (
            core::mem::transmute::<usize, AllocatePages>(rd_ptr(bs, 40)),
            core::mem::transmute::<usize, GetMemoryMap>(rd_ptr(bs, 56)),
            core::mem::transmute::<usize, ExitBootServices>(rd_ptr(bs, 232)),
        )
    };
    let ram_top = dump_map(get_map);
    // 1. claim the kernel's whole footprint at its link address
    let mut addr = KERNEL_BASE;
    let status = alloc_pages(2 /* AllocateAddress */, 2 /* EfiLoaderData */, FOOTPRINT / 4096, &mut addr);
    if status != 0 || addr != KERNEL_BASE {
        puts("RV64-UEFI-LOADER FAIL: cannot claim the kernel's address range, status=");
        put_hex(status as u64);
        puts("\n");
        return status | 1;
    }
    // 2. copy the image
    // SAFETY: [KERNEL_BASE, KERNEL_BASE + FOOTPRINT) was just allocated to us and is RAM the firmware reaches by identity; the image is smaller than the footprint.
    unsafe {
        core::ptr::copy_nonoverlapping(kstart, KERNEL_BASE as *mut u8, klen);
    }
    let (dtb, dtb_how) = if cfg!(feature = "plant_no_dtb") { (0, "plant_no_dtb") } else { find_dtb(st, ram_top) };
    let hart = boot_hart_id(bs);
    puts("RV64-UEFI-LOADER kernel placed bytes=");
    put_hex(klen as u64);
    puts(" dtb=");
    put_hex(dtb);
    puts(" (");
    puts(dtb_how);
    puts(") boot-hart=");
    match hart {
        Some(h) => put_hex(h),
        None => puts("UNKNOWN"),
    }
    puts("\n");
    let Some(hart) = hart else {
        puts("RV64-UEFI-LOADER FAIL: the firmware does not publish RISCV_EFI_BOOT_PROTOCOL, the boot hart id is unknown\n");
        return 1;
    };
    // 3. leave boot services (a stale map key is refused: fetch a fresh map and try again)
    let mut done = false;
    for _ in 0..8 {
        let mut size = MAP_BYTES;
        let (mut key, mut dsz, mut dver) = (0usize, 0usize, 0u32);
        // MAP is this image's own buffer; the loader is the only code running.
        let st1 = get_map(&mut size, core::ptr::addr_of_mut!(MAP).cast::<u8>(), &mut key, &mut dsz, &mut dver);
        if st1 != 0 {
            continue;
        }
        if exit_bs(image, key) == 0 {
            done = true;
            break;
        }
    }
    if !done {
        puts("RV64-UEFI-LOADER FAIL: ExitBootServices refused\n");
        return 1;
    }
    puts("RV64-UEFI-LOADER boot services exited, entering the kernel\n");
    // 4. instruction fence, interrupts off, paging off, jump
    enter_kernel(KERNEL_BASE, hart, dtb, LOADER_MAGIC)
}

/// Mask interrupts, turn paging off, order the copied code before fetch, and jump to `entry` in S-mode with a0 = `hart`, a1 = `dtb`, a2 = `magic`. Does not return.
#[allow(unsafe_code)]
fn enter_kernel(entry: u64, hart: u64, dtb: u64, magic: u64) -> ! {
    // SAFETY: after ExitBootServices nothing else runs. `sie` = 0 masks every supervisor interrupt, `satp` = 0 selects Bare translation (this code keeps executing at the same
    // physical addresses: the firmware identity-maps), `fence.i` makes the instructions the copy wrote visible to fetch. The branch target is the kernel entry that expects
    // exactly this state (paging off, interrupts masked, a0 = hart, a1 = device tree).
    unsafe {
        asm!(
            "csrw sie, zero",
            "csrw satp, zero",
            "sfence.vma",
            "fence.i",
            "jr t0",
            in("t0") entry, in("a0") hart, in("a1") dtb, in("a2") magic,
            options(noreturn)
        );
    }
}
