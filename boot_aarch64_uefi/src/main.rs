// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS AArch64 UEFI loader (B17, owner ruling UEFI-ONLY-1).
//!
//! EDK2/AAVMF starts this PE/COFF application on QEMU `virt` (cortex-a72). It does only what a loader must:
//!
//! 1. place the kernel Image (`boot_aarch64`, linked at 0x4008_0000, embedded here) at that address with `AllocatePages(AllocateAddress)` -- the page range the kernel's stack, heap
//!    and tables occupy is claimed too, so the firmware cannot hand it to anything else;
//! 2. find the device tree in the firmware's configuration table (EFI_DTB_TABLE_GUID);
//! 3. `ExitBootServices` (retrying with a fresh memory-map key as the specification requires);
//! 4. clean the data cache over the copied image and invalidate the instruction cache, turn the MMU and caches OFF at the current exception level, and jump to the kernel's entry
//!    with `x0` = the device tree and `x1` = [`LOADER_MAGIC`], which the kernel reports as its boot path.
//!
//! WHERE THE FACTS COME FROM: the UEFI specification (SystemTable at +96 BootServices, +104/+112 configuration table; BootServices AllocatePages +40, GetMemoryMap +56, ExitBootServices
//! +232; configuration-table entries are a 16-byte GUID and an 8-byte pointer) and the Arm Architecture Reference Manual (cache maintenance by VA, SCTLR_ELx). Nothing is ported.
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item (firmware ABI walks, MMIO, system registers), like the other boot roots.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

use core::arch::asm;
use core::ffi::c_void;

/// The kernel Image, flat binary linked at [`KERNEL_BASE`] (`llvm-objcopy -O binary boot_aarch64`).
/// Empty when the loader was built without `SYNTHYRION_A64_IMAGE` (see `build.rs`): the loader then refuses to boot.
static KERNEL: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/kernel.Image"));
/// Where the kernel is linked and entered (`boot_aarch64/link.ld`).
const KERNEL_BASE: u64 = 0x4008_0000;
/// The kernel's whole footprint after its base: image + 512 KiB stack + 32 MiB heap (link.ld), rounded up; it must stay inside the first free 64 MiB entry of the firmware map (0x4000_0000..0x4400_0000) or AllocateAddress refuses a range that spans entries.
const FOOTPRINT: usize = 34 * 1024 * 1024;
/// What the kernel sees in x1 when this loader started it ("SYNTHYRIONUEFI").
const LOADER_MAGIC: u64 = 0x5359_4E54_5545_4649;
/// EFI_DTB_TABLE_GUID b1b621d5-f19c-41a5-830b-d9152c69aae0, in its in-memory (mixed-endian) byte order.
const DTB_GUID: [u8; 16] = [0xd5, 0x21, 0xb6, 0xb1, 0x9c, 0xf1, 0xa5, 0x41, 0x83, 0x0b, 0xd9, 0x15, 0x2c, 0x69, 0xaa, 0xe0];

// ───────────────────────────── PL011 (QEMU virt) ─────────────────────────────
const PL011: usize = 0x0900_0000;

#[allow(unsafe_code)]
fn putc(b: u8) {
    // SAFETY: the QEMU virt PL011 data and flag registers; the flag register is polled so the FIFO is never overrun. The firmware identity-maps device memory.
    unsafe {
        while core::ptr::read_volatile((PL011 + 0x18) as *const u32) & (1 << 5) != 0 {}
        core::ptr::write_volatile(PL011 as *mut u32, u32::from(b));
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

/// Stop for good (wait-for-event in a loop).
fn halt() -> ! {
    loop {
        #[allow(unsafe_code)]
        // SAFETY: wfe is a hint instruction.
        unsafe {
            asm!("wfe", options(nomem, nostack));
        }
    }
}

#[panic_handler]
fn panic(_i: &core::panic::PanicInfo) -> ! {
    puts("\nA64-UEFI-LOADER PANIC\n");
    loop {
        #[allow(unsafe_code)]
        // SAFETY: wfe is a hint instruction.
        unsafe {
            asm!("wfe", options(nomem, nostack));
        }
    }
}

type AllocatePages = extern "efiapi" fn(u32, u32, usize, *mut u64) -> usize;
type GetMemoryMap = extern "efiapi" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize;
type ExitBootServices = extern "efiapi" fn(*mut c_void, usize) -> usize;

/// Room for the firmware's memory map (a QEMU virt map is a few KiB).
static mut MAP: [u8; 65536] = [0; 65536];

#[allow(unsafe_code)]
fn rd_ptr(base: *const u8, off: usize) -> usize {
    // SAFETY: the caller passes a pointer into a firmware table of the documented layout and an offset inside it.
    unsafe { (base.add(off) as *const usize).read_unaligned() }
}

/// Print the firmware memory map (type, physical start, pages) so a failed claim can be read off the log.
#[allow(unsafe_code)]
fn dump_map(get_map: GetMemoryMap) {
    let mut size = 65536usize;
    let (mut key, mut dsz, mut dver) = (0usize, 0usize, 0u32);
    let st = get_map(&mut size, core::ptr::addr_of_mut!(MAP).cast::<u8>(), &mut key, &mut dsz, &mut dver);
    if st != 0 || dsz == 0 {
        puts("A64-UEFI-LOADER memmap unavailable
");
        return;
    }
    let n = size / dsz;
    for i in 0..n {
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
        puts("
");
    }
}

/// The device-tree address from the configuration table, or 0.
#[allow(unsafe_code)]
fn find_dtb(st: *const u8) -> u64 {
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
            return ptr as u64;
        }
    }
    // This EDK2 build does not publish the device tree in its configuration table when QEMU boots it without -kernel. QEMU's `virt` machine documents where it does put the
    // blob in that case: the base of RAM. The magic (0xd00dfeed, big endian, devicetree specification) decides whether anything is there.
    // SAFETY: 0x4000_0000 is the first byte of QEMU virt RAM, identity-mapped by the firmware; a 4-byte read.
    #[allow(unsafe_code)]
    let magic = unsafe { u32::from_be((0x4000_0000usize as *const u32).read_volatile()) };
    if magic == 0xd00d_feed {
        puts("A64-UEFI-LOADER device tree found at the base of RAM (not in the configuration table)
");
        return 0x4000_0000;
    }
    0
}

#[no_mangle]
#[allow(unsafe_code)]
pub extern "efiapi" fn efi_main(image: *mut c_void, st: *mut c_void) -> usize {
    if KERNEL.is_empty() {
        // A build made without a kernel must never start anything: say so and stop.
        puts("A64-UEFI-LOADER REFUSED: no kernel image embedded (built without SYNTHYRION_A64_IMAGE)\n");
        halt();
    }
    puts("\nA64-UEFI-LOADER start\n");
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
    dump_map(get_map);
    // 1. claim the kernel's whole footprint at its link address
    let mut addr = KERNEL_BASE;
    let pages = FOOTPRINT / 4096;
    let status = alloc_pages(2 /* AllocateAddress */, 2 /* EfiLoaderData */, pages, &mut addr);
    if status != 0 || addr != KERNEL_BASE {
        puts("A64-UEFI-LOADER FAIL: cannot claim the kernel's address range, status=");
        put_hex(status as u64);
        puts("\n");
        return status | 1;
    }
    // 2. copy the image
    // SAFETY: [KERNEL_BASE, KERNEL_BASE + FOOTPRINT) was just allocated to us and is identity-mapped RAM; the image is smaller than the footprint.
    unsafe {
        core::ptr::copy_nonoverlapping(KERNEL.as_ptr(), KERNEL_BASE as *mut u8, KERNEL.len());
    }
    let dtb = if cfg!(feature = "plant_no_dtb") { 0 } else { find_dtb(st) };
    puts("A64-UEFI-LOADER kernel placed bytes=");
    put_hex(KERNEL.len() as u64);
    puts(" dtb=");
    put_hex(dtb);
    puts("\n");
    // 3. leave boot services (a stale map key is refused: fetch a fresh map and try again)
    let mut done = false;
    for _ in 0..8 {
        let mut size = 65536usize;
        let (mut key, mut dsz, mut dver) = (0usize, 0usize, 0u32);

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
        puts("A64-UEFI-LOADER FAIL: ExitBootServices refused\n");
        return 1;
    }
    puts("A64-UEFI-LOADER boot services exited, entering the kernel\n");
    // 4. caches clean, MMU off, jump
    // (QEMU's TCG does not model caches, so a missing clean cannot be made to fail there; the sequence follows the Arm ARM and is the one real silicon needs.)
    clean_dcache_and_invalidate_icache(KERNEL_BASE, KERNEL.len() as u64);
    enter_kernel(KERNEL_BASE, dtb, LOADER_MAGIC)
}

/// `dc cvac` every line of [base, base+len), then invalidate the instruction cache: after this, what the (cached) copy wrote is in memory and no stale instruction survives.
#[allow(unsafe_code)]
fn clean_dcache_and_invalidate_icache(base: u64, len: u64) {
    let ctr: u64;
    // SAFETY: CTR_EL0 is readable at every EL; cache maintenance by VA on RAM we own; barriers order it.
    unsafe {
        asm!("mrs {c}, ctr_el0", c = out(reg) ctr, options(nomem, nostack, preserves_flags));
        let line = 4u64 << ((ctr >> 16) & 0xf);
        let mut a = base & !(line - 1);
        while a < base + len {
            asm!("dc civac, {a}", a = in(reg) a, options(nostack));
            a += line;
        }
        asm!("dsb ish", "ic iallu", "dsb ish", "isb", options(nostack));
    }
}

/// Mask all exceptions, switch the MMU and both caches off at the current EL, and branch to `entry` with x0 = `dtb`, x1 = `magic`. Does not return.
#[allow(unsafe_code)]
fn enter_kernel(entry: u64, dtb: u64, magic: u64) -> ! {
    // SAFETY: after ExitBootServices nothing else runs. The SCTLR write clears M (bit 0), C (bit 2) and I (bit 12); this code keeps executing through the firmware's identity map,
    // which is the same physical addresses with the MMU off. The branch target is the kernel entry that expects exactly this state (MMU off, interrupts masked).
    unsafe {
        asm!(
            "msr daifset, #0xf",
            "mrs x3, CurrentEL",
            "cmp x3, #8",
            "b.eq 2f",
            "mrs x4, sctlr_el1",
            "bic x4, x4, #(1 << 0)",
            "bic x4, x4, #(1 << 2)",
            "bic x4, x4, #(1 << 12)",
            "msr sctlr_el1, x4",
            "isb",
            "b 3f",
            "2:",
            "mrs x4, sctlr_el2",
            "bic x4, x4, #(1 << 0)",
            "bic x4, x4, #(1 << 2)",
            "bic x4, x4, #(1 << 12)",
            "msr sctlr_el2, x4",
            "isb",
            "3:",
            "dsb sy",
            "isb",
            "mov x0, x21",
            "mov x1, x22",
            "br x20",
            in("x20") entry, in("x21") dtb, in("x22") magic,
            options(noreturn)
        );
    }
}
