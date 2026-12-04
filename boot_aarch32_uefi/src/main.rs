// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS AArch32 UEFI loader (B18 / F25c, owner ruling UEFI-ONLY-1).
//!
//! EDK2 ArmVirt starts this Thumb-2 PE/COFF application (machine ARMNT) on QEMU `virt` (cortex-a15). It does only what a loader must:
//!
//! 1. place the kernel image (`boot_aarch32`, linked at 0x4001_0000, embedded here) at that address with `AllocatePages(AllocateAddress)` -- the page range the kernel's stack, heap
//!    and tables occupy is claimed too, so the firmware cannot hand it to anything else;
//! 2. find the device tree in the firmware's configuration table (EFI_DTB_TABLE_GUID);
//! 3. `ExitBootServices` (retrying with a fresh memory-map key as the specification requires);
//! 4. clean and invalidate the data cache over the copied image and invalidate the instruction cache, turn the MMU and caches OFF, and branch to the kernel's entry in ARM state with
//!    `r0` = 0, `r1` = [`LOADER_MAGIC`] (the kernel reports it as its boot path) and `r2` = the device tree (the Linux/U-Boot register convention the kernel already follows).
//!
//! WHERE THE FACTS COME FROM: the UEFI specification, 32-bit layouts (SystemTable: BootServices at +60, NumberOfTableEntries at +64, ConfigurationTable at +68; BootServices:
//! AllocatePages +32, GetMemoryMap +40, ExitBootServices +128; configuration-table entries are a 16-byte GUID and a 4-byte pointer; `EFI_PHYSICAL_ADDRESS` is 64 bits even here) and
//! the Arm Architecture Reference Manual ARMv7-A (cache maintenance by MVA, SCTLR, CTR). Nothing is ported. EVIDENCE IS VM ONLY.
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item (firmware ABI walks, MMIO, coprocessor registers), like the other boot roots.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

use core::arch::asm;
use core::ffi::c_void;

/// The kernel image, flat binary linked at [`KERNEL_BASE`] (`llvm-objcopy -O binary boot_aarch32`).
/// Empty when the loader was built without `SYNTHYRION_A32_IMAGE` (see `build.rs`): the loader then refuses to boot.
static KERNEL: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/kernel.bin"));
/// Where the kernel is linked and entered (`boot_aarch32/link.ld`).
const KERNEL_BASE: u64 = 0x4001_0000;
/// The kernel's whole footprint after its base: image + 512 KiB stack + three 16 KiB exception stacks + 32 MiB heap (link.ld), rounded up.
const FOOTPRINT: usize = 34 * 1024 * 1024;
/// What the kernel sees in r1 when this loader started it ("SYNTHYRION").
const LOADER_MAGIC: u32 = 0x5359_4E54;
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
    puts("\nA32-UEFI-LOADER PANIC\n");
    halt()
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
        puts("A32-UEFI-LOADER memmap unavailable\n");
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
        puts("\n");
    }
}

/// The device-tree address from the configuration table, or 0.
#[allow(unsafe_code)]
fn find_dtb(st: *const u8) -> u32 {
    let n = rd_ptr(st, 64);
    let tab = rd_ptr(st, 68) as *const u8;
    for i in 0..n.min(256) {
        // SAFETY: entries are 20 bytes (16-byte GUID, 4-byte pointer) inside the firmware's configuration-table array of `n` entries.
        let (guid, ptr) = unsafe {
            let e = tab.add(i * 20);
            let mut g = [0u8; 16];
            for (k, b) in g.iter_mut().enumerate() {
                *b = e.add(k).read();
            }
            (g, (e.add(16) as *const usize).read_unaligned())
        };
        if guid == DTB_GUID {
            return ptr as u32;
        }
    }
    // This EDK2 build may not publish the device tree in its configuration table when QEMU boots it without -kernel. QEMU's `virt` machine documents where it does put the blob in
    // that case: the base of RAM. The magic (0xd00dfeed, big endian, devicetree specification) decides whether anything is there.
    // SAFETY: 0x4000_0000 is the first byte of QEMU virt RAM, identity-mapped by the firmware; a 4-byte read.
    #[allow(unsafe_code)]
    let magic = unsafe { u32::from_be((0x4000_0000usize as *const u32).read_volatile()) };
    if magic == 0xd00d_feed {
        puts("A32-UEFI-LOADER device tree found at the base of RAM (not in the configuration table)\n");
        return 0x4000_0000;
    }
    0
}

#[no_mangle]
#[allow(unsafe_code)]
pub extern "efiapi" fn efi_main(image: *mut c_void, st: *mut c_void) -> usize {
    if KERNEL.is_empty() {
        // A build made without a kernel must never start anything: say so and stop.
        puts("A32-UEFI-LOADER REFUSED: no kernel image embedded (built without SYNTHYRION_A32_IMAGE)\n");
        halt();
    }
    puts("\nA32-UEFI-LOADER start\n");
    let st = st as *const u8;
    let bs = rd_ptr(st, 60) as *const u8;
    // SAFETY: BootServices function pointers at the offsets the UEFI specification fixes for 32-bit; `bs` came from the system table the firmware passed.
    let (alloc_pages, get_map, exit_bs): (AllocatePages, GetMemoryMap, ExitBootServices) = unsafe {
        (
            core::mem::transmute::<usize, AllocatePages>(rd_ptr(bs, 32)),
            core::mem::transmute::<usize, GetMemoryMap>(rd_ptr(bs, 40)),
            core::mem::transmute::<usize, ExitBootServices>(rd_ptr(bs, 128)),
        )
    };
    dump_map(get_map);
    // 1. claim the kernel's whole footprint at its link address
    let mut addr = KERNEL_BASE;
    let pages = FOOTPRINT / 4096;
    let status = alloc_pages(2 /* AllocateAddress */, 2 /* EfiLoaderData */, pages, &mut addr);
    if status != 0 || addr != KERNEL_BASE {
        puts("A32-UEFI-LOADER FAIL: cannot claim the kernel's address range, status=");
        put_hex(status as u64);
        puts("\n");
        return status | 1;
    }
    // 2. copy the image
    // SAFETY: [KERNEL_BASE, KERNEL_BASE + FOOTPRINT) was just allocated to us and is identity-mapped RAM; the image is smaller than the footprint.
    unsafe {
        core::ptr::copy_nonoverlapping(KERNEL.as_ptr(), KERNEL_BASE as usize as *mut u8, KERNEL.len());
    }
    let dtb = if cfg!(feature = "plant_no_dtb") { 0 } else { find_dtb(st) };
    puts("A32-UEFI-LOADER kernel placed bytes=");
    put_hex(KERNEL.len() as u64);
    puts(" dtb=");
    put_hex(u64::from(dtb));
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
        puts("A32-UEFI-LOADER FAIL: ExitBootServices refused\n");
        return 1;
    }
    puts("A32-UEFI-LOADER boot services exited, entering the kernel\n");
    // 4. caches clean, MMU off, jump
    // (QEMU's TCG does not model caches, so a missing clean cannot be made to fail there; the sequence follows the Arm ARM and is the one real silicon needs.)
    clean_dcache_and_invalidate_icache(KERNEL_BASE as u32, KERNEL.len() as u32);
    enter_kernel(KERNEL_BASE as u32, dtb, LOADER_MAGIC)
}

/// Clean and invalidate the data cache by MVA over [base, base+len) (DCCIMVAC), then invalidate the instruction cache and branch predictor: after this, what the (cached) copy wrote is in
/// memory and no stale instruction survives. The line size is CTR.DminLine (bits 19:16, log2 of words).
#[allow(unsafe_code)]
fn clean_dcache_and_invalidate_icache(base: u32, len: u32) {
    let ctr: u32;
    // SAFETY: CTR is readable at PL1; cache maintenance by MVA on RAM we own; barriers order it.
    unsafe {
        asm!("mrc p15, 0, {c}, c0, c0, 1", c = out(reg) ctr, options(nomem, nostack, preserves_flags));
        let line = 4u32 << ((ctr >> 16) & 0xf);
        let mut a = base & !(line - 1);
        while a < base + len {
            asm!("mcr p15, 0, {a}, c7, c14, 1", a = in(reg) a, options(nostack));
            a += line;
        }
        asm!("dsb", "mov {z}, #0", "mcr p15, 0, {z}, c7, c5, 0", "mcr p15, 0, {z}, c7, c5, 6", "dsb", "isb", z = out(reg) _, options(nostack));
    }
}

/// Mask IRQ/FIQ/abort, switch the MMU and both caches off, and branch to `entry` (ARM state: the target address has bit 0 clear) with r0 = 0, r1 = `magic`, r2 = `dtb`. Does not return.
#[allow(unsafe_code)]
fn enter_kernel(entry: u32, dtb: u32, magic: u32) -> ! {
    // SAFETY: after ExitBootServices nothing else runs. The SCTLR write clears M (bit 0), C (bit 2) and I (bit 12); this code keeps executing through the firmware's identity map, which is
    // the same physical addresses with the MMU off. The branch target is the kernel entry that expects exactly this state (MMU off, interrupts masked, ARM state).
    unsafe {
        asm!(
            "cpsid aif",
            "mrc p15, 0, r3, c1, c0, 0",
            "bic r3, r3, #1",
            "bic r3, r3, #4",
            "bic r3, r3, #0x1000",
            "mcr p15, 0, r3, c1, c0, 0",
            "isb",
            "dsb",
            "isb",
            "bx r4",
            in("r4") entry, in("r0") 0u32, in("r1") magic, in("r2") dtb,
            options(noreturn)
        );
    }
}

/// The Windows-ARM runtime's 64-bit unsigned divide helper. `compiler_builtins` (built for this Windows triple) names it from its 128-bit division, which nothing in this loader calls
/// (the loader divides only 32-bit values, with the hardware `udiv` the target features enable). The linker still needs the symbol, so it is defined here as a stop that SAYS what happened
/// if it were ever reached, never a quiet wrong answer.
#[no_mangle]
#[allow(unsafe_code)]
extern "C" fn __rt_udiv64() -> ! {
    puts("\nA32-UEFI-LOADER PANIC: unexpected 64-bit divide\n");
    halt()
}
