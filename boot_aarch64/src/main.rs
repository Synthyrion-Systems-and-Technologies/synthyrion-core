// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- aarch64 bring-up image (ANY-DEVICE-1, the first non-x86 boot root).
//!
//! WHAT THIS IS. The smallest SYNTHYRION kernel image that boots on an ARMv8-A machine: it runs at whatever
//! exception level the firmware/VMM hands it (EL1 or EL2), prints the SYNTHYRION banner on the PL011 UART,
//! installs an exception-vector table and PROVES it by taking a deliberate BRK exception and returning,
//! reads the generic timer, and runs the SAME arch-independent crates the x86 kernel uses
//! (`synthyrion_crypto` SHA-512 against the FIPS 180-4 vector, `synthyrion_pmm` the physical frame allocator)
//! natively on ARM. It then powers the machine off through PSCI.
//!
//! WHERE THE FACTS COME FROM. The Arm Architecture Reference Manual (system registers, exception
//! vector layout, ESR_ELx encoding, PSCI function ids from the Arm PSCI specification) and the QEMU
//! `virt` machine's documented memory map (PL011 at 0x0900_0000, RAM from 0x4000_0000). Nothing here
//! is ported from any other kernel. `synthyrion_a64` carries the same encodings as tested library code.
//!
//! WHAT THIS IS NOT. Not SMP (secondary cores are parked), no MMU yet (so data accesses are
//! Device-nGnRnE and the build is strict-align), no interrupts, no devices beyond the UART. Each of
//! those is a later step in `docs/SYNTHYRION_KERNEL_DEVICE_MATRIX.md`. It has been run only under
//! `qemu-system-aarch64 -M virt`; it has NOT been run on any ARM silicon.
//!
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item, like the x86 boot
//! roots; there is no way to touch a system register or an MMIO address without it.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

extern crate alloc;

mod authority;
mod irq;
mod smp;
mod mmu;
mod asid_scene;
mod cache_scene;
#[cfg(feature = "scenarios")]
mod vm_scene;
#[cfg(feature = "scenarios")]
mod usr;
#[cfg(feature = "scenarios")]
mod live;
#[cfg(feature = "scenarios")]
mod arena;
#[cfg(feature = "scenarios")]
mod scen;
#[cfg(feature = "scenarios")]
#[path = "../../boot_riscv64/src/scen_select.rs"] // ONE stored copy of the selection rule (RV64-FULL-SPLIT-1)
mod scen_select;
#[cfg(feature = "scenarios")]
mod bootroot;
mod tablewin;

use core::arch::asm;

use core::panic::PanicInfo;

// ───────────────────────────── entry and exception vectors (assembly) ─────────────────────────────
//
// Frame saved on the stack by the vector stubs (288 bytes, 16-aligned):
//   x0..x30 at 0..=240, ELR at 248, SPSR at 256, ESR at 264, FAR at 272, vector index at 280.
#[allow(unsafe_code)] // the entry stub and vector table can only be written in assembly
mod entry_asm {
core::arch::global_asm!(
    r#"
    .section .text.boot, "ax"
    .global _start
_start:
    // Linux arm64 "Image" header (Documentation/arm64/booting: 64 bytes, magic "ARMd" at +56).
    // This is the de-facto boot protocol of QEMU -kernel, U-Boot booti and EDK2: with it the loader
    // hands the device-tree address in x0. Field layout is a published ABI fact, not borrowed code.
    b       1f                      // code0: jump over the header
    .long   0                       // code1
    .quad   0x80000                 // text_offset from the 2 MiB-aligned RAM base
    .quad   __image_size            // effective image size, bss included
    .quad   0x2                     // flags: little-endian, 4 KiB pages
    .quad   0
    .quad   0
    .quad   0
    .long   0x644d5241              // magic "ARMd"
    .long   0                       // reserved
1:  mov     x19, x0                 // the loader passes the device-tree address in x0; keep it
    mov     x20, x1                 // x1 = the SYNTHYRION loader magic when started by boot_aarch64_uefi (0 from QEMU -kernel)
    mrs     x1, mpidr_el1
    and     x1, x1, #0xff           // Aff0 = core number within the cluster
    cbnz    x1, 9f                  // secondary cores: park (SMP is a later step)
    adrp    x1, __stack_top
    add     x1, x1, :lo12:__stack_top
    mov     sp, x1
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    adrp    x2, __bss_end
    add     x2, x2, :lo12:__bss_end
1:  cmp     x1, x2
    b.hs    2f
    str     xzr, [x1], #8
    b       1b
2:  mov     x0, x19
    mov     x1, x20
    bl      a64_main
9:  wfe
    b       9b

    .macro VENT idx
    .balign 0x80
    sub     sp, sp, #288
    stp     x0, x1, [sp, #0]
    mov     x0, #\idx
    b       exc_common
    .endm

    .section .text.vectors, "ax"
    .balign 2048
    .global a64_vectors
a64_vectors:
    VENT 0
    VENT 1
    VENT 2
    VENT 3
    VENT 4
    VENT 5
    VENT 6
    VENT 7
    VENT 8
    VENT 9
    VENT 10
    VENT 11
    VENT 12
    VENT 13
    VENT 14
    VENT 15

    .balign 4
exc_common:
    stp     x2, x3, [sp, #16]
    stp     x4, x5, [sp, #32]
    stp     x6, x7, [sp, #48]
    stp     x8, x9, [sp, #64]
    stp     x10, x11, [sp, #80]
    stp     x12, x13, [sp, #96]
    stp     x14, x15, [sp, #112]
    stp     x16, x17, [sp, #128]
    stp     x18, x19, [sp, #144]
    stp     x20, x21, [sp, #160]
    stp     x22, x23, [sp, #176]
    stp     x24, x25, [sp, #192]
    stp     x26, x27, [sp, #208]
    stp     x28, x29, [sp, #224]
    str     x30, [sp, #240]
    str     x0, [sp, #280]
    mrs     x1, CurrentEL
    cmp     x1, #8
    b.eq    3f
    mrs     x2, elr_el1
    mrs     x3, spsr_el1
    mrs     x4, esr_el1
    mrs     x5, far_el1
    b       4f
3:  mrs     x2, elr_el2
    mrs     x3, spsr_el2
    mrs     x4, esr_el2
    mrs     x5, far_el2
4:  stp     x2, x3, [sp, #248]
    stp     x4, x5, [sp, #264]
    mov     x0, sp
    bl      a64_exception
    ldr     x2, [sp, #248]
    ldr     x3, [sp, #256]          // B17: SPSR is restored from the frame too, so a handler can switch to a task that returns to a different exception level / state
    mrs     x1, CurrentEL
    cmp     x1, #8
    b.eq    5f
    msr     elr_el1, x2
    msr     spsr_el1, x3
    b       6f
5:  msr     elr_el2, x2
    msr     spsr_el2, x3
6:  ldp     x0, x1, [sp, #0]
    ldp     x2, x3, [sp, #16]
    ldp     x4, x5, [sp, #32]
    ldp     x6, x7, [sp, #48]
    ldp     x8, x9, [sp, #64]
    ldp     x10, x11, [sp, #80]
    ldp     x12, x13, [sp, #96]
    ldp     x14, x15, [sp, #112]
    ldp     x16, x17, [sp, #128]
    ldp     x18, x19, [sp, #144]
    ldp     x20, x21, [sp, #160]
    ldp     x22, x23, [sp, #176]
    ldp     x24, x25, [sp, #192]
    ldp     x26, x27, [sp, #208]
    ldp     x28, x29, [sp, #224]
    ldr     x30, [sp, #240]
    add     sp, sp, #288
    eret
    "#
);
}

/// Register frame the vector stubs build (layout fixed by the assembly above).
#[repr(C)]
pub struct Frame {
    pub(crate) x: [u64; 31],
    pub(crate) elr: u64,
    pub(crate) spsr: u64,
    pub(crate) esr: u64,
    pub(crate) far: u64,
    pub(crate) index: u64,
}

// ───────────────────────────── PL011 UART (QEMU virt: 0x0900_0000) ─────────────────────────────
const PL011_BASE: usize = 0x0900_0000;
const UARTDR: usize = 0x000;
const UARTFR: usize = 0x018;
const FR_TXFF: u32 = 1 << 5;

#[allow(unsafe_code)] // MMIO store to the UART data register
fn putc(b: u8) {
    // SAFETY: PL011_BASE is the QEMU virt UART; the flag register is polled so the FIFO is never overrun.
    unsafe {
        while core::ptr::read_volatile((PL011_BASE + UARTFR) as *const u32) & FR_TXFF != 0 {}
        core::ptr::write_volatile((PL011_BASE + UARTDR) as *mut u32, b as u32);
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

fn put_hex(mut v: u64) {
    puts("0x");
    let mut started = false;
    for i in (0..16).rev() {
        let n = ((v >> (i * 4)) & 0xf) as u8;
        if n != 0 || started || i == 0 {
            started = true;
            putc(b"0123456789abcdef"[n as usize]);
        }
    }
    v = 0;
    let _ = v;
}

fn put_dec(mut v: u64) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    if v == 0 {
        putc(b'0');
        return;
    }
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    for b in &buf[i..] {
        putc(*b);
    }
}

// ───────────────────────────── heap: the ONE kernel allocator (HEAP-1) ───────────────────────────────────────
// `synthyrion_hal::kalloc::KAlloc` over `synthyrion_heap::kheap` (size-class pages and page runs, coalescing, double/foreign-free refusal, measured panic-free by the kernel-math census),
// the same allocator the x86 UEFI image runs. The 32 MiB region lives in a `.heap` NOLOAD section that `link.ld` places after the stack, exactly where the old bump arena
// was (`mmu.rs` maps the image pages up to `__stack_bottom` and everything above as read-write, no-execute 2 MiB blocks, so the heap stays outside the image's page table).
// The lock masks IRQ and FIQ while held (`A64Irq`), so an exception handler cannot spin on a lock its own core holds. The control words start zero (`.heap` is NOLOAD and QEMU
// RAM is zero) and `heap_reset` below also sets them explicitly at boot, so a board whose RAM is not zero does not depend on it. SUPERSEDED: the size-class `Bump` that was
// here is kept in `10_core/synthyrion_os/_archived_crates/superseded_2026-10-25_heap1_aarch64/`.
use synthyrion_hal::kalloc::{total_for, A64Irq, KAlloc};

// The span of the `.heap` section, from the linker script (`link.ld`): `bootroot.rs` subtracts it from the RAM it hands the root task. Declared once, here (the same two symbols the old
// bump arena declared, so the image imports no new symbol).
extern "C" {
    static __heap_start: u8;
    static __heap_end: u8;
}

/// The bytes the heap manages (the old arena was 32 MiB too; `KAlloc` keeps 1.2 % of it for its own metadata).
const HEAP_BYTES: usize = 32 * 1024 * 1024;

#[global_allocator]
// NOTE (no unsafe code here: `link_section` is an attribute) CLASS 5 (entry points / ABI symbols): `link_section` only chooses WHERE the static is placed (the `.heap` NOLOAD section `link.ld` defines); it changes no value and no access. What the compiler cannot check is that the
// section exists and is large enough: `link.ld` defines it and sizes it from the static itself (`__heap_start`..`__heap_end` bracket exactly this object), and the image build fails to link if it is missing.
#[allow(unsafe_code)]
#[link_section = ".heap"]
static HEAP: KAlloc<{ total_for(HEAP_BYTES) }, A64Irq> = KAlloc::new();

/// Forget every allocation (single core, between scenarios: everything a finished scenario allocated is dead; and once at boot).
#[allow(unsafe_code)]
fn heap_reset() {
    // SAFETY: single core (secondary cores are parked or run no allocation), called only at boot and between scenarios, when nothing the previous scenario allocated is referenced any more.
    unsafe { HEAP.reset() }
}

/// Name the scenario that is about to run (for the panic line).
#[allow(dead_code)]
fn set_scenario(name: &'static str) {
    CURRENT_SCENARIO.store(name.as_ptr() as *mut u8, core::sync::atomic::Ordering::Relaxed);
    CURRENT_SCENARIO_LEN.store(name.len(), core::sync::atomic::Ordering::Relaxed);
}

/// The physical counter.
#[allow(dead_code)]
#[allow(unsafe_code)]
fn mrs_cntpct() -> u64 {
    let v: u64;
    // SAFETY: reading the physical counter has no side effects.
    unsafe {
        asm!("mrs {v}, cntpct_el0", v = out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

/// The scenario the image is running (for the panic line).
static CURRENT_SCENARIO: core::sync::atomic::AtomicPtr<u8> = core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());
static CURRENT_SCENARIO_LEN: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

// ───────────────────────────── system registers and PSCI ─────────────────────────────
macro_rules! mrs {
    ($reg:literal) => {{
        let v: u64;
        // SAFETY: reading an ID/counter system register has no side effects.
        #[allow(unsafe_code)]
        unsafe {
            asm!(concat!("mrs {}, ", $reg), out(reg) v, options(nomem, nostack, preserves_flags));
        }
        v
    }};
}

fn current_el() -> u64 {
    (mrs!("CurrentEL") >> 2) & 3
}

/// PSCI call (Arm PSCI spec): function id in x0. The conduit is HVC when the guest runs at EL1 and
/// SMC when it runs at EL2 (QEMU virt follows exactly that rule).
#[allow(unsafe_code)] // HVC/SMC conduit instruction
fn psci(fid: u64) -> u64 {
    let mut r = fid;
    // SAFETY: PSCI calls clobber only x0-x3 per the SMC calling convention.
    unsafe {
        if current_el() == 2 {
            asm!("smc #0", inout("x0") r, in("x1") 0u64, in("x2") 0u64, in("x3") 0u64, options(nostack));
        } else {
            asm!("hvc #0", inout("x0") r, in("x1") 0u64, in("x2") 0u64, in("x3") 0u64, options(nostack));
        }
    }
    r
}
const PSCI_VERSION: u64 = 0x8400_0000;
const PSCI_SYSTEM_OFF: u64 = 0x8400_0008;

fn halt() -> ! {
    psci(PSCI_SYSTEM_OFF);
    loop {
        #[allow(unsafe_code)]
        // SAFETY: wfe is a hint instruction.
        unsafe {
            asm!("wfe", options(nomem, nostack));
        }
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    puts("\n!! A64-PANIC: ");
    let n = CURRENT_SCENARIO_LEN.load(core::sync::atomic::Ordering::Relaxed);
    if n != 0 {
        puts("in scenario ");
        // SAFETY: the pointer and length were stored together from a 'static str by the scenario runner.
        #[allow(unsafe_code)]
        let name = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(CURRENT_SCENARIO.load(core::sync::atomic::Ordering::Relaxed), n)) };
        puts(name);
        puts(" at ");
    }
    if let Some(l) = info.location() {
        puts(l.file());
        puts(":");
        put_dec(l.line() as u64);
    }
    puts("\n");
    halt()
}

// ───────────────────────────── exception handling ─────────────────────────────
static mut BRK_SEEN: u32 = 0;

const EC_BRK64: u64 = 0x3c;

/// Called by the vector stubs with the saved frame. Decodes ESR_ELx (EC = bits 31:26, ISS = 24:0).
#[no_mangle]
#[allow(unsafe_code)]
extern "C" fn a64_exception(f: &mut Frame) {
    // EL0 tasks (B17): every exception from a lower exception level belongs to the user-task layer while it is running.
    #[cfg(feature = "scenarios")]
    if synthyrion_a64::user::is_lower_el_a64_vector(f.index) && usr::active() {
        usr::on_lower(f);
        return;
    }
    // IRQ from the current EL (index 5) or from a lower EL in A64 (index 9): the interrupt controller decides what it was.
    if f.index == 5 || f.index == 9 {
        irq::on_irq(current_el());
        return;
    }
    // An armed fault probe (mmu.rs) absorbs data/instruction aborts and resumes; anything else falls through to the unexpected-exception halt below.
    if let Some(new_elr) = mmu::on_abort(f.esr, f.far, f.elr, f.x[30]) {
        f.elr = new_elr;
        return;
    }
    let ec = (f.esr >> 26) & 0x3f;
    if ec == EC_BRK64 {
        // SAFETY: single core, handler is not re-entered.
        unsafe {
            BRK_SEEN += 1;
        }
        puts("A64-EXC vector=");
        put_dec(f.index);
        puts(" EC=");
        put_hex(ec);
        puts(" ISS=");
        put_hex(f.esr & 0x1ff_ffff);
        puts(" (BRK) ELR=");
        put_hex(f.elr);
        puts("\n");
        f.elr += 4; // step over the BRK and resume
        return;
    }
    puts("\n!! A64-UNEXPECTED-EXCEPTION vector=");
    put_dec(f.index);
    puts(" EC=");
    put_hex(ec);
    puts(" ESR=");
    put_hex(f.esr);
    puts(" ELR=");
    put_hex(f.elr);
    puts(" FAR=");
    put_hex(f.far);
    puts("\n");
    halt()
}

#[allow(unsafe_code)]
fn install_vectors() {
    extern "C" {
        static a64_vectors: u8;
    }
    // SAFETY: a64_vectors is the 2 KiB-aligned table above; VBAR for the current EL.
    unsafe {
        let v = core::ptr::addr_of!(a64_vectors) as u64;
        if current_el() == 2 {
            asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
        } else {
            asm!("msr vbar_el1, {}", "isb", in(reg) v, options(nostack));
        }
    }
}

// (the MMU moved to mmu.rs in B17: 4 KiB pages with W^X; the 1 GiB identity-block version it replaces is in git history)

// ───────────────────────────── the self-tests ─────────────────────────────
fn hex_digest(d: &[u8; 64], out: &mut [u8; 128]) {
    for (i, b) in d.iter().enumerate() {
        out[2 * i] = b"0123456789abcdef"[(b >> 4) as usize];
        out[2 * i + 1] = b"0123456789abcdef"[(b & 15) as usize];
    }
}

/// FIPS 180-4 / NIST CAVP example: SHA-512("abc").
const SHA512_ABC: &[u8; 128] = b"ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f";

fn check(name: &str, ok: bool, fails: &mut u32) {
    puts(name);
    if ok {
        puts(" PASS\n");
    } else {
        puts(" FAIL\n");
        *fails += 1;
    }
}

#[no_mangle]
#[allow(unsafe_code)]
extern "C" fn a64_main(dtb_in: u64, boot_magic: u64) -> ! {
    // x0 = device-tree address, given by the loader because the image carries the arm64 Image header.
    // (A bare ELF gets x0 = 0 from QEMU; that was measured, which is why the header exists.)
    let dtb = dtb_in;
    heap_reset(); // the allocator starts from a known state whatever the RAM held
    puts("\nSYNTHYRION OS aarch64 bring-up (ANY-DEVICE-1)\n");
    puts(if boot_magic == 0x5359_4E54_5545_4649 { "A64-BOOT-PATH=UEFI-LOADER (EDK2/AAVMF -> boot_aarch64_uefi -> this kernel)\n" } else { "A64-BOOT-PATH=DIRECT (-kernel)\n" });
    let el = current_el();
    puts("A64-EL=");
    put_dec(el);
    puts("\nA64-MIDR=");
    put_hex(mrs!("MIDR_EL1"));
    puts("\nA64-MPIDR=");
    put_hex(mrs!("MPIDR_EL1"));
    puts("\nA64-CNTFRQ=");
    put_dec(mrs!("CNTFRQ_EL0"));
    puts(" Hz\n");

    install_vectors();
    let mut fails = 0u32;

    // Device tree handed over by the loader: magic 0xd00dfeed, big-endian (devicetree spec).
    // SAFETY: QEMU places the DTB at the address passed in x0; a zero or wrong value is detected by the magic.
    let magic = if dtb != 0 { unsafe { u32::from_be(core::ptr::read_volatile(dtb as *const u32)) } } else { 0 };
    puts("A64-DTB addr=");
    put_hex(dtb);
    puts(" magic=");
    put_hex(magic as u64);
    puts("\n");
    check("A64-TEST dtb-magic", magic == 0xd00d_feed, &mut fails);

    // Hardware discovery from the device tree, through the bounds-checked synthyrion_fdt reader: RAM and CPU count.
    if magic == 0xd00d_feed {
        // SAFETY: the header's totalsize (big-endian u32 at +4) bounds the blob; the reader re-validates it.
        let total = unsafe { u32::from_be(core::ptr::read_volatile((dtb + 4) as *const u32)) } as usize;
        // SAFETY: total is bounded to 1 MiB and the blob is only read; the parser re-validates every offset.
        let blob = unsafe { core::slice::from_raw_parts(dtb as *const u8, total.min(1 << 20)) };
        match synthyrion_fdt::Fdt::parse(blob) {
            Ok(fdt) => {
                authority::note_dtb(&fdt);
                puts("A64-AUTH source=");
                puts(match authority::source() { synthyrion_crypto::authority512::Source::FirmwareSeed => "firmware-rng-seed", synthyrion_crypto::authority512::Source::CountersOnly => "counter-only" });
                if authority::opted_out() {
                    puts(" (allow_counter_only: this build opted out of the seed requirement)");
                }
                puts("\n");
                let mut mem = [(0u64, 0u64); 4];
                let nmem = fdt.memory_regions(&mut mem).unwrap_or(0);
                let ncpu = fdt.cpu_count().unwrap_or(0);
                smp::note_ncpu(ncpu as u64);
                #[cfg(feature = "scenarios")]
                if nmem > 0 {
                    bootroot::note_memory(mem[0], dtb, total as u64);
                }
                puts("A64-FDT memory regions=");
                put_dec(nmem as u64);
                if nmem > 0 {
                    puts(" first=");
                    put_hex(mem[0].0);
                    puts("+");
                    put_hex(mem[0].1);
                }
                puts(" cpus=");
                put_dec(ncpu as u64);
                puts("\n");
                // The kernel runs at 0x4008_0000 and the identity map covers 0x4000_0000..0x8000_0000: the RAM the
                // tree reports must contain the kernel and fit inside that map, or the map is wrong for this board.
                let ok = nmem >= 1 && mem[0].0 <= 0x4008_0000 && mem[0].0 + mem[0].1 > 0x4010_0000 && mem[0].0 + mem[0].1 <= 0x8000_0000 && ncpu >= 1;
                check("A64-TEST fdt-ram-contains-kernel-and-fits-identity-map", ok, &mut fails);
            }
            Err(_) => check("A64-TEST fdt-parse", false, &mut fails),
        }
    }

    // MMU: identity map, then prove it is really on by doing what Device memory forbids: an atomic
    // read-modify-write and an unaligned load (both fault on Device-nGnRnE, i.e. with the MMU off).
    let mmu_on = mmu::enable(el == 2);
    check("A64-TEST mmu-enabled (SCTLR.M=1)", mmu_on, &mut fails);
    if mmu_on {
        let ctr = core::sync::atomic::AtomicU64::new(40);
        let old = ctr.fetch_add(2, core::sync::atomic::Ordering::SeqCst);
        check("A64-TEST atomic-rmw-on-normal-memory", old == 40 && ctr.load(core::sync::atomic::Ordering::SeqCst) == 42, &mut fails);
        let buf: [u8; 8] = [0, 0x11, 0x22, 0x33, 0x44, 0, 0, 0];
        // SAFETY: reads 4 bytes inside `buf` at offset 1 (unaligned on purpose).
        let w = unsafe { core::ptr::read_unaligned(buf.as_ptr().add(1) as *const u32) };
        check("A64-TEST unaligned-load-on-normal-memory", w == 0x4433_2211, &mut fails);
    }

    // W^X and the page tables, proved by the CPU: each probe is an access the tables must refuse (or allow), and the abort syndrome is decoded.
    if mmu_on {
        use synthyrion_a64::abort::{Access, FaultStatus};
        let t_fn = a64_main as *const () as usize as u64;
        // 1. the kernel text is not writable: store the word already there (harmless if it were allowed)
        let word = mmu::probe_read(t_fn);
        mmu::arm(true);
        mmu::probe_write(t_fn, word);
        mmu::arm(false);
        let r = mmu::take();
        check("A64-TEST text-is-not-writable (permission fault on a store)", matches!(r, Some(x) if x.abort.access == Access::Write && matches!(x.abort.status, FaultStatus::Permission { .. }) && x.addr == t_fn), &mut fails);
        // 2. a read-only data page is not writable, but is readable
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RO, 0x1234_5678);
        let _ = mmu::probe_read(mmu::PAGE_RO);
        mmu::arm(false);
        let r = mmu::take();
        check("A64-TEST read-only-page-refuses-a-store (and a load is fine)", matches!(r, Some(x) if x.abort.access == Access::Write && x.addr == mmu::PAGE_RO), &mut fails);
        // 3. the read-write page works and raises nothing
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RW, 0xA5A5_0001);
        let back = mmu::probe_read(mmu::PAGE_RW);
        mmu::arm(false);
        check("A64-TEST read-write-page-round-trips-without-a-fault", mmu::take().is_none() && back == 0xA5A5_0001, &mut fails);
        // 4. data is not executable: put a `ret` on the no-execute page and call it
        mmu::probe_write(mmu::PAGE_NX, 0xd65f_03c0);
        // SAFETY: instruction-cache maintenance after writing code; no memory effect the compiler tracks.
        unsafe {
            asm!("dsb ish", "ic iallu", "dsb ish", "isb", options(nostack));
        }
        mmu::arm(true);
        mmu::probe_call(mmu::PAGE_NX);
        mmu::arm(false);
        let r = mmu::take();
        check("A64-TEST data-page-is-not-executable (permission fault on a fetch)", matches!(r, Some(x) if x.abort.access == Access::Exec && matches!(x.abort.status, FaultStatus::Permission { .. }) && x.addr == mmu::PAGE_NX), &mut fails);
        // 5. an address no table maps is a translation fault
        mmu::arm(true);
        let _ = mmu::probe_read(mmu::UNMAPPED);
        mmu::arm(false);
        let r = mmu::take();
        check("A64-TEST unmapped-address-is-a-translation-fault", matches!(r, Some(x) if x.abort.access == Access::Read && matches!(x.abort.status, FaultStatus::Translation { .. }) && x.addr == mmu::UNMAPPED), &mut fails);
    }

    // Exception vectors: take a BRK and come back with every register intact.
    // SAFETY: BRK raises a synchronous exception handled by a64_exception, which steps over it.
    let before = unsafe { BRK_SEEN };
    let keep: u64;
    // SAFETY: `brk` raises a synchronous exception that a64_exception handles and steps over; `keep` is written by the asm only.
    unsafe {
        asm!("mov {k}, #0x5a5a", "brk #0x7", k = out(reg) keep, options(nostack));
    }
    // SAFETY: reads the static the BRK handler wrote; single core, the handler has returned.
    check("A64-TEST exception-vector-roundtrip", unsafe { BRK_SEEN } == before + 1 && keep == 0x5a5a, &mut fails);

    // Generic timer advances.
    let t0 = mrs!("CNTPCT_EL0");
    let mut t1 = t0;
    let mut spins = 0u32;
    while t1 == t0 && spins < 10_000_000 {
        t1 = mrs!("CNTPCT_EL0");
        spins += 1;
    }
    check("A64-TEST generic-timer-advances", t1 > t0, &mut fails);

    // Interrupts: GICv2 + the physical timer. Five ticks at 10 ms must arrive through the distributor and the CPU interface, be handled at the current EL, and take about 50 ms.
    let gic_ok = irq::gic_init();
    puts("A64-GIC=v");
    put_dec(u64::from(irq::version()));
    puts("\n");
    check("A64-TEST gic-present", gic_ok, &mut fails);
    if gic_ok {
        let freq = mrs!("CNTFRQ_EL0");
        let t_start = mrs!("CNTPCT_EL0");
        irq::timer_start(freq, 10);
        irq::irq_enable();
        let deadline = t_start + freq / 2; // give up after 500 ms
        while irq::ticks() < 5 && mrs!("CNTPCT_EL0") < deadline {
            core::hint::spin_loop(); // bounded by the deadline: a lost interrupt must END the test, not hang it (a wfi here would sleep for ever)
        }
        let t_end = mrs!("CNTPCT_EL0");
        irq::irq_disable();
        irq::timer_stop();
        let got = irq::ticks();
        let ms = (t_end - t_start) * 1000 / freq;
        puts("A64-IRQ ticks=");
        put_dec(got);
        puts(" in ");
        put_dec(ms);
        puts(" ms, handled at EL");
        put_dec(irq::last_el());
        puts(", spurious=");
        put_dec(irq::spurious());
        puts(" other=");
        put_dec(irq::other());
        puts("\n");
        check("A64-TEST timer-interrupt-delivered (5 ticks of 10 ms, 40..400 ms)", got >= 5 && (40..400).contains(&ms) && irq::last_el() == el, &mut fails);
    }

    // The microkernel's own IPC / notification / fault / untyped-memory scenarios, the same assertions the host tests run (see scen.rs and build.rs).
    #[cfg(feature = "scenarios")]
    {
        let mut ran = 0u32;
        // Proof knob (build-time env, used by b17_scen_proof.py): run only the scenario whose name ends with this text, so a planted fault is convicted by the scenario it is aimed at.
        let only = option_env!("SYNTHYRION_SCEN_ONLY");
        // ARM-FULL-ROWS-1: the complement of `only`, so nightly rows can split the sweep; the image declares ITS OWN total (`selected`), by the one rule of boot_riscv64/src/scen_select.rs
        let except = option_env!("SYNTHYRION_SCEN_EXCEPT");
        let selected = scen::SCENARIOS.iter().filter(|(n, _)| scen_select::selected(n, only, except)).count();
        // dev knob (never in a proof run): skip the microkernel scenarios to iterate on the layers after them
        let skip_mk = option_env!("SYNTHYRION_SKIP_SCEN").is_some();
        for (name, f) in scen::SCENARIOS {
            if skip_mk {
                break;
            }
            if !scen_select::selected(name, only, except) {
                continue;
            }
            CURRENT_SCENARIO.store(name.as_ptr() as *mut u8, core::sync::atomic::Ordering::Relaxed);
            CURRENT_SCENARIO_LEN.store(name.len(), core::sync::atomic::Ordering::Relaxed);
            puts("A64-SCEN ");
            puts(name);
            puts("
");
            f();
            heap_reset();
            ran += 1;
        }
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        puts("A64-SCEN-TOTAL ran=");
        put_dec(ran as u64);
        puts(" of ");
        put_dec(selected as u64);
        puts("
");
        check("A64-TEST microkernel-scenarios (kernel_ipc + sel4_equiv)", skip_mk || (ran as usize == selected && ran > 0), &mut fails);
    }

    // LIVE scenarios: real MMU faults and a real timer interrupt drive the microkernel's fault delivery and notification objects (see live.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        let n = live::run_all(mrs!("CNTFRQ_EL0"));
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        puts("A64-LIVE-TOTAL ran=");
        put_dec(n as u64);
        puts("\n");
        check("A64-TEST live-scenarios (hardware faults and interrupts drive the microkernel)", n == 4, &mut fails);
    }

    // EL0 user tasks: own page tables, context switch, SVC gate, timer preemption, a user-level supervisor (usr.rs). EL1 only.
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        if el == 1 {
            let f = usr::run_scenarios(mrs!("CNTFRQ_EL0"));
            CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
            check("A64-TEST user-tasks (EL0 contexts, SVC gate, preemption, user supervisor)", f == 0, &mut fails);
        } else {
            puts("A64-SKIP user-tasks at EL2: an EL0 task under EL2 needs the VHE/TGE configuration this image does not build
");
        }
    }

    // SMP: PSCI CPU_ON brings the other cores up; a big lock, inter-core signals, per-core timers, the single-core microkernel under the lock (smp.rs). Skipped by name on a one-core machine.
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        let f = smp::run_scenarios(mrs!("CNTFRQ_EL0"), el == 2);
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        check("A64-TEST smp (PSCI CPU_ON, big lock, SGI, per-core timers, kernel under the lock)", f == 0, &mut fails);
    }

    // F24 (d): the root task boots through `Kernel::boot_root_task` over the device tree's real RAM (bootroot.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on {
        bootroot::run(&mut fails);
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
    }

    // F21-G1: AArch64 ASIDs and TLB invalidation on real translation trees (asid_scene.rs). EL1 only: TTBR0_EL2 has no ASID field in the non-VHE layout this image uses at EL2.
    if mmu_on {
        if el == 1 {
            asid_scene::run(&mut fails);
        } else {
            puts("A64-SKIP asid-scene at EL2: TTBR0_EL2 (non-VHE) has no ASID field
");
        }
    }

    // F21-G2: AArch64 cache maintenance (cache_scene.rs): the instructions are issued over the planned range, once per line, without faulting and without losing data.
    if mmu_on {
        cache_scene::run(el == 2, &mut fails);
    }

    // F22b / F22c (ARM): an EL1 guest under the kernel at EL2 -- a stage-2 space made from a capability object and a virtual interrupt injected by capability (vm_scene.rs). EL2 only.
    #[cfg(feature = "scenarios")]
    if mmu_on {
        if el == 2 {
            vm_scene::run(&mut fails);
            vm_scene::run_two(&mut fails);
            vm_scene::run_timer(&mut fails);
            vm_scene::run_blocks(&mut fails);
            vm_scene::run_maint(&mut fails);
            CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        } else {
            puts("A64-SKIP vm-scene at EL1: a guest under the kernel needs the kernel at EL2
");
        }
    }

    // Shared arch-independent crates, same source as the x86 kernel.
    let d = synthyrion_crypto::sha512::sha512(b"abc");
    let mut hex = [0u8; 128];
    hex_digest(&d, &mut hex);
    check("A64-TEST shared-crate synthyrion_crypto sha512(abc)", &hex == SHA512_ABC, &mut fails);

    let mut pmm = synthyrion_pmm::FrameAllocator::new(1024);
    let a = pmm.alloc();
    let b = pmm.alloc();
    let ok = a.is_some() && b.is_some() && a != b && pmm.used() == 2;
    if let Some(fr) = a {
        pmm.free(fr);
    }
    check("A64-TEST shared-crate synthyrion_pmm alloc/free", ok && pmm.used() == 1 && pmm.total() == 1024, &mut fails);

    puts("A64-PSCI-VERSION=");
    put_hex(psci(PSCI_VERSION));
    puts("\n");

    if fails == 0 {
        puts("SYNT-A64-BOOT-OK\n");
    } else {
        puts("SYNTHYRION-A64-BOOT-FAIL count=");
        put_dec(fails as u64);
        puts("\n");
    }
    halt()
}
