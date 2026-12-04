// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- AArch32 bring-up image (B18 / F25c, owner ruling SEL4-SUPERSET-2: "AArch32 is to be sized by the lane").
//!
//! WHAT THIS IS. The SYNTHYRION microkernel on an ARMv7-A machine with LPAE, in the same shape as the AArch64 port: it runs at whatever mode the loader hands it (SVC, or Hyp which it
//! drops out of), prints the SYNTHYRION banner on the PL011 UART, installs the exception vector table and proves it with a deliberate UNDEFINED instruction, turns the MMU on with a
//! 4 KiB-page LONG-DESCRIPTOR (LPAE) table set with W^X and proves every permission with a recorded fault, takes real timer interrupts through the GICv2, and runs the microkernel's
//! own scenarios (the same assertions the host tests run), a live set (real MMU faults and a real interrupt drive the kernel's fault and notification objects) and USER-MODE tasks
//! behind an `svc` gate (own page tables, context switch, timer preemption, a user-level fault supervisor). It then powers the machine off through PSCI.
//!
//! WHERE THE FACTS COME FROM. The Arm Architecture Reference Manual ARMv7-A and ARMv7-R edition (DDI 0406C): CPSR modes, the exception vectors and return addresses, CP15 registers, the
//! long-descriptor format and the LPAE fault status; the Arm PSCI specification; the QEMU `virt` machine's memory map. Nothing here is ported from any other kernel. `synthyrion_a32` carries
//! the encodings as host-tested library code.
//!
//! WHAT THIS IS NOT. EVIDENCE IS VM ONLY: it has run under `qemu-system-arm -M virt -cpu cortex-a15` and on no AArch32 silicon (none is owned). Not SMP (one core), no caches modelled
//! (TCG does not model them), no UEFI loader (rustc has no ARM UEFI target; sized in docs/kernel/SYNTHYRION_AARCH32_SIZING_2026-10-24.md), no Hyp-mode kernel.
//!
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item, like the other boot roots; there is no way to touch a coprocessor register or an MMIO address without it.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

extern crate alloc;

mod authority;
mod irq;
mod mmu;
#[cfg(feature = "scenarios")]
mod hyp;
#[cfg(feature = "scenarios")]
mod smp;
#[cfg(feature = "scenarios")]
mod live;
#[cfg(feature = "scenarios")]
mod arena;
#[cfg(feature = "scenarios")]
#[path = "../../boot_aarch64/src/scen.rs"] // ONE stored copy, shared with the AArch64 image (KERNEL-FIRST-2)
mod scen;
#[cfg(feature = "scenarios")]
#[path = "../../boot_riscv64/src/scen_select.rs"] // ONE stored copy of the selection rule (RV64-FULL-SPLIT-1)
mod scen_select;
#[cfg(feature = "scenarios")]
mod usr;

use core::alloc::{GlobalAlloc, Layout};
use core::arch::asm;
use core::cell::UnsafeCell;
use core::panic::PanicInfo;

// ───────────────────────────── entry and exception vectors (assembly) ─────────────────────────────
//
// The frame an exception stub builds on the exception mode's own stack (80 bytes, 8-aligned), lowest address first:
//   index (stub number), far (DFAR/IFAR), fsr (DFSR/IFSR), spsr, sp_usr, lr_usr, r0..r12, pc (the address to resume at).
// `pc` is the instruction to RETRY for an IRQ and the aborts, and the NEXT instruction for an SVC and an UNDEFINED instruction (synthyrion_a32::retry_or_next_pc).
#[allow(unsafe_code)] // the entry stub and vector table can only be written in assembly
mod entry_asm {
    core::arch::global_asm!(
        r#"
    .arch_extension virt
    .section .text.boot, "ax"
    .arm
    .global _start
_start:
    mrs     r4, cpsr
    and     r8, r4, #0x1f           @ the mode the loader started us in (kept for a32_main)
    cmp     r8, #0x1a               @ Hyp?
    bne     1f
    mov     r4, #3
    mcr     p15, 4, r4, c14, c1, 0  @ CNTHCTL: PL1PCTEN | PL1PCEN, so the kernel at PL1 may read the counter and use the physical timer
    mrc     p15, 0, r5, c0, c0, 5
    and     r5, r5, #3
    add     r5, r5, #1
    lsl     r5, r5, #12
    movw    r6, #:lower16:A32_HYP_STACKS
    movt    r6, #:upper16:A32_HYP_STACKS
    add     sp, r6, r5              @ Hyp mode's own stack (this core's 4 KiB)
    movw    r5, #:lower16:A32_HVBAR_SKIP
    movt    r5, #:upper16:A32_HVBAR_SKIP
    ldr     r5, [r5]
    cmp     r5, #0
    bne     0f
    movw    r6, #:lower16:a32_hyp_vectors
    movt    r6, #:upper16:a32_hyp_vectors
    mcr     p15, 4, r6, c12, c0, 0  @ HVBAR: the kernel keeps Hyp mode and owns its vector table (hyp.rs)
0:  mov     r5, #0
    mcr     p15, 4, r5, c1, c1, 0   @ HCR = 0: nothing is trapped until the kernel asks
    isb
    mov     r4, #0x1d3              @ SPSR_hyp: SVC mode, A/I/F masked
    msr     spsr_hyp, r4
    adr     r4, 1f
    msr     elr_hyp, r4
    eret
1:  cpsid   if, #0x13               @ SVC mode, IRQ and FIQ masked
    mov     r7, r2                  @ r2 = the device-tree address (r0 = 0, r1 = machine id from QEMU / U-Boot, or the SYNTHYRION loader magic from boot_aarch32_uefi)
    mov     r9, r1
    movw    r0, #:lower16:__abt_stack_top
    movt    r0, #:upper16:__abt_stack_top
    cps     #0x17
    mov     sp, r0
    movw    r0, #:lower16:__und_stack_top
    movt    r0, #:upper16:__und_stack_top
    cps     #0x1b
    mov     sp, r0
    movw    r0, #:lower16:__irq_stack_top
    movt    r0, #:upper16:__irq_stack_top
    cps     #0x12
    mov     sp, r0
    cps     #0x13
    movw    sp, #:lower16:__stack_top
    movt    sp, #:upper16:__stack_top
    movw    r1, #:lower16:__bss_start
    movt    r1, #:upper16:__bss_start
    movw    r2, #:lower16:__bss_end
    movt    r2, #:upper16:__bss_end
    mov     r3, #0
2:  cmp     r1, r2
    bhs     3f
    str     r3, [r1], #4
    b       2b
3:  mov     r0, r7
    mov     r1, r8
    mov     r2, r9
    bl      a32_main
4:  wfe
    b       4b

    @ One stub per exception. The CPU has switched to the exception's own mode, saved the interrupted CPSR in SPSR_<mode> and the return address in LR_<mode>.
    .macro VENT name, idx, bias, fsrop1, fsrcrm, farop2
    .balign 4
\name:
    sub     lr, lr, #\bias
    stmdb   sp!, {{lr}}              @ pc
    stmdb   sp!, {{r0-r12}}
    sub     sp, sp, #24
    mrs     r0, spsr
    str     r0, [sp, #12]
    add     r1, sp, #16
    stmia   r1, {{sp, lr}}^          @ the USER-bank sp and lr
    mov     r0, #\idx
    str     r0, [sp, #0]
    .if \fsrop1
    mrc     p15, 0, r0, c5, c0, \fsrcrm   @ DFSR (0) / IFSR (1)
    mrc     p15, 0, r1, c6, c0, \farop2   @ DFAR (0) / IFAR (2)
    str     r0, [sp, #8]
    str     r1, [sp, #4]
    .endif
    mov     r0, sp
    bl      a32_exception
    b       a32_return
    .endm

    .section .text.vectors, "ax"
    .balign 32
    .global a32_vectors
a32_vectors:
    b       a32_v_reset
    b       a32_v_und
    b       a32_v_svc
    b       a32_v_pabt
    b       a32_v_dabt
    b       a32_v_hyp
    b       a32_v_irq
    b       a32_v_fiq

    VENT a32_v_und,  0, {b_und}, 0, 0, 0
    VENT a32_v_svc,  1, {b_svc}, 0, 0, 0
    VENT a32_v_pabt, 2, {b_pabt}, 1, 1, 2
    VENT a32_v_dabt, 3, {b_dabt}, 1, 0, 0
    VENT a32_v_irq,  4, {b_irq}, 0, 0, 0
    VENT a32_v_reset, 5, 0, 0, 0, 0
    VENT a32_v_hyp,  6, 0, 0, 0, 0
    VENT a32_v_fiq,  7, 4, 0, 0, 0

    .balign 4
a32_return:
    ldr     r0, [sp, #12]
    msr     spsr_cxsf, r0
    add     r1, sp, #16
    ldmia   r1, {{sp, lr}}^
    nop
    add     sp, sp, #24
    ldmia   sp!, {{r0-r12, pc}}^     @ pops the registers and the pc, and copies SPSR into CPSR
    "#,
        // The return-address bias of each vector comes from synthyrion_a32 (host-tested): the single source of truth, so a wrong bias there breaks THIS image (the self-tests check the recorded pc).
        b_und = const synthyrion_a32::lr_bias(synthyrion_a32::Exc::Undef),
        b_svc = const synthyrion_a32::lr_bias(synthyrion_a32::Exc::Svc),
        b_pabt = const synthyrion_a32::lr_bias(synthyrion_a32::Exc::PrefetchAbort),
        b_dabt = const synthyrion_a32::lr_bias(synthyrion_a32::Exc::DataAbort),
        b_irq = const synthyrion_a32::lr_bias(synthyrion_a32::Exc::Irq),
    );
}

/// Register frame the vector stubs build (layout fixed by the assembly above).
#[repr(C)]
pub struct Frame {
    pub(crate) index: u32,
    pub(crate) far: u32,
    pub(crate) fsr: u32,
    pub(crate) spsr: u32,
    pub(crate) sp_usr: u32,
    pub(crate) lr_usr: u32,
    pub(crate) r: [u32; 13],
    pub(crate) pc: u32,
}

/// Vector stub numbers (the `idx` of each `VENT` above).
pub const V_UND: u32 = 0;
pub const V_SVC: u32 = 1;
pub const V_PABT: u32 = 2;
pub const V_DABT: u32 = 3;
pub const V_IRQ: u32 = 4;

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

/// `core::fmt` over the UART, for the few places that print a `Debug` value.
struct Uart;
impl core::fmt::Write for Uart {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        puts(s);
        Ok(())
    }
}

fn put_hex(v: u64) {
    puts("0x");
    let mut started = false;
    for i in (0..16).rev() {
        let n = ((v >> (i * 4)) & 0xf) as u8;
        if n != 0 || started || i == 0 {
            started = true;
            putc(b"0123456789abcdef"[n as usize]);
        }
    }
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

// ───────────────────────────── heap: size classes over one arena, freed blocks are reused (single core) ──────
// Power-of-two size classes from 16 B; a block is aligned to min(its size, 4 KiB). A freed block goes on its class's list and the next request of that class takes it back; fresh
// memory comes from a bump cursor over `__heap_start..__heap_end`. Nothing is coalesced. Pointers are 32 bits here: every address is a `usize`.
const CLASSES: usize = 28;
struct Bump {
    next: UnsafeCell<usize>,
    free: UnsafeCell<[usize; CLASSES]>,
}
#[allow(unsafe_code)] // single-core bring-up: there is no concurrent access
// SAFETY: the allocator state is touched by one core only (single-core bring-up), so there is no concurrent access.
unsafe impl Sync for Bump {}

extern "C" {
    static __heap_start: u8;
    static __heap_end: u8;
}

fn class_of(size: usize, align: usize) -> Option<(usize, usize)> {
    let need = size.max(align).max(16).checked_next_power_of_two()?;
    let c = need.trailing_zeros() as usize - 4;
    if c < CLASSES {
        Some((c, need))
    } else {
        None
    }
}

#[allow(unsafe_code)] // GlobalAlloc is an unsafe trait by definition
// SAFETY: GlobalAlloc is an unsafe trait; the impl upholds its contract (size and alignment honoured, no overlap between live blocks, null on failure), argued at each method.
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let Some((c, blk)) = class_of(l.size(), l.align()) else { return core::ptr::null_mut() };
        let free = &mut *self.free.get();
        let head = free[c];
        if head != 0 {
            free[c] = *(head as *const usize);
            return head as *mut u8;
        }
        let start = core::ptr::addr_of!(__heap_start) as usize;
        let end = core::ptr::addr_of!(__heap_end) as usize;
        let cur = *self.next.get();
        let base = if cur == 0 { start } else { cur };
        let al = blk.min(4096);
        let Some(aligned) = base.checked_add(al - 1).map(|v| v & !(al - 1)) else { return core::ptr::null_mut() };
        match aligned.checked_add(blk) {
            Some(e) if e <= end => {
                *self.next.get() = e;
                aligned as *mut u8
            }
            _ => core::ptr::null_mut(),
        }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if let Some((c, _)) = class_of(l.size(), l.align()) {
            let free = &mut *self.free.get();
            *(p as *mut usize) = free[c];
            free[c] = p as usize;
        }
    }
}

#[global_allocator]
static HEAP: Bump = Bump { next: UnsafeCell::new(0), free: UnsafeCell::new([0; CLASSES]) };

/// Forget every allocation (single core, between scenarios: everything a finished scenario allocated is dead).
#[allow(unsafe_code)]
#[cfg(feature = "scenarios")]
fn heap_reset() {
    // SAFETY: single core; called only between scenarios, when nothing allocated by the previous one is referenced any more.
    unsafe {
        *HEAP.next.get() = 0;
        *HEAP.free.get() = [0; CLASSES];
    }
}

/// Name the scenario that is about to run (for the panic line).
#[allow(dead_code)]
fn set_scenario(name: &'static str) {
    CURRENT_SCENARIO.store(name.as_ptr() as *mut u8, core::sync::atomic::Ordering::Relaxed);
    CURRENT_SCENARIO_LEN.store(name.len(), core::sync::atomic::Ordering::Relaxed);
}

/// The scenario the image is running (for the panic line).
static CURRENT_SCENARIO: core::sync::atomic::AtomicPtr<u8> = core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());
static CURRENT_SCENARIO_LEN: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

// ───────────────────────────── coprocessor registers and PSCI ─────────────────────────────
macro_rules! mrc {
    ($op1:literal, $crn:literal, $crm:literal, $op2:literal) => {{
        let v: u32;
        // SAFETY: reading an ID/counter register has no side effects.
        #[allow(unsafe_code)]
        unsafe {
            asm!(concat!("mrc p15, ", $op1, ", {}, ", $crn, ", ", $crm, ", ", $op2), out(reg) v, options(nomem, nostack, preserves_flags));
        }
        v
    }};
}

/// The 64-bit physical counter (CNTPCT, `mrrc p15, 0, lo, hi, c14`).
#[allow(dead_code)]
#[allow(unsafe_code)]
fn mrs_cntpct() -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: reading the physical counter has no side effects.
    unsafe {
        asm!("mrrc p15, 0, {lo}, {hi}, c14", lo = out(reg) lo, hi = out(reg) hi, options(nomem, nostack, preserves_flags));
    }
    (u64::from(hi) << 32) | u64::from(lo)
}

fn cntfrq() -> u64 {
    u64::from(mrc!("0", "c14", "c0", "0"))
}

/// The mode the loader started the image in (CPSR.M), recorded at boot: it picks the PSCI conduit (Hyp: SMC, as on AArch64 at EL2; SVC: HVC).
static BOOT_MODE: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// The mode the image was started in (`synthyrion_a32::MODE_HYP` or SVC): it picks the PSCI conduit.
#[cfg(feature = "scenarios")]
fn boot_mode() -> u32 {
    BOOT_MODE.load(core::sync::atomic::Ordering::Relaxed)
}

/// PSCI call (Arm PSCI spec, SMC32 convention): function id in r0.
#[allow(unsafe_code)]
fn psci(fid: u32) -> u32 {
    let mut r = fid;
    // SAFETY: PSCI calls clobber only r0-r3 per the SMC calling convention.
    unsafe {
        if BOOT_MODE.load(core::sync::atomic::Ordering::Relaxed) == synthyrion_a32::MODE_HYP {
            asm!(".arch_extension sec", "smc #0", inout("r0") r, in("r1") 0u32, in("r2") 0u32, in("r3") 0u32, options(nostack));
        } else {
            asm!(".arch_extension virt", "hvc #0", inout("r0") r, in("r1") 0u32, in("r2") 0u32, in("r3") 0u32, options(nostack));
        }
    }
    r
}

fn halt() -> ! {
    psci(synthyrion_a32::PSCI_SYSTEM_OFF);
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
    puts("\n!! A32-PANIC: ");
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
        put_dec(u64::from(l.line()));
    }
    puts("\n");
    halt()
}

// ───────────────────────────── exception handling ─────────────────────────────
static UDF_SEEN: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// What the SYNTHYRION UEFI loader (`boot_aarch32_uefi`) puts in r1 ("SYNTHYRION"); QEMU and U-Boot put a machine id there.
const LOADER_MAGIC: u32 = 0x5359_4E54;

/// The ARM-state encoding of `udf #7`, the deliberate undefined instruction the vector self-test executes.
const UDF_7: u32 = 0xE7F0_00F7;

/// Called by the vector stubs with the saved frame.
#[no_mangle]
#[allow(unsafe_code)]
extern "C" fn a32_exception(f: &mut Frame) {
    let user = synthyrion_a32::is_user(f.spsr);
    // User-mode tasks (B18): every exception from user mode belongs to the user-task layer while it is running.
    #[cfg(feature = "scenarios")]
    if user && usr::active() {
        usr::on_lower(f);
        return;
    }
    if f.index == V_IRQ {
        irq::on_irq(if user { 0 } else { 1 });
        return;
    }
    // An armed fault probe (mmu.rs) absorbs data/instruction aborts and resumes; anything else falls through to the unexpected-exception halt below.
    if f.index == V_PABT || f.index == V_DABT {
        if let Some(new_pc) = mmu::on_abort(f.index == V_PABT, f.fsr, f.far, f.pc, user) {
            f.pc = new_pc;
            return;
        }
    }
    if f.index == V_UND {
        // SAFETY: f.pc is the NEXT instruction (the stub stores LR for an undefined instruction); the one before it is readable kernel text.
        let insn = unsafe { core::ptr::read_volatile((f.pc.wrapping_sub(4)) as *const u32) };
        if insn == UDF_7 {
            UDF_SEEN.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
            puts("A32-EXC vector=");
            put_dec(u64::from(f.index));
            puts(" (UNDEF udf #7) PC=");
            put_hex(u64::from(f.pc.wrapping_sub(4)));
            puts("\n");
            return; // pc is already the next instruction
        }
    }
    puts("\n!! A32-UNEXPECTED-EXCEPTION vector=");
    put_dec(u64::from(f.index));
    puts(" FSR=");
    put_hex(u64::from(f.fsr));
    puts(" FAR=");
    put_hex(u64::from(f.far));
    puts(" PC=");
    put_hex(u64::from(f.pc));
    puts(" SPSR=");
    put_hex(u64::from(f.spsr));
    puts("\n");
    halt()
}

#[allow(unsafe_code)]
fn install_vectors() {
    extern "C" {
        static a32_vectors: u8;
    }
    // SAFETY: a32_vectors is the 32-byte-aligned table above; VBAR (p15, 0, c12, c0, 0) holds its address, SCTLR.V stays clear.
    unsafe {
        let v = core::ptr::addr_of!(a32_vectors) as u32;
        asm!("mcr p15, 0, {v}, c12, c0, 0", "isb", v = in(reg) v, options(nostack));
    }
}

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
extern "C" fn a32_main(dtb: u32, boot_mode: u32, loader_magic: u32) -> ! {
    BOOT_MODE.store(boot_mode, core::sync::atomic::Ordering::Relaxed);
    puts("\nSYNTHYRION OS aarch32 bring-up (B18 / F25c)\n");
    puts(if loader_magic == LOADER_MAGIC { "A32-BOOT-PATH=UEFI-LOADER (EDK2 ArmVirt -> boot_aarch32_uefi -> this kernel); EVIDENCE=VM (qemu-system-arm), not bare metal\n" } else { "A32-BOOT-PATH=DIRECT (-kernel, raw binary); EVIDENCE=VM (qemu-system-arm), not bare metal\n" });
    puts("A32-BOOT-MODE=");
    put_hex(u64::from(boot_mode));
    puts(if boot_mode == synthyrion_a32::MODE_HYP { " (Hyp, dropped to SVC)\n" } else { " (SVC)\n" });
    puts("A32-MIDR=");
    put_hex(u64::from(mrc!("0", "c0", "c0", "0")));
    puts("\nA32-MPIDR=");
    put_hex(u64::from(mrc!("0", "c0", "c0", "5")));
    puts("\nA32-ID_MMFR0=");
    put_hex(u64::from(mrc!("0", "c0", "c1", "4")));
    puts(" (VMSA field 3:0 >= 5 means LPAE)\nA32-CNTFRQ=");
    put_dec(cntfrq());
    puts(" Hz\n");

    install_vectors();
    let mut fails = 0u32;

    // Large Physical Address Extension present? ID_MMFR0.VMSA (bits 3:0) = 5 is "VMSAv7 with long-descriptor translation table format support".
    check("A32-TEST lpae-present (ID_MMFR0.VMSA >= 5)", mrc!("0", "c0", "c1", "4") & 0xf >= 5, &mut fails);

    // Device tree handed over by the loader: magic 0xd00dfeed, big-endian (devicetree spec).
    // SAFETY: QEMU places the DTB at the address passed in r2; a zero or wrong value is detected by the magic.
    let magic = if dtb != 0 { unsafe { u32::from_be(core::ptr::read_volatile(dtb as *const u32)) } } else { 0 };
    puts("A32-DTB addr=");
    put_hex(u64::from(dtb));
    puts(" magic=");
    put_hex(u64::from(magic));
    puts("\n");
    check("A32-TEST dtb-magic", magic == 0xd00d_feed, &mut fails);

    // Hardware discovery from the device tree, through the bounds-checked synthyrion_fdt reader: RAM and CPU count.
    if magic == 0xd00d_feed {
        // SAFETY: the header's totalsize (big-endian u32 at +4) bounds the blob; the reader re-validates it.
        let total = unsafe { u32::from_be(core::ptr::read_volatile((dtb + 4) as *const u32)) } as usize;
        // SAFETY: total is bounded to 4 MiB and the blob is only read; the parser re-validates every offset.
        let blob = unsafe { core::slice::from_raw_parts(dtb as *const u8, total.min(1 << 22)) };
        match synthyrion_fdt::Fdt::parse(blob) {
            Ok(fdt) => {
                authority::note_dtb(&fdt);
                puts("A32-AUTH source=");
                puts(match authority::source() { synthyrion_crypto::authority512::Source::FirmwareSeed => "firmware-rng-seed", synthyrion_crypto::authority512::Source::CountersOnly => "counter-only" });
                if authority::opted_out() {
                    puts(" (allow_counter_only: this build opted out of the seed requirement)");
                }
                puts("\n");
                let mut mem = [(0u64, 0u64); 4];
                let nmem = fdt.memory_regions(&mut mem).unwrap_or(0);
                let ncpu = fdt.cpu_count().unwrap_or(0);
                #[cfg(feature = "scenarios")]
                smp::note_ncpu(ncpu as u64);
                puts("A32-FDT memory regions=");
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
                // The kernel runs at 0x4008_0000 and the identity map covers 0x4000_0000..0x8000_0000: the RAM the tree reports must contain the kernel and fit inside that map.
                let ok = nmem >= 1 && mem[0].0 <= 0x4008_0000 && mem[0].0 + mem[0].1 > 0x4010_0000 && mem[0].0 + mem[0].1 <= 0x8000_0000 && ncpu >= 1;
                check("A32-TEST fdt-ram-contains-kernel-and-fits-identity-map", ok, &mut fails);
            }
            Err(e) => {
                // say WHY: the reader's own error, not just "failed"
                puts("A32-FDT parse error: ");
                let _ = core::fmt::Write::write_fmt(&mut Uart, format_args!("{:?} (totalsize={})", e, total));
                puts("
");
                check("A32-TEST fdt-parse", false, &mut fails)
            }
        }
    }

    // MMU: LPAE identity map, then prove it is really on by doing what Strongly-ordered/Device memory forbids: an atomic read-modify-write (LDREX/STREX) and an unaligned load.
    let mmu_on = mmu::enable();
    check("A32-TEST mmu-enabled (SCTLR.M=1, TTBCR.EAE=1)", mmu_on, &mut fails);
    if mmu_on {
        let ctr = core::sync::atomic::AtomicU32::new(40);
        let old = ctr.fetch_add(2, core::sync::atomic::Ordering::SeqCst);
        check("A32-TEST atomic-rmw-on-normal-memory (ldrex/strex)", old == 40 && ctr.load(core::sync::atomic::Ordering::SeqCst) == 42, &mut fails);
        let ctr64 = core::sync::atomic::AtomicU64::new(0xFFFF_FFFF);
        let old64 = ctr64.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
        check("A32-TEST atomic-u64-rmw-carries-across-the-32-bit-halves (ldrexd/strexd)", old64 == 0xFFFF_FFFF && ctr64.load(core::sync::atomic::Ordering::SeqCst) == 0x1_0000_0000, &mut fails);
        let buf: [u8; 8] = [0, 0x11, 0x22, 0x33, 0x44, 0, 0, 0];
        let w: u32;
        // SAFETY: loads 4 bytes inside `buf` at offset 1 (unaligned on purpose, with one `ldr`; the image is built strict-align so the compiler itself never emits one). SCTLR.A is clear and the page is Normal.
        unsafe {
            asm!("ldr {w}, [{p}]", w = out(reg) w, p = in(reg) buf.as_ptr().add(1), options(nostack, readonly));
        }
        check("A32-TEST unaligned-ldr-on-normal-memory", w == 0x4433_2211, &mut fails);
    }

    // W^X and the page tables, proved by the CPU: each probe is an access the tables must refuse (or allow), and the abort syndrome is decoded.
    if mmu_on {
        use synthyrion_a32::{Access, FaultStatus};
        let t_fn = a32_main as *const () as usize as u64;
        let w_fn = mmu::probe_write as *const () as usize as u64; // the store of the probe is inside this function: the recorded pc must be too
        // 1. the kernel text is not writable: store the word already there (harmless if it were allowed)
        let word = mmu::probe_read(t_fn);
        mmu::arm(true);
        mmu::probe_write(t_fn, word);
        mmu::arm(false);
        let r = mmu::take();
        check("A32-TEST text-is-not-writable (permission fault on a store)", matches!(r, Some(x) if x.abort.access == Access::Write && matches!(x.abort.status, FaultStatus::Permission { .. }) && x.addr == t_fn && (w_fn..w_fn + 64).contains(&x.ip)), &mut fails);
        // 2. a read-only data page is not writable, but is readable
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RO, 0x1234_5678);
        let _ = mmu::probe_read(mmu::PAGE_RO);
        mmu::arm(false);
        let r = mmu::take();
        check("A32-TEST read-only-page-refuses-a-store (and a load is fine)", matches!(r, Some(x) if x.abort.access == Access::Write && x.addr == mmu::PAGE_RO), &mut fails);
        // 3. the read-write page works and raises nothing
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RW, 0xA5A5_0001);
        let back = mmu::probe_read(mmu::PAGE_RW);
        mmu::arm(false);
        check("A32-TEST read-write-page-round-trips-without-a-fault", mmu::take().is_none() && back == 0xA5A5_0001, &mut fails);
        // 4. data is not executable: put a `bx lr` on the no-execute page and call it
        mmu::probe_write(mmu::PAGE_NX, 0xE12F_FF1E);
        mmu::sync_icache();
        mmu::arm(true);
        mmu::probe_call(mmu::PAGE_NX);
        mmu::arm(false);
        let r = mmu::take();
        check("A32-TEST data-page-is-not-executable (permission fault on a fetch)", matches!(r, Some(x) if x.abort.access == Access::Exec && matches!(x.abort.status, FaultStatus::Permission { .. }) && x.addr == mmu::PAGE_NX && x.ip == mmu::PAGE_NX), &mut fails);
        // 5. an address no table maps is a translation fault
        mmu::arm(true);
        let _ = mmu::probe_read(mmu::UNMAPPED);
        mmu::arm(false);
        let r = mmu::take();
        check("A32-TEST unmapped-address-is-a-translation-fault", matches!(r, Some(x) if x.abort.access == Access::Read && matches!(x.abort.status, FaultStatus::Translation { .. }) && x.addr == mmu::UNMAPPED), &mut fails);
        // 6. the same page, made executable, runs: the control that shows the previous fault was the PERMISSION and not a broken probe
        let ctl = mmu::probe_call_checked();
        check("A32-TEST control-the-kernel-text-page-runs-through-the-same-probe (the fault above was the permission)", ctl, &mut fails);
    }

    // Exception vectors: take an UNDEFINED instruction and come back with every register intact.
    let before = UDF_SEEN.load(core::sync::atomic::Ordering::SeqCst);
    let keep: u32;
    // SAFETY: `udf #7` raises the undefined-instruction exception handled by a32_exception, which resumes at the next instruction.
    unsafe {
        asm!("mov {k}, #0x5a", "udf #7", k = out(reg) keep, options(nostack));
    }
    check("A32-TEST exception-vector-roundtrip", UDF_SEEN.load(core::sync::atomic::Ordering::SeqCst) == before + 1 && keep == 0x5a, &mut fails);

    // Generic timer advances.
    let t0 = mrs_cntpct();
    let mut t1 = t0;
    let mut spins = 0u32;
    while t1 == t0 && spins < 10_000_000 {
        t1 = mrs_cntpct();
        spins += 1;
    }
    check("A32-TEST generic-timer-advances", t1 > t0, &mut fails);

    // Interrupts: GICv2 + the physical timer. Five ticks at 10 ms must arrive through the distributor and the CPU interface, be handled in IRQ mode, and take about 50 ms.
    let gic_ok = irq::gic_init();
    puts("A32-GIC=v");
    put_dec(u64::from(irq::version()));
    puts("\n");
    check("A32-TEST gic-present", gic_ok, &mut fails);
    if gic_ok {
        let freq = cntfrq();
        let t_start = mrs_cntpct();
        irq::timer_start(freq, 10);
        irq::irq_enable();
        let deadline = t_start + freq / 2; // give up after 500 ms
        while irq::ticks() < 5 && mrs_cntpct() < deadline {
            core::hint::spin_loop(); // bounded by the deadline: a lost interrupt must END the test, not hang it
        }
        let t_end = mrs_cntpct();
        irq::irq_disable();
        irq::timer_stop();
        let got = irq::ticks();
        let ms = (t_end - t_start) * 1000 / freq;
        puts("A32-IRQ ticks=");
        put_dec(got);
        puts(" in ");
        put_dec(ms);
        puts(" ms, spurious=");
        put_dec(irq::spurious());
        puts(" other=");
        put_dec(irq::other());
        puts("\n");
        check("A32-TEST timer-interrupt-delivered (5 ticks of 10 ms, 40..400 ms)", got >= 5 && (40..400).contains(&ms) && irq::last_mode_was_kernel(), &mut fails);
    }

    // The microkernel's own IPC / notification / fault / untyped-memory scenarios, the same assertions the host tests run (see scen.rs and build.rs).
    #[cfg(feature = "scenarios")]
    {
        let mut ran = 0u32;
        // Proof knob (build-time env, used by b18_proof.py): run only the scenario whose name ends with this text, so a planted fault is convicted by the scenario it is aimed at.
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
            puts("A32-SCEN ");
            puts(name);
            puts("\n");
            let t_scen = mrs_cntpct();
            f();
            let ms = (mrs_cntpct() - t_scen) * 1000 / cntfrq();
            if ms >= 2000 {
                puts("A32-SCEN-SLOW ms=");
                put_dec(ms);
                puts("\n");
            }
            heap_reset();
            ran += 1;
        }
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        puts("A32-SCEN-TOTAL ran=");
        put_dec(u64::from(ran));
        puts(" of ");
        put_dec(selected as u64);
        puts("\n");
        check("A32-TEST microkernel-scenarios (kernel_ipc + sel4_equiv)", skip_mk || (ran as usize == selected && ran > 0), &mut fails);
    }

    // LIVE scenarios: real MMU faults and a real timer interrupt drive the microkernel's fault delivery and notification objects (see live.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        let n = live::run_all(cntfrq());
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        puts("A32-LIVE-TOTAL ran=");
        put_dec(u64::from(n));
        puts("\n");
        check("A32-TEST live-scenarios (hardware faults and interrupts drive the microkernel)", n == 4, &mut fails);
    }

    // User-mode tasks: own page tables, context switch, SVC gate, timer preemption, a user-level supervisor (usr.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        let f = usr::run_scenarios(cntfrq());
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        check("A32-TEST user-tasks (user-mode contexts, SVC gate, preemption, user supervisor)", f == 0, &mut fails);
    }

    // Hyp mode, the kernel part (hyp.rs): the image owns Hyp mode and answers HVC from PL1; skipped by name when it was started in SVC.
    #[cfg(feature = "scenarios")]
    {
        let f = hyp::run_checks(cntfrq());
        check("A32-TEST hyp (Hyp mode owned: vector table, HVC interface, refusal, a trapped WFI)", f == 0, &mut fails);
    }

    // SMP: PSCI CPU_ON brings the other cores up; a big lock, inter-core SGIs, per-core timers, the single-core microkernel under the lock, user tasks on every core (smp.rs). Skipped by name on a one-core machine.
    #[cfg(feature = "scenarios")]
    if mmu_on && gic_ok {
        let f = smp::run_scenarios(cntfrq());
        CURRENT_SCENARIO_LEN.store(0, core::sync::atomic::Ordering::Relaxed);
        check("A32-TEST smp (PSCI CPU_ON, big lock, SGI, per-core timers, kernel under the lock, user tasks on every core)", f == 0, &mut fails);
    }

    // Shared arch-independent crates, same source as the x86 and AArch64 kernels.
    let d = synthyrion_crypto::sha512::sha512(b"abc");
    let mut hex = [0u8; 128];
    hex_digest(&d, &mut hex);
    check("A32-TEST shared-crate synthyrion_crypto sha512(abc)", &hex == SHA512_ABC, &mut fails);

    let mut pmm = synthyrion_pmm::FrameAllocator::new(1024);
    let a = pmm.alloc();
    let b = pmm.alloc();
    let ok = a.is_some() && b.is_some() && a != b && pmm.used() == 2;
    if let Some(fr) = a {
        pmm.free(fr);
    }
    check("A32-TEST shared-crate synthyrion_pmm alloc/free", ok && pmm.used() == 1 && pmm.total() == 1024, &mut fails);

    puts("A32-PSCI-VERSION=");
    put_hex(u64::from(psci(synthyrion_a32::PSCI_VERSION)));
    puts("\n");

    if fails == 0 {
        puts("SYNT-A32-BOOT-OK\n");
    } else {
        puts("SYNTHYRION-A32-BOOT-FAIL count=");
        put_dec(u64::from(fails));
        puts("\n");
    }
    halt()
}
