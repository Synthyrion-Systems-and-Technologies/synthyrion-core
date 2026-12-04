// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- RISC-V 64 bring-up image (F25d, SEL4-SUPERSET-2: RISC-V is a release platform).
//!
//! WHAT THIS IS. The SYNTHYRION kernel image on a RISC-V (RV64GC) machine: OpenSBI (QEMU's firmware) starts it in S-mode, it prints the SYNTHYRION banner on the ns16550 UART, installs the
//! trap vector (`stvec`) and PROVES it by taking a deliberate `ebreak` and returning, programs the timer through the SBI TIME extension and takes five real supervisor timer
//! interrupts, builds Sv39 page tables with W^X and PROVES each permission by making the CPU refuse the access, runs the arch-independent crates (`synthyrion_crypto`, `synthyrion_pmm`) and
//! the microkernel's OWN scenario files (`kernel_ipc`, `sel4_equiv`) on RISC-V, drives the microkernel's fault and notification objects from real page faults and a real timer
//! interrupt (`live.rs`), runs scheduled U-mode tasks through an `ecall` gate (`usr.rs`) and brings the other harts up through the SBI HSM extension (`smp.rs`).
//!
//! WHERE THE FACTS COME FROM. The RISC-V Privileged Architecture specification (supervisor CSRs, `scause`, Sv39), the RISC-V SBI specification (TIME, HSM, SRST) and the QEMU
//! `virt` machine's documented memory map. Nothing here is ported from any other kernel. `synthyrion_rv64` carries the encodings as tested library code.
//!
//! EVIDENCE LABEL. It has been run only under `qemu-system-riscv64 -M virt` (VM, TCG). It has NOT been run on any RISC-V silicon, and there is no RISC-V board in the fleet.
//!
//! UNSAFE: this root is `deny(unsafe_code)` with each use allowed at the item, like the x86 and AArch64 boot roots; there is no way to touch a CSR or an MMIO address without it.
#![no_std]
#![no_main]
#![deny(unsafe_code)]

extern crate alloc;

mod authority;
mod irq;
// F25d / F22: the RISC-V hypervisor extension on the boot hart (probe hstatus/hgatp, a G-stage table, a trivial guest, its designed guest page fault).
#[allow(unsafe_code)]
mod hext;
// F22 on RISC-V: the RV64 VCPU object driven by a minimal VMM loop that serves the guest's SBI ecall (needs the microkernel: feature `scenarios`).
#[cfg(feature = "scenarios")]
#[allow(unsafe_code)]
mod rvm;
mod plic;
mod mmu;
mod smp;
#[cfg(feature = "scenarios")]
mod live;
#[cfg(feature = "scenarios")]
mod arena;
#[cfg(feature = "scenarios")]
mod scen;
#[cfg(feature = "scenarios")]
mod scen_select;
#[cfg(feature = "scenarios")]
mod usr;

use synthyrion_rv64::{decode_scause, sbi, Cause};
use core::alloc::{GlobalAlloc, Layout};
use core::arch::asm;
use core::cell::UnsafeCell;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering};

// ───────────────────────────── entry and trap vector (assembly) ─────────────────────────────
//
// Frame saved on the stack by the trap stub (288 bytes, 16-aligned): x0..x31 at 8*i (x0's slot unused), sepc 256, sstatus 264, scause 272, stval 280.
// `sscratch` is ZERO while the hart runs in S-mode and holds the kernel stack top while it runs a U-mode task, so the first instruction of the vector tells the two apart.
#[allow(unsafe_code)] // the entry stub and the trap vector can only be written in assembly
mod entry_asm {
    core::arch::global_asm!(
        r#"
    .section .text.boot, "ax"
    .global _start
_start:
    // OpenSBI: a0 = this hart's id, a1 = the device-tree address. Interrupts are off, the MMU is off (satp = 0).
    mv      tp, a0                  // tp = this hart's id for the whole run (the trap stub re-establishes it on a trap from U-mode)
    mv      s0, a0
    mv      s1, a1
    mv      s2, a2                  // a2 = the SYNTHYRION loader magic when started by boot_riscv64_uefi (whatever OpenSBI left there from -kernel: not the magic)
    la      sp, __stack_top
    la      t0, __bss_start
    la      t1, __bss_end
1:  bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:  mv      a0, s0
    mv      a1, s1
    mv      a2, s2
    call    rv_main
9:  wfi
    j       9b

    // A secondary hart started by SBI hart_start(hartid, start_addr, opaque): a0 = hartid, a1 = opaque (the address of its descriptor). MMU off, interrupts off.
    .global _secondary
_secondary:
    mv      tp, a0
    mv      s0, a0
    mv      s1, a1
    ld      sp, 0(a1)               // descriptor word 0 = this hart's stack top
    mv      a0, s0
    mv      a1, s1
    call    rv_secondary_main
8:  wfi
    j       8b

    .text
    .balign 4
    .global rv_trap_entry
rv_trap_entry:
    csrrw   sp, sscratch, sp
    bnez    sp, 1f
    csrrw   sp, sscratch, zero      // came from S-mode: sp = the interrupted sp, sscratch = 0 again
1:  addi    sp, sp, -288
    sd      x1, 8(sp)
    sd      x3, 24(sp)
    sd      x4, 32(sp)
    sd      x5, 40(sp)
    sd      x6, 48(sp)
    sd      x7, 56(sp)
    sd      x8, 64(sp)
    sd      x9, 72(sp)
    sd      x10, 80(sp)
    sd      x11, 88(sp)
    sd      x12, 96(sp)
    sd      x13, 104(sp)
    sd      x14, 112(sp)
    sd      x15, 120(sp)
    sd      x16, 128(sp)
    sd      x17, 136(sp)
    sd      x18, 144(sp)
    sd      x19, 152(sp)
    sd      x20, 160(sp)
    sd      x21, 168(sp)
    sd      x22, 176(sp)
    sd      x23, 184(sp)
    sd      x24, 192(sp)
    sd      x25, 200(sp)
    sd      x26, 208(sp)
    sd      x27, 216(sp)
    sd      x28, 224(sp)
    sd      x29, 232(sp)
    sd      x30, 240(sp)
    sd      x31, 248(sp)
    csrrw   t0, sscratch, zero      // from U: t0 = the user sp; from S: t0 = 0
    bnez    t0, 2f
    addi    t0, sp, 288             // from S: the sp before this frame
2:  sd      t0, 16(sp)
    csrr    t0, sepc
    sd      t0, 256(sp)
    csrr    t0, sstatus
    sd      t0, 264(sp)
    csrr    t0, scause
    sd      t0, 272(sp)
    csrr    t0, stval
    sd      t0, 280(sp)
    csrr    t0, sstatus
    andi    t0, t0, 0x100           // SPP = 0: the trap came from U-mode, where tp is the task's own register
    bnez    t0, 4f
    ld      tp, 288(sp)             // from U: every hart that runs user tasks keeps its OWN id word at the top of its own trap stack (usr.rs); tp is restored from it for the handler (the task's tp is in the frame and comes back on return)
4:  mv      a0, sp
    call    rv_trap
    .global rv_trap_exit
rv_trap_exit:
    ld      t0, 256(sp)
    csrw    sepc, t0
    ld      t0, 264(sp)
    csrw    sstatus, t0
    andi    t1, t0, 0x100           // sstatus.SPP: 1 = returning to S, 0 = returning to U
    bnez    t1, 3f
    la      t1, rv_user_ksp         // returning to U: the next trap from U starts on THIS hart's own trap stack (rv_user_ksp[hart id], tp = the hart id here)
    slli    t2, tp, 3
    add     t1, t1, t2
    ld      t1, 0(t1)
    csrw    sscratch, t1
3:  ld      x1, 8(sp)
    ld      x3, 24(sp)
    ld      x4, 32(sp)
    ld      x5, 40(sp)
    ld      x6, 48(sp)
    ld      x7, 56(sp)
    ld      x8, 64(sp)
    ld      x9, 72(sp)
    ld      x10, 80(sp)
    ld      x11, 88(sp)
    ld      x12, 96(sp)
    ld      x13, 104(sp)
    ld      x14, 112(sp)
    ld      x15, 120(sp)
    ld      x16, 128(sp)
    ld      x17, 136(sp)
    ld      x18, 144(sp)
    ld      x19, 152(sp)
    ld      x20, 160(sp)
    ld      x21, 168(sp)
    ld      x22, 176(sp)
    ld      x23, 184(sp)
    ld      x24, 192(sp)
    ld      x25, 200(sp)
    ld      x26, 208(sp)
    ld      x27, 216(sp)
    ld      x28, 224(sp)
    ld      x29, 232(sp)
    ld      x30, 240(sp)
    ld      x31, 248(sp)
    ld      sp, 16(sp)
    sret

    // rv_enter(frame): load the register frame at a0 and `sret` into it (the first entry into a task, or a switch the handler did not do through the frame it was given).
    .global rv_enter
rv_enter:
    mv      sp, a0
    j       rv_trap_exit
    "#
    );
}

/// Register frame the trap stub builds (layout fixed by the assembly above).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Frame {
    pub(crate) x: [u64; 32],
    pub(crate) sepc: u64,
    pub(crate) sstatus: u64,
    pub(crate) scause: u64,
    pub(crate) stval: u64,
}

// ───────────────────────────── ns16550 UART (QEMU virt: 0x1000_0000) ─────────────────────────────
const UART_BASE: usize = 0x1000_0000;
const UART_THR: usize = 0;
const UART_LSR: usize = 5;
const LSR_THRE: u8 = 1 << 5;

#[allow(unsafe_code)] // MMIO store to the UART transmit register
fn putc(b: u8) {
    // SAFETY: UART_BASE is the QEMU virt ns16550; the line-status register is polled so the FIFO is never overrun.
    unsafe {
        while core::ptr::read_volatile((UART_BASE + UART_LSR) as *const u8) & LSR_THRE == 0 {}
        core::ptr::write_volatile((UART_BASE + UART_THR) as *mut u8, b);
    }
}

pub fn puts(s: &str) {
    for b in s.bytes() {
        if b == b'\n' {
            putc(b'\r');
        }
        putc(b);
    }
}

pub fn put_hex(v: u64) {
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

pub fn put_dec(mut v: u64) {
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

// ───────────────────────────── heap: size classes over one arena, freed blocks are reused ──────
// Power-of-two size classes from 16 B; a block is aligned to min(its size, 4 KiB). A freed block goes on its class's list; fresh memory comes from a bump cursor over
// `__heap_start..__heap_end`. Nothing is coalesced (the price of O(1) and no headers). The scenarios free what they allocate, so a long scenario reaches a working set.
// Harts other than the first never allocate (they run small no-alloc routines under the big lock), so the allocator needs no lock of its own.
const CLASSES: usize = 28;
struct Bump {
    next: UnsafeCell<usize>,
    free: UnsafeCell<[usize; CLASSES]>,
}
#[allow(unsafe_code)] // only the boot hart allocates; see the comment above
// SAFETY: only the boot hart allocates (see the comment above), so the allocator state has one accessor at a time.
unsafe impl Sync for Bump {}

extern "C" {
    static __heap_start: u8;
    static __heap_end: u8;
    static __stack_top: u8;
}

fn class_of(size: usize, align: usize) -> Option<(usize, usize)> {
    let need = size.max(align).max(16).next_power_of_two();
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
        let aligned = (base + al - 1) & !(al - 1);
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

/// Forget every allocation (between scenarios: everything a finished scenario allocated is dead).
#[allow(unsafe_code)]
#[cfg(feature = "scenarios")]
fn heap_reset() {
    // SAFETY: called only between scenarios on the boot hart, when nothing allocated by the previous one is referenced any more.
    unsafe {
        *HEAP.next.get() = 0;
        *HEAP.free.get() = [0; CLASSES];
    }
}

/// Name the scenario that is about to run (for the panic line).
#[allow(dead_code)]
fn set_scenario(name: &'static str) {
    CURRENT_SCENARIO.store(name.as_ptr() as *mut u8, Ordering::Relaxed);
    CURRENT_SCENARIO_LEN.store(name.len(), Ordering::Relaxed);
}

/// The scenario the image is running (for the panic line).
static CURRENT_SCENARIO: AtomicPtr<u8> = AtomicPtr::new(core::ptr::null_mut());
static CURRENT_SCENARIO_LEN: AtomicUsize = AtomicUsize::new(0);
pub(crate) fn clear_scenario() {
    CURRENT_SCENARIO_LEN.store(0, Ordering::Relaxed);
}

// ───────────────────────────── CSRs, time and SBI ─────────────────────────────
macro_rules! csrr {
    ($reg:literal) => {{
        let v: u64;
        // SAFETY: reading a supervisor CSR has no side effects.
        #[allow(unsafe_code)]
        unsafe {
            asm!(concat!("csrr {}, ", $reg), out(reg) v, options(nomem, nostack, preserves_flags));
        }
        v
    }};
}
pub(crate) use csrr;

/// The thread-pointer register: this hart's id (set by the entry stubs).
#[allow(unsafe_code)]
pub fn csr_tp() -> u64 {
    let v: u64;
    // SAFETY: reads a general register, no side effects.
    unsafe {
        asm!("mv {v}, tp", v = out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

/// The `time` counter (the wall-clock counter OpenSBI exposes to S-mode; frequency = the device tree's `timebase-frequency`).
#[allow(unsafe_code)]
pub fn rdtime() -> u64 {
    let v: u64;
    // SAFETY: reading `time` has no side effects (the counter is delegated to S-mode by the firmware; the boot self-test fails by name if it is not).
    unsafe {
        asm!("rdtime {v}", v = out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

/// One SBI call: extension id in a7, function id in a6, arguments a0..a2; returns (error, value).
#[allow(unsafe_code)] // the SBI conduit is `ecall` from S-mode
pub fn sbi_call(eid: u64, fid: u64, a0: u64, a1: u64, a2: u64) -> (i64, u64) {
    let (err, val): (i64, u64);
    // SAFETY: an SBI call clobbers only a0 and a1 (the SBI calling convention); memory the firmware writes through a pointer argument is never passed here.
    unsafe {
        asm!("ecall", inlateout("a0") a0 => err, inlateout("a1") a1 => val, in("a2") a2, in("a6") fid, in("a7") eid, options(nostack));
    }
    (err, val)
}

/// One SBI call with five arguments (the remote-fence functions take a mask, its base, a start, a size and an ASID): extension in a7, function in a6, arguments a0..a4; returns (error, value).
#[allow(unsafe_code)] // the SBI conduit is `ecall` from S-mode
pub fn sbi_call5(eid: u64, fid: u64, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64) -> (i64, u64) {
    let (err, val): (i64, u64);
    // SAFETY: as `sbi_call`: an SBI call clobbers only a0 and a1, and no pointer argument is passed.
    unsafe {
        asm!("ecall", inlateout("a0") a0 => err, inlateout("a1") a1 => val, in("a2") a2, in("a3") a3, in("a4") a4, in("a6") fid, in("a7") eid, options(nostack));
    }
    (err, val)
}

/// Power the machine off through the SBI system-reset extension (QEMU exits).
pub fn halt() -> ! {
    let _ = sbi_call(sbi::EID_SRST, sbi::SRST_SYSTEM_RESET, sbi::SRST_TYPE_SHUTDOWN, sbi::SRST_REASON_NONE, 0);
    loop {
        #[allow(unsafe_code)]
        // SAFETY: wfi is a hint instruction.
        unsafe {
            asm!("wfi", options(nomem, nostack));
        }
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    puts("\n!! RV64-PANIC: ");
    let n = CURRENT_SCENARIO_LEN.load(Ordering::Relaxed);
    if n != 0 {
        puts("in scenario ");
        // SAFETY: the pointer and length were stored together from a 'static str by the scenario runner.
        #[allow(unsafe_code)]
        let name = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(CURRENT_SCENARIO.load(Ordering::Relaxed), n)) };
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

// ───────────────────────────── trap handling ─────────────────────────────
static BRK_SEEN: AtomicU64 = AtomicU64::new(0);

/// Length in bytes of the instruction at `pc` (RV64GC has 2-byte compressed and 4-byte instructions; the low two bits tell them apart).
#[allow(unsafe_code)]
pub fn insn_len(pc: u64) -> u64 {
    // SAFETY: `pc` is a sepc the CPU just reported, inside mapped kernel text.
    let h = unsafe { core::ptr::read_volatile(pc as *const u16) };
    if h & 3 == 3 {
        4
    } else {
        2
    }
}

/// Called by the trap stub with the saved frame.
#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute (the symbol is called from the assembly stubs)
#[no_mangle]
extern "C" fn rv_trap(f: &mut Frame) {
    let cause = decode_scause(f.scause);
    // Traps from U-mode (B17 parity): every exception from a user task belongs to the user-task layer while it is running.
    #[cfg(feature = "scenarios")]
    if f.sstatus & synthyrion_rv64::SSTATUS_SPP == 0 && usr::active() {
        usr::on_user(f);
        return;
    }
    if matches!(cause, Cause::SupervisorTimerInterrupt) {
        irq::on_timer();
        return;
    }
    if matches!(cause, Cause::SupervisorExternalInterrupt) {
        plic::on_external();
        return;
    }
    if matches!(cause, Cause::SupervisorSoftwareInterrupt) {
        smp::on_ipi();
        return;
    }
    // The hypervisor-extension check (hext.rs): a trap taken from its guest, or an illegal-instruction answer from its CSR probe.
    if hext::on_trap(f) {
        return;
    }
    // An armed fault probe (mmu.rs) absorbs a memory fault and resumes; anything else falls through to the unexpected-trap halt below.
    if let Some(new_sepc) = mmu::on_fault(f.scause, f.stval, f.sepc, f.x[1]) {
        f.sepc = new_sepc;
        return;
    }
    if matches!(cause, Cause::Breakpoint) {
        BRK_SEEN.fetch_add(1, Ordering::SeqCst);
        puts("RV64-TRAP cause=");
        put_dec(f.scause);
        puts(" (ebreak) sepc=");
        put_hex(f.sepc);
        puts("\n");
        f.sepc += insn_len(f.sepc); // step over the ebreak (2 bytes when compressed) and resume
        return;
    }
    puts("\n!! RV64-UNEXPECTED-TRAP scause=");
    put_hex(f.scause);
    puts(" sepc=");
    put_hex(f.sepc);
    puts(" stval=");
    put_hex(f.stval);
    puts(" sstatus=");
    put_hex(f.sstatus);
    puts("\n");
    halt()
}

extern "C" {
    fn rv_trap_entry();
}

/// Point `stvec` at the trap entry (direct mode) on the calling hart. Returns false if the read-back differs.
#[allow(unsafe_code)]
pub(crate) fn install_vector() -> bool {
    let a = rv_trap_entry as *const () as usize as u64;
    // PLANT (`plant_no_stvec`, proofs only): the vector is never written.
    if !cfg!(feature = "plant_no_stvec") {
        // SAFETY: rv_trap_entry is the 4-byte-aligned entry above; direct mode (low bits 00).
        unsafe {
            asm!("csrw stvec, {}", in(reg) a, options(nostack));
        }
    }
    csrr!("stvec") == a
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

pub(crate) fn check(name: &str, ok: bool, fails: &mut u32) {
    puts(name);
    if ok {
        puts(" PASS\n");
    } else {
        puts(" FAIL\n");
        *fails += 1;
    }
}

/// `timebase-frequency` (Hz) from the device tree's `/cpus` node: the unit of `rdtime` and of the SBI timer.
fn timebase_from_fdt(blob: &[u8]) -> Option<u64> {
    let fdt = synthyrion_fdt::Fdt::parse(blob).ok()?;
    let mut hz = None;
    let _ = fdt.walk(|e| {
        if let synthyrion_fdt::Event::Prop { depth: 2 | 1, name, value } = e {
            if name == b"timebase-frequency" {
                hz = synthyrion_fdt::cells_to_u64(value);
            }
        }
        true
    });
    hz
}

pub(crate) static TIMEBASE: AtomicU64 = AtomicU64::new(10_000_000);
/// The boot hart's id; the trap stub reads it by symbol name (see rv_trap_entry).
#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute
#[no_mangle]
pub static RV_BOOT_HART: AtomicU64 = AtomicU64::new(0);
pub(crate) static DTB_ADDR: AtomicU64 = AtomicU64::new(0);

#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute (the symbol is called from the assembly stubs)
#[no_mangle]
extern "C" fn rv_main(hartid: u64, dtb: u64, boot_magic: u64) -> ! {
    RV_BOOT_HART.store(hartid, Ordering::SeqCst);
    DTB_ADDR.store(dtb, Ordering::SeqCst);
    puts("\nSYNTHYRION OS riscv64 bring-up (F25d, SEL4-SUPERSET-2)\n");
    puts(if boot_magic == 0x5359_4E54_5545_4649 {
        "RV64-BOOT-PATH=UEFI-LOADER (OpenSBI -> EDK2 -> boot_riscv64_uefi -> this kernel, S-mode; VM evidence only, no RISC-V board)\n"
    } else {
        "RV64-BOOT-PATH=OPENSBI -> S-mode (-kernel, VM evidence only, no RISC-V board)\n"
    });
    puts("RV64-HART=");
    put_dec(hartid);
    puts("\n");
    let mut fails = 0u32;

    // The trap vector, then the proof that it works: an ebreak comes back with a callee-saved register intact.
    let vec_ok = install_vector();
    check("RV64-TEST stvec-points-at-the-trap-entry", vec_ok, &mut fails);

    // SBI: the base extension tells the specification version and which extensions the firmware has.
    let (_, spec) = sbi_call(sbi::EID_BASE, sbi::BASE_GET_SPEC_VERSION, 0, 0, 0);
    let (_, impl_id) = sbi_call(sbi::EID_BASE, 1, 0, 0, 0);
    puts("RV64-SBI spec=");
    put_dec((spec >> 24) & 0x7f);
    puts(".");
    put_dec(spec & 0xff_ffff);
    puts(" impl=");
    put_dec(impl_id);
    puts("\n");
    let probe = |eid: u64| sbi_call(sbi::EID_BASE, sbi::BASE_PROBE_EXTENSION, eid, 0, 0).1 != 0;
    check("RV64-TEST sbi-has-TIME-HSM-SRST-IPI", probe(sbi::EID_TIME) && probe(sbi::EID_HSM) && probe(sbi::EID_SRST) && probe(sbi::EID_IPI), &mut fails);

    // Device tree handed over by the firmware: magic 0xd00dfeed, big-endian (devicetree spec).
    // SAFETY: OpenSBI passes the DTB address in a1; a zero or wrong value is detected by the magic.
    #[allow(unsafe_code)]
    let magic = if dtb != 0 { unsafe { u32::from_be(core::ptr::read_volatile(dtb as *const u32)) } } else { 0 };
    puts("RV64-DTB addr=");
    put_hex(dtb);
    puts(" magic=");
    put_hex(magic as u64);
    puts("\n");
    check("RV64-TEST dtb-magic", magic == 0xd00d_feed, &mut fails);
    let mut ncpu = 1usize;
    if magic == 0xd00d_feed {
        #[allow(unsafe_code)]
        // SAFETY: the header's totalsize (big-endian u32 at +4) bounds the blob; the reader re-validates it.
        let (total, blob) = unsafe {
            let total = u32::from_be(core::ptr::read_volatile((dtb + 4) as *const u32)) as usize;
            (total, core::slice::from_raw_parts(dtb as *const u8, total.min(1 << 20)))
        };
        let _ = total;
        match synthyrion_fdt::Fdt::parse(blob) {
            Ok(fdt) => {
                authority::note_dtb(&fdt);
                puts("RV64-AUTH source=");
                puts(match authority::source() { synthyrion_crypto::authority512::Source::FirmwareSeed => "firmware-rng-seed", synthyrion_crypto::authority512::Source::CountersOnly => "counter-only" });
                if authority::opted_out() {
                    puts(" (allow_counter_only: this build opted out of the seed requirement)");
                }
                puts("\n");
                let mut mem = [(0u64, 0u64); 4];
                let nmem = fdt.memory_regions(&mut mem).unwrap_or(0);
                ncpu = fdt.cpu_count().unwrap_or(0);
                if let Some(hz) = timebase_from_fdt(blob) {
                    TIMEBASE.store(hz, Ordering::SeqCst);
                }
                smp::note_ncpu(ncpu as u64);
                puts("RV64-FDT memory regions=");
                put_dec(nmem as u64);
                if nmem > 0 {
                    puts(" first=");
                    put_hex(mem[0].0);
                    puts("+");
                    put_hex(mem[0].1);
                }
                puts(" cpus=");
                put_dec(ncpu as u64);
                puts(" timebase=");
                put_dec(TIMEBASE.load(Ordering::SeqCst));
                puts(" Hz\n");
                // The kernel runs at 0x8020_0000; the page tables map RAM up to 0x9000_0000: the RAM the tree reports must contain the kernel and fit that map.
                let ok = nmem >= 1 && mem[0].0 <= 0x8020_0000 && mem[0].0 + mem[0].1 > 0x8030_0000 && mem[0].0 + mem[0].1 <= 0x9000_0000 && ncpu >= 1;
                check("RV64-TEST fdt-ram-contains-kernel-and-fits-the-page-tables", ok, &mut fails);
            }
            Err(_) => check("RV64-TEST fdt-parse", false, &mut fails),
        }
    }
    let _ = ncpu;

    // The trap vector, proved: ebreak and back with a register intact. Skipped (as a named FAIL) when the vector is not installed, because an ebreak with no vector never returns.
    if vec_ok {
        let before = BRK_SEEN.load(Ordering::SeqCst);
        let keep: u64;
        #[allow(unsafe_code)]
        // SAFETY: ebreak raises a synchronous exception handled by rv_trap, which steps over it.
        unsafe {
            asm!("li {k}, 0x5a5a", "ebreak", k = out(reg) keep, options(nostack));
        }
        check("RV64-TEST trap-vector-roundtrip (ebreak)", BRK_SEEN.load(Ordering::SeqCst) == before + 1 && keep == 0x5a5a, &mut fails);
    } else {
        check("RV64-TEST trap-vector-roundtrip (ebreak)", false, &mut fails);
    }

    // The time counter advances.
    let t0 = rdtime();
    let mut t1 = t0;
    let mut spins = 0u32;
    while t1 == t0 && spins < 10_000_000 {
        t1 = rdtime();
        spins += 1;
    }
    check("RV64-TEST time-counter-advances", t1 > t0, &mut fails);

    // Paging: Sv39, identity map, W^X. Each probe is an access the tables must refuse (or allow), and the cause is decoded.
    let mmu_on = vec_ok && mmu::enable();
    check("RV64-TEST mmu-enabled (satp.MODE=Sv39)", mmu_on, &mut fails);
    if mmu_on {
        let (n, bad) = mmu::audit_wx();
        puts("RV64-MMU entries audited=");
        put_dec(n as u64);
        puts(" wx-violations=");
        put_dec(bad as u64);
        puts("\n");
        check("RV64-TEST page-tables-hold-no-writable-executable-entry", n > 0 && bad == 0, &mut fails);

        use synthyrion_rv64::Access;
        let t_fn = rv_main as *const () as usize as u64;
        // 1. the kernel text is not writable: store the word already there (harmless if it were allowed)
        let word = mmu::probe_read(t_fn);
        mmu::arm(true);
        mmu::probe_write(t_fn, word);
        mmu::arm(false);
        let r = mmu::take();
        check("RV64-TEST text-is-not-writable (store page fault)", matches!(r, Some(x) if x.fault.access == Access::Write && x.addr == t_fn), &mut fails);
        // 2. a read-only data page is not writable, but is readable
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RO, 0x1234_5678);
        let _ = mmu::probe_read(mmu::PAGE_RO);
        mmu::arm(false);
        let r = mmu::take();
        check("RV64-TEST read-only-page-refuses-a-store (and a load is fine)", matches!(r, Some(x) if x.fault.access == Access::Write && x.addr == mmu::PAGE_RO), &mut fails);
        // 3. the read-write page works and raises nothing
        mmu::arm(true);
        mmu::probe_write(mmu::PAGE_RW, 0xA5A5_0001);
        let back = mmu::probe_read(mmu::PAGE_RW);
        mmu::arm(false);
        check("RV64-TEST read-write-page-round-trips-without-a-fault", mmu::take().is_none() && back == 0xA5A5_0001, &mut fails);
        // 4. data is not executable: put a `ret` (jalr x0, 0(ra)) on the no-execute page and call it
        mmu::probe_write(mmu::PAGE_NX, 0x0000_8067);
        mmu::fence_i();
        mmu::arm(true);
        mmu::probe_call(mmu::PAGE_NX);
        mmu::arm(false);
        let r = mmu::take();
        check("RV64-TEST data-page-is-not-executable (instruction page fault)", matches!(r, Some(x) if x.fault.access == Access::Exec && x.addr == mmu::PAGE_NX), &mut fails);
        // 5. an address no table maps is a load page fault
        mmu::arm(true);
        let _ = mmu::probe_read(mmu::UNMAPPED);
        mmu::arm(false);
        let r = mmu::take();
        check("RV64-TEST unmapped-address-is-a-page-fault", matches!(r, Some(x) if x.fault.access == Access::Read && x.fault.class == synthyrion_rv64::FaultClass::Page && x.addr == mmu::UNMAPPED), &mut fails);
        // 5b. PMP (F25d f): OpenSBI's own memory is denied to S-mode by the PMP OpenSBI configured: a load there is an ACCESS fault, not a page fault
        let r = mmu::probe_firmware_load();
        check("RV64-TEST pmp-denies-the-s-mode-load-of-the-opensbi-region (load access fault, scause 5)", matches!(r, Some(x) if x.fault.access == Access::Read && x.fault.class == synthyrion_rv64::FaultClass::AccessFault && x.addr == mmu::RAM_BASE), &mut fails);
        // 6. atomics work on RAM (the A extension)
        let ctr = AtomicU64::new(40);
        let old = ctr.fetch_add(2, Ordering::SeqCst);
        check("RV64-TEST atomic-rmw", old == 40 && ctr.load(Ordering::SeqCst) == 42, &mut fails);
    }

    // Interrupts: the SBI timer. Five ticks at 10 ms must arrive as supervisor timer interrupts, be handled in S-mode, and take about 50 ms.
    let freq = TIMEBASE.load(Ordering::SeqCst);
    if vec_ok {
        let t_start = rdtime();
        irq::timer_start(freq, 10);
        irq::irq_enable();
        let deadline = t_start + freq / 2; // give up after 500 ms
        while irq::ticks() < 5 && rdtime() < deadline {
            core::hint::spin_loop(); // bounded by the deadline: a lost interrupt must END the test, not hang it
        }
        let t_end = rdtime();
        irq::irq_disable();
        irq::timer_stop();
        let got = irq::ticks();
        let ms = (t_end - t_start) * 1000 / freq;
        puts("RV64-IRQ ticks=");
        put_dec(got);
        puts(" in ");
        put_dec(ms);
        puts(" ms, spurious=");
        put_dec(irq::spurious());
        puts("\n");
        check("RV64-TEST timer-interrupt-delivered (5 ticks of 10 ms, 40..400 ms)", got >= 5 && (40..400).contains(&ms), &mut fails);
    } else {
        check("RV64-TEST timer-interrupt-delivered (5 ticks of 10 ms, 40..400 ms)", false, &mut fails);
    }

    // The PLIC (F25d c): a real device interrupt (the UART's transmit-empty line, source 10) is claimed, masked, noted and completed, twice; a masked source stays quiet.
    check("RV64-TEST plic-device-interrupts-claimed-masked-and-completed (UART source 10, two rounds, masked source quiet)", plic::self_test(freq), &mut fails);

    // The hypervisor extension (needs QEMU -cpu rv64,h=true; prints RV64-SKIP and nothing else when the hart has none).
    hext::run(&mut fails);
    #[cfg(feature = "scenarios")]
    if hext::present() {
        rvm::run(&mut fails);
        rvm::run_vs(&mut fails);
        rvm::run_virq(&mut fails);
        rvm::run_stc(&mut fails);
        rvm::run_sptp(&mut fails);
        rvm::run_sp0(&mut fails);
        rvm::run_preempt(&mut fails, freq);
    }

    // The microkernel's own IPC / notification / fault / untyped-memory scenarios, the same assertions the host tests run (see scen.rs and build.rs).
    #[cfg(feature = "scenarios")]
    {
        let mut ran = 0u32;
        // Proof knob (build-time env, used by the proof script): run only the scenario whose name ends with this text, so a planted fault is convicted by the scenario it is aimed at.
        let only = option_env!("SYNTHYRION_SCEN_ONLY");
        // RV64-FULL-SPLIT-1: the complement, so two nightly rows (scenario 95 alone, and every other scenario) cover the list exactly once; the image declares ITS OWN total (`selected`)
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
            set_scenario(name);
            puts("RV64-SCEN ");
            puts(name);
            puts("\n");
            let t_scen = rdtime();
            f();
            puts("RV64-SCEN-MS ");
            put_dec((rdtime() - t_scen) * 1000 / TIMEBASE.load(Ordering::SeqCst));
            puts("\n");
            heap_reset();
            ran += 1;
        }
        clear_scenario();
        puts("RV64-SCEN-TOTAL ran=");
        put_dec(ran as u64);
        puts(" of ");
        put_dec(selected as u64);
        puts("\n");
        check("RV64-TEST microkernel-scenarios (kernel_ipc + sel4_equiv)", skip_mk || (ran as usize == selected && ran > 0), &mut fails);
    }

    // LIVE scenarios: real page faults and a real timer interrupt drive the microkernel's fault delivery and notification objects (see live.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on {
        let n = live::run_all(freq);
        clear_scenario();
        puts("RV64-LIVE-TOTAL ran=");
        put_dec(n as u64);
        puts("\n");
        check("RV64-TEST live-scenarios (hardware faults and interrupts drive the microkernel)", n == 5, &mut fails);
    }

    // U-mode user tasks: own page tables, context switch, ecall gate, timer preemption, a user-level supervisor (usr.rs).
    #[cfg(feature = "scenarios")]
    if mmu_on {
        let f = usr::run_scenarios(freq);
        clear_scenario();
        check("RV64-TEST user-tasks (U-mode contexts, ecall gate, preemption, user supervisor)", f == 0, &mut fails);
    }

    // SMP: SBI hart_start brings the other harts up; a big lock, inter-hart IPIs, per-hart timers, the single-core microkernel under the lock (smp.rs). Skipped by name on a one-hart machine.
    #[cfg(feature = "scenarios")]
    if mmu_on {
        let f = smp::run_scenarios(freq);
        clear_scenario();
        check("RV64-TEST smp (SBI HSM hart_start, big lock, IPI, per-hart timers, kernel under the lock)", f == 0, &mut fails);
    }

    // Shared arch-independent crates, same source as the x86 and AArch64 kernels.
    let d = synthyrion_crypto::sha512::sha512(b"abc");
    let mut hex = [0u8; 128];
    hex_digest(&d, &mut hex);
    check("RV64-TEST shared-crate synthyrion_crypto sha512(abc)", &hex == SHA512_ABC, &mut fails);

    let mut pmm = synthyrion_pmm::FrameAllocator::new(1024);
    let a = pmm.alloc();
    let b = pmm.alloc();
    let ok = a.is_some() && b.is_some() && a != b && pmm.used() == 2;
    if let Some(fr) = a {
        pmm.free(fr);
    }
    check("RV64-TEST shared-crate synthyrion_pmm alloc/free", ok && pmm.used() == 1 && pmm.total() == 1024, &mut fails);

    if fails == 0 {
        puts("SYNT-RV64-BOOT-OK\n");
    } else {
        puts("SYNTHYRION-RV64-BOOT-FAIL count=");
        put_dec(fails as u64);
        puts("\n");
    }
    halt()
}

/// Entry of a hart started by `smp` (SBI HSM). Defined in smp.rs; this stub keeps the symbol next to the assembly that calls it.
#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute (the symbol is called from the assembly stubs)
#[no_mangle]
extern "C" fn rv_secondary_main(hartid: u64, desc: u64) -> ! {
    smp::secondary(hartid, desc)
}
