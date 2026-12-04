// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The RISC-V hypervisor extension on the boot hart (F25d / F22 on RISC-V): probe `hstatus` and `hgatp`, install a G-stage page table for a trivial guest, run it, and judge the
//! one guest page fault it is designed to end in.** Written from the RISC-V Privileged specification (Hypervisor Extension chapter); the encodings and the verdict are the pure
//! functions in `synthyrion_rv64::hext`, tested on any host.
//!
//! WHAT RUNS. With `-cpu rv64,h=true` the kernel (HS-mode under OpenSBI) reads `hstatus` (and finds VSXL = 2, 64-bit VS-mode), writes `hgatp` (Sv39x4, VMID 1, a 16 KiB root) and
//! reads it back, builds a three-level G-stage table that maps two guest pages (a code page, read+execute, and a data page, read+write) and leaves a third guest address unmapped,
//! copies a guest program onto the code page and `sret`s into it with `hstatus.SPV` set (VS-mode). The guest stores a word through the G-stage into the data page, then loads from the
//! unmapped address. That load takes a GUEST PAGE FAULT to HS-mode (scause 21, `htval` = the guest-physical address >> 2, `hstatus.SPV` and `GVA` set, `sepc` the load). The trap hook
//! records what the CPU reported, clears `SPV` and resumes the kernel after the `sret` (a setjmp-style return through the saved callee-saved registers).
//!
//! PLANTS (cargo features, never shipped): `plant_hgatp_empty_root` installs `hgatp` but leaves the G-stage table empty (the root is "set", nothing is mapped): the guest's very
//! first fetch faults (scause 20) and the data page never receives the store; `plant_g_leaf_no_u` (forwarded to `synthyrion_rv64`) builds the G-stage leaves without U, which the
//! hardware treats as no permission. Each must turn `RV64-TEST hext-guest-runs-through-the-g-stage-and-faults-as-designed` RED.
//!
//! STRENGTH, stated: VM (QEMU TCG with the hypervisor extension, `-cpu rv64,h=true`), not silicon; there is no RISC-V board in the fleet (HW-DEFERRED-1).
use crate::{check, csrr, insn_len, puts, put_hex, Frame};
use synthyrion_rv64::hext::{self, GPerms, GuestFault, Observed, Verdict};
use core::arch::{asm, global_asm};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// One arena, 16 KiB aligned: the Sv39x4 root (four pages), a level-1 table, a level-0 table, the guest code page and the guest data page.
#[repr(C, align(16384))]
struct Arena([u8; 16384 + 7 * 4096]);

static mut ARENA: Arena = Arena([0; 16384 + 7 * 4096]);

pub(crate) const ROOT_OFF: usize = 0;
pub(crate) const L1_OFF: usize = 16384;
pub(crate) const L0_OFF: usize = 16384 + 4096;
pub(crate) const CODE_OFF: usize = 16384 + 2 * 4096;
pub(crate) const DATA_OFF: usize = 16384 + 3 * 4096;
// the guest's own (VS-stage) Sv39 tables, three pages of GUEST memory: root, level 1, level 0
const VS_ROOT_OFF: usize = 16384 + 4 * 4096;
const VS_L1_OFF: usize = 16384 + 5 * 4096;
const VS_L0_OFF: usize = 16384 + 6 * 4096;
/// Guest-physical addresses of the guest's pages.
const GPA_CODE: u64 = 0x1000;
const GPA_DATA: u64 = 0x2000;
/// Never mapped: the guest's load from here is the designed guest page fault.
const GPA_HOLE: u64 = 0x3000;
/// Guest-physical pages of the guest's VS-stage tables (mapped by the G-stage so the walk can read them).
const GPA_VS_ROOT: u64 = 0x4000;
const GPA_VS_L1: u64 = 0x5000;
const GPA_VS_L0: u64 = 0x6000;
/// Guest VIRTUAL addresses under the guest's own satp: the code (identity), the data page, an address its VS-stage table does not map, and one it maps onto the G-stage hole.
const GVA_CODE: u64 = 0x1000;
const GVA_DATA: u64 = 0x7000;
const GVA_VS_MISS: u64 = 0x9000;
const GVA_G_MISS: u64 = 0xA000;
const MARK2: u64 = 0xB0B;
const MARK: u64 = 0xA10D;

/// A trap taken from the guest is ours while this is set.
static ACTIVE: AtomicBool = AtomicBool::new(false);
/// A CSR probe in progress: an illegal-instruction trap is absorbed and recorded.
static PROBING: AtomicBool = AtomicBool::new(false);
static ILLEGAL: AtomicBool = AtomicBool::new(false);
static GOT: AtomicBool = AtomicBool::new(false);
static O_SCAUSE: AtomicU64 = AtomicU64::new(0);
static O_STVAL: AtomicU64 = AtomicU64::new(0);
static O_HTVAL: AtomicU64 = AtomicU64::new(0);
static O_SEPC: AtomicU64 = AtomicU64::new(0);
static O_HSTATUS: AtomicU64 = AtomicU64::new(0);
/// ra, sp, s0..s11 of the caller of `rv_hext_enter`, restored into the trap frame when the guest traps.
static mut SAVE: [u64; 16] = [0; 16];
/// The guest's registers at its last trap (`x0..x31`, sp/gp/tp included: the register-carrying entry saves them into [`CTX`]; the old non-carrying entry reports `x2` as zero: the guest's `sp` is NOT virtualised, the trap stub runs on the kernel's).
/// The guest CONTEXT of this hart (see `rv_hext_enter_regs`): written by the entry and the guest trap vector only.
static mut CTX: [u64; 56] = [0; 56];
static GREGS: [AtomicU64; 32] = [const { AtomicU64::new(0) }; 32];

#[allow(unsafe_code)] // the guest entry and the guest program can only be written in assembly
mod hext_asm {
    use super::*;
    global_asm!(
        r#"
    .section .text, "ax"
    // rv_hext_enter(a0 = guest pc, a1 = &SAVE): save the callee-saved registers, then `sret` into VS-mode at the guest pc.
    .global rv_hext_enter
rv_hext_enter:
    sd      ra, 0(a1)
    sd      sp, 8(a1)
    sd      s0, 16(a1)
    sd      s1, 24(a1)
    sd      s2, 32(a1)
    sd      s3, 40(a1)
    sd      s4, 48(a1)
    sd      s5, 56(a1)
    sd      s6, 64(a1)
    sd      s7, 72(a1)
    sd      s8, 80(a1)
    sd      s9, 88(a1)
    sd      s10, 96(a1)
    sd      s11, 104(a1)
    sd      gp, 112(a1)
    sd      tp, 120(a1)
    csrw    sepc, a0
    li      t1, 0x80                // hstatus.SPV: `sret` returns into the virtualised (VS) mode
    csrs    0x600, t1
    li      t1, 0x100               // sstatus.SPP: the privilege to return to is S (VS)
    csrs    sstatus, t1
    sret
    // The trap hook lands here (through the frame it rewrote): the callee-saved registers and sp are the caller's again, a0 = 1.
    .global rv_hext_resume
rv_hext_resume:
    ret

    // F25d: the register-carrying entry and the GUEST TRAP VECTOR -- the standard hypervisor idiom (KVM, Xvisor): `sscratch` holds a pointer to this hart's guest CONTEXT while a guest runs, `stvec` is
    // pointed at a vector of its own, and every GPR of the guest -- sp included, whatever its value, 0 too -- is saved into the context before anything else runs.
    // rv_hext_enter_regs(a0 = &block, a1 = &CTX): block[0] = the guest pc, block[1 + i] = guest x[i]. CTX words: 1..31 guest x_i (x2 = the guest sp), 32 ra, 33 sp, 34..45 s0..s11, 46 gp, 47 tp,
    // 48 the kernel's stvec, 49 sepc, 50 scause, 51 stval, 52 htval. Saves the caller's registers into the context, installs the vector, loads EVERY guest register and `sret`s into VS-mode.
    // The caller has cleared sstatus.SIE (no HS interrupt can arrive between the stvec write and the sret); while the guest runs an HS interrupt is taken by the vector below, not by the kernel's stub.
    .global rv_hext_enter_regs
rv_hext_enter_regs:
    sd      ra, 256(a1)
    sd      sp, 264(a1)
    sd      s0, 272(a1)
    sd      s1, 280(a1)
    sd      s2, 288(a1)
    sd      s3, 296(a1)
    sd      s4, 304(a1)
    sd      s5, 312(a1)
    sd      s6, 320(a1)
    sd      s7, 328(a1)
    sd      s8, 336(a1)
    sd      s9, 344(a1)
    sd      s10, 352(a1)
    sd      s11, 360(a1)
    sd      gp, 368(a1)
    sd      tp, 376(a1)
    csrr    t0, stvec
    sd      t0, 384(a1)
    la      t0, rv_guest_trap
    csrw    stvec, t0
    csrw    sscratch, a1
    ld      t0, 0(a0)
    csrw    sepc, t0
    li      t1, 0x80
    csrs    0x600, t1
    li      t1, 0x100
    csrs    sstatus, t1
    mv      t6, a0
    ld      x1, 16(t6)
    ld      x5, 48(t6)
    ld      x6, 56(t6)
    ld      x7, 64(t6)
    ld      x8, 72(t6)
    ld      x9, 80(t6)
    ld      x10, 88(t6)
    ld      x11, 96(t6)
    ld      x12, 104(t6)
    ld      x13, 112(t6)
    ld      x14, 120(t6)
    ld      x15, 128(t6)
    ld      x16, 136(t6)
    ld      x17, 144(t6)
    ld      x18, 152(t6)
    ld      x19, 160(t6)
    ld      x20, 168(t6)
    ld      x21, 176(t6)
    ld      x22, 184(t6)
    ld      x23, 192(t6)
    ld      x24, 200(t6)
    ld      x25, 208(t6)
    ld      x26, 216(t6)
    ld      x27, 224(t6)
    ld      x28, 232(t6)
    ld      x29, 240(t6)
    ld      x30, 248(t6)
    ld      x3, 32(t6)
    ld      x4, 40(t6)
    ld      x2, 24(t6)
    ld      x31, 256(t6)
    sret

    // Any trap taken while the guest runs (a guest exit, or an HS interrupt arriving with V = 1) lands here. sp <-> sscratch: sp = the context, sscratch = the guest's sp.
    .balign 4
    .global rv_guest_trap
rv_guest_trap:
    csrrw   sp, sscratch, sp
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
    csrr    t0, sscratch
    sd      t0, 16(sp)              // the guest's sp, exactly (any value)
    csrw    sscratch, zero          // back to "in S-mode" for the kernel's own stub
    ld      t0, 384(sp)
    csrw    stvec, t0               // the kernel's vector again
    csrr    t0, sepc
    sd      t0, 392(sp)
    csrr    t0, scause
    sd      t0, 400(sp)
    csrr    t0, stval
    sd      t0, 408(sp)
    csrr    t0, 0x643
    sd      t0, 416(sp)
    li      a0, 1                   // 1: the guest trapped (an exit)
    ld      t0, 400(sp)
    bgez    t0, 5f
    li      a0, 2                   // 2: an HS interrupt took the hart from the guest (a PREEMPTION): the guest is intact and resumable at sepc
5:  ld      ra, 256(sp)
    ld      s0, 272(sp)
    ld      s1, 280(sp)
    ld      s2, 288(sp)
    ld      s3, 296(sp)
    ld      s4, 304(sp)
    ld      s5, 312(sp)
    ld      s6, 320(sp)
    ld      s7, 328(sp)
    ld      s8, 336(sp)
    ld      s9, 344(sp)
    ld      s10, 352(sp)
    ld      s11, 360(sp)
    ld      gp, 368(sp)
    ld      tp, 376(sp)
    ld      sp, 264(sp)
    ret

    // The guest program: PC-relative-free, so it runs at any guest address. Store a mark through the G-stage into the data page, then load from the hole.
    .balign 4
    .global rv_hext_guest_start
rv_hext_guest_start:
    li      t0, 0x2000
    li      t1, 0xA10D
    sd      t1, 0(t0)
    li      t2, 0x3000
    .global rv_hext_guest_load
rv_hext_guest_load:
    ld      t3, 0(t2)
1:  j       1b
    .global rv_hext_guest_end
rv_hext_guest_end:

    // Guest 2: its own satp (two-stage translation), its own trap handler, a virtual interrupt, a VS-stage miss, then a G-stage miss. No compressed instructions: the handler steps over a fixed 4 bytes.
    .option push
    .option norvc
    .balign 4
    .global rv_hext2_start
rv_hext2_start:
    la      t0, rv_hext2_handler
    csrw    stvec, t0               // the guest's own vstvec
    li      t0, 0x8000000000000004  // vsatp: Sv39, ASID 0, root at guest-physical 0x4000
    csrw    satp, t0
    sfence.vma
    li      t3, 0x7000              // from here every access goes VS-stage, then G-stage
    li      t1, 0xB0B
    sd      t1, 0(t3)               // word 0: the two-stage store
    li      t0, 2
    csrs    sie, t0                 // vsie.SSIE (reads zero unless hideleg delegated VSSIP)
    csrsi   sstatus, 2              // vsstatus.SIE: a pending, delegated VSSIP is taken now
    nop
    li      t2, 0x9000
    ld      t4, 0(t2)               // VS-stage miss: a page fault the GUEST's handler takes (hedeleg bit 13)
    li      t2, 0xA000
    .global rv_hext2_load
rv_hext2_load:
    ld      t4, 0(t2)               // VS-stage maps it, the G-stage does not: a guest page fault to HS
3:  j       3b
    .balign 4
rv_hext2_handler:
    csrr    t4, scause
    bltz    t4, 5f
    sd      t4, 8(t3)               // word 1: scause the guest saw
    csrr    t5, stval
    sd      t5, 16(t3)              // word 2: stval the guest saw
    csrr    t5, sepc
    addi    t5, t5, 4
    csrw    sepc, t5
    sret
5:  sd      t4, 24(t3)              // word 3: the interrupt's scause
    li      t5, 2
    csrc    sip, t5                 // clear SSIP (the alias of hvip.VSSIP)
    sret
    .global rv_hext2_end
rv_hext2_end:
    .option pop
"#
    );
}

extern "C" {
    fn rv_hext_enter(guest_pc: u64, save: *mut u64) -> u64;
    fn rv_hext_enter_regs(block: *const u64, ctx: *mut u64) -> u64;
    fn rv_hext_resume();
    fn rv_hext_guest_start();
    fn rv_hext_guest_load();
    fn rv_hext_guest_end();
    fn rv_hext2_start();
    fn rv_hext2_load();
    fn rv_hext2_end();
}

/// The trap hook, called first by `rv_trap`. Returns true when the trap was ours.
pub(crate) fn on_trap(f: &mut Frame) -> bool {
    // A CSR probe: an illegal instruction is the answer "this hart has no H extension"; step over it.
    if PROBING.load(Ordering::SeqCst) && f.scause == 2 {
        ILLEGAL.store(true, Ordering::SeqCst);
        f.sepc += insn_len(f.sepc);
        return true;
    }
    if !ACTIVE.load(Ordering::SeqCst) || f.scause >> 63 != 0 {
        return false;
    }
    let hstatus = csrr!("0x600");
    if hstatus & hext::HSTATUS_SPV == 0 {
        return false;
    }
    O_SCAUSE.store(f.scause, Ordering::SeqCst);
    O_STVAL.store(f.stval, Ordering::SeqCst);
    O_HTVAL.store(csrr!("0x643"), Ordering::SeqCst);
    O_SEPC.store(f.sepc, Ordering::SeqCst);
    O_HSTATUS.store(hstatus, Ordering::SeqCst);
    for i in 0..32 {
        GREGS[i].store(if (2..=4).contains(&i) { 0 } else { f.x[i] }, Ordering::SeqCst);
    }
    GOT.store(true, Ordering::SeqCst);
    ACTIVE.store(false, Ordering::SeqCst);
    clear_spv();
    // Return into the kernel, not the guest: the caller's registers back from SAVE, a0 = 1, and the `sret` lands on rv_hext_resume.
    // SAFETY: SAVE was written by `rv_hext_enter` on this hart before the guest ran and nothing else writes it while ACTIVE; the volatile read copies 14 u64 words out of that static.
    #[allow(unsafe_code)]
    let s = unsafe { core::ptr::read_volatile(core::ptr::addr_of!(SAVE)) };
    f.x[1] = s[0];
    f.x[2] = s[1];
    f.x[3] = s[14];
    f.x[4] = s[15];
    f.x[8] = s[2];
    f.x[9] = s[3];
    for i in 0..10 {
        f.x[18 + i] = s[4 + i];
    }
    f.x[10] = 1;
    f.sepc = rv_hext_resume as *const () as usize as u64;
    f.sstatus |= 0x100; // return to S-mode (HS)
    true
}

#[allow(unsafe_code)]
fn clear_spv() {
    // SAFETY: clears hstatus.SPV only (a CSR bit in a hart that has the H extension: the hook runs only after a trap with SPV set, which proves it).
    unsafe { asm!("csrc 0x600, {}", in(reg) hext::HSTATUS_SPV, options(nostack)) };
}

macro_rules! csrw {
    ($reg:literal, $v:expr) => {{
        let v: u64 = $v;
        // SAFETY: a write to a hypervisor CSR after the probe found the H extension; the value is built by the checked constructors in synthyrion_rv64::hext.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(concat!("csrw ", $reg, ", {}"), in(reg) v, options(nostack));
        }
    }};
}

pub(crate) use csrw;

macro_rules! csrr {
    ($reg:literal) => {{
        let v: u64;
        // SAFETY: a read of a VS-level CSR after the probe found the H extension (a read has no side effect on the hart).
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(concat!("csrr {}, ", $reg), out(reg) v, options(nostack));
        }
        v
    }};
}

/// **Write one VCPU's VS-level CSR image into the hart** (F25d), in the order `synthyrion_rv64::hext::VS_CSRS` names. The kernel carries the image per VCPU (`microkernel::RvVsCsrs`); the hart holds
/// only the one that is about to run. PLANT (`plant_rv_vs_hart`): nothing is switched -- the hart's VS CSRs are whatever the last guest left.
pub(crate) fn load_vs(vs: &microkernel::RvVsCsrs) {
    #[cfg(not(feature = "plant_rv_vs_hart"))]
    {
        csrw!("0x200", vs.vsstatus);
        csrw!("0x204", vs.vsie);
        csrw!("0x205", vs.vstvec);
        csrw!("0x240", vs.vsscratch);
        csrw!("0x241", vs.vsepc);
        csrw!("0x242", vs.vscause);
        csrw!("0x243", vs.vstval);
        csrw!("0x280", vs.vsatp);
    }
    #[cfg(feature = "plant_rv_vs_hart")]
    let _ = vs;
    // F25d (Sstc): the guest's timer compare. Not switched when the hart has no Sstc (the CSR would trap), nor under `plant_rv_vstimecmp_hart` (the hart's vstimecmp is whatever the last guest left).
    #[cfg(not(any(feature = "plant_rv_vs_hart", feature = "plant_rv_vstimecmp_hart")))]
    if sstc_present() {
        csrw!("0x24D", vs.vstimecmp);
    }
}

/// Read the hart's VS-level CSRs after a guest trap, to be saved into the VCPU that ran.
pub(crate) fn read_vs() -> microkernel::RvVsCsrs {
    microkernel::RvVsCsrs {
        vsstatus: csrr!("0x200"),
        vsie: csrr!("0x204"),
        vstvec: csrr!("0x205"),
        vsscratch: csrr!("0x240"),
        vsepc: csrr!("0x241"),
        vscause: csrr!("0x242"),
        vstval: csrr!("0x243"),
        vsatp: csrr!("0x280"),
        vstimecmp: if sstc_present() { csrr!("0x24D") } else { u64::MAX },
    }
}

/// Put every VS-level CSR the guest can leave behind back to its reset value (`vsstatus`, `vsie`, `vstvec`, `vsscratch`, `vsepc`, `vscause`, `vstval`, `vsip`, `vsatp`). They live in the hart, not in a
/// VCPU object: a guest that ran before leaves its `vstvec` and its enabled interrupts there, and the next guest would take a pending virtual interrupt into the previous one's handler. (A real
/// per-VCPU save/restore of these is not built: one VCPU at a time, reset between guests.)
pub(crate) fn reset_vs_state() {
    csrw!("0x200", 0);
    csrw!("0x204", 0);
    csrw!("0x205", 0);
    csrw!("0x240", 0);
    csrw!("0x241", 0);
    csrw!("0x242", 0);
    csrw!("0x243", 0);
    csrw!("0x244", 0);
    csrw!("0x280", 0);
    if sstc_present() {
        csrw!("0x24D", u64::MAX); // a reset vstimecmp must NOT be an expired timer
    }
}

/// Does this hart implement Sstc (the `vstimecmp` CSR, 0x24D)? Read once, absorbing the illegal-instruction trap a hart without it takes; the answer is remembered.
#[allow(unsafe_code)]
pub(crate) fn sstc_present() -> bool {
    use core::sync::atomic::AtomicU8;
    static ANSWER: AtomicU8 = AtomicU8::new(0); // 0 unknown, 1 absent, 2 present
    match ANSWER.load(Ordering::SeqCst) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    ILLEGAL.store(false, Ordering::SeqCst);
    PROBING.store(true, Ordering::SeqCst);
    let v: u64;
    // SAFETY: reading a CSR that may not exist: on a hart without Sstc the instruction traps (illegal instruction) and the hook steps over it, leaving v = 0.
    unsafe { asm!("li {0}, 0", "csrr {0}, 0x24D", out(reg) v, options(nostack)) };
    PROBING.store(false, Ordering::SeqCst);
    let _ = v;
    let present = !ILLEGAL.load(Ordering::SeqCst);
    ANSWER.store(if present { 2 } else { 1 }, Ordering::SeqCst);
    present
}

/// Let VS-mode use `stimecmp` (it aliases `vstimecmp`) and read `time`: `henvcfg.STCE` and `hcounteren.TM`. A hart without Sstc is left alone (STCE would be a reserved bit).
pub(crate) fn sstc_enable_for_guest() {
    if sstc_present() {
        csrw!("0x60A", synthyrion_rv64::hext::HENVCFG_STCE);
        csrw!("0x606", synthyrion_rv64::hext::HCOUNTEREN_TM);
    }
}

/// Read `hstatus`, absorbing the illegal-instruction trap a hart without the H extension takes. `None` = no H extension.
#[allow(unsafe_code)]
fn probe_hstatus() -> Option<u64> {
    ILLEGAL.store(false, Ordering::SeqCst);
    PROBING.store(true, Ordering::SeqCst);
    let v: u64;
    // SAFETY: reading a CSR that may not exist: on a hart without H the instruction traps (illegal instruction) and the hook above steps over it, leaving v = 0.
    unsafe { asm!("li {0}, 0", "csrr {0}, 0x600", out(reg) v, options(nostack)) };
    PROBING.store(false, Ordering::SeqCst);
    if ILLEGAL.load(Ordering::SeqCst) {
        None
    } else {
        Some(v)
    }
}

/// The guest registers recorded at the last trap (`x[2]` is zero: see [`GREGS`]).
pub(crate) fn guest_regs() -> [u64; 32] {
    let mut r = [0u64; 32];
    for i in 0..32 {
        r[i] = GREGS[i].load(Ordering::SeqCst);
    }
    r
}

/// What the CPU reported for the last guest trap.
pub(crate) fn last_observed() -> Observed {
    Observed {
        scause: O_SCAUSE.load(Ordering::SeqCst),
        stval: O_STVAL.load(Ordering::SeqCst),
        htval: O_HTVAL.load(Ordering::SeqCst),
        sepc: O_SEPC.load(Ordering::SeqCst),
        hstatus: O_HSTATUS.load(Ordering::SeqCst),
    }
}

/// Whether the last `enter_with_regs` ended in a guest trap the hook recorded.
pub(crate) fn trapped() -> bool {
    GOT.load(Ordering::SeqCst)
}

/// Enter the guest ONCE with `pc` and `x` (a block of 33 words: the pc, then x0..x31 -- sp, gp and tp included) and return when the hart comes back: `1` = the guest trapped (an exit: [`last_observed`] and
/// [`guest_regs`] describe it), `2` = an HS interrupt took the hart (a PREEMPTION: the guest is intact, `sepc` and its registers are in [`guest_regs`] / [`last_observed`], and the interrupt is still pending
/// for the kernel's own stub to take). HS interrupts stay ENABLED while the guest runs: the guest cannot keep the hart. The caller has installed `hgatp`, `hideleg` and `hvip`.
/// PLANTS: `plant_rv_sptp_not_loaded` (the VCPU's sp, gp and tp are not given: zeros are), `plant_rv_sp_clamped` (a guest sp of 0 is loaded as 1), `plant_rv_hs_irq_masked` (HS interrupts are masked for the run:
/// a spinning guest keeps the hart).
pub(crate) fn enter_once(pc: u64, x: &[u64; 32]) -> u64 {
    let mut block = [0u64; 33];
    block[0] = pc;
    block[1..].copy_from_slice(x);
    #[cfg(feature = "plant_rv_sptp_not_loaded")]
    {
        block[3] = 0;
        block[4] = 0;
        block[5] = 0;
    }
    #[cfg(feature = "plant_rv_sp_clamped")]
    if block[3] == 0 {
        block[3] = 1;
    }
    #[cfg(feature = "plant_rv_hs_irq_masked")]
    let sie = csrr!("0x104");
    #[cfg(feature = "plant_rv_hs_irq_masked")]
    csrw!("0x104", 0);
    // no HS interrupt may arrive between the vector switch and the sret: SIE is clear for the entry, restored after
    let sstatus = csrr!("0x100");
    csrw!("0x100", sstatus & !2);
    GOT.store(false, Ordering::SeqCst);
    // SAFETY: `block` is a live 33-word array on this stack; CTX is this module's single-writer static (one guest runs at a time on this hart); rv_hext_enter_regs saves the caller's registers into it, installs
    // the guest trap vector, `sret`s into the guest, and the vector restores them and returns here with the exit code.
    #[allow(unsafe_code)]
    let code = unsafe { rv_hext_enter_regs(block.as_ptr(), core::ptr::addr_of_mut!(CTX) as *mut u64) };
    csrw!("0x100", sstatus);
    clear_spv();
    #[cfg(feature = "plant_rv_hs_irq_masked")]
    csrw!("0x104", sie);
    // SAFETY: CTX was just written by the guest trap vector on this hart and nothing else touches it; 56 words, volatile copies.
    #[allow(unsafe_code)]
    let c = unsafe { core::ptr::read_volatile(core::ptr::addr_of!(CTX)) };
    for i in 1..32 {
        GREGS[i].store(c[i], Ordering::SeqCst);
    }
    GREGS[0].store(0, Ordering::SeqCst);
    O_SEPC.store(c[49], Ordering::SeqCst);
    O_SCAUSE.store(c[50], Ordering::SeqCst);
    O_STVAL.store(c[51], Ordering::SeqCst);
    O_HTVAL.store(c[52], Ordering::SeqCst);
    GOT.store(code == 1, Ordering::SeqCst);
    code
}

/// Enter the guest and return when it EXITS (not when it is preempted): every HS interrupt that takes the hart from it is given to the kernel (a short interrupt window with the kernel's own vector back) and the
/// guest is resumed where it was. Returns how many times the guest was preempted on the way.
pub(crate) fn enter_with_regs(pc: u64, x: &[u64; 32]) -> u32 {
    let (mut pc, mut x) = (pc, *x);
    let mut preempts = 0u32;
    loop {
        match enter_once(pc, &x) {
            2 => {
                preempts += 1;
                host_irq_window();
                pc = last_observed().sepc;
                x = guest_regs();
            }
            _ => return preempts,
        }
    }
}

/// Let the kernel take the HS interrupt that preempted a guest: SIE on for a few instructions with the kernel's vector installed (the interrupt is pending, so it is taken at once), then off again.
pub(crate) fn host_irq_window() {
    crate::irq::irq_enable();
    for _ in 0..8 {
        core::hint::spin_loop();
    }
    crate::irq::irq_disable();
}

/// A volatile read / write of a u64 in the identity-mapped arena (the guest's data page as the kernel sees it).
#[allow(unsafe_code)]
pub(crate) fn read_u64(pa: u64) -> u64 {
    // SAFETY: `pa` is inside ARENA (the data page offset), identity-mapped read-write kernel data, 8-aligned.
    unsafe { core::ptr::read_volatile(pa as *const u64) }
}

#[allow(unsafe_code)]
pub(crate) fn write_u64(pa: u64, v: u64) {
    // SAFETY: as `read_u64`.
    unsafe { core::ptr::write_volatile(pa as *mut u64, v) }
}

#[allow(unsafe_code)]
pub(crate) fn arena_base() -> u64 {
    core::ptr::addr_of_mut!(ARENA) as u64
}

#[allow(unsafe_code)]
pub(crate) fn put64(pa: u64, idx: usize, v: u64) {
    // SAFETY: `pa` is inside ARENA (the offsets above), identity-mapped read-write kernel data; `idx` stays inside the 4 KiB table (index fields are 9 bits, the root's 11 bits lie inside its 16 KiB).
    unsafe { core::ptr::write_volatile((pa as *mut u64).add(idx), v) }
}

#[allow(unsafe_code)]
pub(crate) fn copy_guest(dst: u64, s: usize, e: usize) -> usize {
    let n = e - s;
    // SAFETY: source = the guest blob in kernel text (n bytes between the two labels), destination = the 4 KiB code page of ARENA (the blob is a few dozen bytes); no overlap.
    unsafe { core::ptr::copy_nonoverlapping(s as *const u8, dst as *mut u8, n) };
    n
}

#[allow(unsafe_code)]
fn read_data(pa: u64) -> u64 {
    // SAFETY: `pa` is the data page of ARENA; the guest wrote an 8-byte word there through the G-stage.
    unsafe { core::ptr::read_volatile(pa as *const u64) }
}

#[allow(unsafe_code)]
pub(crate) fn hfence_gvma() {
    // SAFETY: `hfence.gvma zero, zero` (encoding 0x62000073): flushes all G-stage translations; legal in HS-mode on a hart with H.
    unsafe { asm!(".word 0x62000073", options(nostack)) };
}

/// Whether this hart has the hypervisor extension (the probe of `run`, without the output).
pub(crate) fn present() -> bool {
    probe_hstatus().is_some()
}

/// The whole check: returns after printing the verdict lines (`fails` counts the failures).
pub(crate) fn run(fails: &mut u32) {
    let Some(h0) = probe_hstatus() else {
        puts("RV64-SKIP hext (no hypervisor extension on this hart: start QEMU with -cpu rv64,h=true)\n");
        return;
    };
    puts("RV64-HEXT hstatus=");
    put_hex(h0);
    puts("\n");
    check("RV64-TEST hext-hstatus-readable-and-vs-mode-is-64-bit (hstatus.VSXL = 2)", hext::hstatus_vsxl(h0) == 2, fails);

    let base = arena_base();
    let root = base + ROOT_OFF as u64;
    let want = match hext::hgatp(hext::HGATP_MODE_SV39X4, 1, root) {
        Ok(v) => v,
        Err(_) => 0,
    };
    csrw!("0x680", want);
    let got = csrr!("0x680");
    let (m, vmid, ppn) = hext::decode_hgatp(got);
    puts("RV64-HEXT hgatp=");
    put_hex(got);
    puts("\n");
    check(
        "RV64-TEST hext-hgatp-sv39x4-accepted-and-reads-back (mode 8, vmid 1, the root page number)",
        want != 0 && m == hext::HGATP_MODE_SV39X4 && vmid == 1 && ppn == root >> 12,
        fails,
    );

    // The G-stage tables: root[0] -> L1, L1[0] -> L0, L0[1] = code (RX), L0[2] = data (RW); L0[3] (the hole) stays empty.
    let (l1, l0) = (base + L1_OFF as u64, base + L0_OFF as u64);
    let (code, data) = (base + CODE_OFF as u64, base + DATA_OFF as u64);
    let built = (|| -> Result<(), hext::HextError> {
        if !cfg!(feature = "plant_hgatp_empty_root") {
            put64(root, hext::gpa_index(2, GPA_CODE)?, hext::g_table(l1)?);
            put64(l1, hext::gpa_index(1, GPA_CODE)?, hext::g_table(l0)?);
            put64(l0, hext::gpa_index(0, GPA_CODE)?, hext::g_leaf(code, GPerms::RX)?);
            put64(l0, hext::gpa_index(0, GPA_DATA)?, hext::g_leaf(data, GPerms::RW)?);
        }
        Ok(())
    })();
    let n = copy_guest(code, rv_hext_guest_start as *const () as usize, rv_hext_guest_end as *const () as usize);
    mmu_fence_i();
    check("RV64-TEST hext-g-stage-tables-built-by-the-checked-constructors (Sv39x4, code RX, data RW, U set)", built.is_ok() && n > 0 && n < 4096, fails);

    // Run the guest.
    csrw!("0x280", 0); // vsatp = Bare: the guest's virtual addresses are its guest-physical addresses
    hfence_gvma();
    GOT.store(false, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    // SAFETY: rv_hext_enter saves the callee-saved registers into SAVE and `sret`s into the guest at GPA_CODE; the trap hook above returns here with those registers restored.
    #[allow(unsafe_code)]
    let r = unsafe { rv_hext_enter(GPA_CODE, core::ptr::addr_of_mut!(SAVE) as *mut u64) };
    ACTIVE.store(false, Ordering::SeqCst);
    let o = Observed {
        scause: O_SCAUSE.load(Ordering::SeqCst),
        stval: O_STVAL.load(Ordering::SeqCst),
        htval: O_HTVAL.load(Ordering::SeqCst),
        sepc: O_SEPC.load(Ordering::SeqCst),
        hstatus: O_HSTATUS.load(Ordering::SeqCst),
    };
    puts("RV64-HEXT guest trap: scause=");
    put_hex(o.scause);
    puts(" htval=");
    put_hex(o.htval);
    puts(" stval=");
    put_hex(o.stval);
    puts(" sepc=");
    put_hex(o.sepc);
    puts(" hstatus=");
    put_hex(o.hstatus);
    puts("\n");
    let load_pc = GPA_CODE + (rv_hext_guest_load as *const () as usize - rv_hext_guest_start as *const () as usize) as u64;
    let verdict = hext::judge(&o, GuestFault::Load, GPA_HOLE, load_pc);
    let stored = read_data(data);
    check(
        "RV64-TEST hext-guest-runs-through-the-g-stage-and-faults-as-designed (store reaches the data page, then a load guest-page-fault at the unmapped address)",
        r == 1 && GOT.load(Ordering::SeqCst) && verdict == Verdict::AsDesigned && stored == MARK,
        fails,
    );
    if verdict != Verdict::AsDesigned {
        puts("RV64-HEXT verdict: ");
        puts(match verdict {
            Verdict::NotFromGuest => "the trap did not come from the guest",
            Verdict::WrongCause(_) => "a different guest fault than designed (see scause)",
            Verdict::WrongGpa(_) => "the right fault at a different guest-physical address",
            Verdict::GvaClear => "hstatus.GVA clear",
            Verdict::WrongPc(_) => "the fault is at a different guest instruction",
            Verdict::WrongGva(_) => "stval is not the wanted guest virtual address",
            Verdict::AsDesigned => "",
        });
        puts("\n");
    }
    // The kernel is back in HS-mode with the guest gone: hstatus.SPV is clear again.
    check("RV64-TEST hext-back-in-hs-mode-after-the-guest (hstatus.SPV clear)", csrr!("0x600") & hext::HSTATUS_SPV == 0, fails);
    run_two_stage(fails, base, root, got);
    // leave hgatp Bare so nothing else runs under a G-stage
    csrw!("0x680", 0);
    hfence_gvma();
}

/// Step 2: the guest runs with its OWN satp (a VS-stage table inside guest memory, over the G-stage). It stores through both stages, takes a virtual interrupt injected through
/// `hvip` in its own handler, takes a VS-stage miss in its own handler (hedeleg), and ends on a G-stage miss behind a valid VS-stage mapping, which exits to HS with `htval` set.
///
/// PLANTS (proofs only): `plant_vs_table_unbacked` leaves the VS tables out of the G-stage (the guest's first translated fetch walks a table the G-stage does not map: a guest page
/// fault at the table's guest-physical page, so every check after it goes RED); `plant_hvip_not_delegated` injects VSSIP but never delegates it (hideleg stays 0), so the guest
/// never sees the interrupt and only the interrupt check goes RED.
fn run_two_stage(fails: &mut u32, base: u64, root: u64, hgatp_value: u64) {
    let (l1, l0) = (base + L1_OFF as u64, base + L0_OFF as u64);
    let (code, data) = (base + CODE_OFF as u64, base + DATA_OFF as u64);
    let (vs_root, vs_l1, vs_l0) = (base + VS_ROOT_OFF as u64, base + VS_L1_OFF as u64, base + VS_L0_OFF as u64);
    // a fresh G-stage: clear the level-0 table and the VS table pages (the first run left entries in them), then map code, data and (unless planted) the three VS table pages
    for i in 0..512usize {
        put64(l0, i, 0);
        put64(vs_root, i, 0);
        put64(vs_l1, i, 0);
        put64(vs_l0, i, 0);
    }
    let built = (|| -> Result<(), hext::HextError> {
        put64(root, hext::gpa_index(2, GPA_CODE)?, hext::g_table(l1)?);
        put64(l1, hext::gpa_index(1, GPA_CODE)?, hext::g_table(l0)?);
        put64(l0, hext::gpa_index(0, GPA_CODE)?, hext::g_leaf(code, GPerms::RX)?);
        put64(l0, hext::gpa_index(0, GPA_DATA)?, hext::g_leaf(data, GPerms::RW)?);
        if !cfg!(feature = "plant_vs_table_unbacked") {
            put64(l0, hext::gpa_index(0, GPA_VS_ROOT)?, hext::g_leaf(vs_root, GPerms::RW)?);
            put64(l0, hext::gpa_index(0, GPA_VS_L1)?, hext::g_leaf(vs_l1, GPerms::RW)?);
            put64(l0, hext::gpa_index(0, GPA_VS_L0)?, hext::g_leaf(vs_l0, GPerms::RW)?);
        }
        Ok(())
    })();
    // the guest's own Sv39 table, written with GUEST-physical page numbers: code identity-mapped RX, the data page RW at GVA 0x7000, GVA 0x9000 unmapped, GVA 0xA000 -> GPA 0x3000 (the G-stage hole)
    let vs_built = (|| -> Result<(), synthyrion_rv64::PteError> {
        let ix = |va: u64| synthyrion_rv64::va_indices(va);
        put64(vs_root, ix(GVA_CODE)[0], synthyrion_rv64::table_pte(GPA_VS_L1)?);
        put64(vs_l1, ix(GVA_CODE)[1], synthyrion_rv64::table_pte(GPA_VS_L0)?);
        put64(vs_l0, ix(GVA_CODE)[2], synthyrion_rv64::leaf_pte(GPA_CODE, synthyrion_rv64::Perms::KERN_RX, synthyrion_rv64::PAGE_4K)?);
        put64(vs_l0, ix(GVA_DATA)[2], synthyrion_rv64::leaf_pte(GPA_DATA, synthyrion_rv64::Perms::KERN_RW, synthyrion_rv64::PAGE_4K)?);
        put64(vs_l0, ix(GVA_G_MISS)[2], synthyrion_rv64::leaf_pte(GPA_HOLE, synthyrion_rv64::Perms::KERN_RW, synthyrion_rv64::PAGE_4K)?);
        Ok(())
    })();
    let (g2s, g2e) = (rv_hext2_start as *const () as usize, rv_hext2_end as *const () as usize);
    // the data page: clear the guest's four words
    for i in 0..4usize {
        put64(data, i, 0);
    }
    let n = copy_guest(code, g2s, g2e);
    mmu_fence_i();
    check(
        "RV64-TEST hext2-two-stage-tables-built (G-stage for code, data and the VS tables; the guest's own Sv39 table in guest memory)",
        built.is_ok() && vs_built.is_ok() && n > 0 && n < 4096,
        fails,
    );
    csrw!("0x680", hgatp_value);
    reset_vs_state(); // a previous guest's vstvec / vsie / vsstatus must not be inherited (found live: a pending VSSIP was taken into the previous guest's handler address)
    // delegate the VS-stage load page fault to the guest, delegate and inject a virtual supervisor software interrupt
    csrw!("0x602", hext::HEDELEG_VS_PAGE_FAULTS);
    if !cfg!(feature = "plant_hvip_not_delegated") {
        csrw!("0x603", hext::VSSIP);
    }
    csrw!("0x645", hext::VSSIP);
    hfence_gvma();
    GOT.store(false, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    // SAFETY: as for the first guest: rv_hext_enter saves the callee-saved registers, `sret`s into the guest at its first instruction, and the trap hook returns here.
    #[allow(unsafe_code)]
    let r = unsafe { rv_hext_enter(GPA_CODE, core::ptr::addr_of_mut!(SAVE) as *mut u64) };
    ACTIVE.store(false, Ordering::SeqCst);
    csrw!("0x645", 0);
    csrw!("0x603", 0);
    csrw!("0x602", 0);
    let o = Observed {
        scause: O_SCAUSE.load(Ordering::SeqCst),
        stval: O_STVAL.load(Ordering::SeqCst),
        htval: O_HTVAL.load(Ordering::SeqCst),
        sepc: O_SEPC.load(Ordering::SeqCst),
        hstatus: O_HSTATUS.load(Ordering::SeqCst),
    };
    let words = [read_data(data), read_data(data + 8), read_data(data + 16), read_data(data + 24)];
    puts("RV64-HEXT guest2 words: ");
    for w in words {
        put_hex(w);
        puts(" ");
    }
    puts("\nRV64-HEXT guest2 exit: scause=");
    put_hex(o.scause);
    puts(" htval=");
    put_hex(o.htval);
    puts(" stval=");
    put_hex(o.stval);
    puts(" sepc=");
    put_hex(o.sepc);
    puts("\n");
    let load_pc = GVA_CODE + (rv_hext2_load as *const () as usize - rv_hext2_start as *const () as usize) as u64;
    check(
        "RV64-TEST hext2-two-stage-store-reaches-the-data-page (GVA 0x7000, the guest's satp, then the G-stage)",
        r == 1 && hext::judge_store(words[0], MARK2) == hext::StoreVerdict::Reached,
        fails,
    );
    check(
        "RV64-TEST hext2-vs-stage-miss-is-a-page-fault-taken-by-the-guests-own-handler (hedeleg; scause 13, stval = the guest address)",
        hext::judge_vs_fault(words[1], words[2], GVA_VS_MISS) == hext::VsFaultVerdict::AtTheGuestLevel,
        fails,
    );
    check(
        "RV64-TEST hext2-virtual-interrupt-injected-through-hvip-is-delivered-to-the-guests-handler (VSSIP, guest scause = SSIP)",
        hext::judge_interrupt(words[3]) == hext::InterruptVerdict::Delivered,
        fails,
    );
    let v = hext::judge_two_stage_exit(&o, GPA_HOLE, GVA_G_MISS, load_pc);
    check(
        "RV64-TEST hext2-g-stage-miss-behind-a-valid-vs-mapping-exits-to-hs-with-htval-set (scause 21, htval = GPA >> 2, stval = the guest VA)",
        GOT.load(Ordering::SeqCst) && v == Verdict::AsDesigned,
        fails,
    );
    csrw!("0x680", 0);
    hfence_gvma();
}

pub(crate) fn mmu_fence_i() {
    crate::mmu::fence_i();
}
