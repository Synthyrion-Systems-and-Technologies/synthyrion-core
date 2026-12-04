// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! U-MODE TASKS (F25d): the microkernel's tasks run as scheduled USER tasks on RISC-V -- own page tables, a real context switch, an `ecall` syscall gate, timer preemption, and a
//! user-level supervisor that answers hardware faults. The same scenario the AArch64 image runs, written from the RISC-V Privileged specification.
//!
//! WHAT RUNS. Each task is a small RV64 program (assembly blobs below, `.option norvc` so every instruction is 4 bytes) copied into its own physical code page and mapped, with its
//! data and stack page, at the same user addresses in ITS OWN level-0 table: the user region is one 2 MiB slot of the RAM map whose level-1 entry the scheduler swaps at every
//! context switch, so a task can touch only the three pages it was given and everything else (the kernel, the other tasks) is a page fault in U-mode. The kernel is the `Kernel` of
//! the `microkernel` crate: every task is a kernel task, the scheduler is `Kernel::schedule`, IPC is `syscall_sealed` over capabilities the kernel put in the task's capability
//! table (a task names a SLOT, never an object), and a hardware fault becomes `raise_fault`, a message a supervisor TASK receives and answers.
//!
//! THE GATE (`ecall` from U-mode, number in a7, arguments a0..a3, results a0..a3): 0 EXIT(status), 1 YIELD, 2 PUTC, 3 SEND(slot, word), 4 RECV(slot) -> (code, word),
//! 5 FAULT_RECV(slot) -> (got, task, kind, addr), 6 REPLY(word), 7 HARTMASK -> the harts that have run user code, 8 HARTID. Codes: 0 ok, 1 empty/none, 2 refused, 3 anything else.
//!
//! F25d (b) USER TASKS ON EVERY HART. The same layer runs on all harts at once: each hart has its OWN trap stack (with its id at the top, so the trap stub can restore `tp`), its own kernel context
//! (`rv_kctx[hart]`), its own first frame and current-task slot, and its own root and level-1 table (mmu.rs), so swapping the user slot on one hart touches no other hart's map. Everything the harts
//! SHARE (the kernel object `KERN`, the task table, the ASID pool) is touched only under the BIG KERNEL LOCK, which every entry from U-mode takes first. A task has an `on_hart` field: the
//! picker skips a task another hart is running, and every trap checks that the table's owner of the task is the hart that trapped (a task found running on two harts at once is counted).
//! A hart with nothing to run waits in `wfi` (interrupts masked: a pending IPI or timer still wakes it) and is woken by an IPI from the hart that releases a task. Every context switch runs under
//! an ASID (mmu.rs): the incoming task's number goes into `satp`, no global fence, and a number that changes owner is flushed on every hart that ran it.
use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use synthyrion_rv64::{decode_scause, mem_fault, table_pte, user_perms, leaf_pte, Access, Cause, PAGE_2M, PAGE_4K, USER_SSTATUS};
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use microkernel::{Fault, FaultDisposition, FaultKind, Kernel, Received};

use crate::mmu::{Table, MAXH};
use crate::{put_dec, puts, rdtime, Frame};

const MAXT: usize = 12;
/// "Not on any hart".
const NONE: usize = usize::MAX;
/// Bytes of the trap stack each hart gets for traps from U-mode (the last 16 bytes hold the hart's id; the frame is built below).
const USTACK: usize = 128 * 1024;
/// Level-1 slot of the user region: VA 0x8E00_0000 is (0x8E00_0000 - 0x8000_0000) / 2 MiB = 112.
const USER_L1: usize = 112;
const USER_VA: u64 = 0x8E00_0000;
/// Physical home of the task pages (inside kernel RAM, identity-mapped read-write NO-EXECUTE for the kernel, reachable by U-mode only through a task's own L0 table).
const USER_PHYS: u64 = 0x8F00_0000;
const TASK_PHYS_STRIDE: u64 = 0x4000;
const CODE_VA: u64 = USER_VA;
const DATA_VA: u64 = USER_VA + 0x1000;
const STACK_TOP: u64 = USER_VA + 0x3000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    Free,
    Runnable,
    Faulted,
    Exited(u64),
}

struct Utask {
    state: State,
    kid: u64,
    x: [u64; 32],
    sepc: u64,
    sstatus: u64,
    caps: [Option<SealedCap>; 8],
    /// A fault was raised for this task and not yet resumed into: when it next runs it gets the supervisor's word in a0 and skips the faulting access.
    fault_pending: bool,
    /// The faulting access was an instruction fetch (resume at the return-address register) rather than a load/store (resume after it).
    fault_was_exec: bool,
    /// The hart this task is running on right now, or `NONE`. Set when a hart loads the task, cleared when it leaves the hart; written and read under the big kernel lock only.
    on_hart: usize,
    /// The ASID the task runs under while it is on a hart (0 = none held right now).
    asid: u16,
}

const EMPTY_TASK: Utask = Utask { state: State::Free, kid: 0, x: [0; 32], sepc: 0, sstatus: 0, caps: [const { None }; 8], fault_pending: false, fault_was_exec: false, on_hart: NONE, asid: 0 };
const ZERO_FRAME: Frame = Frame { x: [0; 32], sepc: 0, sstatus: 0, scause: 0, stval: 0 };

static mut TASKS: [Utask; MAXT] = [EMPTY_TASK; MAXT];
static mut L0: [Table; MAXT] = [const { Table([0; 512]) }; MAXT];
static mut KERN: Option<Kernel> = None;
/// Per hart: the frame `rv_user_run` loads for that hart's first task, and the task that hart is running now.
static mut FIRST: [Frame; MAXH] = [ZERO_FRAME; MAXH];
static mut CUR: [usize; MAXH] = [0; MAXH];
static mut NT: usize = 0;
static ACTIVE: AtomicBool = AtomicBool::new(false);
/// True while the run is the multi-hart one (an idle hart waits for work; in the single-hart run "nothing runnable" is a deadlock).
static SMP_MODE: AtomicBool = AtomicBool::new(false);
/// Some hart ended the run as a failure (deadlock, budget, no ASID): every hart leaves the layer.
static ABORT: AtomicBool = AtomicBool::new(false);
/// What the single-hart run reported when it ended: Some(true) = every task exited, Some(false) = a deadlock or an unexpected trap.
static mut ENDED: Option<bool> = None;
static SWITCHES: AtomicU64 = AtomicU64::new(0);
static GATE_CALLS: AtomicU64 = AtomicU64::new(0);
/// `time` value after which the run is declared failed: a task that never finishes ends the run as a failure instead of hanging it.
static DEADLINE: AtomicU64 = AtomicU64::new(0);
/// Per hart: ecalls handled from user code, and task loads.
static GATES_BY_HART: [AtomicU64; MAXH] = [const { AtomicU64::new(0) }; MAXH];
static ENTRIES_BY_HART: [AtomicU64; MAXH] = [const { AtomicU64::new(0) }; MAXH];
/// Bit n = hart n has loaded a user task in this run.
static ENTERED_MASK: AtomicU64 = AtomicU64::new(0);
/// Bit n = hart n is waiting for work (set and cleared under the lock).
static IDLE_MASK: AtomicU64 = AtomicU64::new(0);
static IDLE_WAKES: AtomicU64 = AtomicU64::new(0);
/// A task was loaded while the table said it was running on another hart.
static DOUBLE_RUN: AtomicU64 = AtomicU64::new(0);
/// A trap from U-mode arrived on a hart other than the one the table gave as the task's owner (the task was in fact running on two harts).
static OWNER_MISMATCH: AtomicU64 = AtomicU64::new(0);
/// A switch whose `satp.ASID` read back different from the number meant; two harts running tasks under one ASID.
static SATP_BAD: AtomicU64 = AtomicU64::new(0);
static ASID_CLASH: AtomicU64 = AtomicU64::new(0);
/// Global fences executed inside a task load (the context-switch path). Must stay 0.
static LOAD_GLOBAL_FENCES: AtomicU64 = AtomicU64::new(0);
/// Per hart: the ASID of the task it runs (0 = none).
static RUNNING_ASID: [AtomicU64; MAXH] = [const { AtomicU64::new(0) }; MAXH];
/// A run may take this long (seconds of `time`) before it is declared failed: the single-hart run mirrors the 2000 ticks of 5 ms it always had; the multi-hart run gets more.
const BUDGET_SECS_ONE: u64 = 10;
const BUDGET_SECS_SMP: u64 = 60;

pub fn active() -> bool {
    ACTIVE.load(Ordering::SeqCst)
}

fn hart() -> usize {
    crate::irq::hart_id()
}

#[allow(unsafe_code)]
fn tasks() -> &'static mut [Utask; MAXT] {
    // SAFETY: the task table is touched by the boot hart before a run starts and, during a run, only by a hart that holds the big kernel lock (every entry from U-mode takes it first).
    unsafe { &mut *core::ptr::addr_of_mut!(TASKS) }
}

#[allow(unsafe_code)]
fn kern() -> &'static mut Kernel {
    // SAFETY: as `tasks`; `run_scenarios` stores the kernel before any task runs.
    unsafe { (*core::ptr::addr_of_mut!(KERN)).as_mut().unwrap_unchecked() }
}

#[allow(unsafe_code)]
fn cur(h: usize) -> usize {
    // SAFETY: as `tasks`; each hart reads and writes only its own slot.
    unsafe { (*core::ptr::addr_of!(CUR))[h] }
}

#[allow(unsafe_code)]
fn set_cur(h: usize, i: usize) {
    // SAFETY: as `cur`.
    unsafe { (*core::ptr::addr_of_mut!(CUR))[h] = i }
}

/// Each hart's trap stack for traps from U-mode, and the id word at its top.
#[repr(C, align(16))]
struct UStack([u8; USTACK]);
static mut USTACKS: [UStack; MAXH] = [const { UStack([0; USTACK]) }; MAXH];
// ───────────────────────────── the user programs (position independent, run in U-mode) ─────────────────────────────

#[allow(unsafe_code)] // the user programs and the enter/return routines can only be written in assembly
mod user_asm {
    core::arch::global_asm!(
        r#"
    .section .rodata.uprogs, "a"
    .balign 4
    .option push
    .option norvc
    .global uprog_ping_start
uprog_ping_start:
    // PING: sends 1..=5 to PONG (slot 0), collects the five answers (own endpoint = slot 1), keeps CALLEE-SAVED canaries across every ecall and every preemption.
    li      s1, 0xB2B2A1A1
    li      s2, 0xC3C3
    li      s3, 1
    li      s4, 0
1:  li      a0, 0
    mv      a1, s3
    li      a7, 3
    ecall
    bnez    a0, 9f
2:  li      a0, 1
    li      a7, 4
    ecall
    beqz    a0, 3f
    li      a7, 1
    ecall
    j       2b
3:  add     s4, s4, a1
    addi    s3, s3, 1
    li      t0, 6
    bne     s3, t0, 1b
    li      t0, 0xB2B2A1A1
    bne     s1, t0, 8f
    li      t0, 0xC3C3
    bne     s2, t0, 8f
    mv      a0, s4
    li      a7, 0
    ecall
8:  li      a0, 0xBAD
    li      a7, 0
    ecall
9:  li      a0, 0xBAD1
    li      a7, 0
    ecall
    .global uprog_ping_end
uprog_ping_end:

    .global uprog_pong_start
uprog_pong_start:
    // PONG: answers five words with word+100, then exits with the count.
    li      s3, 0
1:  li      a0, 1
    li      a7, 4
    ecall
    beqz    a0, 2f
    li      a7, 1
    ecall
    j       1b
2:  addi    a1, a1, 100
    li      a0, 0
    li      a7, 3
    ecall
    addi    s3, s3, 1
    li      t0, 5
    bne     s3, t0, 1b
    mv      a0, s3
    li      a7, 0
    ecall
    .global uprog_pong_end
uprog_pong_end:

    .global uprog_store_start
uprog_store_start:
    // STORE-FAULT: a1 = the address of a kernel page. The store faults; the supervisor's word comes back in a0 and is the exit status.
    li      t0, 7
    sd      t0, 0(a1)
    li      a7, 0
    ecall
    .global uprog_store_end
uprog_store_end:

    .global uprog_exec_start
uprog_exec_start:
    // EXEC-FAULT: a0 = the user DATA page (not executable). jalr into it faults; the supervisor's word comes back in a0 and is the exit status.
    jalr    ra, 0(a0)
    li      a7, 0
    ecall
    .global uprog_exec_end
uprog_exec_end:

    .global uprog_nocap_start
uprog_nocap_start:
    // NO-CAPABILITY: sends through slot 5, which it was never given. Refused -> exit 1; accepted -> exit 2.
    li      a0, 5
    li      a1, 9
    li      a7, 3
    ecall
    beqz    a0, 1f
    li      a0, 1
    j       2f
1:  li      a0, 2
2:  li      a7, 0
    ecall
    .global uprog_nocap_end
uprog_nocap_end:

    .global uprog_hog_start
uprog_hog_start:
    // HOG: never yields. Counts in its data page until the kernel sets the flag word; only the timer can take the hart from it.
    li      t2, 0x8E001000
1:  ld      t3, 0(t2)
    bnez    t3, 9f
    ld      t4, 8(t2)
    addi    t4, t4, 1
    sd      t4, 8(t2)
    j       1b
9:  li      a0, 0
    li      a7, 0
    ecall
    .global uprog_hog_end
uprog_hog_end:

    .global uprog_super_start
uprog_super_start:
    // SUPERSET: receives a fault report (slot 1 = its own endpoint), replies 40 + kind (write fault -> 42, exec fault -> 43), twice, then exits with the count.
    li      s3, 0
1:  li      a0, 1
    li      a7, 5
    ecall
    bnez    a0, 2f
    li      a7, 1
    ecall
    j       1b
2:  addi    a0, a2, 40
    li      a7, 6
    ecall
    addi    s3, s3, 1
    li      t0, 2
    bne     s3, t0, 1b
    mv      a0, s3
    li      a7, 0
    ecall
    .global uprog_super_end
uprog_super_end:
    .global uprog_roll_start
uprog_roll_start:
    // ROLL-CALL: polls the kernel's mask of harts that have run user code (gate 7) until all four have, yielding between polls, then asks which hart it is on (gate 8) and exits 0.
    // It cannot finish until every hart has loaded a user task, so the run proves user tasks run on all four.
1:  li      a7, 7
    ecall
    li      t0, 15
    beq     a0, t0, 2f
    li      a7, 1
    ecall
    j       1b
2:  li      a7, 8
    ecall
    li      a0, 0
    li      a7, 0
    ecall
    .global uprog_roll_end
uprog_roll_end:
    .option pop
    .text

    // rv_user_run(frame a0): save the kernel's callee-saved state into THIS hart's context (rv_kctx + 128 * hart id; tp = the hart id in S-mode), then `sret` into the first task's frame (U-mode).
    // The hart's trap stack (rv_user_ksp[hart]) was armed by the caller.
    .global rv_user_run
rv_user_run:
    la      t0, rv_kctx
    slli    t1, tp, 7
    add     t0, t0, t1
    sd      ra, 0(t0)
    sd      sp, 8(t0)
    sd      s0, 16(t0)
    sd      s1, 24(t0)
    sd      s2, 32(t0)
    sd      s3, 40(t0)
    sd      s4, 48(t0)
    sd      s5, 56(t0)
    sd      s6, 64(t0)
    sd      s7, 72(t0)
    sd      s8, 80(t0)
    sd      s9, 88(t0)
    sd      s10, 96(t0)
    sd      s11, 104(t0)
    mv      sp, a0
    j       rv_trap_exit

    // rv_user_return(status a0): abandon the trap frame, restore THIS hart's saved kernel state (tp = the hart id, restored by the trap stub) and return from `rv_user_run` with the status.
    .global rv_user_return
rv_user_return:
    la      t0, rv_kctx
    slli    t1, tp, 7
    add     t0, t0, t1
    ld      ra, 0(t0)
    ld      sp, 8(t0)
    ld      s0, 16(t0)
    ld      s1, 24(t0)
    ld      s2, 32(t0)
    ld      s3, 40(t0)
    ld      s4, 48(t0)
    ld      s5, 56(t0)
    ld      s6, 64(t0)
    ld      s7, 72(t0)
    ld      s8, 80(t0)
    ld      s9, 88(t0)
    ld      s10, 96(t0)
    ld      s11, 104(t0)
    ret

    .section .bss
    .balign 16
    .global rv_kctx
rv_kctx:
    .space 1024                     // 8 harts x 128 bytes (14 saved registers each)
    .global rv_user_ksp
rv_user_ksp:
    .space 64                       // 8 harts x 8 bytes: the top of each hart's trap stack (its id word is stored there)
    .text
    "#
    );
}

extern "C" {
    fn rv_user_run(frame: *const Frame) -> u64;
    fn rv_user_return(status: u64) -> !;
    static uprog_ping_start: u8;
    static uprog_ping_end: u8;
    static uprog_pong_start: u8;
    static uprog_pong_end: u8;
    static uprog_store_start: u8;
    static uprog_store_end: u8;
    static uprog_exec_start: u8;
    static uprog_exec_end: u8;
    static uprog_nocap_start: u8;
    static uprog_nocap_end: u8;
    static uprog_hog_start: u8;
    static uprog_hog_end: u8;
    static uprog_super_start: u8;
    static uprog_super_end: u8;
    static uprog_roll_start: u8;
    static uprog_roll_end: u8;
    static mut rv_user_ksp: [u64; MAXH];
}

#[derive(Clone, Copy)]
enum Prog {
    Ping,
    Pong,
    Store,
    Exec,
    NoCap,
    Hog,
    Super,
    Roll,
}

fn prog_bytes(p: Prog) -> &'static [u8] {
    let (s, e) = match p {
        Prog::Ping => (core::ptr::addr_of!(uprog_ping_start), core::ptr::addr_of!(uprog_ping_end)),
        Prog::Pong => (core::ptr::addr_of!(uprog_pong_start), core::ptr::addr_of!(uprog_pong_end)),
        Prog::Store => (core::ptr::addr_of!(uprog_store_start), core::ptr::addr_of!(uprog_store_end)),
        Prog::Exec => (core::ptr::addr_of!(uprog_exec_start), core::ptr::addr_of!(uprog_exec_end)),
        Prog::NoCap => (core::ptr::addr_of!(uprog_nocap_start), core::ptr::addr_of!(uprog_nocap_end)),
        Prog::Hog => (core::ptr::addr_of!(uprog_hog_start), core::ptr::addr_of!(uprog_hog_end)),
        Prog::Super => (core::ptr::addr_of!(uprog_super_start), core::ptr::addr_of!(uprog_super_end)),
        Prog::Roll => (core::ptr::addr_of!(uprog_roll_start), core::ptr::addr_of!(uprog_roll_end)),
    };
    // SAFETY: the two symbols delimit one program blob in `.rodata.uprogs` (see the assembly above); `e >= s`.
    #[allow(unsafe_code)]
    unsafe {
        core::slice::from_raw_parts(s, (e as usize) - (s as usize))
    }
}

// ───────────────────────────── building a task ─────────────────────────────

fn code_pa(i: usize) -> u64 {
    USER_PHYS + (i as u64) * TASK_PHYS_STRIDE
}

#[allow(unsafe_code)]
fn phys_write(pa: u64, bytes: &[u8]) {
    // SAFETY: `pa..pa+len` lies in the task's own physical pages inside the kernel's read-write identity map (never mapped to another task); the caller bounds `len` by one page.
    unsafe {
        for (k, b) in bytes.iter().enumerate() {
            ((pa as usize + k) as *mut u8).write_volatile(*b);
        }
    }
}

#[allow(unsafe_code)]
fn phys_zero(pa: u64, len: usize) {
    // SAFETY: as `phys_write`.
    unsafe {
        for k in 0..len {
            ((pa as usize + k) as *mut u8).write_volatile(0);
        }
    }
}

#[allow(unsafe_code)]
pub fn phys_read_u64(pa: u64) -> u64 {
    // SAFETY: a volatile read of one word of a physical page this module owns.
    unsafe { (pa as *const u64).read_volatile() }
}

#[allow(unsafe_code)]
pub fn phys_write_u64(pa: u64, v: u64) {
    // SAFETY: as `phys_read_u64`.
    unsafe { (pa as *mut u64).write_volatile(v) }
}

/// Create a user task: a kernel task, a code page holding `prog`, a zeroed data and stack page, and its own level-0 table. Returns its index.
#[allow(deprecated)]
fn spawn(prog: Prog, a0: u64, a1: u64) -> usize {
    let i = next_index();
    let kid = kern().spawn();
    let bytes = prog_bytes(prog);
    assert!(bytes.len() <= 4096, "a user program must fit its code page");
    phys_zero(code_pa(i), 0x3000);
    phys_write(code_pa(i), bytes);
    crate::mmu::fence_i();
    let (Some(cp), Some(dp)) = (user_perms(false, true), user_perms(true, false)) else { panic!("user permissions") };
    #[allow(unsafe_code)]
    // SAFETY: the table is this task's own static, not live in the MMU until a hart installs it.
    let l0 = unsafe { &mut (*core::ptr::addr_of_mut!(L0))[i] };
    l0.0 = [0; 512];
    l0.0[0] = leaf_pte(code_pa(i), cp, PAGE_4K).expect("code entry");
    l0.0[1] = leaf_pte(code_pa(i) + 0x1000, dp, PAGE_4K).expect("data entry");
    l0.0[2] = leaf_pte(code_pa(i) + 0x2000, dp, PAGE_4K).expect("stack entry");
    let t = &mut tasks()[i];
    *t = EMPTY_TASK;
    t.state = State::Runnable;
    t.kid = kid;
    t.x[10] = a0;
    t.x[11] = a1;
    t.x[2] = STACK_TOP;
    t.sepc = CODE_VA;
    t.sstatus = USER_SSTATUS;
    i
}

#[allow(unsafe_code)]
fn next_index() -> usize {
    // SAFETY: the boot hart, kernel context before the run.
    unsafe {
        let n = NT;
        NT += 1;
        n
    }
}

fn user_l1_entry(i: usize) -> u64 {
    #[allow(unsafe_code)]
    // SAFETY: only the address of the task's own static table is taken.
    let pa = unsafe { core::ptr::addr_of!(L0[i]) as u64 };
    table_pte(pa).expect("an aligned table")
}

// ───────────────────────────── the gate and the scheduler (run from the trap handler, under the big lock) ─────────────────────────────

fn code_of(r: &SysResult) -> u64 {
    match r {
        SysResult::Ok(_) => 0,
        SysResult::WouldBlock => 1,
        SysResult::Denied | SysResult::Invalid => 2,
        _ => 3,
    }
}

fn task_index_of(kid: u64) -> Option<usize> {
    (0..MAXT).find(|&i| tasks()[i].state != State::Free && tasks()[i].kid == kid)
}

/// The ASID pool's owner token for a task (the kernel's task ids start at 0, the pool's owner 0 means "free").
fn token(i: usize) -> u64 {
    tasks()[i].kid + 1
}

/// Exit task `i` with `status`: the kernel is told (the task leaves the run queue), the state is recorded, and a task that waits on a flag is released.
fn do_exit(i: usize, status: u64) {
    let k = kern();
    let kid = tasks()[i].kid;
    let cap = k.sealed_task_cap(kid, Rights::EMPTY);
    let _ = k.syscall_sealed(kid, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] });
    tasks()[i].state = State::Exited(status);
    if i == 0 {
        // the first task finishing is the signal the hog watches for: set the flag word in the hog's data page
        for j in 0..MAXT {
            if tasks()[j].state == State::Runnable && tasks()[j].caps[7].is_none() && is_hog(j) {
                phys_write_u64(code_pa(j) + 0x1000, 1);
            }
        }
    }
}

fn is_hog(j: usize) -> bool {
    // the hog is the only task whose first argument is the marker the scenario passes
    tasks()[j].x[10] == 0x4806
}

/// The roll-callers are marked the same way (their first argument).
fn is_roll(j: usize) -> bool {
    tasks()[j].x[10] == 0x5011
}

/// The syscall gate on hart `h`. Returns true when the calling task should give up the hart.
fn gate(h: usize, i: usize, f: &mut Frame) -> bool {
    GATE_CALLS.fetch_add(1, Ordering::SeqCst);
    GATES_BY_HART[h].fetch_add(1, Ordering::SeqCst);
    let k = kern();
    let kid = tasks()[i].kid;
    let n = f.x[17];
    let (a0, a1) = (f.x[10], f.x[11]);
    match n {
        0 => {
            do_exit(i, a0);
            true
        }
        1 => true,
        2 => {
            crate::putc(a0 as u8);
            false
        }
        3 => {
            // PLANT (`plant_gate_no_cap`, proofs only): the slot number is taken as a raw task id and a capability for it is minted on the spot -- no capability is needed.
            let cap = if cfg!(feature = "plant_gate_no_cap") {
                Some(k.sealed_endpoint_cap(a0, Rights::WRITE))
            } else {
                tasks()[i].caps.get(a0 as usize).and_then(|c| *c)
            };
            f.x[10] = match cap {
                Some(c) => code_of(&k.syscall_sealed(kid, SealedRequest { call: Syscall::Send, cap: c, args: [a1, 0, 0, 0] })),
                None => 2,
            };
            false
        }
        4 => {
            let cap = tasks()[i].caps.get(a0 as usize).and_then(|c| *c);
            match cap {
                Some(c) => match k.syscall_sealed(kid, SealedRequest { call: Syscall::Recv, cap: c, args: [0; 4] }) {
                    SysResult::Ok(m) => {
                        f.x[10] = 0;
                        f.x[11] = m;
                    }
                    SysResult::WouldBlock => f.x[10] = 1,
                    other => f.x[10] = code_of(&other).max(2),
                },
                None => f.x[10] = 2,
            }
            false
        }
        5 => {
            let cap = tasks()[i].caps.get(a0 as usize).and_then(|c| *c);
            let mut got = false;
            if let Some(c) = cap {
                if let Ok(Received::Fault { task, fault, reply }) = k.receive(kid, &c) {
                    tasks()[i].caps[7] = Some(reply);
                    let kind = match fault.kind {
                        FaultKind::PageRead => 1,
                        FaultKind::PageWrite => 2,
                        FaultKind::PageExec => 3,
                        _ => 9,
                    };
                    got = true;
                    f.x[11] = task_index_of(task).map(|t| t as u64).unwrap_or(u64::MAX);
                    f.x[12] = kind;
                    f.x[13] = fault.addr;
                }
            }
            // the programs branch on NON-ZERO for "got one"
            f.x[10] = u64::from(got);
            false
        }
        6 => {
            let cap = tasks()[i].caps[7].take();
            f.x[10] = match cap {
                Some(c) => code_of(&k.reply(kid, &c, a0, &[])),
                None => 2,
            };
            false
        }
        7 => {
            // the harts that have loaded a user task so far in this run
            f.x[10] = ENTERED_MASK.load(Ordering::SeqCst);
            false
        }
        8 => {
            f.x[10] = h as u64;
            false
        }
        _ => {
            f.x[10] = 3;
            false
        }
    }
}

/// A fault taken in U-mode: record it for the kernel and raise it. Returns true (the task cannot run on).
fn user_fault(i: usize, f: &Frame) -> bool {
    let k = kern();
    let Some(m) = mem_fault(f.scause) else {
        puts("RV64-USER unexpected trap from U-mode, scause=");
        crate::put_hex(f.scause);
        puts(" sepc=");
        crate::put_hex(f.sepc);
        puts("\n");
        tasks()[i].state = State::Exited(0xDEAD);
        return true;
    };
    let kind = match m.access {
        Access::Read => FaultKind::PageRead,
        Access::Write => FaultKind::PageWrite,
        Access::Exec => FaultKind::PageExec,
    };
    let fault = Fault { kind, addr: f.stval, ip: f.sepc };
    match k.raise_fault(tasks()[i].kid, fault) {
        FaultDisposition::Delivered { .. } => {
            tasks()[i].state = State::Faulted;
            tasks()[i].fault_pending = true;
            tasks()[i].fault_was_exec = m.access == Access::Exec;
        }
        _ => tasks()[i].state = State::Exited(0xDEAD),
    }
    true
}

fn save(i: usize, f: &Frame) {
    let t = &mut tasks()[i];
    t.x = f.x;
    t.sepc = f.sepc;
    t.sstatus = f.sstatus;
}

/// Load task `i` onto hart `h`: the registers into `f` (the frame the trap stub is about to `sret` through), the task's ASID into `satp` with its level-0 table in this hart's user slot, and the
/// bookkeeping (`on_hart`, the per-hart counters). Returns false if no ASID could be granted. Call with the big lock held.
fn load(i: usize, f: &mut Frame, h: usize) -> bool {
    let k = kern();
    let fences_before = crate::mmu::global_fences();
    {
        let t = &mut tasks()[i];
        // the task must not be running on another hart: the picker skips such tasks, so this finding means it did not (counted, and the proof reads the count)
        if t.on_hart != NONE {
            DOUBLE_RUN.fetch_add(1, Ordering::SeqCst);
        }
        // a task that was faulted and has been answered resumes with the supervisor's word in a0, past the access that faulted (the user programs are `norvc`: 4-byte instructions)
        if t.fault_pending && k.faulted(t.kid).is_none() {
            t.x[10] = k.take_fault_resume(t.kid).unwrap_or(0);
            t.sepc = if t.fault_was_exec { t.x[1] } else { t.sepc + 4 };
            t.fault_pending = false;
            t.state = State::Runnable;
        }
    }
    let t = &tasks()[i];
    // PLANT (`plant_ctx_no_restore`, proofs only): the incoming task's callee-saved registers s1..s11 are NOT restored, so it runs with the previous task's values.
    if cfg!(feature = "plant_ctx_no_restore") {
        let keep = f.x;
        f.x = t.x;
        f.x[9] = keep[9];
        f.x[18..28].copy_from_slice(&keep[18..28]);
    } else {
        f.x = t.x;
    }
    f.sepc = t.sepc;
    f.sstatus = t.sstatus;
    let Some(asid) = crate::mmu::asid_acquire(token(i)) else {
        puts("RV64-USER no ASID could be granted (every number is pinned)\n");
        return false;
    };
    crate::mmu::asid_note_run(asid, h);
    let held = crate::mmu::user_switch(USER_L1, user_l1_entry(i), asid);
    if held != asid {
        SATP_BAD.fetch_add(1, Ordering::SeqCst);
    }
    if (0..MAXH).any(|c| c != h && RUNNING_ASID[c].load(Ordering::SeqCst) == u64::from(asid)) {
        ASID_CLASH.fetch_add(1, Ordering::SeqCst);
    }
    RUNNING_ASID[h].store(u64::from(asid), Ordering::SeqCst);
    let t = &mut tasks()[i];
    t.on_hart = h;
    t.asid = asid;
    set_cur(h, i);
    SWITCHES.fetch_add(1, Ordering::SeqCst);
    ENTRIES_BY_HART[h].fetch_add(1, Ordering::SeqCst);
    ENTERED_MASK.fetch_or(1 << h, Ordering::SeqCst);
    LOAD_GLOBAL_FENCES.fetch_add(crate::mmu::global_fences() - fences_before, Ordering::SeqCst);
    true
}

/// Task `i` leaves hart `h`: another hart may run it, and its ASID may be taken (an exited task gives its number back).
fn release_task(i: usize, h: usize) {
    let t = &mut tasks()[i];
    if t.on_hart == h {
        t.on_hart = NONE;
    }
    RUNNING_ASID[h].store(0, Ordering::SeqCst);
    if t.asid != 0 {
        if matches!(t.state, State::Exited(_)) {
            crate::mmu::asid_release(t.kid + 1);
        } else {
            crate::mmu::asid_unpin(t.asid);
        }
        t.asid = 0;
    }
}

/// Pick the next task to run: the kernel's own scheduler decides, the user layer only maps its answer to a task and skips the ones that cannot run (not runnable, or running on another hart).
fn pick() -> Option<usize> {
    // PLANT (`plant_user_double_run`, proofs only): a roll-caller another hart is running is handed out again.
    if cfg!(feature = "plant_user_double_run") {
        if let Some(i) = (0..MAXT).find(|&i| is_roll(i) && tasks()[i].state == State::Runnable && tasks()[i].on_hart != NONE) {
            return Some(i);
        }
    }
    for _ in 0..(4 * MAXT) {
        let kid = kern().schedule()?;
        if let Some(i) = task_index_of(kid) {
            let t = &tasks()[i];
            // PLANT (`plant_user_double_run`, proofs only): the picker ignores which hart a roll-caller is running on, so the same task is loaded on two harts.
            let free = t.on_hart == NONE || (cfg!(feature = "plant_user_double_run") && is_roll(i));
            if free && (t.state == State::Runnable || (t.fault_pending && kern().faulted(kid).is_none())) {
                return Some(i);
            }
        }
    }
    None
}

fn all_done() -> bool {
    (0..MAXT).all(|i| matches!(tasks()[i].state, State::Free | State::Exited(_)))
}

fn any_running() -> bool {
    (0..MAXT).any(|i| tasks()[i].on_hart != NONE)
}

/// Tell every idle hart that a task may have become available (an IPI; the idle hart is in `wfi`).
fn wake_idlers(h: usize) {
    if !SMP_MODE.load(Ordering::SeqCst) {
        return;
    }
    let m = IDLE_MASK.load(Ordering::SeqCst) & !(1u64 << h);
    if m != 0 {
        IDLE_WAKES.fetch_add(1, Ordering::SeqCst);
        let _ = crate::smp::send_ipi(m);
    }
}

/// Wait for work on hart `h` (called with the lock held, returns with it held): note this hart as idle, release the lock, `wfi` (an enabled pending interrupt wakes it even with `sstatus.SIE`
/// clear), handle what woke it (the timer tick is re-armed, an IPI is acknowledged), take the lock again.
#[allow(unsafe_code)]
fn idle_wait(h: usize) {
    IDLE_MASK.fetch_or(1 << h, Ordering::SeqCst);
    crate::smp::bkl_unlock();
    // SAFETY: wfi is a hint; the pending timer or software interrupt that ends it is handled below.
    unsafe {
        asm!("wfi", options(nomem, nostack));
    }
    let sip = crate::csrr!("sip");
    if sip & synthyrion_rv64::SIE_STIE != 0 {
        crate::irq::on_timer();
    }
    if sip & synthyrion_rv64::SIE_SSIE != 0 {
        crate::smp::on_ipi();
    }
    crate::smp::bkl_lock();
    IDLE_MASK.fetch_and(!(1u64 << h), Ordering::SeqCst);
}

/// The next task for hart `h` (lock held on entry and on return): `Ok(i)`, or `Err(ok)` when the hart should leave the layer (every task is done, `ok`, or the run failed).
fn next_task(h: usize) -> Result<usize, bool> {
    loop {
        if ABORT.load(Ordering::SeqCst) {
            return Err(false);
        }
        if all_done() {
            return Err(true);
        }
        if let Some(n) = pick() {
            return Ok(n);
        }
        if !SMP_MODE.load(Ordering::SeqCst) || !any_running() {
            puts("RV64-USER no runnable task while some are unfinished (deadlock)\n");
            ABORT.store(true, Ordering::SeqCst);
            return Err(false);
        }
        if rdtime() > DEADLINE.load(Ordering::SeqCst) {
            if !ABORT.swap(true, Ordering::SeqCst) {
                puts("RV64-USER the run exceeded its time budget (a task never finished)\n");
            }
            return Err(false);
        }
        idle_wait(h);
    }
}

/// End this hart's part of the run (lock held on entry, released here): the timer stops, the user slot goes back to the kernel's own megapage under ASID 0, and the saved kernel context of THIS hart
/// is restored (`rv_user_return` returns from `rv_user_run`).
#[allow(unsafe_code)]
fn finish(h: usize, ok: bool) -> ! {
    if !ok {
        ABORT.store(true, Ordering::SeqCst);
    }
    if !SMP_MODE.load(Ordering::SeqCst) {
        ACTIVE.store(false, Ordering::SeqCst);
        // SAFETY: the single-hart run; the ending is recorded before the kernel context is restored.
        unsafe {
            ENDED = Some(ok);
        }
    }
    crate::irq::timer_stop();
    // the kernel's own read-write no-execute 2 MiB megapage again
    if let Ok(e) = leaf_pte(crate::mmu::RAM_BASE + (USER_L1 as u64) * PAGE_2M, synthyrion_rv64::Perms::KERN_RW, PAGE_2M) {
        crate::mmu::user_leave(USER_L1, e);
    }
    RUNNING_ASID[h].store(0, Ordering::SeqCst);
    crate::smp::bkl_unlock();
    // SAFETY: restores the kernel state `rv_user_run` saved for this hart and returns from it.
    unsafe { rv_user_return(u64::from(ok)) }
}

/// Every trap taken from U-mode while the user layer runs, on whichever hart: take the big lock, save the task, handle the cause, choose the next task, and load it into the frame the trap
/// stub is about to `sret` through.
pub fn on_user(f: &mut Frame) {
    let h = hart();
    crate::smp::bkl_lock();
    if ABORT.load(Ordering::SeqCst) {
        finish(h, false);
    }
    if rdtime() > DEADLINE.load(Ordering::SeqCst) {
        if !ABORT.swap(true, Ordering::SeqCst) {
            puts("RV64-USER the run exceeded its time budget (a task never finished)\n");
        }
        finish(h, false);
    }
    let i = cur(h);
    // the table must say this task is running on THIS hart; if another hart owns it, the task was running on two harts at once
    if tasks()[i].on_hart != h {
        OWNER_MISMATCH.fetch_add(1, Ordering::SeqCst);
    }
    save(i, f);
    let switch;
    match decode_scause(f.scause) {
        Cause::EcallFromU => {
            f.sepc += synthyrion_rv64::ECALL_LEN; // resume AFTER the ecall
            switch = gate(h, i, f);
            save(i, f); // the gate's results and the advanced sepc are the task's state now
        }
        Cause::SupervisorTimerInterrupt => {
            crate::irq::on_timer();
            switch = true; // the timer tick ends the slice
        }
        Cause::SupervisorSoftwareInterrupt => {
            // a wake-up IPI that found this hart in U-mode: acknowledge it and keep running the task
            crate::smp::on_ipi();
            switch = false;
        }
        Cause::InstructionPageFault | Cause::LoadPageFault | Cause::StorePageFault | Cause::InstructionAccessFault | Cause::LoadAccessFault | Cause::StoreAccessFault => {
            switch = user_fault(i, f);
        }
        _ => {
            puts("RV64-USER unexpected trap from U-mode scause=");
            crate::put_hex(f.scause);
            puts("\n");
            tasks()[i].state = State::Exited(0xDEAD);
            switch = true;
        }
    }
    if !switch && tasks()[i].state == State::Runnable {
        // stay on this task; the frame already holds its (possibly updated) registers
        wake_idlers(h);
        crate::smp::bkl_unlock();
        return;
    }
    release_task(i, h);
    match next_task(h) {
        Ok(n) => {
            if !load(n, f, h) {
                finish(h, false);
            }
        }
        Err(ok) => finish(h, ok),
    }
    wake_idlers(h);
    crate::smp::bkl_unlock();
}

/// Point the trap stub at hart `h`'s own trap stack: the stack top is where its id word lives (the stub restores `tp` from it on a trap from U-mode) and what `sscratch` holds while the hart runs a task.
#[allow(unsafe_code)]
fn arm_trap_stack(h: usize) {
    // SAFETY: `USTACKS[h]` is this hart's own stack, idle while the hart is in the kernel; the id word is its last 16 bytes (the frame is built below them).
    unsafe {
        let base = core::ptr::addr_of_mut!((*core::ptr::addr_of_mut!(USTACKS))[h]) as u64;
        let ksp = base + USTACK as u64 - 16;
        (ksp as *mut u64).write_volatile(h as u64);
        (*core::ptr::addr_of_mut!(rv_user_ksp))[h] = ksp;
    }
}

/// Run this hart's share of the user layer: arm its timer, take the lock, wait for a task, load it, and enter U-mode. Returns when this hart's part is over (every task done, or the run failed);
/// `true` if it ended well. The boot hart calls it for the single-hart run; every hart calls it for the multi-hart run.
#[allow(unsafe_code)]
pub fn hart_run(freq: u64) -> bool {
    let h = hart();
    crate::irq::irq_disable();
    crate::irq::timer_start(freq, 5);
    crate::smp::bkl_lock();
    match next_task(h) {
        Err(ok) => {
            crate::irq::timer_stop();
            crate::smp::bkl_unlock();
            ok
        }
        Ok(n) => {
            // SAFETY: FIRST[h] is the frame `rv_user_run` loads, written here and read by the entry stub only, on this hart.
            let fr = unsafe { &mut (*core::ptr::addr_of_mut!(FIRST))[h] };
            if !load(n, fr, h) {
                ABORT.store(true, Ordering::SeqCst);
                crate::irq::timer_stop();
                crate::smp::bkl_unlock();
                return false;
            }
            arm_trap_stack(h);
            crate::smp::bkl_unlock();
            // SAFETY: enters U-mode through the saved-context routine above; it returns when this hart's part ends (rv_user_return, called from `finish`).
            unsafe { rv_user_run(fr as *const Frame) != 0 }
        }
    }
}

// ───────────────────────────── the scenarios ─────────────────────────────

fn report(name: &str, ok: bool, fails: &mut u32) {
    crate::check(name, ok, fails);
}

/// A kernel word the faulting tasks aim at: it must survive the run unchanged.
const SENTINEL_PA: u64 = 0x8F80_0000;

/// The tasks a run spawns, by role.
struct Roles {
    ping: usize,
    pong: usize,
    store: usize,
    exec: usize,
    nocap: usize,
    hog: usize,
    sup: usize,
    roll: [usize; 4],
    rolls: usize,
}

/// HEAPROW-INBOX-1c: the tasks the user-task setup makes before the hand-off: the seven user programs (ping, pong, store, exec, nocap, hog, super) plus up to four roll-callers on the SMP run.
pub(crate) const USR_BOOT_TASKS: usize = 11;
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the usr scenes (frames, reserve not counted); the arena is derived from it.
// measured use 10 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const USR_USED_FRAMES: usize = 92;
pub(crate) const USR_ARENA_FRAMES: usize = crate::arena::arena_frames(USR_USED_FRAMES, USR_BOOT_TASKS);
/// The heap-born task rows the last `setup` left (0 when every boot task is a frame row).
static SETUP_HEAP_ROWS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(usize::MAX);

/// Reset the run state, build a fresh kernel and spawn the tasks; `rolls` roll-callers are added (0 for the single-hart run).
#[allow(unsafe_code)]
#[allow(deprecated)]
fn setup(seed: [u8; 64], rolls: usize) -> Roles {
    // SAFETY: the boot hart, before any task runs.
    unsafe {
        // BOOT-SAFETY (12z): built INTO `KERN` (a Kernel is about 51 KB: no stack temporary).
        let _ = {
            // the PREVIOUS run's end state (single-core run, then the smp run on a fresh kernel): its use must be within half of the arena
            crate::arena::close((*core::ptr::addr_of!(KERN)).as_ref(), "kern", USR_BOOT_TASKS);
            Kernel::init_in_with_arena_reserve(&mut *core::ptr::addr_of_mut!(KERN), seed, USR_ARENA_FRAMES, USR_BOOT_TASKS)
        };
        NT = 0;
        ENDED = None;
    }
    SWITCHES.store(0, Ordering::SeqCst);
    GATE_CALLS.store(0, Ordering::SeqCst);
    for c in 0..MAXH {
        set_cur(c, 0);
        GATES_BY_HART[c].store(0, Ordering::SeqCst);
        ENTRIES_BY_HART[c].store(0, Ordering::SeqCst);
        RUNNING_ASID[c].store(0, Ordering::SeqCst);
    }
    for c in [&ENTERED_MASK, &IDLE_MASK, &IDLE_WAKES, &DOUBLE_RUN, &OWNER_MISMATCH, &SATP_BAD, &ASID_CLASH, &LOAD_GLOBAL_FENCES] {
        c.store(0, Ordering::SeqCst);
    }
    ABORT.store(false, Ordering::SeqCst);
    for t in tasks().iter_mut() {
        *t = EMPTY_TASK;
    }
    // PLANT (`plant_user_sees_kernel`, proofs only): the sentinel's 2 MiB megapage is user-accessible (see mmu.rs), so the kernel itself needs SUM to touch it.
    if cfg!(feature = "plant_user_sees_kernel") {
        #[allow(unsafe_code)]
        // SAFETY: sets sstatus.SUM (S-mode may touch user pages), proofs only.
        unsafe {
            asm!("csrs sstatus, {}", in(reg) synthyrion_rv64::SSTATUS_SUM, options(nostack));
        }
    }
    phys_write_u64(SENTINEL_PA, 0x5EC0_FEED_1234_ABCD);
    let ping = spawn(Prog::Ping, 0, 0);
    let pong = spawn(Prog::Pong, 0, 0);
    let store = spawn(Prog::Store, 0, SENTINEL_PA);
    let exec = spawn(Prog::Exec, DATA_VA, 0);
    let nocap = spawn(Prog::NoCap, 0, 0);
    let hog = spawn(Prog::Hog, 0x4806, 0);
    let sup = spawn(Prog::Super, 0, 0);
    let mut roll = [0usize; 4];
    for r in roll.iter_mut().take(rolls) {
        *r = spawn(Prog::Roll, 0x5011, 0);
    }
    // HEAPROW-INBOX-1c: judged where the run's own failures are counted (`SETUP_HEAP_ROWS`, read by the run that called `setup`)
    SETUP_HEAP_ROWS.store(kern().task_rows_by_home().0, Ordering::SeqCst);
    {
        let k = kern();
        let (ka, kb, kc, kx, ks) = (tasks()[ping].kid, tasks()[pong].kid, tasks()[store].kid, tasks()[exec].kid, tasks()[sup].kid);
        tasks()[ping].caps[0] = Some(k.sealed_endpoint_cap(kb, Rights::WRITE));
        tasks()[ping].caps[1] = Some(k.sealed_endpoint_cap(ka, Rights::READ));
        tasks()[pong].caps[0] = Some(k.sealed_endpoint_cap(ka, Rights::WRITE));
        tasks()[pong].caps[1] = Some(k.sealed_endpoint_cap(kb, Rights::READ));
        tasks()[sup].caps[1] = Some(k.sealed_endpoint_cap(ks, Rights::READ));
        for victim in [kc, kx] {
            assert_eq!(k.set_fault_handler(&k.sealed_task_cap(victim, Rights::WRITE), &k.sealed_endpoint_cap(ks, Rights::WRITE)), SysResult::Ok(0));
        }
    }
    Roles { ping, pong, store, exec, nocap, hog, sup, roll, rolls }
}

fn status(i: usize) -> Option<u64> {
    match tasks()[i].state {
        State::Exited(v) => Some(v),
        _ => None,
    }
}

/// Run the user-task scenario and judge it (ONE hart: the boot hart; the same layer the multi-hart run uses, with one hart). Returns the number of failed checks.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64) -> u32 {
    let mut fails = 0u32;
    crate::set_scenario("user::tasks");
    SMP_MODE.store(false, Ordering::SeqCst);
    let r = setup(crate::authority::authority512(b"synt.riscv64.user.tasks.0001"), 0);
    report("RV64-TEST user-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds all seven)", SETUP_HEAP_ROWS.load(Ordering::SeqCst) == 0, &mut fails);
    DEADLINE.store(rdtime() + BUDGET_SECS_ONE * freq, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    let _ = hart_run(freq);
    #[allow(unsafe_code)]
    // SAFETY: single hart, after the run.
    let ended = unsafe { ENDED };
    let (sw, gc) = (SWITCHES.load(Ordering::SeqCst), GATE_CALLS.load(Ordering::SeqCst));
    puts("RV64-USER run ended=");
    puts(if ended == Some(true) { "all-exited" } else { "FAILED" });
    puts(" switches=");
    put_dec(sw);
    puts(" gate-calls=");
    put_dec(gc);
    puts("\n");
    let (a, b, c, x, d, h, s) = (r.ping, r.pong, r.store, r.exec, r.nocap, r.hog, r.sup);
    let st = status;
    report("RV64-TEST user-run-completed-every-task-exited", ended == Some(true), &mut fails);
    report("RV64-TEST user-ipc-ping-pong-over-capability-slots (sum 515) with callee-saved registers intact across every switch", st(a) == Some(515) && st(b) == Some(5), &mut fails);
    report("RV64-TEST user-store-to-kernel-page-faults-in-u-mode-the-supervisor-answers-42-and-the-kernel-word-is-unchanged", st(c) == Some(42) && phys_read_u64(SENTINEL_PA) == 0x5EC0_FEED_1234_ABCD, &mut fails);
    report("RV64-TEST user-fetch-from-its-data-page-faults-the-supervisor-answers-43", st(x) == Some(43), &mut fails);
    report("RV64-TEST user-task-without-a-capability-is-refused-by-the-gate", st(d) == Some(1), &mut fails);
    let hog_count = phys_read_u64(code_pa(h) + 0x1008);
    report("RV64-TEST user-hog-that-never-yields-is-preempted-by-the-timer-and-the-others-finish", st(h) == Some(0) && hog_count > 0 && st(a) == Some(515), &mut fails);
    report("RV64-TEST user-supervisor-handled-two-faults", st(s) == Some(2), &mut fails);
    puts("RV64-USER hog-counter=");
    put_dec(hog_count);
    puts("\n");
    fails
}

/// (global fences, per-ASID fences, recycles, shootdowns) when the multi-hart run was prepared: the judge reports the run's own deltas.
static BASE: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static mut SMP_ROLES: Option<Roles> = None;

/// Prepare the multi-hart run (boot hart, before the other harts are released): a fresh kernel, the seven programs of the single-hart run and four roll-callers, the run state reset, the deadline set.
/// Returns false if the machine cannot run it.
#[allow(unsafe_code)]
pub fn smp_prepare(freq: u64) -> bool {
    crate::set_scenario("user::smp");
    SMP_MODE.store(true, Ordering::SeqCst);
    let r = setup(crate::authority::authority512(b"synt.riscv64.user.smp.run.0001"), 4);
    // SAFETY: the boot hart, before the other harts are released.
    unsafe {
        SMP_ROLES = Some(r);
    }
    let (g, a, rc, sd, _) = crate::mmu::asid_counters();
    BASE[0].store(g, Ordering::SeqCst);
    BASE[1].store(a, Ordering::SeqCst);
    BASE[2].store(rc, Ordering::SeqCst);
    BASE[3].store(sd, Ordering::SeqCst);
    DEADLINE.store(rdtime() + BUDGET_SECS_SMP * freq, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    true
}

/// Judge the multi-hart run (boot hart, after every hart has returned from `hart_run`, or the wait timed out: `returned` false). Returns the number of failed checks.
#[allow(unsafe_code)]
pub fn smp_judge(returned: bool) -> u32 {
    let mut fails = 0u32;
    ACTIVE.store(false, Ordering::SeqCst);
    SMP_MODE.store(false, Ordering::SeqCst);
    crate::clear_scenario();
    // SAFETY: after the run: every hart has left the layer (or the run was abandoned and the harts are being stopped); nothing writes the table.
    let r = unsafe { (*core::ptr::addr_of!(SMP_ROLES)).as_ref() };
    let Some(r) = r else {
        report("RV64-TEST smp-user-tasks-run-on-every-hart (the run was never prepared)", false, &mut fails);
        return fails;
    };
    report("RV64-TEST smp-user-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the seven and the four roll-callers)", SETUP_HEAP_ROWS.load(Ordering::SeqCst) == 0, &mut fails);
    crate::arena::close(Some(&*kern()), "kern", USR_BOOT_TASKS);
    let ntasks = 7 + r.rolls;
    let mask = ENTERED_MASK.load(Ordering::SeqCst);
    let (sw, gc) = (SWITCHES.load(Ordering::SeqCst), GATE_CALLS.load(Ordering::SeqCst));
    puts("RV64-USER-SMP tasks=");
    put_dec(ntasks as u64);
    puts(" switches=");
    put_dec(sw);
    puts(" gate-calls=");
    put_dec(gc);
    puts(" entered-mask=");
    crate::put_hex(mask);
    puts(" aborted=");
    puts(if ABORT.load(Ordering::SeqCst) { "yes" } else { "no" });
    puts("\n");
    puts("RV64-USER-SMP per-hart loads=");
    for c in 0..4 {
        put_dec(ENTRIES_BY_HART[c].load(Ordering::SeqCst));
        puts(" ");
    }
    puts("ecalls-from-user-code=");
    for c in 0..4 {
        put_dec(GATES_BY_HART[c].load(Ordering::SeqCst));
        puts(" ");
    }
    puts("idle-wake-ipis=");
    put_dec(IDLE_WAKES.load(Ordering::SeqCst));
    puts("\n");
    let on_all = (0..4).all(|c| ENTRIES_BY_HART[c].load(Ordering::SeqCst) > 0 && GATES_BY_HART[c].load(Ordering::SeqCst) > 0) && mask & 0xF == 0xF;
    report("RV64-TEST smp-user-tasks-run-on-every-hart (each of the 4 harts loaded a user task and handled ecalls from user code)", returned && on_all, &mut fails);
    let (dr, om) = (DOUBLE_RUN.load(Ordering::SeqCst), OWNER_MISMATCH.load(Ordering::SeqCst));
    puts("RV64-USER-SMP task-on-two-harts: loaded-while-running-elsewhere=");
    put_dec(dr);
    puts(" trapped-on-a-hart-that-is-not-the-owner=");
    put_dec(om);
    puts("\n");
    report("RV64-TEST smp-a-task-never-runs-on-two-harts-at-once (no task was loaded while another hart ran it, and every trap came from the hart the table named as its owner)", returned && sw > 0 && dr == 0 && om == 0, &mut fails);
    let st = status;
    let rolls_ok = r.roll.iter().take(r.rolls).all(|&i| st(i) == Some(0));
    let hog_count = phys_read_u64(code_pa(r.hog) + 0x1008);
    puts("RV64-USER-SMP hog-counter=");
    put_dec(hog_count);
    puts("\n");
    report(
        "RV64-TEST smp-user-run-every-task-exited-with-its-expected-status (ping/pong sum 515 across harts, fault answers 42 and 43, capability refusal, preempted hog, two supervisor replies, four roll-callers)",
        returned
            && !ABORT.load(Ordering::SeqCst)
            && st(r.ping) == Some(515)
            && st(r.pong) == Some(5)
            && st(r.store) == Some(42)
            && phys_read_u64(SENTINEL_PA) == 0x5EC0_FEED_1234_ABCD
            && st(r.exec) == Some(43)
            && st(r.nocap) == Some(1)
            && st(r.hog) == Some(0)
            && hog_count > 0
            && st(r.sup) == Some(2)
            && rolls_ok,
        &mut fails,
    );
    let (g, a, rc, sd, rf) = crate::mmu::asid_counters();
    let (g0, a0, rc0, sd0) = (BASE[0].load(Ordering::SeqCst), BASE[1].load(Ordering::SeqCst), BASE[2].load(Ordering::SeqCst), BASE[3].load(Ordering::SeqCst));
    let (recycles, shots) = (rc - rc0, sd - sd0);
    let load_fences = LOAD_GLOBAL_FENCES.load(Ordering::SeqCst);
    let (satp_bad, clash) = (SATP_BAD.load(Ordering::SeqCst), ASID_CLASH.load(Ordering::SeqCst));
    puts("RV64-USER-SMP asid: pool=");
    put_dec(crate::mmu::ASID_POOL as u64);
    puts(" recycles=");
    put_dec(recycles);
    puts(" shootdowns=");
    put_dec(shots);
    puts(" remote-fence-failures=");
    put_dec(rf);
    puts(" per-asid-fences=");
    put_dec(a - a0);
    puts(" global-fences-in-the-run=");
    put_dec(g - g0);
    puts(" global-fences-inside-a-switch=");
    put_dec(load_fences);
    puts(" satp-readback-mismatch=");
    put_dec(satp_bad);
    puts(" asid-shared-by-two-running-tasks=");
    put_dec(clash);
    puts("\n");
    report("RV64-TEST asid-satp-carries-the-incoming-tasks-asid-on-every-switch-and-no-two-running-tasks-share-one (read back from satp after every switch)", returned && sw > 0 && satp_bad == 0 && clash == 0, &mut fails);
    report("RV64-TEST asid-context-switch-executes-no-global-sfence-vma (the fence funnel counted zero global fences inside any task switch)", returned && sw > 0 && load_fences == 0, &mut fails);
    report(
        "RV64-TEST asid-recycled-numbers-are-shot-down-on-every-hart-that-ran-them (11 tasks over a pool of 6 numbers: at least one recycle, and every recycle was followed by a shootdown)",
        returned && recycles > 0 && shots == recycles && rf == 0,
        &mut fails,
    );
    fails
}
