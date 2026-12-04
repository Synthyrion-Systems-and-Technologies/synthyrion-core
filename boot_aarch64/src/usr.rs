// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! EL0 TASKS (B17): the microkernel's tasks run as scheduled USER tasks on AArch64 -- own page tables, a real context switch, an SVC syscall gate, timer preemption, and a
//! user-level supervisor that answers hardware faults.
//!
//! WHAT RUNS. Each task is a small AArch64 program (assembly blobs below) copied into its own physical code page and mapped, with its data and stack page, at the same user
//! addresses in ITS OWN level-3 table: the user region is one 2 MiB slot of the RAM map whose level-2 entry the scheduler swaps at every context switch, so a task can touch only
//! the three pages it was given and everything else (the kernel, the other tasks) is a permission or translation fault at EL0. The kernel is the `Kernel` of the `microkernel` crate: every task
//! is a kernel task, the scheduler is `Kernel::schedule`, IPC is `syscall_sealed` over capabilities the kernel put in the task's capability table (a task names a SLOT, never an
//! object), and a hardware fault becomes `raise_fault`, a message a supervisor TASK receives and answers.
//!
//! THE GATE (`svc #0`, number in x8, arguments x0..x3, results x0..x3): 0 EXIT(status), 1 YIELD, 2 PUTC, 3 SEND(slot, word), 4 RECV(slot) -> (code, word), 5 FAULT_RECV(slot) ->
//! (got, task, kind, addr), 6 REPLY(word). Codes: 0 ok, 1 empty/none, 2 refused, 3 anything else.
//!
//! EL1 only: at EL2 an EL0 task needs the VHE/TGE configuration, which this image does not build; the self-test says so instead of pretending.
use synthyrion_a64::abort::{decode_abort, Access};
use synthyrion_a64::user::{user_attrs, SPSR_EL0T};
use synthyrion_a64::{page_desc_l3, table_desc};
use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use core::arch::asm;
use core::sync::atomic::{AtomicBool, Ordering};
use microkernel::{Fault, FaultDisposition, FaultKind, Kernel, Received};

use crate::mmu::Table;
use crate::{put_dec, puts, Frame};

const MAXT: usize = 8;
/// HEAPROW-INBOX-1c: the tasks the user-task scenario makes before the hand-off: one per user program it spawns (ping, pong, store, exec, nocap, hog, super).
pub(crate) const USR_BOOT_TASKS: usize = 7;
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the usr scenes (frames, reserve not counted); the arena is derived from it.
// measured use 10 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const USR_USED_FRAMES: usize = 92;
pub(crate) const USR_ARENA_FRAMES: usize = crate::arena::arena_frames(USR_USED_FRAMES, USR_BOOT_TASKS);
/// Level-2 slot of the user region: VA 0x4E00_0000 is (0x4E00_0000 - 0x4000_0000) / 2 MiB = 112.
const USER_L2: usize = 112;
const USER_VA: u64 = 0x4E00_0000;
/// Physical home of the task pages (inside kernel RAM, identity-mapped read-write NO-EXECUTE for the kernel, reachable by EL0 only through a task's own L3 table).
const USER_PHYS: u64 = 0x4F00_0000;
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
    x: [u64; 31],
    elr: u64,
    spsr: u64,
    sp_el0: u64,
    caps: [Option<SealedCap>; 8],
    /// A fault was raised for this task and not yet resumed into: when it next runs it gets the supervisor's word in x0 and skips the faulting access.
    fault_pending: bool,
    /// The faulting access was an instruction fetch (resume at the link register) rather than a load/store (resume after it).
    fault_was_exec: bool,
}

const EMPTY_TASK: Utask = Utask { state: State::Free, kid: 0, x: [0; 31], elr: 0, spsr: 0, sp_el0: 0, caps: [const { None }; 8], fault_pending: false, fault_was_exec: false };

static mut TASKS: [Utask; MAXT] = [EMPTY_TASK; MAXT];
static mut L3: [Table; MAXT] = [const { Table([0; 512]) }; MAXT];
static mut KERN: Option<Kernel> = None;
static mut CUR: usize = 0;
static mut NT: usize = 0;
static ACTIVE: AtomicBool = AtomicBool::new(false);
/// What the run reported when it ended: Some(true) = every task exited, Some(false) = a deadlock or an unexpected exception.
static mut ENDED: Option<bool> = None;
static mut SWITCHES: u64 = 0;
static mut GATE_CALLS: u64 = 0;
/// Timer ticks (5 ms) the whole run may take: a task that never finishes ends the run as a failure instead of hanging it.
static mut TICKS_IN_RUN: u64 = 0;
const RUN_BUDGET_TICKS: u64 = 1000;

pub fn active() -> bool {
    ACTIVE.load(Ordering::SeqCst)
}

#[allow(unsafe_code)]
fn tasks() -> &'static mut [Utask; MAXT] {
    // SAFETY: single core; the task table is touched only by the kernel before a run and by the exception handler during it (never concurrently: exceptions do not nest here, IRQs are masked at EL1).
    unsafe { &mut *core::ptr::addr_of_mut!(TASKS) }
}

#[allow(unsafe_code)]
fn kern() -> &'static mut Kernel {
    // SAFETY: as `tasks`; `begin` stores the kernel before any task runs.
    unsafe { (*core::ptr::addr_of_mut!(KERN)).as_mut().unwrap_unchecked() }
}

#[allow(unsafe_code)]
fn cur() -> usize {
    // SAFETY: as `tasks`.
    unsafe { CUR }
}

// ───────────────────────────── the user programs (position independent, run at EL0) ─────────────────────────────

#[allow(unsafe_code)] // the user programs and the enter/return routines can only be written in assembly
mod user_asm {
core::arch::global_asm!(
    r#"
    .section .rodata.uprogs, "a"
    .balign 4
    .global uprog_ping_start
uprog_ping_start:
    // PING: sends 1..=5 to PONG (slot 0), collects the five answers (own endpoint = slot 1), keeps CALLEE-SAVED canaries across every svc and every preemption.
    movz    x19, #0xA1A1
    movk    x19, #0xB2B2, lsl #16
    movz    x20, #0xC3C3
    mov     x21, #1
    mov     x22, #0
1:  mov     x0, #0
    mov     x1, x21
    mov     x8, #3
    svc     #0
    cbnz    x0, 9f
2:  mov     x0, #1
    mov     x8, #4
    svc     #0
    cbz     x0, 3f
    mov     x8, #1
    svc     #0
    b       2b
3:  add     x22, x22, x1
    add     x21, x21, #1
    cmp     x21, #6
    b.ne    1b
    movz    x9, #0xA1A1
    movk    x9, #0xB2B2, lsl #16
    cmp     x19, x9
    b.ne    8f
    movz    x9, #0xC3C3
    cmp     x20, x9
    b.ne    8f
    mov     x0, x22
    mov     x8, #0
    svc     #0
8:  movz    x0, #0xBAD
    mov     x8, #0
    svc     #0
9:  movz    x0, #0xBAD1
    mov     x8, #0
    svc     #0
    .global uprog_ping_end
uprog_ping_end:

    .global uprog_pong_start
uprog_pong_start:
    // PONG: answers five words with word+100, then exits with the count.
    mov     x21, #0
1:  mov     x0, #1
    mov     x8, #4
    svc     #0
    cbz     x0, 2f
    mov     x8, #1
    svc     #0
    b       1b
2:  add     x1, x1, #100
    mov     x0, #0
    mov     x8, #3
    svc     #0
    add     x21, x21, #1
    cmp     x21, #5
    b.ne    1b
    mov     x0, x21
    mov     x8, #0
    svc     #0
    .global uprog_pong_end
uprog_pong_end:

    .global uprog_store_start
uprog_store_start:
    // STORE-FAULT: x1 = the address of a kernel page. The store faults; the supervisor's word comes back in x0 and is the exit status.
    mov     x2, #7
    str     x2, [x1]
    mov     x8, #0
    svc     #0
    .global uprog_store_end
uprog_store_end:

    .global uprog_exec_start
uprog_exec_start:
    // EXEC-FAULT: x0 = the user DATA page (not executable). blr into it faults; the supervisor's word comes back in x0 and is the exit status.
    blr     x0
    mov     x8, #0
    svc     #0
    .global uprog_exec_end
uprog_exec_end:

    .global uprog_nocap_start
uprog_nocap_start:
    // NO-CAPABILITY: sends through slot 5, which it was never given. Refused -> exit 1; accepted -> exit 2.
    mov     x0, #5
    mov     x1, #9
    mov     x8, #3
    svc     #0
    cbz     x0, 1f
    mov     x0, #1
    b       2f
1:  mov     x0, #2
2:  mov     x8, #0
    svc     #0
    .global uprog_nocap_end
uprog_nocap_end:

    .global uprog_hog_start
uprog_hog_start:
    // HOG: never yields. Counts in its data page until the kernel sets the flag word; only the timer can take the CPU from it.
    movz    x2, #0x4E00, lsl #16
    add     x2, x2, #0x1000
1:  ldr     x3, [x2]
    cbnz    x3, 9f
    ldr     x4, [x2, #8]
    add     x4, x4, #1
    str     x4, [x2, #8]
    b       1b
9:  mov     x0, #0
    mov     x8, #0
    svc     #0
    .global uprog_hog_end
uprog_hog_end:

    .global uprog_super_start
uprog_super_start:
    // SUPERVISOR: receives a fault report (slot 1 = its own endpoint), replies 40 + kind (write fault -> 42, exec fault -> 43), twice, then exits with the count.
    mov     x21, #0
1:  mov     x0, #1
    mov     x8, #5
    svc     #0
    cbnz    x0, 2f
    mov     x8, #1
    svc     #0
    b       1b
2:  add     x0, x2, #40
    mov     x8, #6
    svc     #0
    add     x21, x21, #1
    cmp     x21, #2
    b.ne    1b
    mov     x0, x21
    mov     x8, #0
    svc     #0
    .global uprog_super_end
uprog_super_end:
    .text

    // a64_user_run(first_elr x0, first_sp_el0 x1, first_arg0 x2, first_arg1 x3): save the kernel's callee-saved state, then `eret` into the first task at EL0t.
    .global a64_user_run
a64_user_run:
    adrp    x9, a64_kctx
    add     x9, x9, :lo12:a64_kctx
    stp     x19, x20, [x9, #0]
    stp     x21, x22, [x9, #16]
    stp     x23, x24, [x9, #32]
    stp     x25, x26, [x9, #48]
    stp     x27, x28, [x9, #64]
    stp     x29, x30, [x9, #80]
    mov     x10, sp
    str     x10, [x9, #96]
    msr     elr_el1, x0
    msr     sp_el0, x1
    msr     spsr_el1, xzr
    mov     x0, x2
    mov     x1, x3
    mov     x2, xzr
    mov     x3, xzr
    mov     x8, xzr
    eret

    // a64_user_return(status x0): abandon the exception frame, restore the kernel's callee-saved state and return from `a64_user_run` with the status.
    .global a64_user_return
a64_user_return:
    adrp    x9, a64_kctx
    add     x9, x9, :lo12:a64_kctx
    ldp     x19, x20, [x9, #0]
    ldp     x21, x22, [x9, #16]
    ldp     x23, x24, [x9, #32]
    ldp     x25, x26, [x9, #48]
    ldp     x27, x28, [x9, #64]
    ldp     x29, x30, [x9, #80]
    ldr     x10, [x9, #96]
    mov     sp, x10
    ret

    .section .bss
    .balign 16
    .global a64_kctx
a64_kctx:
    .space 128
    .text
    "#
);
}

extern "C" {
    fn a64_user_run(elr: u64, sp_el0: u64, a0: u64, a1: u64) -> u64;
    fn a64_user_return(status: u64) -> !;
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

/// Create a user task: a kernel task, a code page holding `prog`, a zeroed data and stack page, and its own level-3 table. Returns its index.
#[allow(deprecated)]
fn spawn(prog: Prog, a0: u64, a1: u64) -> usize {
    let i = unsafe_nt();
    let kid = kern().spawn();
    let bytes = prog_bytes(prog);
    assert!(bytes.len() <= 4096, "a user program must fit its code page");
    phys_zero(code_pa(i), 0x3000);
    phys_write(code_pa(i), bytes);
    #[allow(unsafe_code)]
    // SAFETY: instruction-cache maintenance after writing code the task will execute; no memory effect the compiler tracks.
    unsafe {
        asm!("dsb ish", "ic iallu", "dsb ish", "isb", options(nostack));
    }
    let (Some(ca), Some(da)) = (user_attrs(false, true), user_attrs(true, false)) else { panic!("user attributes") };
    #[allow(unsafe_code)]
    // SAFETY: the table is this task's own static, not live in the MMU until the scheduler installs it.
    let l3 = unsafe { &mut (*core::ptr::addr_of_mut!(L3))[i] };
    l3.0 = [0; 512];
    l3.0[0] = page_desc_l3(code_pa(i), ca).expect("code descriptor");
    l3.0[1] = page_desc_l3(code_pa(i) + 0x1000, da).expect("data descriptor");
    l3.0[2] = page_desc_l3(code_pa(i) + 0x2000, da).expect("stack descriptor");
    let t = &mut tasks()[i];
    *t = EMPTY_TASK;
    t.state = State::Runnable;
    t.kid = kid;
    t.x[0] = a0;
    t.x[1] = a1;
    t.elr = CODE_VA;
    t.spsr = SPSR_EL0T;
    t.sp_el0 = STACK_TOP;
    i
}

#[allow(unsafe_code)]
fn unsafe_nt() -> usize {
    // SAFETY: single core, kernel context before the run.
    unsafe {
        let n = NT;
        NT += 1;
        n
    }
}

fn user_l2_desc(i: usize) -> u64 {
    #[allow(unsafe_code)]
    // SAFETY: only the address of the task's own static table is taken.
    let pa = unsafe { core::ptr::addr_of!(L3[i]) as u64 };
    table_desc(pa).expect("an aligned table")
}

// ───────────────────────────── the gate and the scheduler (run from the exception handler) ─────────────────────────────

fn code_of(r: &SysResult) -> u64 {
    match r {
        SysResult::Ok(_) => 0,
        SysResult::WouldBlock => 1,
        SysResult::Denied | SysResult::Invalid => 2,
        _ => 3,
    }
}

fn fault_kind(a: Access) -> (FaultKind, u64) {
    match a {
        Access::Read => (FaultKind::PageRead, 1),
        Access::Write => (FaultKind::PageWrite, 2),
        Access::Exec => (FaultKind::PageExec, 3),
    }
}

fn task_index_of(kid: u64) -> Option<usize> {
    (0..MAXT).find(|&i| tasks()[i].state != State::Free && tasks()[i].kid == kid)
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
    tasks()[j].x[0] == 0x4806
}

/// The syscall gate. Returns true when the calling task should give up the CPU.
fn gate(i: usize, f: &mut Frame) -> bool {
    #[allow(unsafe_code)]
    // SAFETY: single core, exception context.
    unsafe {
        GATE_CALLS += 1;
    }
    let k = kern();
    let kid = tasks()[i].kid;
    let n = f.x[8];
    let (a0, a1) = (f.x[0], f.x[1]);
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
            f.x[0] = match cap {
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
                        f.x[0] = 0;
                        f.x[1] = m;
                    }
                    SysResult::WouldBlock => f.x[0] = 1,
                    other => f.x[0] = code_of(&other).max(2),
                },
                None => f.x[0] = 2,
            }
            false
        }
        5 => {
            let cap = tasks()[i].caps.get(a0 as usize).and_then(|c| *c);
            f.x[0] = 1;
            if let Some(c) = cap {
                if let Ok(Received::Fault { task, fault, reply }) = k.receive(kid, &c) {
                    tasks()[i].caps[7] = Some(reply);
                    let kind = match fault.kind {
                        FaultKind::PageRead => 1,
                        FaultKind::PageWrite => 2,
                        FaultKind::PageExec => 3,
                        _ => 9,
                    };
                    f.x[0] = 0;
                    f.x[1] = task_index_of(task).map(|t| t as u64).unwrap_or(u64::MAX);
                    f.x[2] = kind;
                    f.x[3] = fault.addr;
                }
            }
            // got = 0 is spelled "cbnz x0" by the program: it wants NON-ZERO for "got one"
            f.x[0] = if f.x[0] == 0 { 1 } else { 0 };
            false
        }
        6 => {
            let cap = tasks()[i].caps[7].take();
            f.x[0] = match cap {
                Some(c) => code_of(&k.reply(kid, &c, a0, &[])),
                None => 2,
            };
            false
        }
        _ => {
            f.x[0] = 3;
            false
        }
    }
}

/// A fault taken at EL0: record it for the kernel and raise it. Returns true (the task cannot run on).
fn lower_fault(i: usize, f: &Frame) -> bool {
    let k = kern();
    let Some(a) = decode_abort(f.esr) else {
        puts("A64-USER unexpected synchronous exception from EL0, ESR=");
        crate::put_hex(f.esr);
        puts("\n");
        tasks()[i].state = State::Exited(0xDEAD);
        return true;
    };
    let (kind, _) = fault_kind(a.access);
    let fault = Fault { kind, addr: f.far, ip: f.elr };
    match k.raise_fault(tasks()[i].kid, fault) {
        FaultDisposition::Delivered { .. } => {
            tasks()[i].state = State::Faulted;
            tasks()[i].fault_pending = true;
            tasks()[i].fault_was_exec = a.access == Access::Exec;
        }
        _ => tasks()[i].state = State::Exited(0xDEAD),
    }
    true
}

fn save(i: usize, f: &Frame) {
    let t = &mut tasks()[i];
    t.x = f.x;
    t.elr = f.elr;
    t.spsr = f.spsr;
    #[allow(unsafe_code)]
    // SAFETY: reading SP_EL0 has no side effects.
    unsafe {
        let v: u64;
        asm!("mrs {v}, sp_el0", v = out(reg) v, options(nomem, nostack, preserves_flags));
        t.sp_el0 = v;
    }
}

fn load(i: usize, f: &mut Frame) {
    let k = kern();
    {
        let t = &mut tasks()[i];
        // a task that was faulted and has been answered resumes with the supervisor's word in x0, past the access that faulted
        if t.fault_pending && k.faulted(t.kid).is_none() {
            t.x[0] = k.take_fault_resume(t.kid).unwrap_or(0);
            t.elr = if t.fault_was_exec { t.x[30] } else { t.elr + 4 };
            t.fault_pending = false;
            t.state = State::Runnable;
        }
    }
    let t = &tasks()[i];
    // PLANT (`plant_ctx_no_restore`, proofs only): the incoming task's callee-saved registers x19..x28 are NOT restored, so it runs with the previous task's values.
    if cfg!(feature = "plant_ctx_no_restore") {
        let keep = f.x;
        f.x = t.x;
        f.x[19..29].copy_from_slice(&keep[19..29]);
    } else {
        f.x = t.x;
    }
    f.elr = t.elr;
    f.spsr = t.spsr;
    #[allow(unsafe_code)]
    // SAFETY: SP_EL0 is the user stack pointer of the task about to run.
    unsafe {
        asm!("msr sp_el0, {v}", v = in(reg) t.sp_el0, options(nomem, nostack, preserves_flags));
        CUR = i;
        SWITCHES += 1;
    }
    crate::mmu::l2_set(USER_L2, user_l2_desc(i));
}

/// Pick the next task to run: the kernel's own scheduler decides, the user layer only maps its answer to a task and skips the ones that cannot run.
fn pick() -> Option<usize> {
    for _ in 0..(4 * MAXT) {
        let kid = kern().schedule()?;
        if let Some(i) = task_index_of(kid) {
            if tasks()[i].state == State::Runnable || (tasks()[i].fault_pending && kern().faulted(kid).is_none()) {
                return Some(i);
            }
        }
    }
    None
}

fn all_done() -> bool {
    (0..MAXT).all(|i| matches!(tasks()[i].state, State::Free | State::Exited(_)))
}

#[allow(unsafe_code)]
fn finish(ok: bool) -> ! {
    ACTIVE.store(false, Ordering::SeqCst);
    // SAFETY: single core; the ending is recorded before the kernel context is restored.
    unsafe {
        ENDED = Some(ok);
    }
    crate::irq::timer_stop();
    // the kernel's own read-write no-execute 2 MiB block again
    if let (Some(a), true) = (synthyrion_a64::abort::normal(false, true, false), true) {
        if let Ok(d) = synthyrion_a64::block_desc_l2(0x4000_0000 + (USER_L2 as u64) * 0x20_0000, a) {
            crate::mmu::l2_set(USER_L2, d);
        }
    }
    // SAFETY: restores the kernel state `a64_user_run` saved and returns from it.
    unsafe { a64_user_return(u64::from(ok)) }
}

/// Every exception taken from EL0 while the user layer runs: save the task, handle the cause, choose the next task, and load it into the frame the vector stub is about to `eret` through.
pub fn on_lower(f: &mut Frame) {
    let i = cur();
    save(i, f);
    let switch;
    match f.index {
        8 => {
            if let Some(imm) = synthyrion_a64::user::decode_svc(f.esr) {
                let _ = imm;
                switch = gate(i, f);
                if !switch {
                    tasks()[i].x[0] = f.x[0];
                    tasks()[i].x[1] = f.x[1];
                    tasks()[i].x[2] = f.x[2];
                    tasks()[i].x[3] = f.x[3];
                } else {
                    tasks()[i].x[0] = f.x[0];
                }
            } else {
                switch = lower_fault(i, f);
            }
        }
        9 => {
            crate::irq::on_irq(1);
            switch = true; // the timer tick ends the slice
            #[allow(unsafe_code)]
            // SAFETY: single core, exception context.
            unsafe {
                TICKS_IN_RUN += 1;
                if TICKS_IN_RUN > RUN_BUDGET_TICKS {
                    puts("A64-USER the run exceeded its time budget (a task never finished)
");
                    finish(false);
                }
            }
        }
        _ => {
            puts("A64-USER unexpected vector from EL0\n");
            tasks()[i].state = State::Exited(0xDEAD);
            switch = true;
        }
    }
    if !switch && tasks()[i].state == State::Runnable {
        // stay on this task; the frame already holds its (possibly updated) registers
        f.x[0..4].copy_from_slice(&tasks()[i].x[0..4]);
        return;
    }
    if all_done() {
        finish(true);
    }
    match pick() {
        Some(n) => load(n, f),
        None => {
            puts("A64-USER no runnable task while some are unfinished (deadlock)\n");
            finish(false)
        }
    }
}

// ───────────────────────────── the scenario ─────────────────────────────

fn report(name: &str, ok: bool, fails: &mut u32) {
    puts(name);
    if ok {
        puts(" PASS\n");
    } else {
        puts(" FAIL\n");
        *fails += 1;
    }
}

/// Run the user-task scenario and judge it. Returns the number of failed checks.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64) -> u32 {
    let mut fails = 0u32;
    crate::set_scenario("user::tasks");
    #[allow(unsafe_code)]
    // SAFETY: single core, before any task runs.
    unsafe {
        // BOOT-SAFETY (12z): built INTO `KERN` (a Kernel is about 51 KB: no stack temporary).
        let _ = {
            // the PREVIOUS run's end state (single-core run, then the smp run on a fresh kernel): its use must be within half of the arena
            crate::arena::close((*core::ptr::addr_of!(KERN)).as_ref(), "kern", USR_BOOT_TASKS);
            Kernel::init_in_with_arena_reserve(&mut *core::ptr::addr_of_mut!(KERN), crate::authority::authority512(b"synt.aarch64.user.tasks.0001"), USR_ARENA_FRAMES, USR_BOOT_TASKS)
        };
        NT = 0;
        CUR = 0;
        SWITCHES = 0;
        GATE_CALLS = 0;
        TICKS_IN_RUN = 0;
        ENDED = None;
    }
    for t in tasks().iter_mut() {
        *t = EMPTY_TASK;
    }
    // a kernel word the faulting tasks aim at: it must survive the run unchanged
    const SENTINEL_PA: u64 = 0x4F80_0000;
    phys_write_u64(SENTINEL_PA, 0x5EC0_FEED_1234_ABCD);
    let a = spawn(Prog::Ping, 0, 0);
    let b = spawn(Prog::Pong, 0, 0);
    let c = spawn(Prog::Store, 0, SENTINEL_PA);
    let x = spawn(Prog::Exec, DATA_VA, 0);
    let d = spawn(Prog::NoCap, 0, 0);
    let h = spawn(Prog::Hog, 0x4806, 0);
    let s = spawn(Prog::Super, 0, 0);
    crate::check("A64-TEST user-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds all seven)", kern().task_rows_by_home().0 == 0, &mut fails);
    {
        let k = kern();
        let (ka, kb, kc, kx, ks) = (tasks()[a].kid, tasks()[b].kid, tasks()[c].kid, tasks()[x].kid, tasks()[s].kid);
        tasks()[a].caps[0] = Some(k.sealed_endpoint_cap(kb, Rights::WRITE));
        tasks()[a].caps[1] = Some(k.sealed_endpoint_cap(ka, Rights::READ));
        tasks()[b].caps[0] = Some(k.sealed_endpoint_cap(ka, Rights::WRITE));
        tasks()[b].caps[1] = Some(k.sealed_endpoint_cap(kb, Rights::READ));
        tasks()[s].caps[1] = Some(k.sealed_endpoint_cap(ks, Rights::READ));
        for victim in [kc, kx] {
            assert_eq!(k.set_fault_handler(&k.sealed_task_cap(victim, Rights::WRITE), &k.sealed_endpoint_cap(ks, Rights::WRITE)), SysResult::Ok(0));
        }
    }
    // the first task to run is whichever the kernel's scheduler picks
    let first = pick().expect("a runnable task");
    {
        let t = &tasks()[first];
        #[allow(unsafe_code)]
        // SAFETY: single core.
        unsafe {
            CUR = first;
        }
        crate::mmu::l2_set(USER_L2, user_l2_desc(first));
        ACTIVE.store(true, Ordering::SeqCst);
        crate::irq::gic_init();
        crate::irq::timer_start(freq, 5);
        #[allow(unsafe_code)]
        // SAFETY: enters EL0 through the saved-context routine above; it returns when the last task has exited (a64_user_return).
        let ok = unsafe { a64_user_run(t.elr, t.sp_el0, t.x[0], t.x[1]) } != 0;
        let _ = ok;
    }
    #[allow(unsafe_code)]
    // SAFETY: single core, after the run.
    let (ended, sw, gc) = unsafe { (ENDED, SWITCHES, GATE_CALLS) };
    puts("A64-USER run ended=");
    puts(if ended == Some(true) { "all-exited" } else { "FAILED" });
    puts(" switches=");
    put_dec(sw);
    puts(" gate-calls=");
    put_dec(gc);
    puts("\n");
    let st = |i: usize| match tasks()[i].state {
        State::Exited(v) => Some(v),
        _ => None,
    };
    report("A64-TEST user-run-completed-every-task-exited", ended == Some(true), &mut fails);
    report("A64-TEST user-ipc-ping-pong-over-capability-slots (sum 515) with callee-saved registers intact across every switch", st(a) == Some(515) && st(b) == Some(5), &mut fails);
    report("A64-TEST user-store-to-kernel-page-faults-at-el0-the-supervisor-answers-42-and-the-kernel-word-is-unchanged", st(c) == Some(42) && phys_read_u64(SENTINEL_PA) == 0x5EC0_FEED_1234_ABCD, &mut fails);
    report("A64-TEST user-fetch-from-its-data-page-faults-the-supervisor-answers-43", st(x) == Some(43), &mut fails);
    report("A64-TEST user-task-without-a-capability-is-refused-by-the-gate", st(d) == Some(1), &mut fails);
    let hog_count = phys_read_u64(code_pa(h) + 0x1008);
    report("A64-TEST user-hog-that-never-yields-is-preempted-by-the-timer-and-the-others-finish", st(h) == Some(0) && hog_count > 0 && st(a) == Some(515), &mut fails);
    report("A64-TEST user-supervisor-handled-two-faults", st(s) == Some(2), &mut fails);
    puts("A64-USER hog-counter=");
    put_dec(hog_count);
    puts("\n");
    crate::arena::close(Some(&*kern()), "usr", USR_BOOT_TASKS);
    fails
}
