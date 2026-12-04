// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! USER-MODE TASKS (B18): the microkernel's tasks run as scheduled USER tasks on AArch32 -- own page tables, a real context switch, an `svc` syscall gate, timer preemption, and a
//! user-level supervisor that answers hardware faults. The AArch32 twin of the AArch64 EL0 layer (`boot_aarch64/src/usr.rs`), with the same scenario and the same pass conditions.
//!
//! WHAT RUNS. Each task is a small ARM-state program (assembly blobs below) copied into its own physical code page and mapped, with its data and stack page, at the same user
//! addresses in ITS OWN level-3 table: the user region is one 2 MiB slot of the RAM map whose level-2 entry the scheduler swaps at every context switch, so a task can touch only
//! the three pages it was given and everything else (the kernel, the other tasks) is a permission or translation fault in user mode. The kernel is the `Kernel` of the `microkernel`
//! crate: every task is a kernel task, the scheduler is `Kernel::schedule`, IPC is `syscall_sealed` over capabilities the kernel put in the task's capability table (a task names a
//! SLOT, never an object), and a hardware fault becomes `raise_fault`, a message a supervisor TASK receives and answers.
//!
//! THE GATE (`svc #0`, number in r7, arguments r0..r3, results r0..r3): 0 EXIT(status), 1 YIELD, 2 PUTC, 3 SEND(slot, word), 4 RECV(slot) -> (code, word), 5 FAULT_RECV(slot) ->
//! (got, task, kind, addr), 6 REPLY(word), 7 COREMASK -> the cores that have run user code, 8 COREID. Codes: 0 ok, 1 empty/none, 2 refused, 3 anything else. Words are 32 bits (a register); the kernel's words stay 64-bit.
//!
//! F25c (SMP) USER TASKS ON EVERY CORE. The same layer runs on all cores at once: each core has its OWN level-1 and level-2 table (mmu.rs), its own exception-mode stacks (smp.rs), its own saved
//! kernel context (`a32_kctx[core]`), first frame and current-task slot. What the cores SHARE (the kernel object `KERN`, the task table) is touched only under the BIG KERNEL LOCK, which every
//! exception from user mode takes first. A task has an `on_core` field: the picker skips a task another core is running, and every trap checks that the table's owner of the task is the core that
//! trapped (a task found running on two cores at once is counted). A core with nothing to run waits in `wfi` (IRQs masked: a pending interrupt still wakes it) and is woken by an SGI from the core
//! that releases a task. F25c ASIDs (unit U2): a task has its OWN root (`TROOT_*`), installed through TTBR0 with an ASID; a switch flushes NO TLB, a core flushes once per ASID generation (rollover).
use synthyrion_a32::asid::{nonglobal, AsidAlloc, Assignment};
use synthyrion_a32::{page_desc_l3, table_desc, user_attrs, Access, CPSR_USER_START};
use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use microkernel::{Fault, FaultDisposition, FaultKind, Kernel, Received};

use crate::mmu::{Table, MAXC};
use crate::{mrs_cntpct, put_dec, puts, Frame};

const MAXT: usize = 12;
/// "Not on any core".
const NONE: usize = usize::MAX;
/// Level-2 slot of the user region: VA 0x4E00_0000 is (0x4E00_0000 - 0x4000_0000) / 2 MiB = 112.
const USER_L2: usize = 112;
const USER_VA: u32 = 0x4E00_0000;
/// Physical home of the task pages (inside kernel RAM, identity-mapped read-write NO-EXECUTE for the kernel, reachable by user mode only through a task's own L3 table).
const USER_PHYS: u64 = 0x4F00_0000;
const TASK_PHYS_STRIDE: u64 = 0x4000;
const CODE_VA: u32 = USER_VA;
const DATA_VA: u32 = USER_VA + 0x1000;
const STACK_TOP: u32 = USER_VA + 0x3000;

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
    r: [u32; 13],
    pc: u32,
    cpsr: u32,
    sp: u32,
    lr: u32,
    caps: [Option<SealedCap>; 8],
    /// A fault was raised for this task and not yet resumed into: when it next runs it gets the supervisor's word in r0 and skips the faulting access.
    fault_pending: bool,
    /// The faulting access was an instruction fetch (resume at the link register) rather than a load/store (resume after it).
    fault_was_exec: bool,
    /// The core this task is running on right now, or `NONE`. Written and read under the big kernel lock only.
    on_core: usize,
    /// The ASID this task runs under and the generation it was given in (`None` until its first switch-in).
    asid: Option<Assignment>,
    /// The program this task runs (`Prog as u8`), fixed at spawn.
    kind: u8,
}

const EMPTY_TASK: Utask = Utask { state: State::Free, kid: 0, r: [0; 13], pc: 0, cpsr: 0, sp: 0, lr: 0, caps: [const { None }; 8], fault_pending: false, fault_was_exec: false, on_core: NONE, kind: 0, asid: None };
const ZERO_FRAME: Frame = Frame { index: 0, far: 0, fsr: 0, spsr: 0, sp_usr: 0, lr_usr: 0, r: [0; 13], pc: 0 };

static mut TASKS: [Utask; MAXT] = [EMPTY_TASK; MAXT];
static mut L3: [Table; MAXT] = [const { Table([0; 512]) }; MAXT];
/// F25c ASIDs, unit U1: each task's OWN level-1 and level-2 table (derived from the shared map, `synthyrion_a32::root`), 4 KiB aligned like every table here. Charged as fixed statics: 12 x 8 KiB, no allocation.
/// Unit U1 builds and checks them; the scheduler still swaps the user slot of the shared per-core map (`l2_set`). Unit U2 installs a task's root through TTBR0 instead.
static mut TROOT_L1: [Table; MAXT] = [const { Table([0; 512]) }; MAXT];
static mut TROOT_L2: [Table; MAXT] = [const { Table([0; 512]) }; MAXT];
/// Roots derived and found to differ from the shared map only in the user slot / roots that did not.
/// The ASID allocator (touched only under the big kernel lock, at a task switch, and by the boot core before a run) and its counters.
static mut ALLOC: AsidAlloc = AsidAlloc::new();
/// Whole-TLB flushes the user layer took (a core's first switch in a generation), TLB flushes by ASID, and task switches that installed a root.
/// ASID pool size of the next `setup` (255 = the whole pool; the rollover scenario shrinks it so the generation counter is exercised with a handful of tasks).
static POOL_LIMIT: AtomicU64 = AtomicU64::new(255);
/// Task switches at which another LIVE task held the same ASID of the same generation (must stay 0).
static ASID_CLASH: AtomicU64 = AtomicU64::new(0);
static FULL_FLUSHES: AtomicU64 = AtomicU64::new(0);
static ASID_FLUSHES: AtomicU64 = AtomicU64::new(0);
static ROOT_SWITCHES: AtomicU64 = AtomicU64::new(0);
static ROOTS_OK: AtomicU64 = AtomicU64::new(0);
static ROOTS_BAD: AtomicU64 = AtomicU64::new(0);
static mut KERN: Option<Kernel> = None;
/// Per core: the frame `a32_user_run` loads for that core's first task, and the task that core is running now.
static mut FIRST: [Frame; MAXC] = [ZERO_FRAME; MAXC];
static mut CUR: [usize; MAXC] = [0; MAXC];
static mut NT: usize = 0;
static ACTIVE: AtomicBool = AtomicBool::new(false);
/// True while the run is the multi-core one (an idle core waits for work; in the single-core run "nothing runnable" is a deadlock).
static SMP_MODE: AtomicBool = AtomicBool::new(false);
/// Some core ended the run as a failure (deadlock, budget): every core leaves the layer.
static ABORT: AtomicBool = AtomicBool::new(false);
/// What the single-core run reported when it ended: Some(true) = every task exited, Some(false) = a deadlock or an unexpected exception.
static mut ENDED: Option<bool> = None;
static SWITCHES: AtomicU64 = AtomicU64::new(0);
static GATE_CALLS: AtomicU64 = AtomicU64::new(0);
/// Counter value after which the run is declared failed: a task that never finishes ends the run as a failure instead of hanging it.
static DEADLINE: AtomicU64 = AtomicU64::new(0);
static GATES_BY_CORE: [AtomicU64; MAXC] = [const { AtomicU64::new(0) }; MAXC];
static ENTRIES_BY_CORE: [AtomicU64; MAXC] = [const { AtomicU64::new(0) }; MAXC];
/// Bit n = core n has loaded a user task in this run.
static ENTERED_MASK: AtomicU64 = AtomicU64::new(0);
/// Bit n = core n is waiting for work (set and cleared under the lock).
static IDLE_MASK: AtomicU64 = AtomicU64::new(0);
static IDLE_WAKES: AtomicU64 = AtomicU64::new(0);
/// A task was loaded while the table said it was running on another core.
static DOUBLE_RUN: AtomicU64 = AtomicU64::new(0);
/// A trap from user mode arrived on a core other than the one the table gave as the task's owner (the task was in fact running on two cores).
static OWNER_MISMATCH: AtomicU64 = AtomicU64::new(0);
/// Seconds of the counter a run may take before it is declared failed (the single-core run mirrors the 1000 ticks of 5 ms it always had, doubled for a slow host).
const BUDGET_SECS_ONE: u64 = 10;
const BUDGET_SECS_SMP: u64 = 120;
/// The SGI id the releasing core sends to wake idle cores.
const SGI_WAKE: u8 = 2;

pub fn active() -> bool {
    ACTIVE.load(Ordering::SeqCst)
}

fn core_no() -> usize {
    crate::irq::core_id()
}

#[allow(unsafe_code)]
fn tasks() -> &'static mut [Utask; MAXT] {
    // SAFETY: the task table is touched by the boot core before a run starts and, during a run, only by a core that holds the big kernel lock (every exception from user mode takes it first).
    unsafe { &mut *core::ptr::addr_of_mut!(TASKS) }
}

#[allow(unsafe_code)]
fn kern() -> &'static mut Kernel {
    // SAFETY: as `tasks`; `run_scenarios` stores the kernel before any task runs.
    unsafe { (*core::ptr::addr_of_mut!(KERN)).as_mut().unwrap_unchecked() }
}

#[allow(unsafe_code)]
fn cur(c: usize) -> usize {
    // SAFETY: as `tasks`; each core reads and writes only its own slot.
    unsafe { (*core::ptr::addr_of!(CUR))[c] }
}

#[allow(unsafe_code)]
fn set_cur(c: usize, i: usize) {
    // SAFETY: as `cur`.
    unsafe { (*core::ptr::addr_of_mut!(CUR))[c] = i }
}

// ───────────────────────────── the user programs (position independent, run in user mode) ─────────────────────────────

#[allow(unsafe_code)] // the user programs and the enter/return routines can only be written in assembly
mod user_asm {
    core::arch::global_asm!(
        r#"
    .arm
    .section .rodata.uprogs, "a"
    .balign 4
    .global uprog_ping_start
uprog_ping_start:
    @ PING: sends 1..=5 to PONG (slot 0), collects the five answers (own endpoint = slot 1), keeps CALLEE-SAVED canaries (r4, r5) across every svc and every preemption.
    movw    r4, #0xA1A1
    movt    r4, #0xB2B2
    movw    r5, #0xC3C3
    mov     r6, #1
    mov     r8, #0
1:  mov     r0, #0
    mov     r1, r6
    mov     r7, #3
    svc     #0
    cmp     r0, #0
    bne     9f
2:  mov     r0, #1
    mov     r7, #4
    svc     #0
    cmp     r0, #0
    beq     3f
    mov     r7, #1
    svc     #0
    b       2b
3:  add     r8, r8, r1
    add     r6, r6, #1
    cmp     r6, #6
    bne     1b
    movw    r9, #0xA1A1
    movt    r9, #0xB2B2
    cmp     r4, r9
    bne     8f
    movw    r9, #0xC3C3
    cmp     r5, r9
    bne     8f
    mov     r0, r8
    mov     r7, #0
    svc     #0
8:  movw    r0, #0xBAD
    mov     r7, #0
    svc     #0
9:  movw    r0, #0xBAD1
    mov     r7, #0
    svc     #0
    .global uprog_ping_end
uprog_ping_end:

    .global uprog_pong_start
uprog_pong_start:
    @ PONG: answers five words with word+100, then exits with the count.
    mov     r6, #0
1:  mov     r0, #1
    mov     r7, #4
    svc     #0
    cmp     r0, #0
    beq     2f
    mov     r7, #1
    svc     #0
    b       1b
2:  add     r1, r1, #100
    mov     r0, #0
    mov     r7, #3
    svc     #0
    add     r6, r6, #1
    cmp     r6, #5
    bne     1b
    mov     r0, r6
    mov     r7, #0
    svc     #0
    .global uprog_pong_end
uprog_pong_end:

    .global uprog_store_start
uprog_store_start:
    @ STORE-FAULT: r1 = the address of a kernel page. The store faults; the supervisor's word comes back in r0 and is the exit status.
    mov     r2, #7
    str     r2, [r1]
    mov     r7, #0
    svc     #0
    .global uprog_store_end
uprog_store_end:

    .global uprog_exec_start
uprog_exec_start:
    @ EXEC-FAULT: r0 = the user DATA page (not executable). blx into it faults; the supervisor's word comes back in r0 and is the exit status.
    blx     r0
    mov     r7, #0
    svc     #0
    .global uprog_exec_end
uprog_exec_end:

    .global uprog_nocap_start
uprog_nocap_start:
    @ NO-CAPABILITY: sends through slot 5, which it was never given. Refused -> exit 1; accepted -> exit 2.
    mov     r0, #5
    mov     r1, #9
    mov     r7, #3
    svc     #0
    cmp     r0, #0
    beq     1f
    mov     r0, #1
    b       2f
1:  mov     r0, #2
2:  mov     r7, #0
    svc     #0
    .global uprog_nocap_end
uprog_nocap_end:

    .global uprog_hog_start
uprog_hog_start:
    @ HOG: never yields. Counts in its data page until the kernel sets the flag word; only the timer can take the CPU from it.
    movw    r2, #0x1000
    movt    r2, #0x4E00
1:  ldr     r3, [r2]
    cmp     r3, #0
    bne     9f
    ldr     r4, [r2, #8]
    add     r4, r4, #1
    str     r4, [r2, #8]
    b       1b
9:  mov     r0, #0
    mov     r7, #0
    svc     #0
    .global uprog_hog_end
uprog_hog_end:

    .global uprog_super_start
uprog_super_start:
    @ SUPERVISOR: receives a fault report (slot 1 = its own endpoint), replies 40 + kind (write fault -> 42, exec fault -> 43), twice, then exits with the count.
    mov     r6, #0
1:  mov     r0, #1
    mov     r7, #5
    svc     #0
    cmp     r0, #0
    bne     2f
    mov     r7, #1
    svc     #0
    b       1b
2:  add     r0, r2, #40
    mov     r7, #6
    svc     #0
    add     r6, r6, #1
    cmp     r6, #2
    bne     1b
    mov     r0, r6
    mov     r7, #0
    svc     #0
    .global uprog_super_end
uprog_super_end:

    .global uprog_roll_start
uprog_roll_start:
    @ ROLL-CALL: polls the kernel's mask of cores that have run user code (gate 7) until all four have, yielding between polls, then asks which core it is on (gate 8) and exits 0.
    @ It cannot finish until every core has loaded a user task, so the run proves user tasks run on all four.
1:  mov     r7, #7
    svc     #0
    cmp     r0, #15
    beq     2f
    mov     r7, #1
    svc     #0
    b       1b
2:  mov     r7, #8
    svc     #0
    mov     r0, #0
    mov     r7, #0
    svc     #0
    .global uprog_roll_end
uprog_roll_end:

    @ ONE exported symbol for the bounds of all eight programs: (start, end) pairs, in the order of `Prog`. (Sixteen exported labels would be sixteen FFI imports.)
    .balign 4
    .global uprog_table
uprog_table:
    .word   uprog_ping_start, uprog_ping_end
    .word   uprog_pong_start, uprog_pong_end
    .word   uprog_store_start, uprog_store_end
    .word   uprog_exec_start, uprog_exec_end
    .word   uprog_nocap_start, uprog_nocap_end
    .word   uprog_hog_start, uprog_hog_end
    .word   uprog_super_start, uprog_super_end
    .word   uprog_roll_start, uprog_roll_end
    .text

    @ a32_user_run(frame r0): save THIS core's kernel callee-saved state (a32_kctx + 64 * core number, the core number is MPIDR Aff0), copy the frame onto the kernel stack in the layout the exception
    @ stubs use, and return-from-exception through it into User mode. The kernel stack pointer is therefore exactly where it was at the call, so the next exception from user mode builds its frame below it.
    .global a32_user_run
a32_user_run:
    push    {{r4}}
    mrc     p15, 0, r12, c0, c0, 5
    and     r12, r12, #3
    lsl     r12, r12, #6
    movw    r4, #:lower16:a32_kctx
    movt    r4, #:upper16:a32_kctx
    add     r12, r12, r4
    pop     {{r4}}
    stmia   r12, {{r4-r11, sp, lr}}
    sub     sp, sp, #80
    mov     r1, sp
    mov     r2, #20
1:  ldr     r3, [r0], #4
    str     r3, [r1], #4
    subs    r2, r2, #1
    bne     1b
    ldr     r0, [sp, #12]
    msr     spsr_cxsf, r0
    add     r1, sp, #16
    ldmia   r1, {{sp, lr}}^          @ the USER-bank sp and lr
    nop
    add     sp, sp, #24
    ldmia   sp!, {{r0-r12, pc}}^     @ pops the registers and the pc, and copies SPSR into CPSR

    @ a32_user_return(status r0): from ANY privileged mode (SVC after a gate call, IRQ after the budget, ABT after a fault): abandon the exception frame, reset THIS core's abort, undefined and IRQ
    @ mode stacks (the boot core's are the linker's, a secondary's are slices of SMP_STACKS: 64 KiB per core, SVC | IRQ | ABT | UND = 32 | 12 | 12 | 8 KiB), restore the core's saved kernel
    @ callee-saved state in SVC mode and return from `a32_user_run` with the status.
    .global a32_user_return
a32_user_return:
    cps     #0x13
    mrc     p15, 0, r2, c0, c0, 5
    and     r2, r2, #3
    cmp     r2, #0
    bne     7f
    movw    r1, #:lower16:__abt_stack_top
    movt    r1, #:upper16:__abt_stack_top
    cps     #0x17
    mov     sp, r1
    movw    r1, #:lower16:__und_stack_top
    movt    r1, #:upper16:__und_stack_top
    cps     #0x1b
    mov     sp, r1
    movw    r1, #:lower16:__irq_stack_top
    movt    r1, #:upper16:__irq_stack_top
    cps     #0x12
    mov     sp, r1
    b       8f
7:  movw    r1, #:lower16:SMP_STACKS
    movt    r1, #:upper16:SMP_STACKS
    add     r1, r1, r2, lsl #16
    add     r3, r1, #0xE000
    cps     #0x17
    mov     sp, r3
    add     r3, r1, #0x10000
    cps     #0x1b
    mov     sp, r3
    add     r3, r1, #0xB000
    cps     #0x12
    mov     sp, r3
8:  cps     #0x13
    movw    r12, #:lower16:a32_kctx
    movt    r12, #:upper16:a32_kctx
    add     r12, r12, r2, lsl #6
    ldmia   r12, {{r4-r11, sp, lr}}
    bx      lr

    .section .bss
    .balign 8
    .global a32_kctx
a32_kctx:
    .space 256                      @ 4 cores x 64 bytes (r4-r11, sp, lr)
    .text
    "#
    );
}

extern "C" {
    fn a32_user_run(frame: *const Frame) -> u32;
    fn a32_user_return(status: u32) -> !;
    /// (start, end) of each user program, in the order of [`Prog`]; defined by the assembly above.
    static uprog_table: [[u32; 2]; 8];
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
    let i = p as usize;
    // SAFETY: `uprog_table` is the 8-row table of (start, end) addresses the assembly above defines in `.rodata.uprogs`; `i < 8` because `Prog` has eight variants; each pair delimits one program blob with `end >= start`.
    #[allow(unsafe_code)]
    unsafe {
        let row = (*core::ptr::addr_of!(uprog_table))[i];
        core::slice::from_raw_parts(row[0] as usize as *const u8, (row[1] - row[0]) as usize)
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
    // SAFETY: a volatile read of one word of a physical page this module owns (two 32-bit loads: the image is not told that 64-bit accesses are single-copy atomic).
    unsafe { ((pa as usize) as *const u32).read_volatile() as u64 | ((((pa as usize + 4) as *const u32).read_volatile() as u64) << 32) }
}

#[allow(unsafe_code)]
pub fn phys_write_u64(pa: u64, v: u64) {
    // SAFETY: as `phys_read_u64`.
    unsafe {
        ((pa as usize) as *mut u32).write_volatile(v as u32);
        ((pa as usize + 4) as *mut u32).write_volatile((v >> 32) as u32);
    }
}

/// Create a user task: a kernel task, a code page holding `prog`, a zeroed data and stack page, and its own level-3 table. Returns its index.
#[allow(deprecated)]
fn spawn(prog: Prog, a0: u32, a1: u32) -> usize {
    let i = unsafe_nt();
    let kid = kern().spawn();
    let bytes = prog_bytes(prog);
    assert!(bytes.len() <= 4096, "a user program must fit its code page");
    phys_zero(code_pa(i), 0x3000);
    phys_write(code_pa(i), bytes);
    crate::mmu::sync_icache();
    let (Some(ca), Some(da)) = (user_attrs(false, true), user_attrs(true, false)) else { panic!("user attributes") };
    #[allow(unsafe_code)]
    // SAFETY: the table is this task's own static, not live in the MMU until the scheduler installs it.
    let l3 = unsafe { &mut (*core::ptr::addr_of_mut!(L3))[i] };
    l3.0 = [0; 512];
    l3.0[0] = nonglobal(page_desc_l3(code_pa(i), ca).expect("code descriptor"));
    l3.0[1] = nonglobal(page_desc_l3(code_pa(i) + 0x1000, da).expect("data descriptor"));
    l3.0[2] = nonglobal(page_desc_l3(code_pa(i) + 0x2000, da).expect("stack descriptor"));
    derive_root(i);
    let t = &mut tasks()[i];
    *t = EMPTY_TASK;
    t.state = State::Runnable;
    t.kid = kid;
    t.r[0] = a0;
    t.r[1] = a1;
    t.pc = CODE_VA;
    t.cpsr = CPSR_USER_START;
    t.kind = prog as u8;
    t.sp = STACK_TOP;
    i
}

#[allow(unsafe_code)]
fn unsafe_nt_count() -> u64 {
    // SAFETY: single core, kernel context after the tasks were spawned.
    unsafe { NT as u64 }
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

#[allow(unsafe_code)]
fn alloc() -> &'static mut AsidAlloc {
    // SAFETY: the allocator is touched by the boot core before a run starts and, during a run, only by a core holding the big kernel lock (a task switch takes it first).
    unsafe { &mut *core::ptr::addr_of_mut!(ALLOC) }
}

/// Physical address of task `i`'s level-1 root (a static of this module, identity-mapped).
#[allow(unsafe_code)]
fn root_pa(i: usize) -> u64 {
    // SAFETY: only the address of the task's own static is taken.
    unsafe { (&*core::ptr::addr_of!(TROOT_L1)).get(i).map_or(0, |t| core::ptr::addr_of!(*t) as usize as u64) }
}

/// Build task `i`'s own root from the shared map and CHECK it differs from the shared map only where it must (the level-1 RAM entry, and the user slot of the level-2 table). The result is counted;
/// the scenario fails if any root was bad. A task's root is not installed by this unit.
#[allow(unsafe_code)]
fn derive_root(i: usize) {
    use synthyrion_a32::root::{derive_task_l1, derive_task_l2, differs_only_at, RAM_L1_INDEX};
    let (sh1, sh2) = crate::mmu::boot_tables();
    // SAFETY: only the addresses of this task's own statics are taken, and the tables are written before anything installs them.
    let (r1, r2) = unsafe { (&mut *core::ptr::addr_of_mut!(TROOT_L1), &mut *core::ptr::addr_of_mut!(TROOT_L2)) };
    let (Some(t1), Some(t2)) = (r1.get_mut(i), r2.get_mut(i)) else {
        ROOTS_BAD.fetch_add(1, Ordering::SeqCst);
        return;
    };
    let pa2 = core::ptr::addr_of!(*t2) as usize as u64;
    let l1_shared: [u64; 4] = [sh1[0], sh1[1], sh1[2], sh1[3]];
    // PLANT (`plant_root_shared`, proofs only): the task's "own" level-2 table keeps the shared user-slot entry, so it has no private slot.
    let user_desc = if cfg!(feature = "plant_root_shared") { sh2.get(USER_L2).copied().unwrap_or(0) } else { user_l2_desc(i) };
    let ok = match (derive_task_l2(sh2, USER_L2, user_desc), derive_task_l1(&l1_shared, pa2)) {
        (Some(l2), Ok(l1)) => {
            t2.0 = l2;
            t1.0 = [0; 512];
            t1.0[..4].copy_from_slice(&l1);
            differs_only_at(&t2.0, sh2, USER_L2) && differs_only_at(&t1.0[..4], &l1_shared, RAM_L1_INDEX)
        }
        _ => false,
    };
    if ok { ROOTS_OK.fetch_add(1, Ordering::SeqCst) } else { ROOTS_BAD.fetch_add(1, Ordering::SeqCst) };
}

fn user_l2_desc(i: usize) -> u64 {
    #[allow(unsafe_code)]
    // SAFETY: only the address of the task's own static table is taken.
    let pa = unsafe { core::ptr::addr_of!(L3[i]) as usize as u64 };
    table_desc(pa).expect("an aligned table")
}

// ───────────────────────────── the gate and the scheduler (run from the exception handler, under the big lock) ─────────────────────────────

fn code_of(r: &SysResult) -> u32 {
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
    tasks()[j].r[0] == 0x4806
}

/// The roll-callers are marked the same way (their first argument).
fn is_roll(j: usize) -> bool {
    tasks()[j].kind == Prog::Roll as u8 && tasks()[j].state != State::Free
}

/// The syscall gate on core `c`. Returns true when the calling task should give up the CPU.
fn gate(c: usize, i: usize, f: &mut Frame) -> bool {
    GATE_CALLS.fetch_add(1, Ordering::SeqCst);
    GATES_BY_CORE[c].fetch_add(1, Ordering::SeqCst);
    let k = kern();
    let kid = tasks()[i].kid;
    let n = f.r[7];
    let (a0, a1) = (f.r[0], f.r[1]);
    match n {
        0 => {
            do_exit(i, u64::from(a0));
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
                Some(k.sealed_endpoint_cap(u64::from(a0), Rights::WRITE))
            } else {
                tasks()[i].caps.get(a0 as usize).and_then(|c| *c)
            };
            f.r[0] = match cap {
                Some(c) => code_of(&k.syscall_sealed(kid, SealedRequest { call: Syscall::Send, cap: c, args: [u64::from(a1), 0, 0, 0] })),
                None => 2,
            };
            false
        }
        4 => {
            let cap = tasks()[i].caps.get(a0 as usize).and_then(|c| *c);
            match cap {
                Some(c) => match k.syscall_sealed(kid, SealedRequest { call: Syscall::Recv, cap: c, args: [0; 4] }) {
                    SysResult::Ok(m) => {
                        f.r[0] = 0;
                        f.r[1] = m as u32;
                    }
                    SysResult::WouldBlock => f.r[0] = 1,
                    other => f.r[0] = code_of(&other).max(2),
                },
                None => f.r[0] = 2,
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
                    f.r[1] = task_index_of(task).map(|t| t as u32).unwrap_or(u32::MAX);
                    f.r[2] = kind;
                    f.r[3] = fault.addr as u32;
                }
            }
            // the program wants NON-ZERO in r0 for "got one"
            f.r[0] = u32::from(got);
            false
        }
        6 => {
            let cap = tasks()[i].caps[7].take();
            f.r[0] = match cap {
                Some(c) => code_of(&k.reply(kid, &c, u64::from(a0), &[])),
                None => 2,
            };
            false
        }
        7 => {
            // the cores that have loaded a user task so far in this run
            f.r[0] = ENTERED_MASK.load(Ordering::SeqCst) as u32;
            false
        }
        8 => {
            f.r[0] = c as u32;
            false
        }
        _ => {
            f.r[0] = 3;
            false
        }
    }
}

/// A fault taken in user mode: record it for the kernel and raise it. Returns true (the task cannot run on).
fn lower_fault(i: usize, f: &Frame) -> bool {
    let k = kern();
    let Some(a) = synthyrion_a32::decode_fsr(f.fsr, f.index == crate::V_PABT, true) else {
        puts("A32-USER unexpected abort status from user mode, FSR=");
        crate::put_hex(u64::from(f.fsr));
        puts("\n");
        tasks()[i].state = State::Exited(0xDEAD);
        return true;
    };
    let kind = match a.access {
        Access::Read => FaultKind::PageRead,
        Access::Write => FaultKind::PageWrite,
        Access::Exec => FaultKind::PageExec,
    };
    let fault = Fault { kind, addr: u64::from(f.far), ip: u64::from(f.pc) };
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
    t.r = f.r;
    t.pc = f.pc;
    t.cpsr = f.spsr;
    t.sp = f.sp_usr;
    t.lr = f.lr_usr;
}

/// Load task `i` onto core `c`: the registers into `f` (the frame the vector stub is about to return through), the task's level-3 table into this core's user slot, and the bookkeeping
/// (`on_core`, the per-core counters). Call with the big lock held.
fn load(i: usize, f: &mut Frame, c: usize) {
    let k = kern();
    {
        let t = &mut tasks()[i];
        // the task must not be running on another core: the picker skips such tasks, so this finding means it did not (counted, and the proof reads the count)
        if t.on_core != NONE {
            DOUBLE_RUN.fetch_add(1, Ordering::SeqCst);
        }
        // a task that was faulted and has been answered resumes with the supervisor's word in r0, past the access that faulted
        if t.fault_pending && k.faulted(t.kid).is_none() {
            t.r[0] = k.take_fault_resume(t.kid).unwrap_or(0) as u32;
            t.pc = if t.fault_was_exec { t.lr } else { t.pc.wrapping_add(4) };
            t.fault_pending = false;
            t.state = State::Runnable;
        }
    }
    let t = &tasks()[i];
    // PLANT (`plant_ctx_no_restore`, proofs only): the incoming task's callee-saved registers r4..r11 are NOT restored, so it runs with the previous task's values.
    if cfg!(feature = "plant_ctx_no_restore") {
        let keep = f.r;
        f.r = t.r;
        f.r[4..12].copy_from_slice(&keep[4..12]);
    } else {
        f.r = t.r;
    }
    f.pc = t.pc;
    f.spsr = t.cpsr;
    f.sp_usr = t.sp;
    f.lr_usr = t.lr;
    tasks()[i].on_core = c;
    set_cur(c, i);
    SWITCHES.fetch_add(1, Ordering::SeqCst);
    ENTRIES_BY_CORE[c].fetch_add(1, Ordering::SeqCst);
    ENTERED_MASK.fetch_or(1 << c, Ordering::SeqCst);
    // F25c ASIDs (unit U2): the task runs under its own root and ASID. NO flush at the switch; a core flushes its whole TLB once per ASID generation, BEFORE it uses an ASID of that generation.
    let a = alloc().ensure(&mut tasks()[i].asid);
    // PLANT (`plant_asid_flush_each_switch`, proofs only): the whole TLB is flushed at EVERY switch, as the shared-slot layer did; the no-full-flush check must go RED.
    if cfg!(feature = "plant_asid_flush_each_switch") {
        crate::mmu::tlb_flush_all();
        FULL_FLUSHES.fetch_add(1, Ordering::SeqCst);
    }
    // the invariant the whole scheme rests on: no OTHER live task holds this ASID of this generation (two would share TLB entries). Counted at every switch; the scenario reads the count.
    let clash = tasks().iter().enumerate().any(|(j, t)| j != i && matches!(t.state, State::Runnable | State::Faulted) && t.asid == Some(a));
    if clash {
        ASID_CLASH.fetch_add(1, Ordering::SeqCst);
    }
    if alloc().core_must_flush(c) {
        crate::mmu::tlb_flush_all();
        FULL_FLUSHES.fetch_add(1, Ordering::SeqCst);
    }
    crate::mmu::set_root(root_pa(i), a.asid);
    ROOT_SWITCHES.fetch_add(1, Ordering::SeqCst);
}

/// Task `i` leaves core `c`: another core may run it.
fn release_task(i: usize, c: usize) {
    let t = &mut tasks()[i];
    if t.on_core == c {
        t.on_core = NONE;
    }
}

/// Pick the next task to run: the kernel's own scheduler decides, the user layer only maps its answer to a task and skips the ones that cannot run (not runnable, or running on another core).
fn pick() -> Option<usize> {
    // PLANT (`plant_user_double_run`, proofs only): a roll-caller another core is running is handed out again.
    if cfg!(feature = "plant_user_double_run") {
        if let Some(i) = (0..MAXT).find(|&i| is_roll(i) && tasks()[i].state == State::Runnable && tasks()[i].on_core != NONE) {
            return Some(i);
        }
    }
    for _ in 0..(4 * MAXT) {
        let kid = kern().schedule()?;
        if let Some(i) = task_index_of(kid) {
            let t = &tasks()[i];
            if t.on_core == NONE && (t.state == State::Runnable || (t.fault_pending && kern().faulted(kid).is_none())) {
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
    (0..MAXT).any(|i| tasks()[i].on_core != NONE)
}

/// Tell every idle core that a task may have become available (an SGI; the idle core is in `wfi`).
fn wake_idlers(c: usize) {
    if !SMP_MODE.load(Ordering::SeqCst) {
        return;
    }
    let m = (IDLE_MASK.load(Ordering::SeqCst) & !(1u64 << c)) as u8;
    if m != 0 {
        IDLE_WAKES.fetch_add(1, Ordering::SeqCst);
        let _ = crate::irq::send_sgi(m, SGI_WAKE);
    }
}

/// Wait for work on core `c` (called with the lock held, returns with it held): note this core as idle, release the lock, `wfi` (a pending enabled interrupt wakes it even with the CPSR I bit
/// set), acknowledge what woke it (the timer tick is reloaded, an SGI is counted), take the lock again.
#[allow(unsafe_code)]
fn idle_wait(c: usize) {
    IDLE_MASK.fetch_or(1 << c, Ordering::SeqCst);
    crate::smp::bkl_unlock();
    // SAFETY: wfi is a hint; the pending timer or SGI that ends it is acknowledged below.
    unsafe {
        core::arch::asm!("wfi", options(nomem, nostack));
    }
    crate::irq::on_irq(1);
    crate::smp::bkl_lock();
    IDLE_MASK.fetch_and(!(1u64 << c), Ordering::SeqCst);
}

/// The next task for core `c` (lock held on entry and on return): `Ok(i)`, or `Err(ok)` when the core should leave the layer (every task is done, `ok`, or the run failed).
fn next_task(c: usize) -> Result<usize, bool> {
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
            puts("A32-USER no runnable task while some are unfinished (deadlock)\n");
            ABORT.store(true, Ordering::SeqCst);
            return Err(false);
        }
        if mrs_cntpct() > DEADLINE.load(Ordering::SeqCst) {
            if !ABORT.swap(true, Ordering::SeqCst) {
                puts("A32-USER the run exceeded its time budget (a task never finished)\n");
            }
            return Err(false);
        }
        idle_wait(c);
    }
}

/// End this core's part of the run (lock held on entry, released here): the timer stops, the user slot goes back to the kernel's own block, and the saved kernel context of THIS core is
/// restored (`a32_user_return` returns from `a32_user_run`).
#[allow(unsafe_code)]
fn finish(ok: bool) -> ! {
    if !ok {
        ABORT.store(true, Ordering::SeqCst);
    }
    if !SMP_MODE.load(Ordering::SeqCst) {
        ACTIVE.store(false, Ordering::SeqCst);
        // SAFETY: the single-core run; the ending is recorded before the kernel context is restored.
        unsafe {
            ENDED = Some(ok);
        }
    }
    crate::irq::timer_stop();
    // the kernel's own root again (ASID 0): the shared map's user slot was never changed, it is still the kernel's own read-write no-execute 2 MiB block
    crate::mmu::set_root(crate::mmu::core_root_pa(), 0);
    crate::smp::bkl_unlock();
    // SAFETY: restores the kernel state `a32_user_run` saved for this core and returns from it.
    unsafe { a32_user_return(u32::from(ok)) }
}

/// Every exception taken from user mode while the user layer runs, on whichever core: take the big lock, save the task, handle the cause, choose the next task, and load it into the frame the
/// vector stub is about to return through.
pub fn on_lower(f: &mut Frame) {
    let c = core_no();
    crate::smp::bkl_lock();
    if ABORT.load(Ordering::SeqCst) {
        finish(false);
    }
    if mrs_cntpct() > DEADLINE.load(Ordering::SeqCst) {
        if !ABORT.swap(true, Ordering::SeqCst) {
            puts("A32-USER the run exceeded its time budget (a task never finished)\n");
        }
        finish(false);
    }
    let i = cur(c);
    // the table must say this task is running on THIS core; if another core owns it, the task was running on two cores at once
    if tasks()[i].on_core != c {
        OWNER_MISMATCH.fetch_add(1, Ordering::SeqCst);
    }
    save(i, f);
    let switch;
    match f.index {
        crate::V_SVC => {
            switch = gate(c, i, f);
        }
        crate::V_PABT | crate::V_DABT => {
            switch = lower_fault(i, f);
        }
        crate::V_IRQ => {
            let before = crate::irq::core_ticks(c);
            crate::irq::on_irq(0);
            // a timer tick ends the slice; an SGI (the wake-up signal) does not
            switch = crate::irq::core_ticks(c) != before;
        }
        _ => {
            puts("A32-USER unexpected exception from user mode\n");
            tasks()[i].state = State::Exited(0xDEAD);
            switch = true;
        }
    }
    if !switch && tasks()[i].state == State::Runnable {
        // stay on this task; the frame already holds its (possibly updated) registers
        wake_idlers(c);
        crate::smp::bkl_unlock();
        return;
    }
    release_task(i, c);
    match next_task(c) {
        Ok(n) => load(n, f, c),
        Err(ok) => finish(ok),
    }
    wake_idlers(c);
    crate::smp::bkl_unlock();
}

/// Run this core's share of the user layer: arm its timer, take the lock, wait for a task, load it, and enter user mode. Returns when this core's part is over (every task done, or the run
/// failed); `true` if it ended well. The boot core calls it for the single-core run; every core calls it for the multi-core run.
#[allow(unsafe_code)]
pub fn hart_run(freq: u64) -> bool {
    let c = core_no();
    crate::irq::irq_disable();
    crate::irq::timer_start(freq, 5);
    crate::smp::bkl_lock();
    match next_task(c) {
        Err(ok) => {
            crate::irq::timer_stop();
            crate::smp::bkl_unlock();
            ok
        }
        Ok(n) => {
            // SAFETY: FIRST[c] is the frame `a32_user_run` copies, written here and read by the entry routine only, on this core.
            let fr = unsafe { &mut (*core::ptr::addr_of_mut!(FIRST))[c] };
            load(n, fr, c);
            crate::smp::bkl_unlock();
            // SAFETY: enters user mode through the saved-context routine above; it returns when this core's part ends (a32_user_return, called from `finish`).
            unsafe { a32_user_run(fr as *const Frame) != 0 }
        }
    }
}

// ───────────────────────────── the scenarios ─────────────────────────────

fn report(name: &str, ok: bool, fails: &mut u32) {
    puts(name);
    if ok {
        puts(" PASS\n");
    } else {
        puts(" FAIL\n");
        *fails += 1;
    }
}

/// A kernel word the faulting tasks aim at: it must survive the run unchanged.
const SENTINEL_PA: u64 = 0x4F80_0000;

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

/// Reset the run state, build a fresh kernel and spawn the tasks; `rolls` roll-callers are added (0 for the single-core run).
#[allow(unsafe_code)]
#[allow(deprecated)]
fn setup(seed: [u8; 64], rolls: usize) -> Roles {
    // SAFETY: the boot core, before any task runs.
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
    ROOTS_OK.store(0, Ordering::SeqCst);
    ROOTS_BAD.store(0, Ordering::SeqCst);
    SWITCHES.store(0, Ordering::SeqCst);
    GATE_CALLS.store(0, Ordering::SeqCst);
    for c in 0..MAXC {
        set_cur(c, 0);
        GATES_BY_CORE[c].store(0, Ordering::SeqCst);
        ENTRIES_BY_CORE[c].store(0, Ordering::SeqCst);
    }
    for c in [&ENTERED_MASK, &IDLE_MASK, &IDLE_WAKES, &DOUBLE_RUN, &OWNER_MISMATCH] {
        c.store(0, Ordering::SeqCst);
    }
    ABORT.store(false, Ordering::SeqCst);
    // a recycled address space is cleaned BY ASID (not by a full flush), then the allocator starts over (generation 1: every core still flushes once before its first use)
    for t in tasks().iter() {
        if let Some(a) = t.asid {
            crate::mmu::tlb_flush_asid(a.asid);
            ASID_FLUSHES.fetch_add(1, Ordering::SeqCst);
        }
    }
    *alloc() = AsidAlloc::with_limit(u16::try_from(POOL_LIMIT.load(Ordering::SeqCst)).unwrap_or(255));
    ASID_CLASH.store(0, Ordering::SeqCst);
    FULL_FLUSHES.store(0, Ordering::SeqCst);
    ROOT_SWITCHES.store(0, Ordering::SeqCst);
    for t in tasks().iter_mut() {
        *t = EMPTY_TASK;
    }
    phys_write_u64(SENTINEL_PA, 0x5EC0_FEED_1234_ABCD);
    let ping = spawn(Prog::Ping, 0, 0);
    let pong = spawn(Prog::Pong, 0, 0);
    let store = spawn(Prog::Store, 0, SENTINEL_PA as u32);
    let exec = spawn(Prog::Exec, DATA_VA, 0);
    let nocap = spawn(Prog::NoCap, 0, 0);
    let hog = spawn(Prog::Hog, 0x4806, 0);
    let sup = spawn(Prog::Super, 0, 0);
    let mut roll = [0usize; 4];
    for r in roll.iter_mut().take(rolls) {
        *r = spawn(Prog::Roll, 0x5011, 0);
    }
    // HEAPROW-INBOX-1c: judged where the run's own failures are counted (read by the run that called `setup`)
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

/// Run the user-task scenario and judge it (ONE core: the boot core; the same layer the multi-core run uses, with one core). Returns the number of failed checks.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64) -> u32 {
    let mut fails = 0u32;
    crate::set_scenario("user::tasks");
    SMP_MODE.store(false, Ordering::SeqCst);
    let r = setup(crate::authority::authority512(b"synt.aarch32.user.tasks.0001"), 0);
    report("A32-TEST user-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds all seven)", SETUP_HEAP_ROWS.load(Ordering::SeqCst) == 0, &mut fails);
    DEADLINE.store(mrs_cntpct() + BUDGET_SECS_ONE * freq, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    crate::irq::gic_init();
    let _ = hart_run(freq);
    #[allow(unsafe_code)]
    // SAFETY: single core, after the run.
    let ended = unsafe { ENDED };
    let (sw, gc) = (SWITCHES.load(Ordering::SeqCst), GATE_CALLS.load(Ordering::SeqCst));
    puts("A32-USER run ended=");
    puts(if ended == Some(true) { "all-exited" } else { "FAILED" });
    puts(" switches=");
    put_dec(sw);
    puts(" gate-calls=");
    put_dec(gc);
    puts("\n");
    let (a, b, c, x, d, h, s) = (r.ping, r.pong, r.store, r.exec, r.nocap, r.hog, r.sup);
    let st = status;
    report("A32-TEST user-run-completed-every-task-exited", ended == Some(true), &mut fails);
    report("A32-TEST user-ipc-ping-pong-over-capability-slots (sum 515) with callee-saved registers intact across every switch", st(a) == Some(515) && st(b) == Some(5), &mut fails);
    report("A32-TEST user-store-to-kernel-page-faults-in-user-mode-the-supervisor-answers-42-and-the-kernel-word-is-unchanged", st(c) == Some(42) && phys_read_u64(SENTINEL_PA) == 0x5EC0_FEED_1234_ABCD, &mut fails);
    report("A32-TEST user-fetch-from-its-data-page-faults-the-supervisor-answers-43", st(x) == Some(43), &mut fails);
    report("A32-TEST user-task-without-a-capability-is-refused-by-the-gate", st(d) == Some(1), &mut fails);
    let hog_count = phys_read_u64(code_pa(h) + 0x1008);
    report("A32-TEST user-hog-that-never-yields-is-preempted-by-the-timer-and-the-others-finish", st(h) == Some(0) && hog_count > 0 && st(a) == Some(515), &mut fails);
    report("A32-TEST user-supervisor-handled-two-faults", st(s) == Some(2), &mut fails);
    // F25c ASIDs U1: every task has a root of its own, and it is the shared map except for the user slot (a root that is the shared map, or one with a second changed entry, is convicted by the same check)
    // F25c ASIDs U2: every task switch installed its own root; the whole TLB was flushed once (this core's first use of generation 1), never per switch; no task ran under a root of another task
    report("A32-TEST task-switch-installs-the-task-root-through-ttbr0-with-no-full-tlb-flush (one flush per core and generation, none per switch)", ROOT_SWITCHES.load(Ordering::SeqCst) == sw && sw > 2 && FULL_FLUSHES.load(Ordering::SeqCst) == 1 && alloc().rollovers() == 0, &mut fails);
    report("A32-TEST every-task-has-its-own-root-that-differs-from-the-shared-map-only-in-the-user-slot", ROOTS_BAD.load(Ordering::SeqCst) == 0 && ROOTS_OK.load(Ordering::SeqCst) == unsafe_nt_count(), &mut fails);
    puts("A32-USER hog-counter=");
    put_dec(hog_count);
    puts("\n");
    fails + asid_rollover(freq)
}

/// F25c ASIDs U3: the same user tasks, all at the SAME virtual addresses, run with an ASID pool of 3 so the generation counter rolls over again and again. They must still be isolated (every task
/// exits with its own status), no two live tasks may ever share an ASID of a generation, and every generation must have been preceded by a full TLB flush on this core.
/// VM strength: QEMU TCG flushes its software TLB whenever TTBR0 is written, so a stale ASID-tagged hit cannot show up in the VM; the checks therefore judge the allocator's decisions and the flushes
/// the image actually issued, and the plants break exactly those (`plant_asid_reuse`, `plant_asid_no_flush`).
#[allow(deprecated)]
fn asid_rollover(freq: u64) -> u32 {
    let mut fails = 0u32;
    crate::set_scenario("user::asid-rollover");
    SMP_MODE.store(false, Ordering::SeqCst);
    POOL_LIMIT.store(3, Ordering::SeqCst);
    let r = setup(crate::authority::authority512(b"synt.aarch32.user.asid.roll.0001"), 0);
    POOL_LIMIT.store(255, Ordering::SeqCst);
    DEADLINE.store(mrs_cntpct() + BUDGET_SECS_ONE * freq, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    crate::irq::gic_init();
    let _ = hart_run(freq);
    #[allow(unsafe_code)]
    // SAFETY: single core, after the run.
    let ended = unsafe { ENDED };
    let st = status;
    let (a, b, c, x, d, h, s) = (r.ping, r.pong, r.store, r.exec, r.nocap, r.hog, r.sup);
    let hog_count = phys_read_u64(code_pa(h) + 0x1008);
    let (gens, rolls, flushes, clash) = (u64::from(alloc().generation()), u64::from(alloc().rollovers()), FULL_FLUSHES.load(Ordering::SeqCst), ASID_CLASH.load(Ordering::SeqCst));
    puts("A32-USER asid pool=3 generations=");
    put_dec(gens);
    puts(" rollovers=");
    put_dec(rolls);
    puts(" full-flushes=");
    put_dec(flushes);
    puts(" clashes=");
    put_dec(clash);
    puts("\n");
    report("A32-TEST asid-pool-of-3-rolled-over-more-than-once-under-seven-tasks", ended == Some(true) && rolls >= 2, &mut fails);
    report(
        "A32-TEST asid-rollover-keeps-tasks-at-the-same-virtual-addresses-isolated (every task exited with its own status, the kernel word unchanged)",
        st(a) == Some(515)
            && st(b) == Some(5)
            && st(c) == Some(42)
            && phys_read_u64(SENTINEL_PA) == 0x5EC0_FEED_1234_ABCD
            && st(x) == Some(43)
            && st(d) == Some(1)
            && st(h) == Some(0)
            && hog_count > 0
            && st(s) == Some(2),
        &mut fails,
    );
    report("A32-TEST asid-no-two-live-tasks-share-an-asid-of-one-generation (checked at every switch)", ended == Some(true) && clash == 0, &mut fails);
    report("A32-TEST asid-every-generation-is-preceded-by-a-full-tlb-flush-on-the-core (flushes == generations)", ended == Some(true) && flushes == gens, &mut fails);
    fails
}

static mut SMP_ROLES: Option<Roles> = None;

/// Prepare the multi-core run (boot core, before the other cores are released): a fresh kernel, the seven programs of the single-core run and four roll-callers, the run state reset, the deadline set.
#[allow(unsafe_code)]
pub fn smp_prepare(freq: u64) -> bool {
    crate::set_scenario("user::smp");
    SMP_MODE.store(true, Ordering::SeqCst);
    let r = setup(crate::authority::authority512(b"synt.aarch32.user.smp.run.0001"), 4);
    // SAFETY: the boot core, before the other cores are released.
    unsafe {
        SMP_ROLES = Some(r);
    }
    DEADLINE.store(mrs_cntpct() + BUDGET_SECS_SMP * freq, Ordering::SeqCst);
    ACTIVE.store(true, Ordering::SeqCst);
    true
}

/// Judge the multi-core run (boot core, after every core has returned from `hart_run`, or the wait timed out: `returned` false). Returns the number of failed checks.
#[allow(unsafe_code)]
pub fn smp_judge(returned: bool) -> u32 {
    let mut fails = 0u32;
    ACTIVE.store(false, Ordering::SeqCst);
    SMP_MODE.store(false, Ordering::SeqCst);
    // SAFETY: after the run: every core has left the layer (or the run was abandoned and the cores are being stopped); nothing writes the table.
    let r = unsafe { (*core::ptr::addr_of!(SMP_ROLES)).as_ref() };
    let Some(r) = r else {
        report("A32-TEST smp-user-tasks-run-on-every-core (the run was never prepared)", false, &mut fails);
        return fails;
    };
    report("A32-TEST smp-user-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the seven and the four roll-callers)", SETUP_HEAP_ROWS.load(Ordering::SeqCst) == 0, &mut fails);
    crate::arena::close(Some(&*kern()), "kern", USR_BOOT_TASKS);
    let ntasks = 7 + r.rolls;
    let mask = ENTERED_MASK.load(Ordering::SeqCst);
    let (sw, gc) = (SWITCHES.load(Ordering::SeqCst), GATE_CALLS.load(Ordering::SeqCst));
    puts("A32-USER-SMP tasks=");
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
    puts("A32-USER-SMP per-core loads=");
    for c in 0..MAXC {
        put_dec(ENTRIES_BY_CORE[c].load(Ordering::SeqCst));
        puts(" ");
    }
    puts("svc-from-user-code=");
    for c in 0..MAXC {
        put_dec(GATES_BY_CORE[c].load(Ordering::SeqCst));
        puts(" ");
    }
    puts("idle-wake-sgis=");
    put_dec(IDLE_WAKES.load(Ordering::SeqCst));
    puts("\n");
    let on_all = (0..MAXC).all(|c| ENTRIES_BY_CORE[c].load(Ordering::SeqCst) > 0 && GATES_BY_CORE[c].load(Ordering::SeqCst) > 0) && mask & 0xF == 0xF;
    report("A32-TEST smp-user-tasks-run-on-every-core (each of the 4 cores loaded a user task and handled svc calls from user code)", returned && on_all, &mut fails);
    let (dr, om) = (DOUBLE_RUN.load(Ordering::SeqCst), OWNER_MISMATCH.load(Ordering::SeqCst));
    puts("A32-USER-SMP task-on-two-cores: loaded-while-running-elsewhere=");
    put_dec(dr);
    puts(" trapped-on-a-core-that-is-not-the-owner=");
    put_dec(om);
    puts("\n");
    report("A32-TEST smp-a-task-never-runs-on-two-cores-at-once (no task was loaded while another core ran it, and every trap came from the core the table named as its owner)", returned && sw > 0 && dr == 0 && om == 0, &mut fails);
    // F25c ASIDs U2 on 4 cores: each core flushed its TLB once (its first switch in generation 1), the 100s of switches flushed nothing, and no generation rolled over
    report(
        "A32-TEST smp-task-switches-on-4-cores-flush-no-tlb-beyond-one-per-core (ASID generation never rolled over)",
        returned && ROOT_SWITCHES.load(Ordering::SeqCst) == sw && FULL_FLUSHES.load(Ordering::SeqCst) <= 4 && alloc().rollovers() == 0,
        &mut fails,
    );
    let st = status;
    let rolls_ok = r.roll.iter().take(r.rolls).all(|&i| st(i) == Some(0));
    let hog_count = phys_read_u64(code_pa(r.hog) + 0x1008);
    puts("A32-USER-SMP hog-counter=");
    put_dec(hog_count);
    puts("\n");
    report(
        "A32-TEST smp-user-run-every-task-exited-with-its-expected-status (ping/pong sum 515 across cores, fault answers 42 and 43, capability refusal, preempted hog, two supervisor replies, four roll-callers)",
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
    fails
}
