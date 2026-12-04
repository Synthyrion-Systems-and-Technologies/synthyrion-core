// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — task control block (`synthyrion_task`).
//!
//! The BOM names PCB/TCB as **absent** and "needed for the real context switch": `microkernel` already
//! *schedules* by task id (runnable / weight / stride `pass`) but holds **no register state**, so the
//! scheduler picks and nothing switches. This crate is that missing state — the [`RegisterFile`] a context
//! switch saves and restores, plus the task's stacks, address space (CR3), and lifecycle. Keyed by the same
//! `u64` id the microkernel schedules, so the two compose without duplication.
//!
//! Pure **safe Rust** (`#![forbid(unsafe_code)]`): this crate is the *data*. The `asm!` that actually writes
//! these registers into the CPU is the context-switch routine in `synthyrion_hal_arch` — the one place allowed `unsafe`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// **THE ADMISSION TOKEN, RE-EXPORTED.** [`spawn_admitted`](TaskTable::spawn_admitted) demands an
/// `&synthyrion_appreg::Admitted`, so every caller needed a *direct* `synthyrion_appreg` dependency just to name
/// the type — and that cost was not academic: it is the reason a real call site declined to migrate.
/// `synthyrion_sched_rt/tests/grouping.rs` retained the ungated `spawn` with, in its own words, *"the gated
/// `spawn_admitted` would mean an `synthyrion_appreg::Admitted` and a new dependency for a scheduling
/// fixture"*.
///
/// **A gate whose token is harder to name than the ungated primitive is a gate that loses on
/// ergonomics.** `synthyrion_appreg` is already a hard dependency of this crate, so re-exporting the token
/// beside the function that demands it costs nothing and removes that stated obstacle: any crate that
/// can call `spawn_admitted` can now also name the type it takes.
///
/// This does not weaken anything. `Admitted` still has a private field and no public constructor;
/// re-exporting a name is not handing out a value.
pub use synthyrion_appreg::Admitted;

/// A task's saved CPU state on x86_64 — exactly what `synthyrion_hal_arch`'s switch pushes/pops. All fields are the
/// register's raw value; a live task's are meaningless while it runs (they're only current while suspended).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegisterFile {
    pub r15: u64, pub r14: u64, pub r13: u64, pub r12: u64,
    pub r11: u64, pub r10: u64, pub r9: u64, pub r8: u64,
    pub rbp: u64, pub rdi: u64, pub rsi: u64, pub rdx: u64,
    pub rcx: u64, pub rbx: u64, pub rax: u64,
    pub rip: u64,     // instruction pointer — where the task resumes
    pub rflags: u64,  // flags (IF etc.)
    pub rsp: u64,     // stack pointer
    pub cr3: u64,     // address-space root (page-table physical base)
}

impl RegisterFile {
    /// Initial state for a fresh kernel task: begin at `entry`, on `stack_top`, in address space `cr3`, with
    /// interrupts enabled (RFLAGS.IF=1, plus the always-set reserved bit 1 => 0x202).
    pub fn new_kernel(entry: u64, stack_top: u64, cr3: u64) -> Self {
        RegisterFile { rip: entry, rsp: stack_top, rflags: 0x202, cr3, ..Default::default() }
    }

    /// The names of the 15 general-purpose registers **in the exact order `synthyrion_hal`'s interrupt and
    /// syscall stubs pop them** (`pop r15 … pop rax`). Index `i` here names [`gp_frame`](Self::gp_frame)`[i]`.
    ///
    /// This is a *contract*, not decoration: the stub's `push` sequence and this array are two
    /// statements of one frame layout, and a divergence between them is a context switch that
    /// restores the wrong register.
    pub const GP_FRAME_ORDER: [&'static str; 15] = [
        "r15", "r14", "r13", "r12", "r11", "r10", "r9", "r8", "rdi", "rsi", "rbp", "rbx", "rdx",
        "rcx", "rax",
    ];

    /// The 15 general-purpose registers as one frame, in [`GP_FRAME_ORDER`](Self::GP_FRAME_ORDER).
    ///
    /// # 🚨 WHY EVERY FIELD IS NAMED HERE RATHER THAN A SUBSET
    ///
    /// `unwired` measured on 2026-09-09 that `r15`, `r11`, `rbp` and `rcx` were **dereferenced by
    /// nothing in the tree** — and the other eleven escaped only because their identifiers happen to
    /// appear after a `.` in unrelated crates (`synthyrion_elf`'s code generator names `.rax`, `.rdx`).
    /// The honest measurement was that **`RegisterFile` had no consumer at all**: outside this file
    /// the type is not named once, and the only field touched anywhere is `regs.cr3`, twice, on the
    /// parking path.
    ///
    /// That is the recorded shape of `[[ring3-chose-a-kernel-pointer]]` — *"the syscall return path
    /// restored NO callee-saved registers, so ring 0 stored through a ring-3-chosen `rbx`"*. A saved
    /// register file that nothing reads is a return path that restores nothing, stated as a data
    /// structure. Naming all fifteen in one place means **removing a register from the switch is a
    /// compile error here**, not a silent omission.
    pub fn gp_frame(&self) -> [u64; 15] {
        [
            self.r15, self.r14, self.r13, self.r12, self.r11, self.r10, self.r9, self.r8, self.rdi,
            self.rsi, self.rbp, self.rbx, self.rdx, self.rcx, self.rax,
        ]
    }
}

/// Why a task must not be resumed onto a CPU.
///
/// Every variant is a state a `TaskTable` can actually hold, so every one is drivable from a test —
/// this is the [[verdict-unreachable-through-its-own-inputs]] rule applied to the resume decision:
/// the judgement is a pure function of the `Task`, not an `if` buried inside the switch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResumeRefusal {
    /// Parked by [`TaskTable::spawn_admitted`] and not yet given a [`synthyrion_sandbox::Placement`].
    AwaitingPlacement,
    /// `rip == 0` — resuming would jump to the null page.
    NoEntryPoint,
    /// `rsp == 0` — resuming would push onto the null page.
    NoStack,
    /// A task with a user stack whose resume stack pointer IS the kernel stack. Ring 3 would run on
    /// the kernel's own stack, which is the privilege boundary being the same memory as the thing it
    /// separates.
    Ring3OnKernelStack,
    /// A task with a user stack is being resumed while a general-purpose register still holds a
    /// **kernel** stack address. Named register, so the report says which one.
    ///
    /// This is `[[ring3-chose-a-kernel-pointer]]` in the outbound direction: the inbound bug let ring
    /// 3 choose a pointer ring 0 stored through; this one hands ring 3 a kernel pointer it never had
    /// to guess. Both are the frame not being scrubbed across the boundary.
    KernelPointerInGpFrame(&'static str),
}

impl ResumeRefusal {
    /// A one-line explanation. `no_std`-safe: a `&'static str`, never a formatted `String`.
    pub fn why(self) -> &'static str {
        match self {
            ResumeRefusal::AwaitingPlacement => {
                "parked awaiting a sandbox placement; `place` with a `Placement` is the only exit"
            }
            ResumeRefusal::NoEntryPoint => "rip is 0 — resuming would jump to the null page",
            ResumeRefusal::NoStack => "rsp is 0 — resuming would push onto the null page",
            ResumeRefusal::Ring3OnKernelStack => {
                "a ring-3 task would resume on the KERNEL stack — the boundary and the thing it \
                 separates would be the same memory"
            }
            ResumeRefusal::KernelPointerInGpFrame(_) => {
                "a general-purpose register still holds a kernel stack address across a ring-3 \
                 resume — the frame was not scrubbed"
            }
        }
    }
}

/// Lifecycle state of a task.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    New,
    Ready,
    Running,
    Blocked,
    Zombie,
}

/// A task control block.
#[derive(Clone, Debug)]
pub struct Task {
    pub id: u64,
    pub state: TaskState,
    pub regs: RegisterFile,
    pub kernel_stack_top: u64,
    pub user_stack_top: u64, // 0 for a kernel-only task
    pub address_space: u64,  // CR3
    pub exit_code: Option<i32>,
    /// Whether the admission gate said this task's artifact must be confined.
    ///
    /// Set only by [`TaskTable::spawn_admitted`] from the `Admitted` record. Defaults to `false` for
    /// [`TaskTable::spawn`], which is the kernel-internal path for SYNTHYRION's own already-measured entry
    /// points — the field records what the gate decided, and the gate deciding nothing is not the same
    /// as it deciding "unconfined".
    pub requires_sandbox: bool,
    /// **THE ENFORCEMENT of `requires_sandbox`** (G-B, `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §3.7).
    ///
    /// Until 2026-08-05 the field above was written by everything and read at the point of execution
    /// by nothing — a confined task was created at a caller-chosen `cr3`, schedulable immediately, no
    /// `SessionBox` involved. Now a confined spawn is PARKED: this flag is set, `cr3` is zeroed, and
    /// while it stands [`TaskTable::transition`] refuses every edge and [`TaskTable::ready_ids`] never
    /// lists the task. The only exit is [`TaskTable::place`], which demands an
    /// `&synthyrion_sandbox::Placement` — a token with private fields mintable only from a live, un-scrubbed
    /// `SessionBox` — and runs the task in the BOX's address space, not the caller's.
    ///
    /// **Private on purpose.** Every other field here is `pub` because the kernel's context switch
    /// must write registers through [`TaskTable::get_mut`]. This one is private so that same
    /// `&mut Task` cannot clear the parking: outside this crate, un-parking without a `Placement` is
    /// not a forbidden action but an unwritable one. (Residue, recorded: `state` remains `pub`, so a
    /// `get_mut` caller can still forge `state = Ready` by field write — `ready_ids` additionally
    /// filters on this flag to blunt exactly that, and `cr3 = 0` means even a forged state has no
    /// address space to run in.)
    awaiting_placement: bool,
}

impl Task {
    /// **THE RESUME VERDICT. Pure over the task**, so every branch is drivable from a literal `Task`
    /// and no violation has to be smuggled in through the scheduler to be tested.
    ///
    /// `None` means this task may be put on a CPU. Anything else names the reason it may not.
    ///
    /// # What this made load-bearing
    ///
    /// `kernel_stack_top` and `user_stack_top` were written by [`TaskTable::spawn`] and **read by
    /// nothing** — `unwired` measured both at two occurrences in one file, which is a declaration and
    /// a write. A task control block whose stacks are never consulted is a TCB the switch does not
    /// consult, and "which stack does ring 3 resume on" is not a question a kernel may leave to
    /// whoever wrote the caller.
    pub fn resume_refusal(&self) -> Option<ResumeRefusal> {
        if self.awaiting_placement {
            return Some(ResumeRefusal::AwaitingPlacement);
        }
        if self.regs.rip == 0 {
            return Some(ResumeRefusal::NoEntryPoint);
        }
        if self.regs.rsp == 0 {
            return Some(ResumeRefusal::NoStack);
        }
        // A task with no user stack is kernel-only: ring 0 on the kernel stack is correct, and the
        // two checks below would convict every kernel task. The DISCRIMINATOR is the ring, and it is
        // read from the task rather than assumed — [[confinement-is-two-questions-not-one]].
        if self.user_stack_top == 0 {
            return None;
        }
        if self.regs.rsp == self.kernel_stack_top {
            return Some(ResumeRefusal::Ring3OnKernelStack);
        }
        // Every general-purpose register, by name, against the kernel stack this task owns. The zip
        // is over `GP_FRAME_ORDER` so the report can say WHICH register — a refusal that will not
        // name its subject is a refusal nobody can act on.
        for (name, value) in
            RegisterFile::GP_FRAME_ORDER.iter().zip(self.regs.gp_frame().iter())
        {
            if *value == self.kernel_stack_top {
                return Some(ResumeRefusal::KernelPointerInGpFrame(name));
            }
        }
        None
    }
}

/// Which lifecycle edges are legal. Everything else is rejected — an invalid transition is a kernel bug and
/// must not silently corrupt state.
fn legal(from: TaskState, to: TaskState) -> bool {
    use TaskState::*;
    matches!(
        (from, to),
        (New, Ready)
            | (Ready, Running)
            | (Running, Ready)
            | (Running, Blocked)
            | (Running, Zombie)
            | (Blocked, Ready)
    )
}

/// The kernel's table of tasks, keyed by id (shared id-space with the microkernel scheduler).
#[derive(Default)]
pub struct TaskTable {
    tasks: BTreeMap<u64, Task>,
    next_id: u64,
}

impl TaskTable {
    pub fn new() -> Self {
        TaskTable { tasks: BTreeMap::new(), next_id: 0 }
    }

    /// **THE ADMITTED SPAWN.** Create a task that will begin executing at `entry`, requiring proof that
    /// the admission gate returned a *runnable* disposition for it.
    ///
    /// # Why this exists alongside [`spawn`](Self::spawn) rather than replacing it
    ///
    /// `spawn` sets `rip = entry` and hands the id to the scheduler. That is the moment foreign code
    /// becomes the instruction pointer, and it consulted nothing: the admission gate could refuse an
    /// artifact and this function would still start it. The gate was unforgeable and load-bearing on the
    /// *residency* path (`synthyrion_appreg::request`), and simply not on the path in this file.
    ///
    /// The guard is the `&Admitted` **parameter**, not an `if` in the body. `Admitted` has a private
    /// field and no public constructor (see [`synthyrion_appreg::Admitted`]); since 2026-09-13 the only way to
    /// hold one is `Admitted::from_grant(synthyrion_admit::AdmissionGrant)`, and only the admission gate mints a
    /// grant, only for a disposition that runs. (The `from_disposition(runs, requires_sandbox)` and
    /// `cfg`-gated boot constructor this sentence used to name are gone: both minted from nothing.) So a caller that cannot prove admission
    /// cannot call this function *at all* — the requirement is discharged by the type checker rather
    /// than remembered by a programmer, and a refusal is a value that does not exist rather than a
    /// branch someone can forget to write.
    ///
    /// `spawn` is retained and unchanged: it is the kernel-internal constructor for tasks whose entry
    /// point is SYNTHYRION's own code already measured by the boot chain (idle task, per-CPU workers), and
    /// deleting it would break every caller that legitimately has no artifact to admit.
    ///
    /// Returns the new task id. There is no failure path here, because failure is unrepresentable: a
    /// caller holding an `&Admitted` is holding the gate's own affirmative answer.
    ///
    /// # A CONFINED admission is PARKED, not started (G-B, 2026-08-05)
    ///
    /// If `admitted.requires_sandbox()`, the task is created **awaiting placement**: `cr3` is forced
    /// to 0 (the caller-chosen address space is discarded — running confined bytes in an arbitrary
    /// space was the hole), no lifecycle transition is legal, and the scheduler never sees the id.
    /// It becomes runnable only through [`place`](Self::place), whose `&synthyrion_sandbox::Placement`
    /// argument can only be minted from a live `SessionBox`. Before this, `requires_sandbox` was
    /// recorded here and enforced by nothing at the point of execution — the admission gate's whole
    /// output was a field, not a boundary.
    pub fn spawn_admitted(
        &mut self,
        admitted: &synthyrion_appreg::Admitted,
        entry: u64,
        kernel_stack_top: u64,
        cr3: u64,
    ) -> u64 {
        #[allow(deprecated)] // the gated form IS the replacement; it must still call the primitive.
        let id = self.spawn(entry, kernel_stack_top, cr3);
        // The disposition's confinement bit is retained on the task, so a later stage cannot lose track
        // of whether this task owed the sandbox. Recording it here rather than re-deriving it later is
        // the difference between confinement being a property of the task and a property of whoever
        // remembers to look it up.
        if let Some(t) = self.tasks.get_mut(&id) {
            t.requires_sandbox = admitted.requires_sandbox();
            if t.requires_sandbox {
                // PARK. The address space the caller passed is the caller's choice, and a confined
                // artifact does not run where the caller chooses — it runs where a SessionBox is.
                t.awaiting_placement = true;
                t.regs.cr3 = 0;
                t.address_space = 0;
            }
        }
        id
    }

    /// **THE ONLY EXIT FROM PARKING.** Bind a confined task to a live sandbox and make it runnable.
    ///
    /// The `&synthyrion_sandbox::Placement` parameter is the enforcement: private fields, no public
    /// constructor, minted only by `SessionBox::placement()` on an un-scrubbed box. A caller without
    /// a live box cannot produce the argument, so "run a confined task outside a sandbox" is not a
    /// branch that can be taken. The task's address space becomes the **box's** — not restored to
    /// the one the spawner chose.
    ///
    /// Returns `false` if the task is unknown or was not awaiting placement (placing an unconfined
    /// task is a no-op refusal, not an error path that could be leaned on).
    pub fn place(&mut self, id: u64, placement: &synthyrion_sandbox::Placement) -> bool {
        match self.tasks.get_mut(&id) {
            Some(t) if t.awaiting_placement => {
                t.regs.cr3 = placement.aspace_root();
                t.address_space = placement.aspace_root();
                t.awaiting_placement = false;
                true
            }
            _ => false,
        }
    }

    /// Create a task (state `New`) that will begin at `entry` on `kernel_stack_top` in address space `cr3`.
    ///
    /// **Unadmitted.** See [`spawn_admitted`](Self::spawn_admitted) for the gated entry point that any
    /// caller starting a *foreign* artifact must use.
    ///
    /// # M-3 SWEEP COMPLETE (2026-08-17) — WHO STILL CALLS THIS, AND WHY
    ///
    /// The workspace was swept and re-measured: **`cargo check --workspace --all-targets` went from 76
    /// `use of deprecated` warnings to 0.** The important half of that measurement is not the zero:
    ///
    /// **Not one of the 76 was in shipping code.** Every site was a test — 57 under `tests/`, 19 inside
    /// `#[cfg(test)] mod tests`. The gate had *already* been closed everywhere it bears on the TCB; what
    /// remained was fixtures reaching around it, which is how a closed gate reopens.
    ///
    /// The remaining callers of this function, in full:
    ///
    /// * **This crate's own `#[cfg(test)] mod tests`** — the only coverage `spawn` itself still has, now
    ///   that every `tests/` caller uses `spawn_admitted`. Retained under a module-scoped
    ///   `#[allow(deprecated)]` that names this reason. `spawn` is not deleted: move-and-supersede.
    /// * **`boot_uefi/src/main.rs`** (a SEPARATE workspace with its own `Cargo.lock`, so it needs its own
    ///   build to verify) — four sites, each already carrying an `#[allow(deprecated)]` naming the reason.
    ///   These are the genuine article: the loader's own boot self-test and ring-3 demonstration tasks,
    ///   first-party code with no artifact behind them and therefore no `Admitted` to forward.
    ///
    /// **A retention that was retired.** `synthyrion_sched_rt/tests/grouping.rs` had claimed its fixture tasks
    /// were "kernel-internal RT tasks whose entry point is SYNTHYRION's own boot-measured code". They were not:
    /// the entry was the literal `0x1000`, chosen by the fixture, measured by nothing. Its other stated
    /// reason — that the gated form "would mean a new dependency" — was a real cost, and was removed
    /// rather than argued around by re-exporting [`Admitted`] from this crate. **A gate harder to reach
    /// than the primitive it supersedes loses on ergonomics, and that call site was the evidence.**
    #[deprecated(
        since = "0.0.1",
        note = "M-3 (Phase 10 §9): the admission gate was opt-in — a gated sibling beside an ungated \
                original is not a gate. Use `spawn_admitted(&Admitted, entry, kernel_stack_top, cr3)`. \
                Retained for kernel-internal tasks whose entry point is SYNTHYRION's own boot-measured code."
    )]
    // synthyrion-mediation: argued -- superseded by spawn_admitted(&Admitted, entry, kernel_stack_top, cr3), which is the sanctioned entry point and which CALLS this primitive; gating the primitive too would make the gated form recursive, and #[deprecated] warns every remaining caller at compile time
    pub fn spawn(&mut self, entry: u64, kernel_stack_top: u64, cr3: u64) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.tasks.insert(id, Task {
            id,
            state: TaskState::New,
            regs: RegisterFile::new_kernel(entry, kernel_stack_top, cr3),
            kernel_stack_top,
            user_stack_top: 0,
            address_space: cr3,
            exit_code: None,
            requires_sandbox: false,
            awaiting_placement: false,
        });
        id
    }

    /// Whether `id` is parked awaiting a sandbox placement (readable so the parking is observable;
    /// writable only through [`spawn_admitted`](Self::spawn_admitted) and [`place`](Self::place)).
    pub fn awaiting_placement(&self, id: u64) -> bool {
        self.tasks.get(&id).is_some_and(|t| t.awaiting_placement)
    }

    pub fn get(&self, id: u64) -> Option<&Task> {
        self.tasks.get(&id)
    }
    pub fn get_mut(&mut self, id: u64) -> Option<&mut Task> {
        self.tasks.get_mut(&id)
    }
    pub fn len(&self) -> usize {
        self.tasks.len()
    }
    pub fn is_empty(&self) -> bool {
        self.tasks.is_empty()
    }

    /// Attempt a lifecycle transition. Returns `false` (no change) if the task is unknown or the edge illegal.
    ///
    /// **A task awaiting placement has NO legal edges** (G-B): the parking is part of the transition
    /// relation, not a convention. [`place`](Self::place) is the only way out, and it demands the
    /// unforgeable sandbox token.
    ///
    /// # 🚨 THE EDGE INTO `Running` ALSO ASKS [`Task::resume_refusal`]
    ///
    /// Every other edge is a bookkeeping change. `-> Running` is the moment the saved
    /// [`RegisterFile`] becomes the CPU, and until 2026-09-09 nothing on that path read the register
    /// file or either stack — `unwired` found `RegisterFile` named by no file but its own. So the
    /// resume verdict is asked HERE, at the one edge whose meaning is "put this frame on a CPU",
    /// rather than left as an advisory function a switch could forget to call. A refused resume is a
    /// `false` return and **no state change**, exactly like an illegal edge: the task stays where it
    /// was rather than becoming half-started.
    pub fn transition(&mut self, id: u64, to: TaskState) -> bool {
        match self.tasks.get_mut(&id) {
            Some(t) if !t.awaiting_placement && legal(t.state, to) => {
                if to == TaskState::Running && t.resume_refusal().is_some() {
                    return false;
                }
                t.state = to;
                true
            }
            _ => false,
        }
    }

    /// Why `id` may not be resumed, or `None` if it may. Unknown ids report
    /// [`ResumeRefusal::NoEntryPoint`] — an absent task has no entry point, and reporting `None`
    /// ("fine to run") for a task that does not exist would be the quiet answer.
    ///
    /// Public so the refusal is **observable** rather than only enforced: a scheduler that is told
    /// `false` by [`transition`](Self::transition) and cannot find out why is a scheduler whose logs
    /// say a task stopped being picked and never say what for.
    pub fn resume_refusal(&self, id: u64) -> Option<ResumeRefusal> {
        match self.tasks.get(&id) {
            Some(t) => t.resume_refusal(),
            None => Some(ResumeRefusal::NoEntryPoint),
        }
    }

    /// Terminate a task: Running -> Zombie, recording its exit code. Returns false if not Running.
    pub fn exit(&mut self, id: u64, code: i32) -> bool {
        match self.tasks.get_mut(&id) {
            Some(t) if legal(t.state, TaskState::Zombie) => {
                t.state = TaskState::Zombie;
                t.exit_code = Some(code);
                true
            }
            _ => false,
        }
    }

    /// Remove all Zombie tasks (reaped by the reaper). Returns how many were freed.
    pub fn reap(&mut self) -> usize {
        let dead: Vec<u64> = self
            .tasks
            .iter()
            .filter(|(_, t)| t.state == TaskState::Zombie)
            .map(|(id, _)| *id)
            .collect();
        for id in &dead {
            self.tasks.remove(id);
        }
        dead.len()
    }

    /// Ids currently `Ready` (what the scheduler may pick), ascending.
    ///
    /// A task awaiting placement is never listed, even if its `state` field was forged to `Ready`
    /// through [`get_mut`](Self::get_mut) (the field is `pub` for the context switch; the parking
    /// flag is not) — the scheduler's view is filtered on the private flag, so the forgery buys a
    /// state label, not a CPU.
    /// A task the resume verdict refuses is also never listed. Offering the scheduler an id that
    /// [`transition`](Self::transition) will then refuse to run is a live-lock dressed as a queue —
    /// the two answers must be the same answer, so they are the same function.
    pub fn ready_ids(&self) -> Vec<u64> {
        self.tasks
            .iter()
            .filter(|(_, t)| {
                t.state == TaskState::Ready && !t.awaiting_placement && t.resume_refusal().is_none()
            })
            .map(|(id, _)| *id)
            .collect()
    }
}


// ══ THE PREEMPTIVE ROUND-ROBIN POLICY ═══════════════════════════════════════════════════════════════
//
// WHY IT IS HERE AND NOT IN THE KERNEL. `boot_legacy/kernel_legacy/src/main.rs`'s `schedule()` is an
// `extern "C"` symbol the timer ISR calls with a raw stack pointer and whose RETURN VALUE is loaded
// straight into `rsp`. Nothing can put a test in front of it: it is a bare-metal binary with no host
// test target, it decides inline from data it built itself, and getting it wrong switches the CPU onto
// arbitrary memory rather than producing a Rust error. That is the [[verdict-unreachable-through-its-own-inputs]]
// shape exactly — so the DECISION is extracted here, where a test can hand it a violating input, and the
// ISR keeps only the register plumbing that genuinely cannot be tested on a host.
//
// This module is deliberately allocation-free, panic-free and `#[inline]`-able: `schedule()` runs in
// interrupt context, where the `TaskTable` above (a `BTreeMap`) would be a hazard, not a convenience.
// The two layers are not duplicates — `TaskTable` is the *lifecycle*, this is the *tick decision*.
pub mod rr {
    /// **THE PRIVILEGE-BLINDNESS INVARIANT, WRITTEN AS A PARAMETER.**
    ///
    /// `outgoing_cpl` is the privilege level the timer interrupted — 0 for a kernel task, 3 for a
    /// ring-3 process. It is accepted and then IGNORED, and that is the whole point: a scheduler that
    /// declines to preempt ring 3 is a scheduler in which a user process runs to completion, which is
    /// the defect this function exists to make refutable. Because the level is an ARGUMENT, a policy
    /// that consulted it is expressible here — so `tests/rr_policy.rs` can assert, over every level,
    /// that the answer does not move. Had the level not been a parameter the test could not have been
    /// written and the property would have been an unfalsifiable claim in a comment.
    ///
    /// Returns whether this tick must switch tasks: only when preemption is armed and there is more
    /// than one task to rotate between.
    #[inline]
    pub fn preempts(outgoing_cpl: u8, sched_on: bool, task_count: usize) -> bool {
        // `outgoing_cpl` is READ so that removing the parameter is a signature change rather than a
        // silent narrowing, and DISCARDED so that no privilege level can buy a task extra CPU.
        let _ = outgoing_cpl;
        sched_on && task_count >= 2
    }

    /// The next RUNNABLE slot strictly after `cur`, wrapping. `runnable[i] == false` means slot `i` has
    /// exited (or was never seeded) and must be SKIPPED, not merely stepped over: a dead slot's saved
    /// stack pointer still exists and resuming it would re-enter a process that already called exit.
    ///
    /// Falls back to slot 0 when nothing else is runnable. Slot 0 is the resident kernel task
    /// (the shell), which never exits — so this is a fail-safe, not a case the caller must handle.
    /// `count` is clamped to `runnable.len()` so a caller whose task count outran its table cannot
    /// index out of bounds from interrupt context.
    #[inline]
    pub fn next_runnable(cur: usize, count: usize, runnable: &[bool]) -> usize {
        let n = core::cmp::min(count, runnable.len());
        if n == 0 {
            return 0;
        }
        let mut i = cur % n;
        for _ in 0..n {
            i = (i + 1) % n;
            if runnable[i] {
                return i;
            }
        }
        0
    }
}

#[cfg(test)]
// RETAINED, WITH THE REASON NAMED (M-3). These unit tests call the RETAINED ungated `spawn` on
// purpose: after the M-3 sweep migrated every `tests/` call site to `spawn_admitted`, this module is
// **the only remaining coverage of `spawn` itself**. `spawn` is not deleted — move-and-supersede
// forbids that, and the deprecation note retains it for kernel-internal tasks whose entry point is
// SYNTHYRION's own boot-measured code. A retained primitive with zero tests is worse than a deprecated one.
//
// The gated path is NOT left to this module: `tests/admission_proofs.rs` and
// `tests/confinement_enforced.rs` prove the refusal and the parking of a confined admission.
//
// The `allow` is scoped to this test module, so a deprecated `spawn` in NON-test code still warns —
// which is the whole enforcement mechanism and must not be blanketed at crate level.
#[allow(deprecated)]
mod tests {
    use super::*;

    #[test]
    fn spawn_assigns_ascending_ids_in_new_state() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        let b = tt.spawn(0x1000, 0xA000, 0x2000);
        assert_eq!((a, b), (0, 1));
        assert_eq!(tt.get(a).unwrap().state, TaskState::New);
        assert_eq!(tt.len(), 2);
    }

    #[test]
    fn register_file_initialised_for_entry() {
        let rf = RegisterFile::new_kernel(0xDEAD, 0xBEEF000, 0x3000);
        assert_eq!(rf.rip, 0xDEAD);
        assert_eq!(rf.rsp, 0xBEEF000);
        assert_eq!(rf.cr3, 0x3000);
        assert_eq!(rf.rflags, 0x202); // IF + reserved bit
        assert_eq!(rf.rax, 0);
    }

    #[test]
    fn legal_transitions_pass_illegal_rejected() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        assert!(tt.transition(a, TaskState::Ready)); // New -> Ready
        assert!(!tt.transition(a, TaskState::Zombie)); // Ready -> Zombie illegal
        assert!(tt.transition(a, TaskState::Running)); // Ready -> Running
        assert!(tt.transition(a, TaskState::Blocked)); // Running -> Blocked
        assert!(!tt.transition(a, TaskState::Running)); // Blocked -> Running illegal
        assert!(tt.transition(a, TaskState::Ready)); // Blocked -> Ready
    }

    #[test]
    fn new_directly_to_running_is_illegal() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        assert!(!tt.transition(a, TaskState::Running)); // must go through Ready
    }

    #[test]
    fn exit_zombifies_running_and_records_code() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        tt.transition(a, TaskState::Ready);
        tt.transition(a, TaskState::Running);
        assert!(tt.exit(a, 42));
        assert_eq!(tt.get(a).unwrap().state, TaskState::Zombie);
        assert_eq!(tt.get(a).unwrap().exit_code, Some(42));
        assert!(!tt.exit(a, 0)); // already a zombie
    }

    #[test]
    fn reap_frees_only_zombies() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        let b = tt.spawn(0x1000, 0xA000, 0x2000);
        tt.transition(a, TaskState::Ready);
        tt.transition(a, TaskState::Running);
        tt.exit(a, 0);
        assert_eq!(tt.reap(), 1);
        assert!(tt.get(a).is_none());
        assert!(tt.get(b).is_some());
    }

    #[test]
    fn ready_ids_tracks_state() {
        let mut tt = TaskTable::new();
        let a = tt.spawn(0x1000, 0x9000, 0x2000);
        let b = tt.spawn(0x1000, 0xA000, 0x2000);
        assert_eq!(tt.ready_ids(), Vec::<u64>::new()); // both New
        tt.transition(a, TaskState::Ready);
        tt.transition(b, TaskState::Ready);
        tt.transition(b, TaskState::Running);
        assert_eq!(tt.ready_ids(), alloc::vec![a]); // only a is Ready
    }

    #[test]
    fn unknown_task_transitions_are_rejected() {
        let mut tt = TaskTable::new();
        assert!(!tt.transition(999, TaskState::Ready));
        assert!(!tt.exit(999, 0));
    }
}
