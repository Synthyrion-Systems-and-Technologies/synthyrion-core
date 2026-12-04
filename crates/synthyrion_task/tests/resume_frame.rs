// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in this crate's
// `src/lib.rs` is an INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! **THE RESUME VERDICT** — proofs that `Task::resume_refusal` is real, is REACHED, and convicts the
//! shape it was built for.
//!
//! # Why this file exists
//!
//! On 2026-09-09 `synthyrion_suitectl unwired` reported `RegisterFile::r15`, `::r11`, `::rbp` and `::rcx`
//! as dereferenced by nothing in the tree. Reading around the finding produced a worse fact than the
//! finding: **`RegisterFile` was named by no file but its own**, and the only field touched anywhere
//! was `regs.cr3`, twice, on the parking path. `Task::kernel_stack_top` and `Task::user_stack_top`
//! were each two occurrences in one file — a declaration and a write.
//!
//! A saved register file nothing reads is a return path that restores nothing, which is
//! `[[ring3-chose-a-kernel-pointer]]` stated as a data structure rather than as an instruction
//! sequence. So the fields now have a consumer at the one edge whose meaning is "put this frame on a
//! CPU", and this file is the proof that the consumer is reached from `transition` and `ready_ids`
//! rather than merely available to them.
//!
//!   R1  every refusal variant is REACHABLE from a `TaskTable` a caller can build
//!   R2  a refused resume is refused BY `transition`, and leaves the state untouched
//!   R3  a refused task is not listed by `ready_ids` — the queue and the gate agree
//!   R4  the GP frame names all fifteen registers, in the stub's pop order
//!   R5  NEGATIVE CONTROL — an ordinary kernel task is NOT refused (the gate can pass)
//!   R6  the register that convicts is NAMED, and it is the one that was planted

use synthyrion_task::{RegisterFile, ResumeRefusal, TaskState, TaskTable};

/// The same first-party, unconfined disposition every other fixture in this crate uses.
fn first_party() -> synthyrion_task::Admitted {
    synthyrion_task::Admitted::from_grant(synthyrion_admit::fixture::first_party())
}

const ENTRY: u64 = 0x1000;
const KSTACK: u64 = 0x9000;
const USTACK: u64 = 0x7000;

fn table_with_one() -> (TaskTable, u64) {
    let mut tt = TaskTable::new();
    let id = tt.spawn_admitted(&first_party(), ENTRY, KSTACK, 0x10_0000);
    (tt, id)
}

// ══ R5 — THE NEGATIVE CONTROL, FIRST ═════════════════════════════════════════════════════════════
//
// A gate that refuses everything proves nothing, and this one runs on the hottest edge in the
// kernel. Before any conviction is claimed, the ordinary case must be shown to PASS.
#[test]
fn r5_an_ordinary_kernel_task_is_not_refused() {
    let (mut tt, id) = table_with_one();
    assert_eq!(tt.resume_refusal(id), None, "a freshly spawned kernel task must be resumable");
    assert!(tt.transition(id, TaskState::Ready));
    assert_eq!(tt.ready_ids(), vec![id], "and it must be offered to the scheduler");
    assert!(tt.transition(id, TaskState::Running), "and the resume edge must succeed");
    assert_eq!(tt.get(id).map(|t| t.state), Some(TaskState::Running));
}

// ══ R1 — EVERY VARIANT IS REACHABLE ══════════════════════════════════════════════════════════════

#[test]
fn r1_no_entry_point_is_reachable() {
    let (mut tt, id) = table_with_one();
    tt.get_mut(id).expect("spawned").regs.rip = 0;
    assert_eq!(tt.resume_refusal(id), Some(ResumeRefusal::NoEntryPoint));
}

#[test]
fn r1_no_stack_is_reachable() {
    let (mut tt, id) = table_with_one();
    tt.get_mut(id).expect("spawned").regs.rsp = 0;
    assert_eq!(tt.resume_refusal(id), Some(ResumeRefusal::NoStack));
}

#[test]
fn r1_awaiting_placement_is_reachable() {
    let mut tt = TaskTable::new();
    let confined = synthyrion_task::Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    let id = tt.spawn_admitted(&confined, ENTRY, KSTACK, 0x10_0000);
    assert!(tt.awaiting_placement(id), "a confined admission parks");
    assert_eq!(tt.resume_refusal(id), Some(ResumeRefusal::AwaitingPlacement));
}

#[test]
fn r1_an_unknown_id_refuses_rather_than_reporting_fine() {
    let tt = TaskTable::new();
    assert_eq!(
        tt.resume_refusal(9_999),
        Some(ResumeRefusal::NoEntryPoint),
        "reporting `None` for a task that does not exist would be the quiet answer"
    );
}

#[test]
fn r1_ring3_on_the_kernel_stack_is_reachable() {
    let (mut tt, id) = table_with_one();
    {
        let t = tt.get_mut(id).expect("spawned");
        t.user_stack_top = USTACK; // it is now a ring-3 task …
        t.regs.rsp = KSTACK; // … resuming on the KERNEL stack
    }
    assert_eq!(tt.resume_refusal(id), Some(ResumeRefusal::Ring3OnKernelStack));
}

// ══ R6 — THE PLANTED KERNEL POINTER, AND THE REGISTER THAT IS NAMED ══════════════════════════════
//
// One case per register that `unwired` reported unread, plus one that it did not — the four it
// found were not special, they were merely the four whose identifiers happen not to appear after a
// `.` anywhere else in the tree. Driving `rbx` too states that here rather than leaving it implied.
#[test]
fn r6_a_kernel_pointer_in_any_gp_register_convicts_by_name() {
    for (name, plant) in [
        ("r15", (|r: &mut RegisterFile| r.r15 = KSTACK) as fn(&mut RegisterFile)),
        ("r11", |r: &mut RegisterFile| r.r11 = KSTACK),
        ("rbp", |r: &mut RegisterFile| r.rbp = KSTACK),
        ("rcx", |r: &mut RegisterFile| r.rcx = KSTACK),
        ("rbx", |r: &mut RegisterFile| r.rbx = KSTACK),
    ] {
        let (mut tt, id) = table_with_one();
        {
            let t = tt.get_mut(id).expect("spawned");
            t.user_stack_top = USTACK;
            t.regs.rsp = USTACK; // on its own stack — so this is NOT the Ring3OnKernelStack case
            plant(&mut t.regs);
        }
        assert_eq!(
            tt.resume_refusal(id),
            Some(ResumeRefusal::KernelPointerInGpFrame(name)),
            "a kernel stack address left in {name} across a ring-3 resume must convict, by name"
        );
    }
}

#[test]
fn r6_the_same_planted_value_is_harmless_for_a_kernel_only_task() {
    // THE DISCRIMINATOR IS THE RING, not the value. A kernel task legitimately holds kernel
    // pointers; convicting it would be a gate that reports a problem where there is none, and a
    // check that fires on the innocent case gets switched off.
    let (mut tt, id) = table_with_one();
    tt.get_mut(id).expect("spawned").regs.rbp = KSTACK;
    assert_eq!(tt.get(id).and_then(|t| t.user_stack_top.eq(&0).then_some(())), Some(()));
    assert_eq!(tt.resume_refusal(id), None);
}

// ══ R2 — THE VERDICT IS REACHED FROM `transition`, AND REFUSAL CHANGES NOTHING ═══════════════════

#[test]
fn r2_transition_into_running_is_refused_and_the_state_is_untouched() {
    let (mut tt, id) = table_with_one();
    assert!(tt.transition(id, TaskState::Ready));
    {
        let t = tt.get_mut(id).expect("spawned");
        t.user_stack_top = USTACK;
        t.regs.rsp = USTACK;
        t.regs.r15 = KSTACK;
    }
    assert!(!tt.transition(id, TaskState::Running), "the resume edge must refuse");
    assert_eq!(
        tt.get(id).map(|t| t.state),
        Some(TaskState::Ready),
        "a refused resume must leave the task where it was, not half-started"
    );
}

#[test]
fn r2_only_the_running_edge_asks_the_resume_verdict() {
    // New -> Ready is bookkeeping and must stay possible for a task that could not be resumed:
    // widening the refusal to every edge would make a violating task unreapable.
    let (mut tt, id) = table_with_one();
    {
        let t = tt.get_mut(id).expect("spawned");
        t.user_stack_top = USTACK;
        t.regs.rsp = KSTACK;
    }
    assert!(tt.resume_refusal(id).is_some(), "the fixture must actually be violating");
    assert!(tt.transition(id, TaskState::Ready), "New -> Ready is not a resume");
}

// ══ R3 — THE QUEUE AND THE GATE GIVE ONE ANSWER ══════════════════════════════════════════════════

#[test]
fn r3_a_refused_task_is_never_offered_to_the_scheduler() {
    let (mut tt, id) = table_with_one();
    let ok = tt.spawn_admitted(&first_party(), 0x2000, 0xA000, 0x10_0000);
    assert!(tt.transition(id, TaskState::Ready));
    assert!(tt.transition(ok, TaskState::Ready));
    assert_eq!(tt.ready_ids(), vec![id, ok], "both are ready before the plant");

    tt.get_mut(id).expect("spawned").regs.rip = 0;
    assert_eq!(
        tt.ready_ids(),
        vec![ok],
        "offering an id that `transition` will then refuse is a live-lock dressed as a queue"
    );
}

// ══ R4 — THE FRAME LAYOUT IS THE CONTRACT ════════════════════════════════════════════════════════

#[test]
fn r4_the_gp_frame_names_fifteen_registers_in_the_stubs_pop_order() {
    assert_eq!(RegisterFile::GP_FRAME_ORDER.len(), 15);
    assert_eq!(
        RegisterFile::GP_FRAME_ORDER,
        ["r15", "r14", "r13", "r12", "r11", "r10", "r9", "r8", "rdi", "rsi", "rbp", "rbx", "rdx",
         "rcx", "rax"],
        "this array and `synthyrion_hal`'s `pop r15 … pop rax` are two statements of one frame layout"
    );

    // Each slot carries its OWN register, so a copy/paste in `gp_frame` is a failing test rather
    // than a context switch that restores the wrong value.
    let r = RegisterFile {
        r15: 1, r14: 2, r13: 3, r12: 4, r11: 5,
        r10: 6, r9: 7, r8: 8, rdi: 9, rsi: 10,
        rbp: 11, rbx: 12, rdx: 13, rcx: 14, rax: 15,
        ..Default::default()
    };
    assert_eq!(r.gp_frame(), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
}

#[test]
fn r4_every_refusal_carries_a_written_reason() {
    for v in [
        ResumeRefusal::AwaitingPlacement,
        ResumeRefusal::NoEntryPoint,
        ResumeRefusal::NoStack,
        ResumeRefusal::Ring3OnKernelStack,
        ResumeRefusal::KernelPointerInGpFrame("rbp"),
    ] {
        assert!(v.why().len() >= 40, "{v:?} must explain itself: a refusal nobody can read is noise");
    }
}
