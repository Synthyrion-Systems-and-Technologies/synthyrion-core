// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-3 (C13): LIVENESS of this crate's schedulers, checked by the first-party temporal / fairness
//! layer (`synthyrion_kmath::fair`) over graphs built from this crate's REAL pure decisions (`synthyrion_kmath::live`),
//! run from this crate so an edit to the functions under proof stales the rows.
//!
//! Also here: the two scheduler defects the fairness layer MEASURED (2026-10-09), each pinned as a concrete
//! regression on the real `Kernel`, so the fix cannot quietly come undone without a named test going red.
#![forbid(unsafe_code)]

mod kmath_admit;
use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use kmath_admit::{first_party, sandboxed};


use synthyrion_abi::{SealedRequest, Syscall};
use synthyrion_caps::Rights;
use synthyrion_kmath::live::{prove_partition_progress, prove_stride_progress, ProgressProof};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;
use microkernel::{Dispatch, Kernel, Window};

/// **Row V-556** -- every runnable task eventually runs under the stride scheduler (or stops being runnable),
/// on every run where the dispatcher keeps ticking, whatever the other tasks do: block, wake, exit, spawn.
#[test]
fn every_runnable_task_eventually_runs_under_the_stride_scheduler() {
    match prove_stride_progress() {
        ProgressProof::Holds { states, edges } => assert!(states > 100 && edges > states, "states {states}, edges {edges}"),
        other => panic!("a runnable task can starve under the stride scheduler: {other:#?}"),
    }
}

/// **Row V-557** -- the same under the time-partitioned scheduler, for every task whose partition owns a
/// window, over every schedule of `synthyrion_kmath::live::partition_schedules`.
#[test]
fn every_runnable_task_of_a_scheduled_partition_eventually_runs() {
    match prove_partition_progress() {
        ProgressProof::Holds { states, edges } => assert!(states > 100 && edges > states, "states {states}, edges {edges}"),
        other => panic!("a runnable task can starve under the partitioned scheduler: {other:#?}"),
    }
}

// ── the measured defects, as concrete regressions ─────────────────────────────────────────────────────────

fn exit(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    let _ = k.syscall_sealed(id, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] });
}

/// **KM6-D4 -- A RESTART LOOP STARVES EVERY WAITING TASK.** Measured before the fix: a task spawned with the
/// pass `vtime` is the minimum, runs, and leaves `vtime` where it was (`vtime = max(vtime, pass)` and its pass
/// WAS `vtime`); if it then exits and a new one is spawned -- a crash loop under a restarting supervisor -- the
/// next one does the same, forever. A task waiting with any pass above `vtime` never ran again (0 quanta in
/// 1,000 restarts). The fairness layer found it as a lasso: spawn, dispatch(newcomer), exit.
#[test]
#[allow(deprecated)] // `spawn_weighted` is the reviewed unadmitted surface kernel tests use
fn a_restart_loop_cannot_starve_a_waiting_task() {
    let mut k = Kernel::new();
    let w = k.spawn_weighted(1);
    let x = k.spawn_weighted(4);
    // Run until the watched task's pass is ahead of vtime (it ran once; x has caught up behind it).
    for _ in 0..5 {
        k.schedule_weighted();
    }
    let (ran_w, ran_x) = (k.ran(w), k.ran(x));
    for _ in 0..1_000 {
        let n = k.spawn_weighted(4);
        k.schedule_weighted();
        exit(&mut k, n);
    }
    let (got_w, got_x) = (k.ran(w) - ran_w, k.ran(x) - ran_x);
    assert!(
        got_w > 0 && got_x > 0,
        "KM6-D4: over 1,000 restarts the waiting tasks ran {got_w} (weight 1) and {got_x} (weight 4) quanta"
    );
}


/// Quanta box B's task `b2` waits for after being woken, having been blocked while the system ran `frames`
/// major frames of the schedule [A: 1 tick, B: 1 tick] (A: one weight-1 task; B: `b1` and `b2`, weight 4).
fn b2_wait_after(frames: u64) -> u64 {
    let mut k = Kernel::with_secret(*b"synt.microkernel.km6.d5.test.001synt.microkernel.km6.d5.test.001");
    let mut sb = Sandboxer::new(DirId(1));
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let box_a = sb.open_session(&[Permission::Storage], &[Permission::Storage], res);
    let box_b = sb.open_session(&[Permission::Storage], &[Permission::Storage], res);
    let a1 = k.spawn_admitted(sandboxed(), 1);
    let b1 = k.spawn_admitted(sandboxed(), 4);
    let b2 = k.spawn_admitted(sandboxed(), 4);
    assert!(k.place(a1, &box_a.placement().expect("live box")));
    assert!(k.place(b1, &box_b.placement().expect("live box")));
    assert!(k.place(b2, &box_b.placement().expect("live box")));
    let (ra, rb) = (box_a.aspace_root(), box_b.aspace_root());
    assert!(k.set_partition_schedule(vec![Window { partition: ra, ticks: 1 }, Window { partition: rb, ticks: 1 }]));
    k.set_blocked(b2);
    for _ in 0..2 * frames {
        k.schedule_partitioned();
    }
    k.set_runnable(b2);
    let before = k.ran(b2);
    let mut waited = 0;
    while k.ran(b2) == before {
        if let Dispatch::BestEffort(id) = k.schedule_partitioned() {
            if id == b1 {
                waited += 1;
            }
        }
        assert!(waited <= 1_000_000, "b2 never ran");
    }
    waited
}

/// **KM6-D5 -- ONE PARTITION'S PACE MUST NOT DECIDE ANOTHER'S ORDER.** Measured before the fix: `vtime` was
/// ONE number for the whole system, advanced by every partition's dispatches and used for every partition's
/// joins. A partition whose tasks advance slowly (heavy weights) falls behind it without bound, so a task
/// woken there joined far ahead of its own peers and waited for them to catch up -- a wait that grew with
/// UPTIME (the starvation V-545 closed for one queue, back across partitions), and a channel by which
/// partition A's activity changed partition B's internal schedule. The fairness layer could not even close the
/// partitioned graph (the drift is unbounded). Now each partition keeps its own virtual time.
#[test]
fn a_partitions_pace_does_not_grow_another_partitions_wait() {
    let short = b2_wait_after(10);
    let long = b2_wait_after(1_000);
    assert!(short <= 4 && long <= 4, "KM6-D5: b2 waited {short} quanta after 10 frames, {long} after 1,000");
}

// ── KERNEL-MATH-3 item 3: SCHEDULER REFINEMENT ───────────────────────────────────────────────────────────────

fn confined_w(k: &mut Kernel, w: u64) -> u64 {
    k.spawn_admitted(sandboxed(), w)
}
fn unconfined_w(k: &mut Kernel, w: u64) -> u64 {
    k.spawn_admitted(first_party(), w)
}
const WSP: synthyrion_kmath::schedref::WeightedSpawners =
    synthyrion_kmath::schedref::WeightedSpawners { confined: confined_w, unconfined: unconfined_w, secret: *b"synt.kmath.schedref.refinement01synt.kmath.schedref.refinement01" };

/// **Row V-558** -- the REAL scheduler glue (dispatch, joins on wake / spawn / placement, exit) refines the
/// scheduler model whose liveness V-556 / V-557 prove: every concrete step, from every reachable state of the
/// stated domain, is one of the model's own steps. Both the unpartitioned stride tier and the time-partitioned
/// dispatcher (two real sandbox boxes).
#[test]
fn the_kernel_scheduler_refines_the_model_its_liveness_is_proven_on() {
    use synthyrion_kmath::schedref::{prove_scheduler_refinement, SchedRefMode, SchedRefProof, SCHEDREF_DEPTH};
    for mode in [SchedRefMode::Stride, SchedRefMode::Partitioned] {
        match prove_scheduler_refinement(mode, WSP) {
            SchedRefProof::Refines { states, steps, depth } => {
                eprintln!("V-558 {mode:?}: {states} concrete states, {steps} steps, depth {depth}");
                assert!(depth == SCHEDREF_DEPTH && states > 500 && steps > states, "{mode:?}: states {states}, steps {steps}");
            }
            other => panic!("{mode:?}: the kernel scheduler does a step its model does not allow: {other:#?}"),
        }
    }
}

/// **SUITE-SPEED-5: the parallel lean-arena sweep explores EXACTLY what the one-thread default-arena sweep (the sweep as it was) explores.** Both modes, at a reduced depth the
/// slow reference can reach in a test: the same proof (states, steps, depth) AND the same visited set, element for element, on 1, 3 and 8 threads; and 1 thread against 8 two
/// levels deeper, where a level has hundreds of entries and every chunk boundary matters. Planted fault: a merge that drops, reorders or double-counts an entry changes the set or the
/// counts -> RED; a lean arena too small for a world fails its own FIXTURE asserts; a real scheduler fault is still `NonRefining` (the full-depth test above, on every core).
#[test]
fn the_parallel_lean_sweep_explores_exactly_the_set_of_the_serial_default_arena_sweep() {
    use synthyrion_kmath::schedref::{explore_scheduler_refinement, explore_scheduler_refinement_reference, SchedRefMode, SchedRefProof};
    for mode in [SchedRefMode::Stride, SchedRefMode::Partitioned] {
        let (ref_proof, ref_set) = explore_scheduler_refinement_reference(mode, WSP, 4);
        let SchedRefProof::Refines { states, steps, depth } = ref_proof.clone() else { panic!("{mode:?}: the reference must refine at depth 4: {ref_proof:#?}") };
        eprintln!("{mode:?} reference depth {depth}: {states} states, {steps} steps");
        assert!(states > 50 && steps > states, "{mode:?}: non-trivial: states {states}, steps {steps}");
        assert_eq!(ref_set.len(), states);
        for threads in [1usize, 3, 8] {
            let (proof, set) = explore_scheduler_refinement(mode, WSP, 4, threads);
            assert_eq!(proof, ref_proof, "{mode:?}, {threads} threads: the proof");
            assert_eq!(set, ref_set, "{mode:?}, {threads} threads: the visited set");
        }
        let (one_proof, one_set) = explore_scheduler_refinement(mode, WSP, 6, 1);
        let (many_proof, many_set) = explore_scheduler_refinement(mode, WSP, 6, 8);
        assert_eq!(one_proof, many_proof, "{mode:?} depth 6, 1 thread against 8: the proof");
        assert_eq!(one_set, many_set, "{mode:?} depth 6, 1 thread against 8: the visited set");
    }
}
