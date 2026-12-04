// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-1 rows that prove this crate's scheduler, run from the crate itself so that an edit to the
//! function under proof stales its row. The sweeps live in `synthyrion_kmath::sched`; see that module for the
//! property, the bound and the stated domain.
#![forbid(unsafe_code)]
use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;

/// **Row V-545** — `stride_join` keeps every runnable task within its wait bound, over every interleaving
/// of dispatch / block / wake / spawn to the stated depth.
#[test]
fn stride_join_keeps_every_runnable_task_within_its_wait_bound() {
    match synthyrion_kmath::sched::prove_stride_liveness() {
        synthyrion_kmath::sched::SchedProof::Proven { states, depth } => {
            assert!(states > 1_000 && depth == synthyrion_kmath::sched::DEPTH, "states {states}, depth {depth}");
        }
        other => panic!("the stride wait bound does not hold: {other:?}"),
    }
}

/// **Row V-547** — `schedule_2tier` never lets best-effort work take a quantum from a runnable real-time task,
/// and dispatches the earliest deadline.
#[test]
fn schedule_2tier_never_lets_best_effort_take_a_realtime_quantum() {
    match synthyrion_kmath::sched::prove_rt_precedence() {
        synthyrion_kmath::sched::RtProof::Proven { configs } => assert_eq!(configs, 144),
        other => panic!("real-time precedence does not hold: {other:?}"),
    }
}

/// **Row V-548 (K21)** — the first-party model checker finds no candidate panic in this crate's
/// dependency-free decision functions (`src/pure.rs`); a loop it declines at its stated unwinding limit is
/// disclosed by name, never counted as proven.
#[test]
fn the_kernel_pure_functions_have_no_candidate_panic() {
    match synthyrion_kmath::mc::prove_kernel_pure(&synthyrion_kmath::mc::kernel_pure_file()) {
        synthyrion_kmath::mc::McProof::Clean { proven, refused } => {
            assert!(proven >= 9, "only {proven} checks proven over pure.rs");
            // Every refusal must be the checker's LOOP limit (a function iterating over a slice), never any other
            // reason; and the loop-carrying functions are named here so a new one is a visible change.
            assert!(refused.iter().all(|r| r.contains("CFG has") && r.contains("loop")), "a non-loop refusal: {refused:?}");
            let names: Vec<&str> = refused.iter().map(|r| r.split(' ').next().unwrap_or("")).collect();
            assert_eq!(names, ["stride_next", "major_frame", "window_at", "partition_next"], "refusals: {refused:?}");
        }
        other => panic!("model check of the kernel's pure functions: {other:?}"),
    }
}

/// **Row V-549 (time partitioning)** — the real `partition_next` lets only the window's partition run, never
/// loses a runnable owner's tick, and never lends an idle window, over every schedule and task set of the
/// stated domain (`synthyrion_kmath::tpart`).
#[test]
fn partition_next_runs_only_the_window_partition_and_never_lends_a_window() {
    match synthyrion_kmath::tpart::prove_time_partitioning() {
        synthyrion_kmath::tpart::TpartProof::Proven { schedules, task_sets, .. } => assert_eq!((schedules, task_sets), (258, 6174)),
        other => panic!("time partitioning does not hold: {other:?}"),
    }
}

/// THE REAL KERNEL'S GLUE: genuinely placed tasks in two sandbox boxes plus one unconfined task, under a
/// schedule [A:2, B:1, kernel:1]. Every tick dispatches only the window owner's task, and when box A's task
/// is blocked, A's windows IDLE instead of running B or the kernel task.
#[test]
fn schedule_partitioned_dispatches_only_the_window_owner_on_the_real_kernel() {
    use synthyrion_appreg::Admitted;
    use synthyrion_sandbox::confine::DirId;
    use synthyrion_sandbox::ext_sandbox::Permission;
    use synthyrion_sandbox::isolate::ResourceCap;
    use synthyrion_sandbox::Sandboxer;
    use microkernel::{window_at, Dispatch, Kernel, Window, KERNEL_ASPACE_ROOT};

    let mut k = Kernel::with_secret(*b"synt.microkernel.tpart.test.0001synt.microkernel.tpart.test.0001");
    let mut sb = Sandboxer::new(DirId(1));
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let rights = vec![Permission::Storage];
    let box_a = sb.open_session(&rights, &[Permission::Storage], res);
    let box_b = sb.open_session(&rights, &[Permission::Storage], res);
    let (ra, rb) = (box_a.aspace_root(), box_b.aspace_root());
    assert_ne!(ra, rb, "FIXTURE: two boxes must have distinct roots");

    let a = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    let b = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    let kt = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1);
    assert!(k.place(a, &box_a.placement().expect("live box")));
    assert!(k.place(b, &box_b.placement().expect("live box")));
    assert_eq!((k.partition_of(a), k.partition_of(b), k.partition_of(kt)), (Some(ra), Some(rb), Some(KERNEL_ASPACE_ROOT)));

    let sched = vec![
        Window { partition: ra, ticks: 2 },
        Window { partition: rb, ticks: 1 },
        Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 },
    ];
    assert!(k.set_partition_schedule(sched.clone()));
    for t in 0..8u64 {
        let owner = window_at(&sched, t).unwrap();
        match k.schedule_partitioned() {
            Dispatch::BestEffort(id) | Dispatch::RealTime(id) => {
                assert_eq!(k.partition_of(id), Some(owner), "tick {t}: task {id} ran in another partition's window")
            }
            Dispatch::Idle => panic!("tick {t}: the owner had a runnable task and the window was lost"),
        }
    }

    // A's task blocked: A's windows idle; B and the kernel task still get exactly their own windows.
    k.set_blocked(a);
    for t in 8..16u64 {
        let owner = window_at(&sched, t).unwrap();
        let d = k.schedule_partitioned();
        if owner == ra {
            assert_eq!(d, Dispatch::Idle, "tick {t}: box A's idle window was lent out: {d:?}");
        } else {
            assert!(matches!(d, Dispatch::BestEffort(id) if k.partition_of(id) == Some(owner)), "tick {t}: {d:?}");
        }
    }

    // A malformed schedule is refused and changes nothing.
    assert!(!k.set_partition_schedule(vec![]));
    assert!(!k.set_partition_schedule(vec![Window { partition: ra, ticks: 0 }]));
    assert!(!k.set_partition_schedule(vec![Window { partition: 0, ticks: 1 }]));
}
