// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! VALIDATOR-SUPERIOR-1 row 5 (lane VALPARITY-15, 2026-10-15): noninterference of the partition scheduler
//! (`common/noninterference.rs`), the confidentiality half of seL4's information-flow theorem, on the REAL
//! `microkernel::partition_next` (a kernel MATH proof, which KERNEL-VALIDATE-AT-END-1 keeps going) and on three
//! deliberately leaky schedulers that must each be refuted.
#![forbid(unsafe_code)]
#[path = "common/noninterference.rs"]
mod noninterference;

use microkernel::{partition_next, window_at, Candidate, Window};
use noninterference::{check, NiProof};
use std::time::Instant;

#[test]
fn the_real_partition_scheduler_leaks_nothing_between_partitions() {
    let t0 = Instant::now();
    let r = check(partition_next);
    println!("{r:?} in {:?}", t0.elapsed());
    assert!(matches!(r, NiProof::Proven { observers: 3, schedules: 258, task_sets: 6174, .. }), "{r:?}");
}

/// LEAK 1 -- window donation: an idle window is lent to any runnable task. The observer then sees, by running in
/// someone else's window, that the owner had nothing to do.
fn donating(s: &[Window], t: u64, c: &[Candidate]) -> Option<usize> {
    partition_next(s, t, c).or_else(|| c.iter().position(|x| x.runnable))
}

/// LEAK 2 -- the owner's choice depends on another partition: when any other partition has a runnable task, the owner's
/// LAST eligible best-effort task runs instead of the stride pick. It obeys isolation, delivery, no donation and
/// real-time first (the four rules `tpart` checks), so only the two-run property can see it.
fn choice_depends_on_others(s: &[Window], t: u64, c: &[Candidate]) -> Option<usize> {
    let pick = partition_next(s, t, c)?;
    let owner = window_at(s, t)?;
    if c[pick].rt_deadline.is_some() || !c.iter().any(|x| x.runnable && x.partition != owner) {
        return Some(pick);
    }
    c.iter().rposition(|x| x.runnable && x.partition == owner && x.rt_deadline.is_none()).or(Some(pick))
}

/// LEAK 3 -- a single tick of delay: the owner's first tick is skipped when another partition has real-time work.
fn delayed_by_others(s: &[Window], t: u64, c: &[Candidate]) -> Option<usize> {
    let owner = window_at(s, t)?;
    if t == 0 && c.iter().any(|x| x.partition != owner && x.rt_deadline.is_some() && x.runnable) {
        return None;
    }
    partition_next(s, t, c)
}

#[test]
fn every_leaky_scheduler_is_refuted_with_a_witness() {
    for (name, r) in [
        ("donating", check(donating)),
        ("choice_depends_on_others", check(choice_depends_on_others)),
        ("delayed_by_others", check(delayed_by_others)),
    ] {
        match r {
            NiProof::Refuted { witness } => println!("{name}: REFUTED -- {witness}"),
            other => panic!("leak `{name}` was not caught: {other:?}"),
        }
    }
}
