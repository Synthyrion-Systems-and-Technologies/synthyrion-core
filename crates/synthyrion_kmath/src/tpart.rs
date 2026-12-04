// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-1 item (2) TIME PARTITIONING, MIL-SPEC-FIRST-1: an exhaustive check of the REAL
//! [`microkernel::partition_next`] -- the one pure decision `Kernel::schedule_partitioned` (and a timer ISR)
//! dispatches through.
//!
//! # The property
//!
//! Under a cyclic window schedule (an ARINC 653-style major frame), for every tick:
//! 1. **Isolation** -- whatever runs belongs to the partition that owns the tick's window, and is runnable.
//! 2. **Delivery** -- if the owner has anything runnable, something runs: a partition's window is never lost.
//! 3. **No donation** -- if the owner has nothing runnable the core idles: the window is never lent to
//!    another partition, so no partition can consume, or time, another's budget.
//! 4. **Real-time first inside the window** -- an eligible admitted real-time task with the earliest deadline
//!    runs before any best-effort task of the same partition.
//!
//! Together 1-3 give the budget statement: over every major frame a partition runs exactly in its own
//! windows -- never more, and never less while it has work.
//!
//! # Domain (stated limit)
//!
//! Partitions {box A, box B, kernel}; every schedule of 1..=3 windows with 1..=2 ticks each (258 schedules);
//! every set of 1..=3 candidate tasks, each in any partition, best-effort or real-time (deadline 10 or 20),
//! runnable or not (6,174 sets); each simulated for two major frames with best-effort passes advancing by
//! the REAL `stride_advance`.

use microkernel::{partition_next, stride_advance, window_at, Candidate, Window, KERNEL_ASPACE_ROOT};

const BOX_A: u64 = 0x1_0000;
const BOX_B: u64 = 0x2_0000;
const PARTS: [u64; 3] = [BOX_A, BOX_B, KERNEL_ASPACE_ROOT];

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TpartProof {
    /// Every configuration obeyed all four rules at every tick.
    Proven { schedules: usize, task_sets: usize, ticks: u64 },
    /// A tick broke a rule; the witness names the schedule, the tasks, the tick and the rule.
    Refuted { witness: String },
}

/// Every schedule of the bounded domain (also the domain of `tests/common/noninterference.rs`, VALPARITY-15).
pub fn schedules() -> Vec<Vec<Window>> {
    let mut all = Vec::new();
    let windows: Vec<Window> =
        PARTS.iter().flat_map(|&p| [1u64, 2].into_iter().map(move |t| Window { partition: p, ticks: t })).collect();
    let mut layer: Vec<Vec<Window>> = vec![vec![]];
    for _ in 0..3 {
        layer = layer.iter().flat_map(|s| windows.iter().map(move |&w| { let mut n = s.clone(); n.push(w); n })).collect();
        all.extend(layer.iter().cloned());
    }
    all
}

/// Every candidate task set of the bounded domain (shared with the noninterference check, VALPARITY-15).
pub fn task_sets() -> Vec<Vec<Candidate>> {
    let one: Vec<Candidate> = PARTS
        .iter()
        .flat_map(|&p| {
            [None, Some(10u64), Some(20)].into_iter().flat_map(move |rt| {
                [true, false].into_iter().map(move |runnable| Candidate { partition: p, pass: 0, weight: 1, runnable, rt_deadline: rt })
            })
        })
        .collect();
    let mut all = Vec::new();
    let mut layer: Vec<Vec<Candidate>> = vec![vec![]];
    for _ in 0..3 {
        layer = layer.iter().flat_map(|s| one.iter().map(move |&c| { let mut n = s.clone(); n.push(c); n })).collect();
        all.extend(layer.iter().cloned());
    }
    all
}

/// **THE PROOF.** See the module header.
pub fn prove_time_partitioning() -> TpartProof {
    let scheds = schedules();
    let sets = task_sets();
    let mut ticks: u64 = 0;
    for s in &scheds {
        let frame: u64 = s.iter().map(|w| w.ticks).sum();
        for set in &sets {
            let mut cands = set.clone();
            for t in 0..2 * frame {
                ticks += 1;
                let owner = window_at(s, t).expect("non-empty schedule");
                let eligible: Vec<usize> = (0..cands.len()).filter(|&i| cands[i].runnable && cands[i].partition == owner).collect();
                let pick = partition_next(s, t, &cands);
                macro_rules! fail {
                    ($rule:expr) => {
                        TpartProof::Refuted {
                            witness: format!("{}: schedule {s:?}, tick {t} (owner {owner:#x}), tasks {cands:?}, picked {pick:?}", $rule),
                        }
                    };
                }
                match pick {
                    Some(i) => {
                        if !eligible.contains(&i) {
                            return fail!("ISOLATION (a task outside the window's partition, or not runnable, ran)");
                        }
                        let best_rt = eligible.iter().filter_map(|&j| cands[j].rt_deadline.map(|d| (d, j))).min();
                        if let Some((d, j)) = best_rt {
                            if cands[i].rt_deadline != Some(d) || i != j {
                                return fail!("REAL-TIME FIRST (an eligible earlier-deadline RT task was passed over)");
                            }
                        } else {
                            cands[i].pass = stride_advance(cands[i].pass, cands[i].weight);
                        }
                    }
                    None => {
                        if !eligible.is_empty() {
                            return fail!("DELIVERY (the owner had runnable work and its tick was lost)");
                        }
                    }
                }
                if pick.is_some() && eligible.is_empty() {
                    return fail!("NO DONATION (an idle window was lent out)");
                }
            }
        }
    }
    TpartProof::Proven { schedules: scheds.len(), task_sets: sets.len(), ticks }
}

#[cfg(test)]
#[path = "tpart_tests.rs"]
mod tpart_tests;
