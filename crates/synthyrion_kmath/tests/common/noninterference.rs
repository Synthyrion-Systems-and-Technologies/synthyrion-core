// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! NONINTERFERENCE of the partition scheduler (lane VALPARITY-15, 2026-10-15; VALIDATOR-SUPERIOR-1 row 5, the
//! confidentiality half of seL4's information-flow theorem, applied to the one shared resource every partition sees:
//! the CPU's time).
//!
//! **The property (a two-run hyperproperty, not a per-tick rule).** Fix a cyclic window schedule and an observer
//! partition O. Take ANY two task sets that are identical on O's own tasks and may differ arbitrarily on every other
//! partition's tasks (runnable or not, real-time or not, how many). Then O's observation must be identical in both runs:
//! at every tick of two major frames, either "one of my tasks ran, and it was my k-th task" or "none of mine ran".
//! If any pair differs, another partition's state is visible to O through the scheduler -- a timing channel -- and
//! the witness names the two runs and the first tick they diverge.
//!
//! **Why this is not the same check as `synthyrion_kmath::tpart`.** `tpart` checks four named rules tick by tick (isolation,
//! delivery, no donation, real-time first). Rules can be incomplete: a scheduler can obey all four and still leak (for
//! example by ordering an owner's tasks with a pass shared across partitions). This check states the SECURITY GOAL
//! itself, so it catches leaks nobody wrote a rule for; `tpart`'s rules are one way of meeting it.
//!
//! **Method.** Exhaustive over the same bounded domain `tpart` uses (every schedule of 1..=3 windows of 1..=2 ticks over
//! {box A, box B, kernel}; every set of 1..=3 candidate tasks), with each run simulated exactly as the kernel does it
//! (best-effort passes advanced by the REAL `stride_advance`). Task sets are grouped by their projection onto O; every
//! member of a group must produce the group's first observation. The decision function is a parameter, so the same
//! check runs on the REAL `microkernel::partition_next` and on deliberately leaky variants (the planted faults).
//!
//! LOCATION: `tests/common/` while lane kmath6 holds `synthyrion_kmath/src/lib.rs`.
use microkernel::{stride_advance, Candidate, Window, KERNEL_ASPACE_ROOT};
use std::collections::BTreeMap;

pub const BOX_A: u64 = 0x1_0000;
pub const BOX_B: u64 = 0x2_0000;
pub const PARTS: [u64; 3] = [BOX_A, BOX_B, KERNEL_ASPACE_ROOT];

/// The outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NiProof {
    /// For every observer, schedule and pair of O-equivalent task sets, the observations were identical.
    Proven { observers: usize, schedules: usize, task_sets: usize, runs: u64 },
    /// Two runs that O cannot tell apart by its own state produced different observations.
    Refuted { witness: String },
}

/// The bounded domain is `synthyrion_kmath::tpart`'s own (one generator, never a copy): every schedule of 1..=3 windows of
/// 1..=2 ticks over the three partitions (258) and every set of 1..=3 candidate tasks (6,174).
pub use synthyrion_kmath::tpart::{schedules, task_sets};

/// What observer `o` sees of one run: per tick, `Some(k)` = its own k-th task ran, `None` = none of its tasks ran.
pub fn observe<F>(decide: &F, s: &[Window], set: &[Candidate], o: u64) -> Vec<Option<usize>>
where
    F: Fn(&[Window], u64, &[Candidate]) -> Option<usize>,
{
    let frame: u64 = s.iter().map(|w| w.ticks).sum();
    let mut cands = set.to_vec();
    let mut seen = Vec::with_capacity((2 * frame) as usize);
    for t in 0..2 * frame {
        let pick = decide(s, t, &cands);
        let mine = pick.filter(|&i| cands.get(i).is_some_and(|c| c.partition == o)).map(|i| {
            // The observer's own index for the task: how many of ITS tasks come before it.
            cands[..i].iter().filter(|c| c.partition == o).count()
        });
        seen.push(mine);
        if let Some(i) = pick {
            if let Some(c) = cands.get_mut(i) {
                if c.rt_deadline.is_none() {
                    c.pass = stride_advance(c.pass, c.weight);
                }
            }
        }
    }
    seen
}

/// **THE CHECK.** See the module header. `decide` is the scheduler decision under test.
pub fn check<F>(decide: F) -> NiProof
where
    F: Fn(&[Window], u64, &[Candidate]) -> Option<usize>,
{
    let scheds = schedules();
    let sets = task_sets();
    let mut runs: u64 = 0;
    for &o in &PARTS {
        // Group the task sets by their projection onto the observer once; every schedule reuses the grouping.
        let mut groups: BTreeMap<Vec<(bool, Option<u64>)>, Vec<usize>> = BTreeMap::new();
        for (i, set) in sets.iter().enumerate() {
            let key: Vec<(bool, Option<u64>)> = set.iter().filter(|c| c.partition == o).map(|c| (c.runnable, c.rt_deadline)).collect();
            groups.entry(key).or_default().push(i);
        }
        for s in &scheds {
            for members in groups.values() {
                let first = observe(&decide, s, &sets[members[0]], o);
                runs += 1;
                for &m in &members[1..] {
                    runs += 1;
                    let other = observe(&decide, s, &sets[m], o);
                    if other != first {
                        let t = first.iter().zip(&other).position(|(a, b)| a != b).unwrap_or(0);
                        return NiProof::Refuted {
                            witness: format!(
                                "observer {o:#x}, schedule {s:?}: tasks {:?} and {:?} agree on the observer's own tasks but its \
                                 view differs first at tick {t} ({:?} vs {:?})",
                                sets[members[0]], sets[m], first[t], other[t]
                            ),
                        };
                    }
                }
            }
        }
    }
    NiProof::Proven { observers: PARTS.len(), schedules: scheds.len(), task_sets: sets.len(), runs }
}
