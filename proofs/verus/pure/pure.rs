// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Verus proof copy of `crates/microkernel/src/pure.rs` (PROOF-VERUS lane, PROOF-PATH-1): the kernel's
//! dependency-free decision functions -- the stride scheduler, the mapping-overlap predicate, the cyclic
//! partition schedule and the partitioned dispatch decision.
//!
//! Executable code = the shipped code except where `proofs/verus/pins.tsv` pins a documented substitution
//! (`iter().enumerate()` loops become index loops; `NonZeroU64`/`checked_*`/`Option::map` sugar becomes the
//! equivalent plain code). Everything else is added specification text, which `check_identical.py` strips.
use vstd::prelude::*;

verus! {

pub const STRIDE1: u64 = 1 << 20;

/// `pass += STRIDE1 / max(weight, 1)`, saturating at `u64::MAX`.
pub open spec fn stride_of(weight: u64) -> int {
    // weights above STRIDE1 are clamped to STRIDE1 (stride 1); weight 0 is clamped to 1 (stride STRIDE1)
    if weight == 0 { STRIDE1 as int } else if weight > STRIDE1 { 1 } else { (STRIDE1 as int) / (weight as int) }
}

pub open spec fn sat64(x: int) -> u64 {
    if x > u64::MAX { u64::MAX } else { x as u64 }
}

/// A runnable candidate's pass beats (is strictly smaller than) or ties `bound`.
pub open spec fn best_stride(c: Seq<(u64, u64, bool)>, i: int, n: int) -> bool {
    // candidate `i` (< n) is the runnable candidate with the smallest pass; ties go to the lowest index
    &&& 0 <= i < n
    &&& c[i].2
    &&& forall|j: int| 0 <= j < n && c[j].2 ==> c[i].0 <= #[trigger] c[j].0
    &&& forall|j: int| 0 <= j < i && c[j].2 ==> c[j].0 > c[i].0
}

pub fn stride_next(candidates: &[(u64, u64, bool)]) -> (r: Option<usize>)
    ensures
        (r is Some) ==> best_stride(candidates@, r->Some_0 as int, candidates@.len() as int),
        (r is None) ==> (forall|j: int| 0 <= j < candidates@.len() ==> !(#[trigger] candidates@[j]).2),
{
    let mut best: Option<(u64, usize)> = None; // (pass, index)
    let mut i = 0usize;
    while i < candidates.len()
        invariant
            0 <= i <= candidates@.len(),
            (best is None) ==> (forall|j: int| 0 <= j < i ==> !(#[trigger] candidates@[j]).2),
            (best is Some) ==> (
                best->Some_0.1 < i
                && candidates@[best->Some_0.1 as int].0 == best->Some_0.0
                && best_stride(candidates@, best->Some_0.1 as int, i as int)),
        decreases candidates@.len() - i,
    {
        let (pass, _weight, runnable) = candidates[i];
        if runnable {
            match best {
                Some((p, _)) if pass >= p => {}
                _ => best = Some((pass, i)),
            }
        }
        i += 1;
    }
    match best {
        Some((_, i)) => Some(i),
        None => None,
    }
}

pub fn stride_advance(pass: u64, weight: u64) -> (r: u64)
    ensures r == sat64(pass as int + stride_of(weight)),
{
    proof { assert(STRIDE1 == 1048576u64) by (compute_only); }
    let w = if weight > STRIDE1 { STRIDE1 } else if weight == 0 { 1 } else { weight };
    pass.saturating_add(STRIDE1 / w)
}

pub fn stride_join(pass: u64, vtime: u64) -> (r: u64)
    ensures r == (if pass > vtime { pass } else { vtime }), r >= pass, r >= vtime,
{
    pass.max(vtime)
}

pub fn stride_spawn_pass(vtime: u64, weight: u64) -> (r: u64)
    ensures
        r == sat64(vtime as int + stride_of(weight)),
        r >= vtime,
{
    stride_advance(stride_join(0, vtime), weight)
}

/// A newly spawned task starts strictly ONE STRIDE ahead of the virtual time (unless the pass saturates), for EVERY weight: the stride is at
/// least 1 because weights above `STRIDE1` are clamped. (Before the 2026-10-20 clamp this lemma needed `weight <= STRIDE1`: a larger weight had
/// stride 0 and the newcomer started AT `vtime`, the crash-loop starvation the spawn rule exists to prevent. That was this proof's finding.)
pub proof fn lemma_spawn_lead(vtime: u64, weight: u64)
    ensures
        stride_of(weight) >= 1,
        vtime as int + stride_of(weight) <= u64::MAX ==> sat64(vtime as int + stride_of(weight)) > vtime,
{
    assert(STRIDE1 == 1048576u64) by (compute_only);
    if weight != 0 && weight <= STRIDE1 {
        assert((STRIDE1 as int) / (weight as int) >= 1) by (nonlinear_arith)
            requires 0 < weight as int <= STRIDE1 as int;
    }
}

/// The exclusive end of region `[s, s + len)`, clipped at the top of the address space.
pub open spec fn rend(s: u64, len: u64) -> int {
    if s as int + len as int > u64::MAX { u64::MAX as int } else { s as int + len as int }
}

pub fn regions_overlap(a: u64, alen: u64, b: u64, blen: u64) -> (r: bool)
    ensures
        r == (alen != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, alen)),
{
    // An EMPTY region overlaps nothing. Without the two length tests a zero-length region lying strictly inside a non-empty one
    // reported an overlap (`a < b_end && b < a` holds for `alen == 0`): found by the first outside-tool run (Kani) on kernel code,
    // 2026-10-19. No kernel code calls this predicate (the map path rejects `len == 0` and queries the real page table), so the
    // wrong answer was not reachable from the kernel, but the predicate is public and its documented property was false.
    alen != 0 && blen != 0 && a < b.saturating_add(blen) && b < a.saturating_add(alen)
}

/// Overlap is symmetric.
pub proof fn lemma_overlap_symmetric(a: u64, alen: u64, b: u64, blen: u64)
    ensures
        (alen != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, alen)) == (blen != 0 && alen != 0 && b < rend(a, alen) && a < rend(b, blen)),
{
}

/// SOUNDNESS of the refusal: if two regions share an address, `regions_overlap` is true (no false negatives), for every length.
pub proof fn lemma_overlap_sound(a: u64, alen: u64, b: u64, blen: u64, x: int)
    requires
        a as int <= x < rend(a, alen),
        b as int <= x < rend(b, blen),
    ensures
        alen != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, alen),
{
}

/// An EMPTY region overlaps nothing (the property the Kani run found false of the old predicate).
pub proof fn lemma_empty_overlaps_nothing(a: u64, b: u64, blen: u64)
    ensures
        !(0u64 != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, 0u64)),
{
}

pub open spec fn in_both(a: u64, alen: u64, b: u64, blen: u64, x: int) -> bool {
    a as int <= x < rend(a, alen) && b as int <= x < rend(b, blen)
}

/// EXACTNESS, now for EVERY input: `regions_overlap` is true exactly when some address lies in both (clipped) regions.
pub proof fn lemma_overlap_exact(a: u64, alen: u64, b: u64, blen: u64)
    ensures
        (alen != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, alen)) == (exists|x: int| #[trigger] in_both(a, alen, b, blen, x)),
{
    if alen != 0 && blen != 0 && a < rend(b, blen) && b < rend(a, alen) {
        let x = if a >= b { a as int } else { b as int };
        assert(in_both(a, alen, b, blen, x));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub partition: u64,
    pub ticks: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub partition: u64,
    pub pass: u64,
    pub weight: u64,
    pub runnable: bool,
    pub rt_deadline: Option<u64>,
}

/// Sum of the first `n` windows' ticks, exact (no saturation).
pub open spec fn sum_ticks(s: Seq<Window>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { sum_ticks(s, n - 1) + s[n - 1].ticks as int }
}

pub proof fn lemma_sum_nonneg(s: Seq<Window>, n: int)
    requires n >= 0,
    ensures sum_ticks(s, n) >= 0,
    decreases n,
{
    if n > 0 { lemma_sum_nonneg(s, n - 1); }
}

pub fn major_frame(schedule: &[Window]) -> (r: u64)
    ensures r == sat64(sum_ticks(schedule@, schedule@.len() as int)),
{
    let mut total: u64 = 0;
    for w in it: schedule
        invariant
            total == sat64(sum_ticks(schedule@, *it.index)),
    {
        proof {
            assert(w == schedule@[*it.index]);
            assert(sum_ticks(schedule@, *it.index + 1) == sum_ticks(schedule@, *it.index) + schedule@[*it.index].ticks as int);
            lemma_sum_nonneg(schedule@, *it.index);
            let sm = sum_ticks(schedule@, *it.index);
            assert(sat64(sat64(sm) as int + w.ticks as int) == sat64(sm + w.ticks as int));
        }
        total = total.saturating_add(w.ticks);
    }
    total
}

/// The partition owning offset `off` when scanning windows from index `k`.
pub open spec fn win_part(s: Seq<Window>, k: int, off: int) -> Option<u64>
    decreases s.len() - k,
{
    if k < 0 || k >= s.len() {
        None
    } else if off < s[k].ticks {
        Some(s[k].partition)
    } else {
        win_part(s, k + 1, off - s[k].ticks as int)
    }
}

pub open spec fn win_spec(s: Seq<Window>, tick: u64) -> Option<u64> {
    let frame = sat64(sum_ticks(s, s.len() as int));
    if frame == 0 { None } else { win_part(s, 0, (tick % frame) as int) }
}

pub fn window_at(schedule: &[Window], tick: u64) -> (r: Option<u64>)
    ensures
        r == win_spec(schedule@, tick),
        // the schedule repeats every major frame, and a non-empty schedule always has an owner
        (r is Some) == (sat64(sum_ticks(schedule@, schedule@.len() as int)) != 0),
{
    let frame = major_frame(schedule);
    let mut offset = tick.checked_rem(frame)?;
    let ghost off0 = offset as int;
    for w in it: schedule
        invariant
            frame == sat64(sum_ticks(schedule@, schedule@.len() as int)),
            frame != 0,
            offset as int + sum_ticks(schedule@, *it.index) == off0,
            off0 == (tick % frame) as int,
            win_part(schedule@, 0, off0) == win_part(schedule@, *it.index, offset as int),
    {
        proof {
            assert(w == schedule@[*it.index]);
            assert(sum_ticks(schedule@, *it.index + 1) == sum_ticks(schedule@, *it.index) + schedule@[*it.index].ticks as int);
        }
        // `checked_sub` is `None` exactly when `offset < w.ticks` -- the same decision as the guard it replaced.
        match offset.checked_sub(w.ticks) {
            None => return Some(w.partition),
            Some(rest) => offset = rest,
        }
    }
    proof {
        assert(off0 < frame as int);
        lemma_sum_nonneg(schedule@, schedule@.len() as int);
        assert(frame as int <= sum_ticks(schedule@, schedule@.len() as int));
        assert(false);
    }
    None
}

/// Candidate `c` is eligible in the window owned by `owner`.
pub open spec fn eligible(c: Candidate, owner: u64) -> bool {
    c.runnable && c.partition == owner
}
pub open spec fn is_rt(c: Candidate, owner: u64) -> bool {
    eligible(c, owner) && c.rt_deadline is Some
}
pub open spec fn is_be(c: Candidate, owner: u64) -> bool {
    eligible(c, owner) && c.rt_deadline is None
}

/// `i < n` is the earliest-deadline eligible real-time candidate among the first `n` (ties to the lowest index).
pub open spec fn best_rt_idx(c: Seq<Candidate>, owner: u64, i: int, n: int) -> bool {
    &&& 0 <= i < n
    &&& is_rt(c[i], owner)
    &&& forall|j: int| 0 <= j < n && is_rt(c[j], owner) ==> c[i].rt_deadline->Some_0 <= #[trigger] c[j].rt_deadline->Some_0
    &&& forall|j: int| 0 <= j < i && is_rt(c[j], owner) ==> c[j].rt_deadline->Some_0 > c[i].rt_deadline->Some_0
}
/// `i < n` is the smallest-pass eligible best-effort candidate among the first `n` (ties to the lowest index).
pub open spec fn best_be_idx(c: Seq<Candidate>, owner: u64, i: int, n: int) -> bool {
    &&& 0 <= i < n
    &&& is_be(c[i], owner)
    &&& forall|j: int| 0 <= j < n && is_be(c[j], owner) ==> c[i].pass <= #[trigger] c[j].pass
    &&& forall|j: int| 0 <= j < i && is_be(c[j], owner) ==> c[j].pass > c[i].pass
}
pub open spec fn any_rt(c: Seq<Candidate>, owner: u64, n: int) -> bool {
    exists|j: int| 0 <= j < n && is_rt(c[j], owner)
}
pub open spec fn any_be(c: Seq<Candidate>, owner: u64, n: int) -> bool {
    exists|j: int| 0 <= j < n && is_be(c[j], owner)
}

pub fn partition_next(schedule: &[Window], tick: u64, candidates: &[Candidate]) -> (r: Option<usize>)
    ensures
        win_spec(schedule@, tick) is None ==> r is None,
        win_spec(schedule@, tick) is Some ==> (
            (r is Some) == (any_rt(candidates@, win_spec(schedule@, tick)->Some_0, candidates@.len() as int)
                || any_be(candidates@, win_spec(schedule@, tick)->Some_0, candidates@.len() as int))),
        (r is Some) ==> eligible(candidates@[r->Some_0 as int], win_spec(schedule@, tick)->Some_0),
        (r is Some && any_rt(candidates@, win_spec(schedule@, tick)->Some_0, candidates@.len() as int))
            ==> best_rt_idx(candidates@, win_spec(schedule@, tick)->Some_0, r->Some_0 as int, candidates@.len() as int),
        (r is Some && !any_rt(candidates@, win_spec(schedule@, tick)->Some_0, candidates@.len() as int))
            ==> best_be_idx(candidates@, win_spec(schedule@, tick)->Some_0, r->Some_0 as int, candidates@.len() as int),
{
    let owner = window_at(schedule, tick)?;
    let mut best_rt: Option<(u64, usize)> = None;
    let mut best_be: Option<(u64, usize)> = None;
    let mut i = 0usize;
    while i < candidates.len()
        invariant
            0 <= i <= candidates@.len(),
            owner == win_spec(schedule@, tick)->Some_0,
            (best_rt is None) == !any_rt(candidates@, owner, i as int),
            (best_be is None) == !any_be(candidates@, owner, i as int),
            (best_rt is Some) ==> (
                best_rt->Some_0.1 < i
                && best_rt_idx(candidates@, owner, best_rt->Some_0.1 as int, i as int)
                && best_rt->Some_0.0 == candidates@[best_rt->Some_0.1 as int].rt_deadline->Some_0),
            (best_be is Some) ==> (
                best_be->Some_0.1 < i
                && best_be_idx(candidates@, owner, best_be->Some_0.1 as int, i as int)
                && best_be->Some_0.0 == candidates@[best_be->Some_0.1 as int].pass),
        decreases candidates@.len() - i,
    {
        let c = &candidates[i];
        let eligible = c.runnable && c.partition == owner;
        if eligible {
            match c.rt_deadline {
                Some(d) => match best_rt {
                    Some((bd, _)) if d >= bd => {}
                    _ => best_rt = Some((d, i)),
                },
                None => match best_be {
                    Some((bp, _)) if c.pass >= bp => {}
                    _ => best_be = Some((c.pass, i)),
                },
            }
        }
        i += 1;
    }
    match best_rt {
        Some((_, j)) => Some(j),
        None => match best_be {
            Some((_, j)) => Some(j),
            None => None,
        },
    }
}

} // verus!
