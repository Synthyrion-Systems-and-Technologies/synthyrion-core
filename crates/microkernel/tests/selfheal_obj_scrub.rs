// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29-HEAL unit 2b-ii (SCRUB-WALK-1): the object scrub does no whole-table walk in one call. Proven here, each with a plant:
//!
//! 1. TWO DISJOINT RINGS (condition 1): two separate, SYMMETRIC rings of children under one parent, `first_child` pointing into only one. The O(1) local link check passes on every header (it is necessary,
//!    not sufficient); the object job's closure verification (count the kids by a scan, walk the ring from `first_child`, compare) catches it and the rebuild repairs it to exactly the original links.
//!    Plant `plant_obj_verify_skip_closure` (the comparison is skipped) makes this test FAIL by name.
//! 2. A broken ring that the local check DOES see (a neighbour that does not name the header back) is repaired the same way.
//! 3. A header slot that neither verifies nor tells its id (the id word is damaged too) is IDENTIFIED by the job (a scan for a link word that names the slot) and condemned like a header with that id.
use synthyrion_caps::Rights;
use synthyrion_kheal::Target;
use microkernel::{Kernel, RetypeKind};

const SECRET: [u8; 64] = *b"synt.microkernel.obj.scrub.walk.synt.microkernel.obj.scrub.walk.";

struct World {
    k: Kernel,
    ut: synthyrion_capauth::SealedCap,
    p: synthyrion_capauth::SealedCap,
    kids: Vec<u64>,
}

/// ut (64) -> p (16) -> four frames (one ring of four children, oldest first).
fn world() -> World {
    let mut k = Kernel::with_secret(SECRET);
    let ut = k.create_root_untyped(64).unwrap();
    let p = k.retype(&ut, RetypeKind::Untyped { frames: 16 }, 1).unwrap().remove(0);
    let kids: Vec<u64> = k.retype(&p, RetypeKind::Frame, 4).unwrap().iter().map(|c| c.object()).collect();
    let _ = Rights::ALL;
    World { k, ut, p, kids }
}

fn links(k: &Kernel, ids: &[u64]) -> Vec<Option<(u64, u64, u64, u64)>> {
    ids.iter().map(|i| k.selfheal_obj_links(*i)).collect()
}

/// **THE STEP BOUND, derived from the jobs' stated costs** (never an arbitrary large number). `n` = headers (a header-slot scan visits at most `2n` slots: a used slot or a frame hop), `kids` = the most
/// children one parent has, `parents` = headers that have children. One job: Count scan <= 2n units + walk <= kids + 1 + rebuild kids x (2n scan + 1 placement) + close + the second verification (2n + kids + 1)
/// units; every `obj_contain` call spends at most OBJ_CONTAIN_FUEL = 256 units, so a job needs ceil(units / 256) calls, and the scrub calls it once per step (+2 for starting and finishing). The cursor
/// passes the table at >= 8 units a step (a 64-unit budget gives every table 8); the damage may be passed once before the job slot is free (the cursor waits on the header, it is not skipped), so TWO passes.
fn repair_bound(n: usize, kids: usize, parents: usize) -> usize {
    let job_units = 2 * n + (kids + 1) + kids * (2 * n + 1) + 1 + 2 * n + (kids + 1);
    let per_job = job_units.div_ceil(256) + 2;
    let pass = (2 * n).div_ceil(8) + 1;
    2 * (pass + parents * per_job)
}

/// Drive the scrub until `done` holds (counted: never hangs); the number of steps, or `bound` when it never held. The scrub's own verification jobs keep starting (one per parent per pass), so a job running
/// or not is no end condition: the state asked for is.
fn scrub_until(k: &mut Kernel, bound: usize, done: impl Fn(&Kernel) -> bool) -> usize {
    for n in 0..bound {
        if done(k) {
            return n;
        }
        k.selfheal_step(64);
    }
    bound
}

#[test]
fn two_disjoint_symmetric_rings_pass_the_local_check_and_the_closure_verification_repairs_them() {
    let mut w = world();
    let p = w.p.object();
    let mut ids = w.kids.clone();
    ids.push(p);
    let original = links(&w.k, &ids);
    let (c1, c2, c3, c4) = (w.kids[0], w.kids[1], w.kids[2], w.kids[3]);
    // ring A: c1 <-> c2 ; ring B: c3 <-> c4 ; the parent points into ring A only
    assert!(w.k.selfheal_obj_set_links(c1, 0, c2, c2));
    assert!(w.k.selfheal_obj_set_links(c2, 0, c1, c1));
    assert!(w.k.selfheal_obj_set_links(c3, 0, c4, c4));
    assert!(w.k.selfheal_obj_set_links(c4, 0, c3, c3));
    assert!(w.k.selfheal_obj_set_links(p, c1, links(&w.k, &[p])[0].unwrap().2, links(&w.k, &[p])[0].unwrap().3));
    for id in &ids {
        assert!(!w.k.selfheal_obj_link_bad(*id), "the local link check passes on {id:#x}: the damage is invisible to it (necessary, not sufficient)");
    }
    assert_ne!(links(&w.k, &ids), original, "the tampering changed the links");
    let bound = repair_bound(w.k.selfheal_obj_ids().len(), 4, 2);
    let steps = scrub_until(&mut w.k, bound, |k| links(k, &ids) == original);
    println!("OBJ-SCRUB closure: repaired after {steps} scrub steps (bound repair_bound(n, kids=4, parents=2) = {bound})");
    assert!(steps < bound, "the repair did not finish inside the derived bound {bound}");
    assert_eq!(links(&w.k, &ids), original, "the closure verification found the second ring and the rebuild restored exactly the original links");
    assert!(w.k.selfheal_counters().1 >= 1, "the repair was counted");
    w.k.untyped_invariants().unwrap();
    let _ = &w.ut;
}

#[test]
fn a_neighbour_that_does_not_name_the_header_back_is_seen_by_the_local_check_and_repaired() {
    let mut w = world();
    let p = w.p.object();
    let mut ids = w.kids.clone();
    ids.push(p);
    let original = links(&w.k, &ids);
    let (a, b) = (w.kids[1], w.kids[2]);
    // b's prev no longer names a (it names itself): a.next == b but b.prev != a
    let (_, bf, bn, _) = links(&w.k, &[b])[0].unwrap();
    assert!(w.k.selfheal_obj_set_links(b, bf, bn, b));
    assert!(w.k.selfheal_obj_link_bad(a), "the local check sees a neighbour that does not name it back");
    let bound = repair_bound(w.k.selfheal_obj_ids().len(), 4, 2);
    let steps = scrub_until(&mut w.k, bound, |k| links(k, &ids) == original);
    println!("OBJ-SCRUB local check: repaired after {steps} scrub steps (bound {bound})");
    assert!(steps < bound, "the repair did not finish inside the derived bound {bound}");
    assert_eq!(links(&w.k, &ids), original, "the ring is rebuilt to the original");
}

#[test]
fn a_header_slot_that_does_not_tell_its_id_is_identified_by_the_job_and_condemned() {
    let mut w = world();
    let victim = w.kids[2];
    let sibling = w.kids[1];
    // the slot's data words are past repair AND its id word is damaged: neither the slot nor its id word verifies
    assert!(w.k.selfheal_inject_obj_slot(victim, 0, 3));
    assert!(w.k.selfheal_inject_obj_slot(victim, 0, 9));
    assert!(w.k.selfheal_inject_obj_slot(victim, 4, 2));
    assert!(w.k.selfheal_inject_obj_slot(victim, 5, 6));
    let n = w.k.selfheal_obj_ids().len();
    let bound = repair_bound(n, n, n);
    let steps = scrub_until(&mut w.k, bound, |k| !k.selfheal_obj_ids().contains(&victim));
    println!("OBJ-SCRUB ident: condemned after {steps} scrub steps (bound {bound})");
    assert!(steps < bound, "the identification and condemnation did not finish inside the derived bound {bound}");
    assert!(!w.k.selfheal_obj_ids().contains(&victim), "the header was identified (a sibling's link word names its slot) and condemned");
    assert!(w.k.selfheal_obj_ids().contains(&sibling), "its sibling is untouched");
    let _ = Target::Word(0);
}

/// **HEAD OF LINE** (SCRUB-WALK-1 fairness): while a long job holds the one job slot, the scrub WAITS on the header that needs a job (its cursor stays on it, so it is never passed over). Proven here:
///   (1) while the job runs, every scrub call returns within its per-call bound (`checked <= budget`) and does no extra work: the cursor does not move, the damaged ring is untouched, the pass does not complete;
///   (2) the waiting header gets its job as soon as the slot frees (the ring is repaired to the original links);
///   (3) the scrub then resumes and completes a whole pass inside the derived bound (`repair_bound` of the blocker plus every parent's job).
#[test]
fn a_header_waiting_for_the_busy_job_slot_holds_the_scrub_without_extra_work_and_gets_its_job_when_it_frees() {
    let mut w = world();
    let p = w.p.object();
    let q = w.k.retype(&w.ut, RetypeKind::Untyped { frames: 8 }, 1).unwrap().remove(0);
    let _qf = w.k.retype(&q, RetypeKind::Frame, 1).unwrap();
    let ids = w.kids.clone();
    // the ring under test is the four kids' links and the parent's `first_child`. The parent's OWN sibling links are left out: the blocker job condemns the region next to it, which legitimately rewrites
    // them (that is the point of the blocker), so they cannot be part of "restored".
    let state = |k: &Kernel| -> (Vec<Option<(u64, u64, u64, u64)>>, u64) { (links(k, &ids), links(k, &[p])[0].unwrap().1) };
    let original = state(&w.k);
    let (c1, c2, c3, c4) = (w.kids[0], w.kids[1], w.kids[2], w.kids[3]);
    assert!(w.k.selfheal_obj_set_links(c1, 0, c2, c2));
    assert!(w.k.selfheal_obj_set_links(c2, 0, c1, c1));
    assert!(w.k.selfheal_obj_set_links(c3, 0, c4, c4));
    assert!(w.k.selfheal_obj_set_links(c4, 0, c3, c3));
    let (_, _, pn, pp) = links(&w.k, &[p])[0].unwrap();
    assert!(w.k.selfheal_obj_set_links(p, c1, pn, pp));
    // a long job holds the slot: the containment of the second region (it takes no step while held)
    assert!(w.k.selfheal_obj_contain_start(q.object()));
    w.k.selfheal_obj_hold_job(true);
    let budget = 64usize;
    let mut cursors = Vec::new();
    for _ in 0..60 {
        let st = w.k.selfheal_step(budget);
        assert!(st.checked as usize <= budget, "a scrub call checked {} units, more than its budget {budget}", st.checked);
        cursors.push(w.k.selfheal_obj_cursor());
    }
    let tail = &cursors[cursors.len() - 20..];
    assert!(tail.windows(2).all(|x| x[0] == x[1]), "the walk's cursor must STAY on the waiting header while the job slot is busy: {tail:?}");
    assert!(w.k.selfheal_obj_contain_running(), "the blocker job still holds the slot");
    assert_ne!(state(&w.k), original, "no extra work was done while waiting: the damaged ring is untouched");
    let passes_at_stall = w.k.selfheal_obj_passes();
    // (2) + (3): release the slot
    w.k.selfheal_obj_hold_job(false);
    let n = w.k.selfheal_obj_ids().len();
    let bound = repair_bound(n, 4, 4) + repair_bound(n, 2, 1);
    let steps = scrub_until(&mut w.k, bound, |k| state(k) == original && !k.selfheal_obj_ids().contains(&q.object()) && k.selfheal_obj_passes() > passes_at_stall);
    println!("OBJ-SCRUB head of line: freed, repaired and a whole pass completed after {steps} scrub steps (bound repair_bound(blocker) + repair_bound(parents) = {bound})");
    assert!(
        steps < bound,
        "the waiting header's job, the blocker's completion and one whole pass did not finish inside the derived bound {bound}: ring restored = {}, blocker region gone = {}, passes {} -> {}, a job still runs = {}",
        state(&w.k) == original,
        !w.k.selfheal_obj_ids().contains(&q.object()),
        passes_at_stall,
        w.k.selfheal_obj_passes(),
        w.k.selfheal_obj_contain_running()
    );
}
