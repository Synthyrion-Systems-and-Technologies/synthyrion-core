// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29-HEAL unit 2b-ii (SCRUB-WALK-1), capability side: the keeper-ring (region bookkeeping) scrub does no whole-ring walk and no allocation in one call. Proven here, each with a plant:
//!
//! 1. TWO DISJOINT SYMMETRIC KEEPER RINGS of one object: every per-cell O(1) check passes, the head cell starts the cap job's closure verification (count the records naming the object by a scan, walk the ring
//!    from the head, compare), which finds the second ring and the rebuild repairs it. Plant `plant_born_verify_skip_closure` (the comparison is skipped) makes this test FAIL by name.
//! 2. A cell that does not name its neighbour back is seen by the per-cell check and the ring is rebuilt.
//! 3. HEAD OF LINE: while a long capability job holds the one job slot, the scrub waits on the cell that needs a job (the born cursor stays on it): each call stays within its budget, does no extra work, and the waiting cell gets
//!    its job when the slot frees; the scrub then completes a whole pass inside the derived bound.
//! Every drive is "until the EXPECTED STATE holds" under a step cap DERIVED from the jobs' bounds (`cap_repair_bound`), with the steps printed: "until idle" is never an end condition (the scrub keeps starting its own jobs).
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind};

const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

struct World {
    k: Kernel,
    t: u64,
    /// The object with the keeper ring under test (a frame with four capabilities).
    o: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.born.scrub.walksynt.microkernel.born.scrub.walk");
    let t = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    // one frame (D0) with three more capabilities for it (D1..D3): a ring of four members; a second frame (D4)
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 4), Ok(()));
    for i in 1..=3u64 {
        assert_eq!(k.cs_copy(t, (in_d(i), 7), (in_d(0), 7), Rights::ALL), Ok(()));
    }
    let o = k.cs_lookup(t, in_d(0), 7).unwrap().unwrap().object;
    k.cspace_invariants().unwrap();
    World { k, t, o }
}

fn cells(k: &Kernel, places: &[u32]) -> Vec<Option<(u32, u32)>> {
    places.iter().map(|p| k.selfheal_born_cell_at_place(*p)).collect()
}

/// **THE STEP BOUND, derived from the jobs' stated costs.** `r` = capability records, `m` = members of the ring. One job: Count scan <= r + CNodes units + walk <= m + 1 + rebuild (two scans of the records, <= 2 (r + CNodes) + 2)
/// units; every `cap_contain_members` call spends at most CONTAIN_FUEL = 256 units (a scan unit costs 1), so a job needs ceil(units / 256) calls, one per scrub step (+2 to start and finish). The born cursor passes the
/// table at >= 8 units a step (a 64-unit budget gives every table 8) over <= r + m occupied cells; the damage may be passed once before the slot is free (the cursor waits on the cell, it is not skipped): TWO passes.
fn cap_repair_bound(r: usize, m: usize) -> usize {
    let scan = r + 16; // records + the CNode table's frame hops of a small world
    let job_units = scan + (m + 1) + 2 * scan + 2;
    let per_job = job_units.div_ceil(256) + 2;
    let pass = (r + m).div_ceil(8) + 1;
    2 * (pass + m * per_job)
}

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
fn two_disjoint_symmetric_keeper_rings_pass_the_cell_check_and_the_closure_verification_repairs_them() {
    let mut w = world();
    let places = w.k.selfheal_born_places(w.o);
    assert_eq!(places.len(), 4, "a ring of four keepers");
    let original = cells(&w.k, &places);
    let set: std::collections::BTreeSet<u32> = places.iter().copied().collect();
    let (p1, p2, p3, p4) = (places[0], places[1], places[2], places[3]);
    // ring A: p1 <-> p2 ; ring B: p3 <-> p4 ; the header's head still points at p1
    assert!(w.k.selfheal_born_set_cell(p1, p2, p2));
    assert!(w.k.selfheal_born_set_cell(p2, p1, p1));
    assert!(w.k.selfheal_born_set_cell(p3, p4, p4));
    assert!(w.k.selfheal_born_set_cell(p4, p3, p3));
    assert_eq!(w.k.selfheal_born_places(w.o).len(), 2, "the ring now closes after two members: the damage is a second, disjoint ring");
    let r = w.k.selfheal_node_ids().len();
    let bound = cap_repair_bound(r, 4);
    let steps = scrub_until(&mut w.k, bound, |k| k.selfheal_born_places(w.o).len() == 4);
    println!("BORN-SCRUB closure: repaired after {steps} scrub steps (bound cap_repair_bound(records={r}, members=4) = {bound})");
    assert!(steps < bound, "the keeper-ring repair did not finish inside the derived bound {bound}");
    let after = w.k.selfheal_born_places(w.o);
    assert_eq!(after.iter().copied().collect::<std::collections::BTreeSet<u32>>(), set, "the ring holds exactly the four keepers again");
    assert_eq!(cells(&w.k, &after), after.iter().map(|p| w.k.selfheal_born_cell_at_place(*p)).collect::<Vec<_>>());
    w.k.cspace_invariants().unwrap();
    let _ = (&original, w.t);
}

#[test]
fn a_cell_that_does_not_name_its_neighbour_back_is_seen_by_the_cell_check_and_the_ring_is_rebuilt() {
    let mut w = world();
    let places = w.k.selfheal_born_places(w.o);
    let (a, b) = (places[1], places[2]);
    // b's prev no longer names a (it names itself): a.next == b but b.prev != a
    let (bn, _) = w.k.selfheal_born_cell_at_place(b).unwrap();
    assert!(w.k.selfheal_born_set_cell(b, bn, b));
    let r = w.k.selfheal_node_ids().len();
    let bound = cap_repair_bound(r, 4);
    let steps = scrub_until(&mut w.k, bound, |k| k.selfheal_born_places(w.o).len() == 4 && k.selfheal_born_cell_at_place(b).is_some_and(|(_, p)| p != b));
    println!("BORN-SCRUB cell check: repaired after {steps} scrub steps (bound {bound})");
    assert!(steps < bound, "the repair did not finish inside the derived bound {bound}");
    let _ = a;
    w.k.cspace_invariants().unwrap();
}

#[test]
fn a_cell_waiting_for_the_busy_job_slot_holds_the_scrub_without_extra_work_and_gets_its_job_when_it_frees() {
    let mut w = world();
    let places = w.k.selfheal_born_places(w.o);
    let (p1, p2, p3, p4) = (places[0], places[1], places[2], places[3]);
    assert!(w.k.selfheal_born_set_cell(p1, p2, p2));
    assert!(w.k.selfheal_born_set_cell(p2, p1, p1));
    assert!(w.k.selfheal_born_set_cell(p3, p4, p4));
    assert!(w.k.selfheal_born_set_cell(p4, p3, p3));
    // a long capability job holds the slot: the containment of the second frame's capability (it takes no step while held)
    let blocker_id = w.k.selfheal_node_ids().into_iter().find(|id| w.k.selfheal_node_slot(*id).is_some_and(|(_, s)| s == 4)).expect("the blocker record (slot 4 of D)");
    assert!(w.k.selfheal_contain_start(blocker_id));
    w.k.selfheal_cap_hold_job(true);
    let budget = 64usize;
    let mut cursors = Vec::new();
    for _ in 0..60 {
        let st = w.k.selfheal_step(budget);
        assert!(st.checked as usize <= budget, "a scrub call checked {} units, more than its budget {budget}", st.checked);
        cursors.push(w.k.selfheal_cap_born_cursor());
    }
    let tail = &cursors[cursors.len() - 20..];
    assert!(tail.windows(2).all(|x| x[0] == x[1]), "the born cursor must STAY on the waiting cell while the job slot is busy: {tail:?}");
    assert!(w.k.selfheal_contain_running(), "the blocker job still holds the slot");
    assert_eq!(w.k.selfheal_born_places(w.o).len(), 2, "no extra work was done while waiting: the second ring is untouched");
    let passes_at_stall = w.k.selfheal_cap_passes();
    w.k.selfheal_cap_hold_job(false);
    let r = w.k.selfheal_node_ids().len();
    let bound = cap_repair_bound(r, 4) + cap_repair_bound(r, 1);
    let o = w.o;
    let steps = scrub_until(&mut w.k, bound, |k| k.selfheal_born_places(o).len() == 4 && k.selfheal_cap_passes() > passes_at_stall);
    println!("BORN-SCRUB head of line: freed, repaired and a whole pass completed after {steps} scrub steps (bound cap_repair_bound(waiting) + cap_repair_bound(blocker) = {bound})");
    assert!(
        steps < bound,
        "the waiting cell's job, the blocker's completion and one whole pass did not finish inside the derived bound {bound}: ring members = {}, passes {} -> {}, a job still runs = {}",
        w.k.selfheal_born_places(w.o).len(),
        passes_at_stall,
        w.k.selfheal_cap_passes(),
        w.k.selfheal_contain_running()
    );
}
