// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN OBJECT ID FINDS ITS HEADER WITH NO INDEX** (HEAP-C unit 2a; the interim heap map `ID_LOCATOR_MAP` is gone). The kernel-level facts, each with the planted fault that turns it RED:
//!   * `a_stale_id_never_reads_a_frame_that_left_the_header_chain` -- `plant_objid_hdr_flag_ignored` (the frame table is not asked);
//!   * `every_id_names_the_slot_that_holds_it_and_a_reused_slot_is_a_new_id` -- `plant_objid_frame_shifted` (the frame field is decoded one bit off), `plant_objhdr_loc_id_unchecked`;
//!   * `a_creation_past_the_id_sequence_is_refused_and_changes_nothing` -- the sequence check is `objstore::hdr_id` (its own unit test pins the edge);
//!   * `the_scrubber_walks_every_header_by_locator_in_constant_steps`;
//!   * `a_destroyed_cnode_id_reads_absent_when_its_table_index_is_reused`.
use super::*;
use crate::objhdr::{loc_frame, loc_slot, HdrMem, FRAME_BYTES};
use crate::objstore::{hdr_id_base, hdr_id_frame, hdr_id_slot, HDR_SEQ_MAX};
use synthyrion_kheal::FaultLog;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.objid.locator.1synt.microkernel.objid.locator.1")
}

/// Revoke everything made from `ut`, to the end.
fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    for _ in 0..10_000 {
        match k.revoke_untyped_step(ut, 64).expect("a revoke step") {
            RevokeStep::Done { .. } => return,
            RevokeStep::More { .. } => {}
        }
    }
    panic!("the revoke did not finish");
}

/// **A stale id never reads a frame that left the header chain**, even when that frame holds a byte-exact, correctly sealed copy of the old header (what a user who was later given the frame
/// could write: the check words are not secret). The frame table's HEADER-FRAME flag is the kernel-held fact a lookup asks first.
#[test]
fn a_stale_id_never_reads_a_frame_that_left_the_header_chain() {
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 8 }, 1).expect("a sub-region")[0];
    let f = k.retype(&sub, RetypeKind::Frame, 1).expect("a frame")[0];
    let fid = f.object();
    let loc = k.o.objs.header_loc(&k.spaces, fid).expect("the frame's header is found from its id");
    let frame = loc_frame(loc);
    assert!(k.o.objs.get(&k.spaces, &fid).is_some());
    // a byte-exact copy of the whole header frame (meta, journal, slots)
    let copy: Vec<u64> = (0..FRAME_BYTES / 8).map(|w| HdrMem::rd(&k.spaces.obj_ram, frame + w * 8).expect("a header-frame word")).collect();
    assert!(copy.iter().any(|w| *w == fid), "the copy holds the header of the frame");
    // the sub-region empties: its header frames leave the chain
    revoke_all(&mut k, &sub);
    assert!(!k.o.objs.chain(&k.spaces).contains(&frame), "the header frame left the chain");
    assert!(!k.spaces.frame_tab.is_hdr(k.spaces.model_of_real(frame)), "and is no header frame in the frame table");
    let faults = k.spaces.obj_ram.faults();
    assert!(k.o.objs.get(&k.spaces, &fid).is_none(), "the id of the deleted frame reads absent");
    // the frame's next holder writes the old words back
    for (w, v) in copy.iter().enumerate() {
        assert!(HdrMem::wr(&mut k.spaces.obj_ram, frame + (w as u64) * 8, *v), "word {w}");
    }
    assert!(k.o.objs.get(&k.spaces, &fid).is_none(), "a stale id read a forged header out of a frame that is not a header frame");
    assert!(!k.o.objs.contains_key(&k.spaces, &fid));
    assert_eq!(k.o.objs.header_loc(&k.spaces, fid), None);
    assert_eq!(k.retyped_frame_phys(&f), None, "and the stale capability names nothing");
    assert_eq!(k.spaces.obj_ram.faults(), faults, "an absent object is not a memory fault");
    assert_eq!(k.selfheal_obj_read_faults(), 0);
}

/// **Every id names the slot that holds it, and a slot that is emptied and refilled holds a NEW id**: the old id (and the capability that carries it) reads absent, quietly.
#[test]
fn every_id_names_the_slot_that_holds_it_and_a_reused_slot_is_a_new_id() {
    let mut k = kernel();
    let root = k.create_root_untyped(256).expect("a root");
    let rid = root.object();
    assert_eq!(hdr_id_base(rid), UNTYPED_BASE);
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a sub-region")[0];
    let mut caps = Vec::new();
    for _ in 0..40 {
        caps.push(k.retype(&sub, RetypeKind::Frame, 1).expect("a frame")[0]);
    }
    caps.push(k.retype(&sub, RetypeKind::Notification, 1).expect("a notification")[0]);
    let mut ids: Vec<u64> = caps.iter().map(|c| c.object()).filter(|i| hdr_id_base(*i) == FRAME_OBJ_BASE).collect();
    ids.push(sub.object());
    ids.push(rid);
    let all = k.o.objs.ids(&k.spaces);
    assert_eq!(all.len(), k.o.objs.len(), "the chain walk lists every header");
    assert_eq!(all.len(), 43, "the root, the sub-region and 41 objects");
    for id in &all {
        let loc = k.o.objs.header_loc(&k.spaces, *id).expect("found from the id alone");
        assert_eq!(hdr_id_slot(*id), loc_slot(loc), "{id:#x}: the id's slot field is the slot");
        assert_eq!(crate::space::FRAME_ARENA_BASE + hdr_id_frame(*id) * FRAME_SIZE, k.spaces.model_of_real(loc_frame(loc)), "{id:#x}: the id's frame field is the header frame");
        assert!(k.o.objs.chain(&k.spaces).contains(&loc_frame(loc)));
        assert!(k.o.objs.get(&k.spaces, id).is_some(), "{id:#x} reads");
    }
    for id in &ids {
        assert!(all.contains(id), "{id:#x} is filed");
    }
    // empty the sub-region and make 41 objects again: the same slots are refilled
    let old: Vec<u64> = all.iter().copied().filter(|i| *i != rid && *i != sub.object()).collect();
    let old_places: Vec<u64> = old.iter().map(|i| k.o.objs.header_loc(&k.spaces, *i).unwrap()).collect();
    revoke_all(&mut k, &sub);
    for id in &old {
        assert!(k.o.objs.get(&k.spaces, id).is_none(), "{id:#x} is gone");
    }
    for _ in 0..41 {
        k.retype(&sub, RetypeKind::Frame, 1).expect("a frame again");
    }
    let new: Vec<u64> = k.o.objs.ids(&k.spaces).into_iter().filter(|i| *i != rid && *i != sub.object()).collect();
    assert_eq!(new.len(), 41);
    let new_places: Vec<u64> = new.iter().map(|i| k.o.objs.header_loc(&k.spaces, *i).unwrap()).collect();
    let reused = old_places.iter().filter(|p| new_places.contains(p)).count();
    assert!(reused >= 30, "the refilled slots are the old ones ({reused} of 41)");
    for id in &old {
        assert!(!new.contains(id), "an id is never handed out twice ({id:#x})");
        assert!(k.o.objs.get(&k.spaces, id).is_none(), "the old id {id:#x} read the object that now sits in its slot");
        assert!(!k.o.objs.contains_key(&k.spaces, id));
    }
    for c in &caps {
        assert_eq!(k.obj_cap(c, Rights::READ, false), Err(ObjError::Denied), "a capability to a deleted object names nothing");
    }
    assert_eq!(k.selfheal_obj_read_faults(), 0, "none of this is a fault");
    assert!(k.untyped_invariants().is_ok(), "{:?}", k.untyped_invariants());
}

/// **A creation the id cannot number is refused and changes nothing** (the sequence field is 32 bits: the id is never truncated, so two objects never share one).
#[test]
fn a_creation_past_the_id_sequence_is_refused_and_changes_nothing() {
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    k.retype(&root, RetypeKind::Frame, 1).expect("a frame");
    let (objs, free) = (k.o.objs.len(), k.spaces.pmm.free_count());
    // the last sequence still makes an object
    k.o.next_frame = HDR_SEQ_MAX - 1;
    let last = k.retype(&root, RetypeKind::Frame, 1).expect("the last frame id")[0];
    assert_eq!(last.object() >> 24 & 0xFFFF_FFFF, HDR_SEQ_MAX);
    assert_eq!(hdr_id_base(last.object()), FRAME_OBJ_BASE, "the last sequence stays inside the frame window");
    assert_eq!(k.retype(&root, RetypeKind::Frame, 1).err(), Some(ObjError::Exhausted), "one past the sequence field");
    assert_eq!(k.retype(&root, RetypeKind::Notification, 1).err(), Some(ObjError::Exhausted));
    assert_eq!(k.o.objs.len(), objs + 1, "the refused retypes filed nothing");
    assert_eq!(k.o.next_frame, HDR_SEQ_MAX, "and the counter did not move");
    // a region: the counter does not move and its frames go back to the allocator
    k.o.next_untyped = HDR_SEQ_MAX;
    assert!(k.create_root_untyped(8).is_none(), "a root past the sequence field is refused");
    assert_eq!(k.o.next_untyped, HDR_SEQ_MAX);
    assert_eq!(k.spaces.pmm.free_count(), free, "the refused root gave its frames back");
    assert_eq!(k.o.objs.len(), objs + 1);
    assert!(k.untyped_invariants().is_ok(), "{:?}", k.untyped_invariants());
}

/// **The scrubber visits every header by LOCATOR, one constant step a unit**: one pass over a table with emptied header frames checks each filed header exactly once, and a cursor standing on a
/// frame that left the chain ends its pass instead of reading that frame.
#[test]
fn the_scrubber_walks_every_header_by_locator_in_constant_steps() {
    let mut k = kernel();
    let root = k.create_root_untyped(512).expect("a root");
    let a = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a")[0];
    let b = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("b")[0];
    for _ in 0..40 {
        k.retype(&a, RetypeKind::Frame, 1).expect("a frame of a");
        k.retype(&b, RetypeKind::Frame, 1).expect("a frame of b");
    }
    let mut log = FaultLog::new();
    let mut cur = objheal::ObjCursor::default();
    let filed = k.o.objs.len();
    let frames = k.o.objs.chain(&k.spaces).len();
    let (mut checked, mut units, mut job_steps) = (0u64, 0usize, 0usize);
    while cur.passes() == 0 {
        let rep = k.obj_scrub(&mut cur, &mut log, [1, 1], usize::MAX);
        checked += rep.stats.checked;
        job_steps += rep.job_steps;
        units += 1;
        // SCRUB-BUDGET-1: a job step (the ring verification of a parent) is charged to the call's units, so each one displaces a table unit: the WALK still takes at most one unit a header and one a frame, and a
        // call that spent a unit on a job step is not a call that walked
        assert!(units <= filed + frames + 2 + job_steps, "a pass takes at most one unit a header and one a frame ({units} calls, {job_steps} of them displaced by job steps)");
    }
    assert!(job_steps > 0, "the pass did start verification jobs (parents), so the displacement term is exercised");
    // THE UPPER BOUND ON THE DISPLACEMENT: a parent's verification is ONE job of a counted scan of the header slots (at most one step a used slot and one a frame hop, plus the one that ends the scan: filed + frames
    // + 1) and a walk of its ring (its kids + 1, at most filed + 1), plus the step that finishes: the units of the job's own phases (objects/objcontain.rs VCount and VWalk, the rows of `obj_contain_run`). A pass
    // starts one job per parent. So the steps are at most parents x (scan + walk + 1); without this a runaway job would still pass the call bound above (PLANT `plant_obj_verify_extra_pass` scans twice: RED).
    let parents = k.o.objs.ids(&k.spaces).into_iter().filter(|i| k.o.objs.view_of(&k.spaces, *i).is_some_and(|v| v.first_child != 0)).count();
    let per_parent = (filed + frames + 1) + (filed + 1) + 1;
    assert!(parents >= 3, "the fixture has the root and the two regions as parents");
    assert!(job_steps <= parents * per_parent, "the verification jobs took {job_steps} steps, above the derived cap {} ({parents} parents x {per_parent})", parents * per_parent);
    assert_eq!(checked as usize, filed, "one pass checked every header once");
    // park the cursor inside region a's headers, then empty region a: its header frames leave the chain under the cursor
    let mut cur = objheal::ObjCursor::default();
    for _ in 0..3 {
        k.obj_scrub(&mut cur, &mut log, [1, 0], usize::MAX);
    }
    let a_frames: Vec<u64> = k.o.objs.ids(&k.spaces).into_iter().filter(|i| k.o.objs.get(&k.spaces, i).is_some_and(|o| o.parent == Some(a.object()))).map(|i| loc_frame(k.o.objs.header_loc(&k.spaces, i).unwrap())).collect();
    revoke_all(&mut k, &a);
    revoke_all(&mut k, &b);
    assert!(a_frames.iter().all(|f| !k.o.objs.chain(&k.spaces).contains(f)));
    let faults = k.spaces.obj_ram.faults();
    let mut steps = 0;
    while cur.passes() < 2 && steps < 1000 {
        k.obj_scrub(&mut cur, &mut log, [1, 0], usize::MAX);
        k.obj_scrub(&mut cur, &mut log, [0, 1], usize::MAX);
        steps += 1;
    }
    assert!(cur.passes() >= 2, "the walk goes on after its frame left the chain");
    assert_eq!(k.spaces.obj_ram.faults(), faults, "and reads nothing that is not a header frame");
    assert!(log.recent(0).is_none(), "nothing was repaired or contained");
}

/// **A destroyed CNode's id reads absent when its table index is reused** (a CNode's header locator sits in the fixed table by that index; the slot's stored id is the whole id).
#[test]
fn a_destroyed_cnode_id_reads_absent_when_its_table_index_is_reused() {
    let mut k = kernel();
    let root = k.create_root_untyped(256).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a sub-region")[0];
    let c1 = k.retype(&sub, RetypeKind::CNode { bits: 4 }, 1).expect("a cnode")[0];
    let id1 = c1.object();
    assert!(crate::cspace::cnode_place(id1).is_some(), "a CNode keeps its capability-space id");
    assert!(k.o.objs.get(&k.spaces, &id1).is_some_and(|o| o.cnode));
    revoke_all(&mut k, &sub);
    assert!(k.o.objs.get(&k.spaces, &id1).is_none(), "the destroyed CNode is gone");
    let c2 = k.retype(&sub, RetypeKind::CNode { bits: 4 }, 1).expect("a cnode again")[0];
    let id2 = c2.object();
    assert_ne!(id1, id2);
    assert_eq!(crate::cspace::cnode_place(id1), crate::cspace::cnode_place(id2), "the table index was reused");
    assert!(k.o.objs.get(&k.spaces, &id2).is_some_and(|o| o.cnode));
    assert!(k.o.objs.get(&k.spaces, &id1).is_none(), "the old CNode id read the CNode that now has its table index");
    assert!(!k.o.objs.contains_key(&k.spaces, &id1));
    assert_eq!(k.selfheal_obj_read_faults(), 0);
}

/// **CNODE-HDR-1 (b): a REFUSED CNode retype leaves nothing behind** (HEADER-PLACEMENT-1: EXHAUSTED when there is no room, nothing left behind). The retype made each CNode (its header written into its frames, its
/// table entry set) before it filed the object header, and a refused filing took back the object headers only: the CNode stayed registered over frames the region no longer charged, and the next object made
/// from the region overwrote its header (the audit: "a header that does not verify"; found at the sequence `[12, 0, 15, 12, 2]` of `sel4_equiv`). The filing is refused with the crate's `cfg(test)` hook
/// `ObjMap::refuse_filings_after` (the object memory's write cut cannot reach it: every cut refuses in the CNode's own registration, before the filing). Two cases: the only CNode of the call is refused,
/// and the SECOND of a two-CNode call is refused after the first was filed and linked (the first must be taken back too). Each must leave: the region's free frames as they were, the slot tree auditing clean
/// with no stray CNode, a notification made next auditing clean (no header overwritten), and the table indexes given back (the next CNodes take the same indexes).
/// Planted fault `plant_cnode_hdr_rollback_leaks` (nothing is taken back, as before) -> RED.
#[test]
fn a_refused_cnode_retype_leaves_nothing_behind() {
    fn world() -> (Kernel, SealedCap) {
        let mut k = kernel();
        let root = k.create_root_untyped(256).expect("a root");
        let sub = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a sub-region").remove(0);
        // one object first, so the region's header frame exists before the refusal (the refusal then charges nothing at all)
        k.retype(&sub, RetypeKind::Notification, 1).expect("a notification");
        (k, sub)
    }
    // the indexes the next two CNodes take on an untouched world
    let (mut k, sub) = world();
    let both = k.retype(&sub, RetypeKind::CNode { bits: 1 }, 2).expect("two CNodes");
    let idxs: Vec<Option<usize>> = both.iter().map(|c| crate::cspace::cnode_place(c.object())).collect();
    for (case, count, allow) in [("the only CNode is refused", 1usize, 0u32), ("the second of two is refused", 2, 1)] {
        let (mut k, sub) = world();
        let free = k.untyped_free_frames(&sub);
        k.o.objs.refuse_filings_after(Some(allow));
        let r = k.retype(&sub, RetypeKind::CNode { bits: 1 }, count);
        k.o.objs.refuse_filings_after(None);
        assert_eq!(r.map(|_| ()), Err(ObjError::Exhausted), "{case}: the filing is refused");
        assert_eq!(k.untyped_free_frames(&sub), free, "{case}: a refused retype charges nothing");
        assert_eq!(k.untyped_invariants(), Ok(()), "{case}: untyped tree");
        assert_eq!(k.cspace_invariants(), Ok(()), "{case}: a refused retype leaves no CNode registered");
        assert!(k.retype(&sub, RetypeKind::Notification, 1).is_ok(), "{case}: a notification takes the frame");
        assert_eq!(k.cspace_invariants(), Ok(()), "{case}: the notification overwrote no header (the refused CNode's header was not left in uncharged frames)");
        let again = k.retype(&sub, RetypeKind::CNode { bits: 1 }, 2).expect("two CNodes after the refusal");
        let got: Vec<Option<usize>> = again.iter().map(|c| crate::cspace::cnode_place(c.object())).collect();
        let mut want = idxs.clone();
        let mut have = got.clone();
        want.sort();
        have.sort();
        assert_eq!(have, want, "{case}: the refused CNodes' table indexes were given back");
        assert_eq!(k.cspace_invariants(), Ok(()), "{case}: the CNodes made after the refusal audit clean");
    }
}

// ---- SELFHEAL-RETYPE-OVERLAP-1: the `stranded` mark in the untyped's own record ----

/// Run the object containment job to its end (a step takes at most `OBJ_CONTAIN_FUEL`).
fn run_obj_job(k: &mut Kernel) {
    let mut log = FaultLog::new();
    for _ in 0..1000 {
        if !k.obj_contain_running() {
            return;
        }
        let mut rep = objheal::ObjReport::new();
        k.obj_contain_run(256, &mut rep, &mut log);
    }
    panic!("the object job did not finish");
}

fn stranded(k: &Kernel, id: u64) -> bool {
    k.o.objs.get(&k.spaces, &id).expect("the region reads").is_stranded()
}

/// **A verification already in flight when a retype strands the region does NOT release it**, and the one that began with the flag set does. The mark is only cleared by a verification that BEGAN with it
/// set: while it is set no retype can start (it is refused), so nothing can strand the region during that verification's flight and it sees every header that names the parent. A verification that began
/// with the flag clear may already have counted the kids without the stranded header, so it never clears the flag. (No epoch: nothing to wrap.)
/// Planted fault `plant_strand_clears_early` -> RED (any verification clears the mark).
#[test]
fn a_verify_in_flight_when_a_retype_strands_the_region_does_not_release_it() {
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 16 }, 1).expect("a sub-region")[0];
    k.retype(&sub, RetypeKind::Frame, 2).expect("two frames");
    let id = sub.object();
    assert!(!stranded(&k, id));
    run_obj_job(&mut k);
    // a verification of the ring begins with the flag CLEAR (the scrub's ordinary visit)
    assert!(k.obj_verify_start(id, false), "the verification starts");
    // a retype strands the region while it is in flight (its mark is written ahead of its first header)
    assert!(k.strand_begin(id), "the mark is written");
    assert!(stranded(&k, id));
    run_obj_job(&mut k);
    assert!(stranded(&k, id), "a verification that began BEFORE the stranding released it");
    assert_eq!(k.retype(&sub, RetypeKind::Frame, 1), Err(ObjError::Revoking), "and the region refuses retypes");
    // the verification that BEGINS with the flag set repairs and releases it, and the region takes a retype again
    // (the refused retype's guard has already asked for it; either way one starts now, with the flag set)
    if !k.obj_contain_running() {
        assert!(k.obj_verify_start(id, false));
    }
    run_obj_job(&mut k);
    assert!(!stranded(&k, id), "the repair verification releases the mark");
    k.retype(&sub, RetypeKind::Frame, 1).expect("the repaired region takes a retype");
    k.untyped_invariants().expect("and tiles");
}

/// **The mark is released only when the region TILES after the repair.** A child whose frames run past the region leaves the watermark plus the header frames over the region's size whatever the repair
/// does to the watermark: the verification finishes (the ring is intact), the flag STAYS, the scrub counts the region `unrepairable` and the region keeps refusing retypes.
/// Planted fault `plant_strand_clear_skips_tiling_check` -> RED (the flag is cleared without asking).
#[test]
fn the_mark_stays_while_the_region_does_not_tile_after_the_repair() {
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 16 }, 1).expect("a sub-region")[0];
    let kids = k.retype(&sub, RetypeKind::Frame, 2).expect("two frames");
    let id = sub.object();
    let h = k.o.objs.get(&k.spaces, &id).expect("the region reads");
    assert!(h.hdr > 0, "the region carries header frames at its top");
    // the youngest child claims the whole region: no repair of the watermark can make mark + header frames fit
    let region_frames = h.frames;
    {
        let mut c = k.o.objs.get_mut(&mut k.spaces, &kids[1].object()).expect("the child reads");
        c.frames = region_frames;
    }
    assert!(k.strand_begin(id));
    assert!(k.obj_verify_start(id, false), "a repair verification (flag set)");
    let (mut log, mut unrepairable) = (FaultLog::new(), 0u64);
    for _ in 0..1000 {
        if !k.obj_contain_running() {
            break;
        }
        let mut rep = objheal::ObjReport::new();
        k.obj_contain_run(256, &mut rep, &mut log);
        unrepairable += rep.stats.unrepairable;
    }
    assert!(!k.obj_contain_running(), "the verification finished");
    assert!(stranded(&k, id), "the flag was released although the region does not tile");
    assert!(unrepairable >= 1, "and the region was counted unrepairable");
    assert_eq!(k.retype(&sub, RetypeKind::Frame, 1), Err(ObjError::Revoking), "the region keeps refusing retypes");
}

/// **The bit is part of the record: it heals with it, and two disagreeing copies are refused.** `stranded` is bit 6 of the flags word of the untyped's header slot. A flip of it in the slot (the data
/// copy) is caught by the next read (the header reads as absent, never as a header with the other flag value) and the record healing restores the exact old state, flag included; a flip of it in the
/// data word AND of the matching check word (two copies that disagree with each other and with the parity) is not repairable: the header stays unreadable and is refused by name, as for every other flag.
#[test]
#[cfg(feature = "fault_injection")]
fn the_stranded_bit_heals_with_its_record_and_two_disagreeing_copies_are_refused() {
    use crate::objhdr::DATA_WORDS;
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 16 }, 1).expect("a sub-region")[0];
    k.retype(&sub, RetypeKind::Frame, 1).expect("a frame");
    let id = sub.object();
    for set in [false, true] {
        if set {
            assert!(k.strand_begin(id));
        }
        assert_eq!(stranded(&k, id), set);
        // one copy flipped: refused by the read, then healed to the exact old state
        assert!(k.o.objs.inject_slot(&mut k.spaces, id, 2, 6), "flag bit 6 of the flags word flips");
        assert!(k.o.objs.get(&k.spaces, &id).is_none(), "stranded={set}: a header with a flipped flag bit reads as ABSENT, not as a header with the other flag value");
        // the RECORD's own healing (the slot's check words and parity), not the verification the scrub would also start for a stranded region
        assert!(k.o.objs.heal(&mut k.spaces, &id).is_some(), "stranded={set}: the record heals");
        assert_eq!(k.o.objs.get(&k.spaces, &id).map(|o| o.is_stranded()), Some(set), "stranded={set}: the record healing restored the flag exactly");
        k.untyped_invariants().expect("and the tiling holds");
    }
    // two copies that disagree: the data word's bit 6 AND the check word that covers it (word DATA_WORDS + 2/2... the guard of data word 2): the record cannot say which is right
    assert!(k.o.objs.inject_slot(&mut k.spaces, id, 2, 6));
    assert!(k.o.objs.inject_slot(&mut k.spaces, id, DATA_WORDS + 2 / 2, 2));
    assert!(k.o.objs.inject_slot(&mut k.spaces, id, DATA_WORDS + DATA_WORDS / 2, 40));
    assert!(k.o.objs.get(&k.spaces, &id).is_none(), "disagreeing copies: refused, never read");
    let _ = k.o.objs.heal(&mut k.spaces, &id);
    assert!(k.o.objs.get(&k.spaces, &id).is_none(), "and the record healing cannot say which copy is right: the header stays refused (the scrub then contains it, as for every other flag)");
}

/// **A ring whose closing link is STALE is rebuilt by the verification, the region then tiles, and a retype goes through.** The budget-510 shape: the oldest child's `prev` names an OLDER child instead of the
/// youngest (a link edit cut after the new child's own words, before the oldest's `prev` moved). `last_child` (the oldest's `prev`) then takes a middle child for the youngest, which ends exactly at the
/// watermark, so a tiling check that trusts it sees nothing wrong. The guard refuses (the ring does not close on it); the verification, whose walk by `next` ends at the real youngest, finds the oldest's
/// `prev` is not it and REBUILDS the ring; afterwards the closing link names the youngest, the audit holds and the region takes a retype.
/// Planted fault `plant_obj_verify_skip_closing_link` -> RED (the verification calls the stale ring clean and the closing link stays wrong).
#[test]
fn a_stale_closing_link_is_rebuilt_by_the_verification_and_the_region_tiles_again() {
    let mut k = kernel();
    let root = k.create_root_untyped(64).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 16 }, 1).expect("a sub-region")[0];
    let kids = k.retype(&sub, RetypeKind::Frame, 3).expect("three frames");
    let (id, oldest, middle, youngest) = (sub.object(), kids[0].object(), kids[1].object(), kids[2].object());
    run_obj_job(&mut k);
    k.untyped_invariants().expect("the region tiles before the damage");
    assert_eq!(k.o.objs.view_of(&k.spaces, oldest).map(|v| v.prev), Some(youngest), "the oldest's `prev` names the youngest");
    // the stale closing link: the oldest's `prev` names the MIDDLE child
    assert!(k.o.objs.ring_set_prev(&mut k.spaces, oldest, middle));
    assert_eq!(k.o.objs.last_child(&k.spaces, &id), Some(middle), "`last_child` now takes the middle child for the youngest");
    // the retype's guard sees the ring does not close on it: refused, whatever the watermark says
    assert_eq!(k.retype(&sub, RetypeKind::Frame, 1), Err(ObjError::Revoking), "the guard refuses a ring whose closing link is stale");
    // a verification (it may already have been asked for by the refused retype) rebuilds it
    if !k.obj_contain_running() {
        assert!(k.obj_verify_start(id, false));
    }
    run_obj_job(&mut k);
    assert_eq!(k.o.objs.view_of(&k.spaces, oldest).map(|v| v.prev), Some(youngest), "the verification rebuilt the closing link: the oldest's `prev` names the youngest again");
    assert_eq!(k.o.objs.last_child(&k.spaces, &id), Some(youngest));
    k.untyped_invariants().expect("the region tiles again");
    k.retype(&sub, RetypeKind::Frame, 1).expect("and takes a retype");
}
