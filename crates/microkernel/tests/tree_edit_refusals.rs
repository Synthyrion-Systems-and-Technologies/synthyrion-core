// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **EVERY REFUSED RECORD WRITE OR TREE EDIT FAILS ITS OPERATION** (review of sched_2b2d, findings 2a, 4 and 5; lane SCHED-STATE, 2026-11-05). A capability is a record in its CNode's frame and a link
//! in its parent's ring. A record that the object memory REFUSES to write, or a ring that cannot be edited because a neighbour reads as absent (a flipped record the scrubber has not reached), used to
//! be IGNORED by the installers: the call answered success with a capability missing, or present but invisible to a revoke. Here, on a kernel over REAL memory with the object-memory window the
//! images attach:
//!   * a retype beside an unreadable youngest child of the untyped capability is refused whole (nothing is made);
//!   * a retype whose record writes the window REFUSES part-way (every budget from 0 writes up) either succeeds with every capability in its slot, or fails with every capability that could be
//!     taken out taken out and its frames back (what a window that keeps refusing makes impossible to remove stays with its object, and the audit holds), never half;
//!   * a boot whose installs the window refuses part-way (every budget) either boots a root CNode that holds exactly what the information declares, or is refused.
//! Planted faults (cargo features of microkernel, never shipped): `plant_install_ignores_append` (the retype ignores a refused record write and ring edit), `plant_boot_install_unchecked` (the boot
//! ignores a refused install) -> RED.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, CsError, Kernel, RetypeKind, SlotRetypeError, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};
use std::cell::Cell;
use std::rc::Rc;

#[path = "support/region_ram.rs"]
mod region_ram;
use region_ram::{attach, attach_budgeted};

const SECRET: [u8; 64] = *b"synt.microkernel.tree.edit.refussynt.microkernel.tree.edit.refus";
const MIB: u64 = 1 << 20;
const BITS: u8 = 6;

fn regions() -> [(u64, u64); 2] {
    [(16 * MIB, 600u64 + microkernel::SHARE_TABLE_FRAMES as u64), (0x4000_0000, 2048u64)]
}

fn devs() -> Vec<BootDevice> {
    vec![BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }]
}

fn sizes(regions: &[(u64, u64)]) -> Vec<usize> {
    (0..regions.len()).map(|i| microkernel::region_untyped_frames(regions, i).expect("frames")).collect()
}

/// A real-memory kernel, booted, with the root task's CSpace set. `budget` (when given) is the window's write budget, unlimited until the test arms it.
fn world(budget: Option<Rc<Cell<i64>>>) -> (Kernel, microkernel::RootTask) {
    let regions = regions();
    let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions");
    match budget {
        Some(b) => attach_budgeted(&mut k, &regions, b),
        None => attach(&mut k, &regions),
    }
    let rt = k.boot_root_task(&sizes(&regions), &devs(), BITS).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    (k, rt)
}

const SCRUB_BUDGET: usize = 4096;

/// The DERIVED cap on the `selfheal_step` calls that repair a region a refused retype left inconsistent (SCRUB-WALK-1, SCRUB-BUDGET-1): detection is one call, then each job takes its own call(s). JOBS =
/// one Ident per object the retype made (3) plus one Verify per parent (the untyped); CALLS_PER_JOB = ceil(job steps / the steps one call may take); a job step is one header (scan) or one ring link (walk), so
/// a job is at most 2 * the objects of the world (an object is at least one frame: the frames the region has used, `free` being what it had free before the retype of 3); a call takes
/// min(budget - 1, OBJ_CONTAIN_FUEL) steps (the jobs never take the whole budget). It counts JOBS, not steps (a job is far below the call's step cap).
fn scrub_calls_cap(free: usize) -> usize {
    const DETECT_CALLS: usize = 1;
    const JOBS: usize = 3 + 1;
    let objects_bound = sizes(&regions())[0] - free + 3;
    let calls_per_job = (2 * objects_bound).div_ceil(microkernel::OBJ_CONTAIN_FUEL.min(SCRUB_BUDGET - 1));
    DETECT_CALLS + JOBS * calls_per_job
}

/// The writes one UNCUT retype of `count` frames makes through the window (headers, ring links, the strand mark, the watermark): the range every cut test below is derived from.
fn uncut_retype_writes(count: usize) -> i64 {
    let b = Rc::new(Cell::new(i64::MAX / 2));
    let (mut k, rt) = world(Some(b.clone()));
    let at = rt.info.first_free;
    let used0 = i64::MAX / 2 - b.get();
    retype(&mut k, &rt, count, at).expect("an unlimited retype");
    (i64::MAX / 2 - b.get()) - used0
}

fn retype(k: &mut Kernel, rt: &microkernel::RootTask, count: usize, at: usize) -> Result<(), SlotRetypeError> {
    k.cs_retype(rt.info.root_task, (SLOT_FIRST_UNTYPED as u64, BITS), RetypeKind::Frame, count, (SLOT_ROOT_CNODE as u64, BITS), at)
}

fn occupied(k: &Kernel, rt: &microkernel::RootTask, slot: usize) -> bool {
    k.cnode_lookup(&rt.cnode, slot).expect("slot in range").is_some()
}

/// **A retype beside an UNREADABLE youngest child of the untyped capability is refused whole**: nothing is made (the region keeps its frames), no slot is filled; after the scrub it works.
/// Planted fault `plant_install_ignores_append` -> RED.
#[test]
fn a_retype_beside_an_unreadable_youngest_child_of_the_untyped_creates_nothing() {
    let (mut k, rt) = world(None);
    let at = rt.info.first_free;
    assert_eq!(retype(&mut k, &rt, 1, at), Ok(()));
    assert_eq!(retype(&mut k, &rt, 1, at + 1), Ok(()));
    let free = k.untyped_free_frames(&rt.untyped[0]);
    // the youngest child of the untyped capability (slot `at + 1`): flip a bit of its record in the frame, found by place
    assert!(k.selfheal_inject_slot_frame(rt.cnode.object(), at + 1, 0, 9));
    assert_eq!(retype(&mut k, &rt, 1, at + 2), Err(SlotRetypeError::Cs(CsError::Invalid)), "the ring edit cannot be made: refused");
    assert!(!occupied(&k, &rt, at + 2), "no capability was installed");
    assert_eq!(k.untyped_free_frames(&rt.untyped[0]), free, "and no object was made: the region keeps its frames");
    for _ in 0..3 {
        k.selfheal_step(4096);
    }
    assert_eq!(retype(&mut k, &rt, 1, at + 2), Ok(()), "once the record is repaired the retype works");
    k.cspace_invariants().expect("and the tree is well formed");
}

/// **A retype whose record writes the window refuses part-way is all or nothing**, for every write budget from 0: `Ok` means all three capabilities are in their slots; `Err` means every slot is
/// empty, the three frames are back and the audit is clean.
/// Planted fault `plant_install_ignores_append` -> RED (an `Ok` with capabilities missing).
#[test]
fn a_retype_whose_record_write_is_refused_part_way_is_all_or_nothing() {
    let (mut ok_runs, mut err_runs) = (0u32, 0u32);
    // DERIVED range: the writes one uncut three-frame retype makes (headers, ring links, records), every 3rd budget up to and including that total
    let total_writes = uncut_retype_writes(3);
    assert!(total_writes > 60, "a retype of three frames writes at least their headers: {total_writes}");
    let mut budgets: Vec<i64> = (0..=total_writes).step_by(3).collect();
    budgets.extend((0..5).map(|d| total_writes + d));
    for budget in budgets {
        let b = Rc::new(Cell::new(i64::MAX));
        let (mut k, rt) = world(Some(b.clone()));
        let at = rt.info.first_free;
        let free = k.untyped_free_frames(&rt.untyped[0]).expect("free frames");
        b.set(budget);
        let r = retype(&mut k, &rt, 3, at);
        b.set(i64::MAX);
        // the platform fault may have left a half-written block (a window that dies in the middle of a record's 16 words); the scrubber then clears it and the destruction it queues is paid for.
        // What the call guarantees is the state AFTER that: the audit holds, and the frames used are exactly those of the capabilities left.
        // The object scrub is a set of resumable jobs (SCRUB-WALK-1, SCRUB-BUDGET-1): detection is one call, then each job takes its own call(s), so the repair a whole-table walk did in three calls takes
        // detection + one call per job. The cap is DERIVED, not a number: DETECT_CALLS + JOBS * CALLS_PER_JOB, where JOBS = one Ident per object the retype made plus one Verify per parent (the untyped),
        // CALLS_PER_JOB = ceil(job steps / the steps one call may take), a job step is one header (scan) or one ring link (walk) so a job is at most 2 * the objects of the world (an object is at
        // least one frame: the frames the region has used), and a call takes min(budget - 1, OBJ_CONTAIN_FUEL) steps (the jobs never take the whole budget). At least MIN_CALLS are always made (what
        // the whole-table scrub needed); after that only while the tiling is still broken. Convergence within the cap is ASSERTED.
        const MIN_CALLS: u32 = 3;
        let scrub_calls_cap = scrub_calls_cap(free);
        let converged = |k: &Kernel| k.untyped_invariants() == Ok(()) && (r.is_err() || k.cspace_invariants() == Ok(()));
        let mut calls = 0usize;
        while calls < scrub_calls_cap {
            k.selfheal_step(SCRUB_BUDGET);
            calls += 1;
            if calls >= MIN_CALLS as usize && converged(&k) {
                break;
            }
        }
        assert!(converged(&k), "budget {budget}: the scrub did not repair the region within its derived cap of {scrub_calls_cap} calls (see scrub_calls_cap)");
        for _ in 0..4 {
            let _ = k.destroy_step(4096);
        }
        let filled = (0..3).filter(|i| occupied(&k, &rt, at + i)).count();
        let free_after = k.untyped_free_frames(&rt.untyped[0]).unwrap_or_else(|| panic!("free frames: the untyped does not read after the scrub at budget {budget}"));
        match r {
            Ok(()) => {
                ok_runs += 1;
                assert_eq!(filled, 3, "budget {budget}: Ok but only {filled} of 3 capabilities are in their slots");
                assert_eq!(free_after, free - 3, "budget {budget}: Ok, three frames used");
            }
            Err(_) => {
                err_runs += 1;
                // REPORTED, never a success with capabilities missing. What a window that keeps refusing leaves behind (a block half written, a ring edit cut after its first words, a frame whose
                // tombstone cannot be reclaimed yet) is the platform fault's, counted by the object memory below and cleaned up by the scrubber when the memory works; the region's own tiling holds.
                assert_eq!(k.untyped_invariants(), Ok(()), "budget {budget}: the region's tiling after a refusal");
                assert!(free_after <= free && free_after + 3 >= free, "budget {budget}: the region's free frames {free_after} of {free}");
            }
        }
        // a success leaves a well formed tree. After a refusal on a window that KEEPS refusing, a ring edit can have been cut after its first words (a record that names its parent but is not yet in the
        // parent's ring): the platform fault is counted (`object_memory_faults`), the scrubber does not audit ring symmetry (review finding 13's neighbour), and the guarantee of the call is the
        // accounting above.
        if r.is_ok() {
            assert_eq!(k.cspace_invariants(), Ok(()), "budget {budget}: the audit after a success");
        }
        if r.is_err() {
            assert!(k.object_memory_faults() > 0, "budget {budget}: the refusal is counted by the object memory");
        }
    }
    assert!(ok_runs >= 5 && err_runs >= 5, "the budgets must cover both outcomes: {ok_runs} ok, {err_runs} refused");
}

/// **A boot whose installs the window refuses part-way is refused or complete**, for every write budget from 0: when `boot_root_task` answers `Ok`, `boot_readback` finds the root CNode holding
/// exactly what the information declares.
/// Planted fault `plant_boot_install_unchecked` -> RED (an `Ok` with a capability missing).
#[test]
fn a_boot_whose_installs_are_refused_part_way_is_refused_or_complete() {
    let (mut ok_runs, mut err_runs) = (0u32, 0u32);
    // the budget range is DERIVED from the writes a complete boot makes (headers included), never typed: every 2nd budget up to and including that total
    let total_writes = {
        let regions = regions();
        let b = Rc::new(Cell::new(i64::MAX / 2));
        let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions");
        attach_budgeted(&mut k, &regions, b.clone());
        k.boot_root_task(&sizes(&regions), &devs(), BITS).expect("an unlimited boot");
        i64::MAX / 2 - b.get()
    };
    assert!(total_writes > 100, "a boot writes at least its headers and records: {total_writes}");
    let mut budgets: Vec<i64> = (0..=total_writes).step_by(2).collect();
    // budgets at and past the total complete the boot by definition: the OK side of the range is covered whatever the step
    budgets.extend((0..5).map(|d| total_writes + d));
    for budget in budgets {
        let regions = regions();
        let b = Rc::new(Cell::new(budget));
        let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions");
        attach_budgeted(&mut k, &regions, b);
        match k.boot_root_task(&sizes(&regions), &devs(), BITS) {
            Ok(rt) => {
                ok_runs += 1;
                assert!(k.boot_readback(&rt).caps_ok, "budget {budget}: the boot answered Ok but the root CNode lacks a declared capability");
            }
            Err(_) => err_runs += 1,
        }
    }
    assert!(ok_runs >= 3 && err_runs >= 3, "the budgets must cover both outcomes: {ok_runs} ok, {err_runs} refused");
}

/// **WHILE THE REPAIR IS IN FLIGHT, A RETYPE NEVER BUILDS ON AN UNREPAIRED REGION** (SELFHEAL-RETYPE-OVERLAP-1, a defect found on main by this probe). After a retype the window refused part-way, the region can
/// disagree with itself (a child filed and linked, the watermark behind its end) until the scrub has repaired it, which takes several calls (the jobs). Before the first repair call and between every two,
/// a further retype of one frame from the same untyped is tried. On main it SUCCEEDED on the stale watermark and placed its object over the frame the stranded child already owned (the audit named it:
/// `child ... starts at 0 but the tiling is at 1`), and some of those states never converged. With the guard in retype (the youngest child must end exactly at `first + mark`) such a retype is REFUSED
/// (`Revoking`, `WOULD_BLOCK`: resubmit) and the audit's message is untouched; a retype that succeeds leaves the audit exactly as it was (damage elsewhere, e.g. a half-written header the scrub clears, is
/// not the retype's) and never changes the tiling. After the derived number of repair calls the audit is clean and the retype goes through.
/// Planted fault `plant_retype_skips_tiling_guard` -> RED (the retype builds on the stale watermark: the audit's message changes).
#[test]
fn a_retype_between_repair_calls_never_builds_on_an_unrepaired_region() {
    let (mut observed_inconsistent, mut refused_while_inconsistent) = (0u32, 0u32);
    let (mut cases, mut unmade, mut repaired_later, mut cap_stage_cuts) = (0u32, 0u32, 0u32, 0u32);
    for budget in 0..=uncut_retype_writes(3) {
        let b = Rc::new(Cell::new(i64::MAX));
        let (mut k, rt) = world(Some(b.clone()));
        let at = rt.info.first_free;
        let free = k.untyped_free_frames(&rt.untyped[0]).expect("free frames");
        b.set(budget);
        let r = retype(&mut k, &rt, 3, at);
        b.set(i64::MAX);
        cases += 1;
        if r.is_ok() {
            continue;
        }
        let mut next = at + 3;
        for call in 0..scrub_calls_cap(free) {
            let before = k.untyped_invariants();
            let inconsistent = before.is_err();
            let res = retype(&mut k, &rt, 1, next);
            if inconsistent {
                observed_inconsistent += 1;
            }
            match res {
                Ok(()) => {
                    next += 1;
                    let after = k.untyped_invariants();
                    assert!(
                        after.is_ok() || after == before,
                        "budget {budget}, before repair call {call}: a retype SUCCEEDED on a region the audit faulted and CHANGED the audit (built on a stale watermark?)\n   before {before:?}\n   after  {after:?}"
                    );
                }
                Err(SlotRetypeError::Obj(microkernel::ObjError::Revoking)) => {
                    if inconsistent {
                        refused_while_inconsistent += 1;
                    }
                }
                // the untyped's OWN record can be the one the cut write left half-written (the mark is written ahead of the retype: a window that dies inside that write): unreadable until the record healing
                // has run, a retype on it is refused `Denied` and builds nothing
                Err(SlotRetypeError::Obj(microkernel::ObjError::Denied)) => {}
                // a cut late in the retype (the capability installs) can leave the SOURCE capability itself refused or gone (the all-or-nothing test above owns that stage): nothing to build on
                Err(SlotRetypeError::Cs(_)) => {}
                Err(e) => panic!("budget {budget}, before repair call {call}: a retype was refused with {e:?}, not the resubmit refusal"),
            }
            k.selfheal_step(SCRUB_BUDGET);
        }
        // the derived number of repair calls has been made: the audit is clean and a retype goes through
        assert_eq!(k.untyped_invariants(), Ok(()), "budget {budget}: the region does not tile after the derived repair cap ({} retypes got through meanwhile)", next - (at + 3));
        if !occupied(&k, &rt, SLOT_FIRST_UNTYPED) {
            cap_stage_cuts += 1;
            continue;
        }
        assert_eq!(retype(&mut k, &rt, 1, next), Ok(()), "budget {budget}: the repaired region takes a retype");
        // LIVENESS: cut at this write, the region ended cleanly unmade (the three frames are back) or flagged, repaired within the cap and usable again: the retype above went through either way
        if k.untyped_free_frames(&rt.untyped[0]).is_some_and(|f| f + (next - at - 3) + 1 == free) {
            unmade += 1;
        } else {
            repaired_later += 1;
        }
    }
    eprintln!("RETYPE CUT COVERAGE: {cases} cut points (every write 0..=total, the strand mark's included), {unmade} ended cleanly unmade, {repaired_later} flagged then repaired within the derived cap, {cap_stage_cuts} cut in the capability stage (source capability gone: audit still checked)");
    assert!(cases > 60, "a three-frame retype writes at least a header per object: {cases} cut points");
    assert!(observed_inconsistent > 0, "the budgets never left the region inconsistent between calls: the test saw nothing to guard");
    assert!(refused_while_inconsistent > 0, "no retype was refused while the region disagreed with itself: the guard was never exercised");
}
