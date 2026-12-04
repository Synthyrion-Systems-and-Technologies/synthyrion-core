// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29-HEAL 2b-iii part B, U3: REGION-DROP-STEP-1. A task's region records are returned in BOUNDED steps, every caller of `retire_task` is bounded, and a task with many regions is finished by the
//! timer tick's scrub quantum with no poisoning event. What drives it: `Kernel::scrub_on_tick` (one `selfheal_step(TICK_SCRUB_UNITS)` per timer tick; selfheal_tick.rs) runs `region_drain_step`.
//!
//! Planted faults (cargo features, never shipped), each RED in its own named test: `plant_region_step_unlinks_nothing`, `plant_region_step_skips_one`, `plant_region_n_unmasked`.
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; these tests are about the retirement, not admission
use crate::*;
use synthyrion_caps::Rights;

const VA: u64 = 0x4000_0000;
const MANY: u64 = 300;

fn world(tag: u8) -> (Kernel, u64) {
    let mut secret = *b"synt.microkernel.u3.passes.k0000synt.microkernel.u3.passes.k0000";
    secret[31] = tag;
    let mut k = Kernel::with_secret(secret);
    assert!(k.spaces.legacy_window_prepare(KERNEL_ASPACE_ROOT, VA, 1, 8, 0).is_ok(), "the tree and a supply for the record frames are made");
    let t = k.spawn();
    (k, t)
}

fn give_regions(k: &mut Kernel, t: u64, n: u64) {
    for i in 0..n {
        assert!(k.region_add(t, KERNEL_ASPACE_ROOT, VA + i * 0x20_0000, 0x1000), "region {i}");
    }
}

/// Ticks until the row is gone, at most `limit`; returns how many it took and the largest drop of the count in one tick.
fn drain(k: &mut Kernel, t: u64, limit: usize) -> (usize, u64) {
    let (mut ticks, mut worst) = (0usize, 0u64);
    while k.tasks.contains_key(&t) && ticks < limit {
        let before = k.tasks.get(&t).map_or(0, |r| r.region_n());
        let _ = k.scrub_on_tick();
        let after = k.tasks.get(&t).map_or(0, |r| r.region_n());
        worst = worst.max(before.saturating_sub(after));
        ticks += 1;
    }
    (ticks, worst)
}

/// **A task with 300 regions (several record frames) that exits is returned over BOUNDED steps by the tick, with no poisoning, and the mapper loses nothing.** The first call returns at most
/// REGION_DROP_PER_STEP records and leaves the row retiring; each tick returns at most that many; the row is gone within ceil(300 / 32) ticks; and 300 new regions then take every record from the free list
/// (the free-frame count does not move), so no record leaked.
/// Planted faults: `plant_region_step_unlinks_nothing` (the row never goes: the bounded-ticks assertion is RED), `plant_region_step_skips_one` (a record leaks: the second round draws a new frame).
#[test]
fn a_task_with_many_regions_is_returned_in_bounded_steps_by_the_tick_and_nothing_leaks() {
    let (mut k, t) = world(1);
    give_regions(&mut k, t, MANY);
    let frames_full = k.frames_free();
    k.retire_task(t);
    let per = crate::mapchain::REGION_DROP_PER_STEP as u64;
    let row = k.tasks.get(&t).expect("a task with 300 regions is still a row after its first step");
    assert!(row.region_retiring(), "the row is retiring");
    assert!(row.region_n() >= MANY - per, "the first step returned at most {per} records, {} are left", row.region_n());
    let bound = MANY.div_ceil(per) as usize;
    let (ticks, worst) = drain(&mut k, t, bound + 1);
    assert!(!k.tasks.contains_key(&t), "the row is gone within {bound} ticks (it took {ticks})");
    assert!(worst <= per, "no tick returned more than {per} records (worst {worst})");
    // nothing leaked: a second 300 regions draw every record from the free list
    let u = k.spawn();
    give_regions(&mut k, u, MANY);
    assert_eq!(k.frames_free(), frames_full, "the mapper's free count is exactly what it was with the first 300 held");
}

/// **A retiring row's count reads as a count, and the flag is never one.** After the first step of a 300-region retirement the count is exactly 300 minus what the step returned (nothing like 2^63),
/// the chain lists exactly that many regions, and the flag is read through its own accessor. The flag bit is above any count (compile-time assert in mapchain.rs).
/// Planted fault `plant_region_n_unmasked`: the count is read with the flag -> RED.
#[test]
fn a_retiring_rows_region_count_never_shows_the_flag() {
    let (mut k, t) = world(2);
    give_regions(&mut k, t, MANY);
    k.retire_task(t);
    let row = k.tasks.get(&t).expect("retiring row");
    let n = row.region_n();
    assert!(row.region_retiring());
    assert!(n < MANY && n >= MANY - crate::mapchain::REGION_DROP_PER_STEP as u64, "a count, not a flag: {n}");
    assert_eq!(k.regions_in_map_order(t).map(|v| v.len() as u64), Some(n), "the chain holds exactly the counted regions");
    assert!(crate::tasktable::REGION_RETIRING > u64::from(u32::MAX) * 2, "the flag bit is above every record count");
}

/// **A task that is retiring cannot be reused, and its old capability reaches nothing.** While its row still holds records: the ids new tasks take are all fresh (the id counter only moves up, and a row that
/// exists is never an id the table hands out again), its old regions are untouched by them, and a capability minted for it before it died (it still VERIFIES: the epoch slot of a task nobody revoked
/// does not change a capability's epoch) names only that id: while the retiring row still holds the id the liveness net (CAP-REUSE-1) refuses it (`Denied`), once the row is gone it reaches no object
/// (`Invalid`), and by id it never reaches another task.
#[test]
fn a_retiring_task_is_not_reused_and_its_old_capability_reaches_nothing() {
    let (mut k, t) = world(3);
    give_regions(&mut k, t, MANY);
    let cap = k.sealed_task_cap(t, Rights::WRITE);
    k.retire_task(t);
    assert!(k.tasks.contains_key(&t), "the row is still there (300 regions)");
    let held = k.regions_in_map_order(t).map(|v| v.len());
    let (n1, n2) = (k.spawn(), k.spawn());
    assert!(n1 > t && n2 > n1, "new tasks take fresh ids ({n1}, {n2} after {t})");
    assert_eq!(k.regions_in_map_order(t).map(|v| v.len()), held, "the old records are untouched by new tasks");
    // CAP-REUSE-1: while the retiring row still exists at the id, the liveness net refuses the dead task's capability (`Dead` verifies only when nothing lives at the id): `Denied`; once the row is gone it
    // verifies and reaches no object: `Invalid` (asserted after the drain below)
    assert_eq!(k.restart_task(&cap), SysResult::Denied, "while the retiring row holds the id the net refuses the old capability");
    assert!(k.tasks.contains_key(&n1) && k.tasks.contains_key(&n2), "and it did not touch the new ones");
    let (ticks, _) = drain(&mut k, t, 12);
    assert!(!k.tasks.contains_key(&t) && ticks <= 12, "the row drains");
    assert_eq!(k.restart_task(&cap), SysResult::Invalid, "still refused once the row is gone");
    let n3 = k.spawn();
    assert!(n3 > n2, "ids keep rising after the drain");
}

/// **RECLAMATION DOES NOT DEPEND ON THE TIMER.** A task with 300 regions exits and NO tick ever runs (an image that arms no timer): the next mappings reclaim its records on demand, each call returning at
/// most REGION_DROP_PER_STEP of them before it draws its own. Another 300 regions then fit in exactly the record frames the first 300 used (the free-frame count never moves, so nothing leaked and no new
/// frame was drawn), the retiring row is gone, and no add refused. Images without a scrub tick that retire tasks: boot_aarch32 and boot_riscv64 (see the commit).
/// Planted fault `plant_region_reclaim_on_demand_dropped`: the adds do not reclaim, so both generations of records are live at once, a new record frame is drawn and the free count drops -> RED.
#[test]
fn a_task_exit_is_reclaimed_by_the_next_mappings_with_no_tick_at_all() {
    let (mut k, t) = world(4);
    give_regions(&mut k, t, MANY);
    let frames_full = k.frames_free();
    k.retire_task(t);
    assert!(k.tasks.contains_key(&t), "the row waits for its records (300 regions)");
    let per = crate::mapchain::REGION_DROP_PER_STEP as u64;
    let u = k.spawn();
    let mut worst = 0u64;
    for i in 0..MANY {
        let before = k.tasks.get(&t).map_or(0, |r| r.region_n());
        assert!(k.region_add(u, KERNEL_ASPACE_ROOT, VA + i * 0x20_0000, 0x1000), "add {i} succeeded (reclaiming on demand)");
        let after = k.tasks.get(&t).map_or(0, |r| r.region_n());
        worst = worst.max(before.saturating_sub(after));
    }
    assert!(worst <= per, "no add returned more than {per} records of the dead task (worst {worst})");
    assert!(!k.tasks.contains_key(&t), "the retiring row was reclaimed without one tick");
    assert_eq!(k.tick_scrub_count(), 0, "no tick ran in this test");
    assert_eq!(k.frames_free(), frames_full, "the free-frame count never moved: the dead task's records were reused, none leaked");
}

/// **A retired task releases every scheduling context it owns and ONLY those** (`sc_settle_retiring`: a counted pass over the list's capacity, `MAX_SCHED_CONTEXTS`). Two tasks each own a context; one retires:
/// its context is unbound (no owner), the other task's context keeps its owner.
/// Planted fault `plant_sc_settle_skips_unbind` -> RED (the retired task's context stays bound to it).
#[test]
fn a_retired_task_releases_its_scheduling_context_and_only_its_own() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u3.passes.k0010synt.microkernel.u3.passes.k0010");
    let (t, u) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let (sc_t, sc_u) = (k.create_sched_context(&auth, 3, 12).expect("a context"), k.create_sched_context(&auth, 4, 12).expect("a context"));
    let (cap_t, cap_u) = (k.sealed_task_cap(t, Rights::WRITE), k.sealed_task_cap(u, Rights::WRITE));
    k.bind_sched_context(&sc_t, &cap_t).expect("bind t");
    k.bind_sched_context(&sc_u, &cap_u).expect("bind u");
    assert_eq!((k.sched_context_owner(sc_t.object()), k.sched_context_owner(sc_u.object())), (Some(t), Some(u)), "each context is owned by its task");
    k.retire_task(t);
    assert_eq!(k.sched_context_owner(sc_t.object()), None, "the retired task's context is released");
    assert_eq!(k.sched_context_owner(sc_u.object()), Some(u), "the other task's context keeps its owner");
}

/// **A retired task releases EVERY ring it owns and only those** (`ring_unbind_owner`: a counted pass over `MAX_RINGS`, one `first_from` search per ring). Five rings of the retiring task and two of another are made
/// directly; the retirement leaves the other task's two bound and none of the first five.
/// Planted fault `plant_ring_unbind_stops_after_one` -> RED (four rings stay bound to the dead task).
#[test]
fn a_retired_task_releases_every_ring_it_owns_and_only_those() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u3.passes.k0011synt.microkernel.u3.passes.k0011");
    let (t, u) = (k.spawn(), k.spawn());
    let make = |k: &mut Kernel, owner: u64, i: u64| {
        let ring = synthyrion_ring::Ring::new(2, 2).expect("a ring");
        let frame = FRAME_OBJ_BASE | (0x7100 + i);
        assert!(k.ring_state_write(frame, Some(owner), 0, &ring));
        k.o.rings.insert(frame, frame);
    };
    for i in 0..5 {
        make(&mut k, t, i);
    }
    for i in 5..7 {
        make(&mut k, u, i);
    }
    assert!(k.ring_owned_by(t) && k.ring_owned_by(u));
    k.retire_task(t);
    assert!(!k.ring_owned_by(t), "no ring is bound to the retired task any more");
    assert!(k.ring_owned_by(u), "the other task's rings are untouched");
}

/// **SOURCE PIN for `forget_task_ipcx`'s handler-clear pass (its loop row is SOURCE-bound: the MIR binder takes a Range, and this is an iterator over the task table).** The retirement clears the fault-handler
/// registration of every task whose handler is the retiring one with exactly ONE pass over the task table (at most MAX_TASKS rows), no nested loop. FAULT-HANDLER-REVERSE-1 (phase 2, recorded) would replace it by an
/// index of registrations. The checker is convicted on a second loop.
#[test]
fn the_handler_clear_pass_of_a_task_retirement_is_one_pass_over_the_task_table() {
    let src = include_str!("ipcx.rs");
    let start = src.find("fn forget_task_ipcx(").expect("forget_task_ipcx");
    let rest = &src[start..];
    // the method ends at the first closing brace at its own indentation
    let end = rest.find("\n    }\n").map_or(rest.len(), |e| e + "\n    }\n".len());
    let body = &rest[..end];
    assert!(body.len() < 4000 && body.contains("forget_owed_step"), "the extracted text is the method, not what follows it");
    let ok = |b: &str| b.matches("for t in self.tasks.values_mut()").count() == 1 && b.contains("fault_handler == Some(id)") && b.matches("for ").count() == 1;
    assert!(ok(body), "forget_task_ipcx must clear handler registrations with exactly one pass over the task table");
    assert!(!ok(&body.replace("fault_handler == Some(id)", "fault_handler.is_some()")), "the checker convicts a pass that no longer clears only the retiring task's registrations");
    assert!(!ok(&format!("{body}\n        for _x in 0..3 {{}}")), "the checker convicts a second loop");
}
