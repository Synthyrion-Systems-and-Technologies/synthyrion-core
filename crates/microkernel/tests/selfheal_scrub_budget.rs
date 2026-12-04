// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! SCRUB-BUDGET-1: the `budget` of `selfheal_step` is the TRUE per-call upper bound. A call's total work is the table units it checks PLUS the steps the capability and object jobs take, and that total never exceeds the
//! budget; and a call with a unit to spend always advances something (a table unit or one job step), so repair completes even at budget 1.
//!   1. every call, at every tiny budget, while real repairs are running (two disjoint rings of object headers, two disjoint keeper rings): `checked + job steps <= budget`.
//!   2. at BUDGET 1 each repair still completes, inside a bound DERIVED from the stated costs (steps printed).
//! Plant `plant_job_ignores_budget` (a job spends its full 256 steps whatever the caller allowed) makes (1) FAIL by name.
use synthyrion_caps::{ObjKind, Rights};
use microkernel::selfheal::CLASSES; // the number of tables the round-robin cycles through: every window and cap below is derived from it, never a literal
use microkernel::{Kernel, RetypeKind};

const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

/// Run `budget`-unit calls until `done` holds, asserting on EVERY call that table units + job steps <= budget; returns the calls taken, or `cap` when it never held.
fn drive(k: &mut Kernel, budget: usize, cap: usize, done: impl Fn(&Kernel) -> bool) -> usize {
    for n in 0..cap {
        if done(k) {
            return n;
        }
        let before = k.selfheal_job_steps();
        let st = k.selfheal_step(budget);
        let job = k.selfheal_job_steps() - before;
        assert!(st.checked + job <= budget as u64, "budget {budget}: a call checked {} table units and took {job} job steps: more than its budget", st.checked);
    }
    cap
}

fn obj_world() -> (Kernel, u64, Vec<u64>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.scrub.budget.o1synt.microkernel.scrub.budget.o1");
    let ut = k.create_root_untyped(64).unwrap();
    let p = k.retype(&ut, RetypeKind::Untyped { frames: 16 }, 1).unwrap().remove(0);
    let kids: Vec<u64> = k.retype(&p, RetypeKind::Frame, 4).unwrap().iter().map(|c| c.object()).collect();
    (k, p.object(), kids)
}

fn born_world() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.scrub.budget.b1synt.microkernel.scrub.budget.b1");
    let t = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0), Ok(()));
    for i in 1..=3u64 {
        assert_eq!(k.cs_copy(t, (in_d(i), 7), (in_d(0), 7), Rights::ALL), Ok(()));
    }
    let o = k.cs_lookup(t, in_d(0), 7).unwrap().unwrap().object;
    (k, o)
}

fn tamper_objs(k: &mut Kernel, p: u64, kids: &[u64]) -> Vec<Option<(u64, u64, u64, u64)>> {
    let original: Vec<_> = kids.iter().map(|i| k.selfheal_obj_links(*i)).collect();
    let (c1, c2, c3, c4) = (kids[0], kids[1], kids[2], kids[3]);
    assert!(k.selfheal_obj_set_links(c1, 0, c2, c2));
    assert!(k.selfheal_obj_set_links(c2, 0, c1, c1));
    assert!(k.selfheal_obj_set_links(c3, 0, c4, c4));
    assert!(k.selfheal_obj_set_links(c4, 0, c3, c3));
    let (_, _, pn, pp) = k.selfheal_obj_links(p).unwrap();
    assert!(k.selfheal_obj_set_links(p, c1, pn, pp));
    original
}

fn tamper_born(k: &mut Kernel, o: u64) -> usize {
    let places = k.selfheal_born_places(o);
    assert_eq!(places.len(), 4);
    let (p1, p2, p3, p4) = (places[0], places[1], places[2], places[3]);
    assert!(k.selfheal_born_set_cell(p1, p2, p2));
    assert!(k.selfheal_born_set_cell(p2, p1, p1));
    assert!(k.selfheal_born_set_cell(p3, p4, p4));
    assert!(k.selfheal_born_set_cell(p4, p3, p3));
    places.len()
}

/// **THE STEP BOUND at a budget `b`, derived.** The tables share a call's budget round-robin over EIGHT tables, so the object tables (headers and scheduling contexts: 2 of 8) get a unit every 4 calls at b = 1 and the
/// capability tables (5 of 8) at least one every 2; take CLASSES calls per unit as the safe factor. Units needed: one pass over the slots (<= 2n) plus one job per parent (count scan 2n + walk + rebuild kids x (2n + 1) + the
/// second verification 2n), two passes (the damage may be passed once before its job). `units(n, kids, parents)` is that sum; calls = CLASSES x units / b.
fn units_needed(n: usize, kids: usize, parents: usize) -> usize {
    let job = 2 * n + (kids + 1) + kids * (2 * n + 1) + 1 + 2 * n + (kids + 1);
    2 * (2 * n + parents * job)
}

#[test]
fn every_call_at_every_tiny_budget_stays_inside_its_budget_while_repairs_run() {
    for budget in [1usize, 2, 3, 5, 8] {
        let (mut k, p, kids) = obj_world();
        let original = tamper_objs(&mut k, p, &kids);
        let n = k.selfheal_obj_ids().len();
        let cap = CLASSES * units_needed(n, 4, 2) / budget + CLASSES;
        let steps = drive(&mut k, budget, cap, |k| kids.iter().map(|i| k.selfheal_obj_links(*i)).collect::<Vec<_>>() == original);
        println!("BUDGET objects: budget {budget}: repaired after {steps} calls (derived cap {cap})");
        assert!(steps < cap, "budget {budget}: the object rings were not repaired inside the derived cap {cap}");
        let (mut k, o) = born_world();
        let m = tamper_born(&mut k, o);
        let r = k.selfheal_node_ids().len();
        let cap = CLASSES * units_needed(r + 16, m, m) / budget + CLASSES;
        let steps = drive(&mut k, budget, cap, |k| k.selfheal_born_places(o).len() == m);
        println!("BUDGET keepers: budget {budget}: repaired after {steps} calls (derived cap {cap})");
        assert!(steps < cap, "budget {budget}: the keeper rings were not repaired inside the derived cap {cap}");
    }
}

#[test]
fn a_budget_of_one_completes_a_full_repair_inside_the_derived_bound() {
    let (mut k, p, kids) = obj_world();
    let original = tamper_objs(&mut k, p, &kids);
    let n = k.selfheal_obj_ids().len();
    let cap = CLASSES * units_needed(n, 4, 2) + CLASSES;
    let steps = drive(&mut k, 1, cap, |k| kids.iter().map(|i| k.selfheal_obj_links(*i)).collect::<Vec<_>>() == original);
    println!("BUDGET 1 (object rings): repaired after {steps} one-unit calls (derived cap {cap} = CLASSES({CLASSES}) x units_needed(n={n}, kids=4, parents=2) + CLASSES)");
    assert!(steps < cap, "at budget 1 the repair did not finish inside the derived cap {cap}: a call with a unit must advance something");
    let (mut k, o) = born_world();
    let m = tamper_born(&mut k, o);
    let r = k.selfheal_node_ids().len();
    let cap = CLASSES * units_needed(r + 16, m, m) + CLASSES;
    let steps = drive(&mut k, 1, cap, |k| k.selfheal_born_places(o).len() == m);
    println!("BUDGET 1 (keeper rings): repaired after {steps} one-unit calls (derived cap {cap})");
    assert!(steps < cap, "at budget 1 the keeper-ring repair did not finish inside the derived cap {cap}");
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
// DETECTION FAIRNESS (SCRUB-BUDGET-1 addition): the jobs run first, but they may never take the WHOLE budget, or no new damage would be detected anywhere while one long job runs.
// At budget >= 2 the jobs take at most `budget - 1` steps between them (a unit of every call goes to the tables); at budget 1 the calls ALTERNATE between the jobs and the tables.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------

fn world_with_sc() -> (Kernel, synthyrion_capauth::SealedCap, u64, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.scrub.budget.s1synt.microkernel.scrub.budget.s1");
    let ut = k.create_root_untyped(64).unwrap();
    let p = k.retype(&ut, RetypeKind::Untyped { frames: 16 }, 1).unwrap().remove(0);
    let _kids = k.retype(&p, RetypeKind::Frame, 4).unwrap();
    let _inner = k.retype(&p, RetypeKind::Untyped { frames: 4 }, 1).unwrap();
    let _sc = k.retype(&ut, RetypeKind::SchedContext { budget: 5, period: 10 }, 1).unwrap();
    // capability records, so the capability tables have WORK to check while the object job runs (the property is that the other tables go on, which needs something for them to check)
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    for slot in 0..4usize {
        k.cnode_install_initial(&auth, &cn, slot, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    }
    let sid = k.selfheal_sc_ids()[0];
    let pid = p.object();
    (k, ut, pid, sid)
}

#[test]
fn a_running_job_never_takes_the_whole_budget_so_a_table_unit_goes_on_in_every_call() {
    for budget in [2usize, 3, 5, 8] {
        let (mut k, _ut, p, _sid) = world_with_sc();
        // a long job: the containment of the region with its subtree (every member a scan of the table)
        assert!(k.selfheal_obj_contain_start(p));
        let (mut calls_with_job, mut max_job) = (0usize, 0u64);
        // ALLOTMENT FAIRNESS, measured on what each call ALLOTTED (not on what it happened to find): in ANY window of CLASSES consecutive calls every table class is allotted at least one unit. `checked` depends on the
        // world's contents (a pass End checks nothing), so it is not the property. Per call: the jobs take at most `budget - 1` steps.
        let mut alloc_window: Vec<[usize; CLASSES]> = Vec::new();
        // SECONDARY, on findings (it depends on the world having work, which this world has: capability records): THE WINDOW, derived: a table with work is served once in CLASSES calls; a service either CHECKS a unit or is
        // the pass's End (a pass wraps; the End is a spent unit that checks nothing); the service after an End checks again. So a table with work checks within TWO rounds: in ANY 2 x CLASSES consecutive calls at least
        // one table unit is CHECKED.
        let window_len = 2 * CLASSES;
        let mut checked_window: Vec<u64> = Vec::new();
        for _ in 0..400 {
            if !k.selfheal_obj_contain_running() {
                break;
            }
            let before = k.selfheal_job_steps();
            let st = k.selfheal_step(budget);
            let job = k.selfheal_job_steps() - before;
            assert!(job <= budget as u64 - 1, "budget {budget}: the jobs took {job} steps, the WHOLE budget (a table unit must remain in every call)");
            checked_window.push(st.checked);
            if checked_window.len() >= window_len {
                let sum: u64 = checked_window[checked_window.len() - window_len..].iter().sum();
                assert!(sum >= 1, "budget {budget}: no table unit was checked in {window_len} (2 x CLASSES) consecutive calls while the job ran; checked per call so far = {checked_window:?}");
            }
            alloc_window.push(k.selfheal_last_alloc().0);
            if alloc_window.len() >= CLASSES {
                let w = &alloc_window[alloc_window.len() - CLASSES..];
                for class in 0..CLASSES {
                    let got: usize = w.iter().map(|a| a[class]).sum();
                    assert!(got >= 1, "budget {budget}: table class {class} was allotted no unit in {CLASSES} consecutive calls while the job ran (allotments per call: {w:?})");
                }
            }
            calls_with_job += 1;
            max_job = max_job.max(job);
        }
        println!("BUDGET fairness: budget {budget}: {calls_with_job} calls with a running job, at most {max_job} job steps in one call (limit {})", budget - 1);
        assert!(calls_with_job >= 5, "budget {budget}: the job finished in {calls_with_job} calls: too short to show anything");
    }
}

#[test]
fn while_a_long_job_is_held_at_budget_two_the_other_tables_still_advance_and_a_fresh_fault_is_detected() {
    let (mut k, _ut, p, sid) = world_with_sc();
    assert!(k.selfheal_obj_contain_start(p));
    k.selfheal_obj_hold_job(true);
    let (cap0, obj0) = (k.selfheal_cap_passes(), k.selfheal_obj_passes());
    // a FRESH repairable fault in a table the held object job does not touch
    assert!(k.selfheal_inject_sc_guard(sid, synthyrion_kheal::Target::Parity, 7));
    // derived bound: the scheduling-context table gets a unit at least once in CLASSES calls (two units per call go round-robin over CLASSES tables); one fault is found within two such rounds, plus one round of slack: 2 x CLASSES + CLASSES
    let cap = CLASSES * 2 + CLASSES;
    let mut n = 0usize;
    while k.selfheal_counters().1 == 0 && n < cap {
        let jobs_before = k.selfheal_job_steps();
        let _ = k.selfheal_step(2);
        assert_eq!(k.selfheal_job_steps(), jobs_before, "a HELD job took steps");
        n += 1;
    }
    println!("BUDGET fairness (held job, budget 2): the fresh fault was repaired after {n} calls (derived cap {cap})");
    assert!(n < cap, "the fresh fault was not detected inside the derived cap {cap} calls while a job was held");
    // the capability tables keep passing too (a held OBJECT job does not stop the capability scrub)
    let pass_cap = CLASSES * CLASSES + CLASSES;
    let mut m = 0usize;
    while k.selfheal_cap_passes() <= cap0 && m < pass_cap {
        k.selfheal_step(2);
        m += 1;
    }
    println!("BUDGET fairness (held job, budget 2): capability passes {cap0} -> {} in {m} calls (cap {pass_cap}); object passes {obj0} -> {}", k.selfheal_cap_passes(), k.selfheal_obj_passes());
    assert!(m < pass_cap, "the capability scrub completed no pass in {pass_cap} calls while an object job was held");
}
