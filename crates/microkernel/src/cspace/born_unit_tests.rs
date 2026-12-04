// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R14 (BORN-STEP-1): the capability drop of a destroy is ONE BOUNDED UNIT** (lane F29-CAP, 2026-11-30). `drop_born_nodes` deletes at most `DROP_BORN_PER_UNIT` capabilities per call and says whether it is finished; the destroy of an object that keeps more capabilities
//! than that waits (queued, alive) and goes on in the next unit. Before, ONE destroy carried a delete for every capability record of the whole table (`MAX_CAP_NODES`), which is what kept `cnode_delete` / `retype` / `cnode_revoke_step` from being BOUNDED.
//! The capabilities that keep an object alive are the ones in its BORN RING: the one a retype put in a slot and every copy of it (a capability installed from outside, `cnode_install_initial`, joins no ring), so the world retypes the frame into a slot.
//! Plant `plant_born_unit_unbounded_answer` (the answer ignores the ring that is left): a unit that stopped half way is called finished, so the first test goes RED.
use crate::cspace::DROP_BORN_PER_UNIT;
use crate::{BootDevice, Kernel, RetypeKind, RevokeStep, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};
use synthyrion_caps::Rights;

const D: u8 = 6;
const BITS: u8 = 8;

/// A booted kernel, the root task, the frame object, and the address of every capability to it: the retyped one in the root CNode and `copies` copies spread over two 256-slot CNodes.
#[allow(deprecated)]
fn world(copies: usize) -> (Kernel, u64, u64, Vec<(u64, u8)>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.born.unit.tst01synt.microkernel.born.unit.tst01");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let (t, at) = (rt.info.root_task, rt.info.first_free);
    let root = (SLOT_FIRST_UNTYPED as u64, D);
    let home = (SLOT_ROOT_CNODE as u64, D);
    assert_eq!(k.cs_retype(t, root, RetypeKind::Frame, 1, home, at), Ok(()));
    for c in 0..copies.div_ceil(256).max(2) {
        assert_eq!(k.cs_retype(t, root, RetypeKind::CNode { bits: BITS }, 1, home, at + 1 + c), Ok(()));
    }
    let src = (at as u64, D);
    let object = k.cs_lookup(t, src.0, src.1).unwrap().expect("the frame capability").object;
    let mut all = vec![src];
    for i in 0..copies {
        let (cn, idx) = (at + 1 + i / 256, i % 256);
        let dst = (((cn as u64) << BITS) | idx as u64, D + BITS);
        assert_eq!(k.cs_copy(t, dst, src, Rights::ALL), Ok(()), "copy {i}");
        all.push(dst);
    }
    (k, t, object, all)
}

fn occupied(k: &Kernel, t: u64, all: &[(u64, u8)]) -> usize {
    all.iter().filter(|a| k.cs_lookup(t, a.0, a.1).ok().flatten().is_some()).count()
}

#[test]
fn one_drop_unit_deletes_at_most_the_unit_and_says_it_is_not_finished() {
    let copies = DROP_BORN_PER_UNIT + 44;
    let (mut k, t, o, all) = world(copies);
    let before = occupied(&k, t, &all);
    assert_eq!(before, copies + 1, "the object is held by every slot (the test is not vacuous)");
    assert!(!k.drop_born_nodes(o), "more capabilities than one unit: NOT finished");
    let after = occupied(&k, t, &all);
    assert_eq!(before - after, DROP_BORN_PER_UNIT, "the unit deleted exactly its budget of capabilities");
    // a second unit finishes it, and a finished drop deletes nothing more
    let mut units = 1usize;
    loop {
        units += 1;
        if k.drop_born_nodes(o) {
            break;
        }
        assert!(units < 8, "the unit is repeated until it answers finished");
    }
    assert_eq!(units, 2, "301 capabilities take two units of 256");
    assert!(k.drop_born_nodes(o), "a finished drop stays finished");
    assert_eq!(occupied(&k, t, &all), 0, "every capability that keeps the object alive is gone");
}

#[test]
fn a_destroy_of_an_object_with_more_capabilities_than_the_unit_waits_and_goes_on() {
    let copies = DROP_BORN_PER_UNIT + 44;
    let (mut k, t, o, all) = world(copies);
    k.queue_expand(o);
    assert_eq!(k.pending_destruction(), 1, "the object is queued (the test is not vacuous)");
    // ONE unit: the capabilities go part of the way, the object is NOT destroyed
    let r = k.destroy_step(1).expect("a step");
    assert!(matches!(r, RevokeStep::More { .. }), "one unit does not finish an object that keeps {} capabilities: {r:?}", copies + 1);
    assert!(k.object_alive(o), "the object stays alive while capabilities to it remain");
    assert!(occupied(&k, t, &all) > 0, "capabilities remain for the next unit");
    // the next units finish it
    let mut guard = 0;
    while !matches!(k.destroy_step(1), Ok(RevokeStep::Done { .. })) {
        guard += 1;
        assert!(guard < 16, "the destroy ends");
    }
    assert!(!k.object_alive(o), "the object is destroyed once its capabilities are gone");
    assert_eq!(k.pending_destruction(), 0);
}

/// R14 (ROUND-UNITS-1): a revoke step does at most `DESTROYS_PER_CALL * ROUND_UNITS` = 1024 units whatever budget it is given, and answers `More` (never a wrong `Done`) while work remains: 1280 capabilities derived from one take two calls.
/// Before, one call with a huge budget did all 1280. Plant `plant_revoke_round_unbounded` (the round ignores its unit count) turns it RED.
#[test]
fn a_revoke_step_with_an_unbounded_budget_does_at_most_the_units_of_its_rounds() {
    let copies = 1280usize;
    let (mut k, t, _o, all) = world(copies);
    let src = all[0];
    let before = occupied(&k, t, &all);
    assert_eq!(before, copies + 1);
    let r = k.cs_revoke_step(t, src, usize::MAX).expect("a step");
    let after = occupied(&k, t, &all);
    let did = before - after;
    assert!(did <= 16 * 64, "one call deleted {did} capabilities, more than its 16 rounds of 64 units");
    assert!(matches!(r, RevokeStep::More { .. }), "work remains: {r:?}");
    let mut guard = 0;
    while !matches!(k.cs_revoke_step(t, src, usize::MAX), Ok(RevokeStep::Done { .. })) {
        guard += 1;
        assert!(guard < 8, "the revoke ends");
    }
    assert_eq!(occupied(&k, t, &all), 1, "every derived capability is gone, the source stays");
}

/// R14 (ROUND-UNITS-1): `destroy_step` with an unbounded budget does at most 1024 units of queued destruction: a CNode that held 1280 capabilities, deleted, takes two calls.
#[test]
fn a_destroy_step_with_an_unbounded_budget_does_at_most_the_units_of_its_rounds() {
    let copies = 1280usize;
    let (mut k, t, _o, all) = world(copies);
    // the five CNodes (retyped into the slots after the frame's) go: their 1280 capabilities are queued work, one cheap unit each
    for c in 0..copies.div_ceil(256) {
        let slot = (all[0].0 + 1 + c as u64, D);
        assert_eq!(k.cs_delete(t, slot), Ok(()), "delete CNode {c}");
    }
    let queued = k.pending_destruction();
    // `pending_destruction` counts roots and dying CNodes (the CNodes), not the capability units under them: the work is the 1280 capabilities, read from the units the calls do
    assert!(queued > 0, "work is queued");
    let done0 = k.destruction_work_done();
    let r = k.destroy_step(usize::MAX).expect("a step");
    let first = k.destruction_work_done() - done0;
    assert!(first <= 16 * 64, "one call did {first} units, more than its 16 rounds of 64");
    assert!(first > 500, "the call used most of its rounds: {first}");
    assert!(matches!(r, RevokeStep::More { .. }), "work remains after one call: {r:?}");
    let mut total = first;
    let mut guard = 0;
    loop {
        let before = k.destruction_work_done();
        let r = k.destroy_step(usize::MAX).expect("a step");
        let did = k.destruction_work_done() - before;
        assert!(did <= 16 * 64, "a later call did {did} units");
        total += did;
        if matches!(r, RevokeStep::Done { .. }) {
            break;
        }
        guard += 1;
        assert!(guard < 8, "the destruction ends");
    }
    assert!(total > 16 * 64, "the whole destruction took more units ({total}) than one call may do: the test is not vacuous");
}
