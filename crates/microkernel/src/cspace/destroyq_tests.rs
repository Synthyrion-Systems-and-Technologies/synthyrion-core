// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 U-B2b (PENDSTACK-INTRUSIVE-1) tests of the destruction queue against the ORACLE: the old `PendingStack` and its worker (`step_work_legacy`, cfg(test) only). Each scenario runs twice, once through the queue and once
//! with `c.oracle = true`, and the logs of what `kill_object` destroyed and `delete_node_dying` deleted must be IDENTICAL (same objects, same order).
//! Planted faults (features, never shipped): `plant_dq_cnode_resume_past_zero` (a pre-empted CNode resumes past slot 0) turns the pre-emption test RED; `plant_dq_cursor_unvalidated` (the walk cursor is trusted)
//! turns the stale-cursor test RED. Run: `cargo test -p microkernel --lib destroyq_tests --features <plant>`.
use super::destroyq::W_WALK_NODE;
use super::*;
use crate::{CsError, RetypeKind, RevokeStep};
use synthyrion_caps::{ObjKind, Rights};
use alloc::collections::BTreeSet;

const SECRET: [u8; 64] = *b"synt.microkernel.destroyq.tests1synt.microkernel.destroyq.tests1";

const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

/// The destruction scenario of the self-heal tests: a task whose CSpace root holds the untyped (slot 0) and a destination CNode D (slot 1); D slot 0 holds a 16-slot CNode E. Flat: E holds 16 notifications.
/// Nested: E slot 0 holds a CNode F (4 slots) with 2 notifications, E slots 1..3 hold 3 notifications, so destroying E is PRE-EMPTED by F's teardown (a newer dying CNode) and resumes after it.
#[allow(deprecated)] // the kernel's own test spawn: a first-party task on a kernel that is never booted (as the other lib tests)
fn world(oracle: bool, nested: bool) -> (Kernel, u64, SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    k.c.oracle = oracle;
    let t = k.spawn();
    let ut = k.create_root_untyped(64).expect("region");
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("D").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).expect("untyped cap");
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).expect("D cap");
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 4 }, 1, (1, 4), 0), Ok(()), "E into D slot 0");
    if nested {
        assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 2 }, 1, (in_d(0), 7), 0), Ok(()), "F into E slot 0");
        assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 3, (in_d(0), 7), 1), Ok(()), "3 notifications into E slots 1..3");
        assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 2, ((in_d(0) << 4) | 0, 11), 0), Ok(()), "2 notifications into F");
    } else {
        assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 16, (in_d(0), 7), 0), Ok(()), "16 notifications into E");
    }
    (k, t, ut)
}

/// Destroy E (delete its only capability) and drain to the end; the logs of what was destroyed and deleted, in order, and the frames the untyped has free afterwards.
fn run(oracle: bool, nested: bool) -> (Vec<u64>, Vec<u64>, Option<usize>) {
    let (mut k, t, ut) = world(oracle, nested);
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "E's only capability");
    let mut calls = 0;
    loop {
        calls += 1;
        assert!(calls < 500, "the drain did not finish");
        match k.destroy_step(3) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            other => panic!("unexpected {other:?}"),
        }
    }
    assert_eq!(k.pending_destruction(), 0, "Done means nothing is queued");
    (k.c.log_killed.clone(), k.c.log_deleted.clone(), k.untyped_free_frames(&ut))
}

/// DQ-CNODE-LIST-1: the FINAL STATE is exactly the old stack's: the same objects destroyed, the same capabilities deleted exactly once, the same frames free. (The ORDER differs by one rule, pinned below: dying CNodes
/// are served before object roots.)
#[test]
fn the_queue_reaches_the_same_final_state_as_the_old_stack() {
    for nested in [false, true] {
        let (nk, nd, nf) = run(false, nested);
        let (ok, od, of) = run(true, nested);
        assert!(!ok.is_empty() && !od.is_empty(), "the scenario destroys something (nested = {nested}): {} objects, {} capabilities", ok.len(), od.len());
        let (nks, oks): (BTreeSet<u64>, BTreeSet<u64>) = (nk.iter().copied().collect(), ok.iter().copied().collect());
        let (nds, ods): (BTreeSet<u64>, BTreeSet<u64>) = (nd.iter().copied().collect(), od.iter().copied().collect());
        assert_eq!(nks.len(), nk.len(), "no object destroyed twice (nested = {nested})");
        assert_eq!(nds.len(), nd.len(), "no capability deleted twice (nested = {nested})");
        assert_eq!(nks, oks, "the same objects destroyed (nested = {nested})");
        assert_eq!(nds, ods, "the same capabilities deleted (nested = {nested})");
        assert_eq!(nf, of, "the same frames free afterwards (nested = {nested})");
    }
}

/// THE ORDER RULE (DQ-CNODE-LIST-1), pinned: a dying CNode is served BEFORE the object roots, so in the flat world every slot's capability is deleted before ANY of the notifications they kept alive is destroyed. The
/// old stack interleaved them (each slot deletion queued a root that ran before the next slot).
#[test]
fn dying_cnodes_are_served_before_object_roots_and_the_old_stack_interleaved() {
    let run_at = |oracle: bool| {
        let (mut k, t, _ut) = world(oracle, false);
        assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
        let mut calls = 0;
        while !matches!(k.destroy_step(3), Ok(RevokeStep::Done { .. })) {
            calls += 1;
            assert!(calls < 500);
        }
        (k.c.log_kill_at.clone(), k.c.log_deleted.len())
    };
    let (new_at, total) = run_at(false);
    let (old_at, old_total) = run_at(true);
    assert_eq!(total, old_total, "the same number of capabilities deleted");
    assert!(new_at.iter().skip(1).all(|&n| n == total), "new order: every notification is destroyed after the last slot deletion: {new_at:?} (total {total})");
    assert!(old_at.iter().skip(1).any(|&n| n < old_total), "the old stack interleaved (some destruction before the last slot deletion): {old_at:?}");
}

/// **One lifetime, both paths.** A CNode destroyed through `kill_object` (the capability cascade) AND one destroyed through `revoke_untyped_step` each finish their slot teardown and give their table index back
/// EXACTLY ONCE (the free list grows by one per CNode, nothing is on it twice).
#[test]
fn a_cnode_destroyed_by_either_path_frees_its_index_exactly_once() {
    // path 1: the capability cascade (E and, nested, F)
    let (mut k, t, _ut) = world(false, true);
    let free0 = k.c.cn_free.len();
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    let mut calls = 0;
    while !matches!(k.destroy_step(3), Ok(RevokeStep::Done { .. })) {
        calls += 1;
        assert!(calls < 500);
    }
    k.drain_cn_gone();
    assert_eq!(k.c.cn_free.len(), free0 + 2, "E and F each gave their index back once");
    // path 2: a region revoked with CNodes in it
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(256).expect("a root");
    let sub = k.retype(&root, RetypeKind::Untyped { frames: 64 }, 1).expect("a sub-region")[0];
    let c1 = k.retype(&sub, RetypeKind::CNode { bits: 4 }, 1).expect("a CNode")[0];
    let c2 = k.retype(&sub, RetypeKind::CNode { bits: 3 }, 1).expect("a CNode")[0];
    let free0 = k.c.cn_free.len();
    let mut calls = 0;
    loop {
        match k.revoke_untyped_step(&sub, 8).expect("a revoke step") {
            RevokeStep::Done { .. } => break,
            RevokeStep::More { .. } => {
                calls += 1;
                assert!(calls < 500);
            }
        }
    }
    assert!(!k.cn_live(c1.object()) && !k.cn_live(c2.object()), "both CNodes are unregistered");
    assert_eq!(k.dq_dying_pending(), 0);
    k.drain_cn_gone();
    assert_eq!(k.c.cn_free.len(), free0 + 2, "each CNode gave its index back once");
}

/// **A CNode pre-empted mid-teardown by a newer dying CNode still has every slot's capability deleted exactly once (the oracle's set).** (Nested world: E is pre-empted by F's teardown, and by each
/// notification's destruction.) PLANT `plant_dq_cnode_resume_past_zero`: E resumes where F's cursor was left, past slots it still holds: the log differs from the oracle's: RED.
#[test]
fn a_cnode_pre_empted_mid_teardown_deletes_every_slot_exactly_once() {
    let (_, nd, _) = run(false, true);
    let (_, od, _) = run(true, true);
    let unique: BTreeSet<u64> = nd.iter().copied().collect();
    assert_eq!(unique.len(), nd.len(), "no capability is deleted twice");
    let ods: BTreeSet<u64> = od.iter().copied().collect();
    assert_eq!(unique, ods, "every capability the oracle deleted is deleted, each exactly once");
    assert!(nd.len() >= 6, "E's three notifications, F's capability and F's two notifications: {} deletions", nd.len());
}

/// PENDING-COUNT-1: `pending_destruction()` is 0 EXACTLY when the queue, the deferred ring and (cfg(test)) the oracle stack are empty, at every step of a full teardown.
#[test]
fn pending_destruction_is_zero_exactly_when_nothing_is_queued_through_a_full_teardown() {
    let (mut k, t, _ut) = world(false, true);
    let empty = |k: &Kernel| k.dq_len() == 0 && k.c.defer.len() == 0 && k.c.pending.len() == 0;
    assert!(empty(&k) && k.pending_destruction() == 0, "before anything is destroyed");
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    let mut steps = 0;
    loop {
        assert_eq!(k.pending_destruction() == 0, empty(&k), "0 <=> empty (step {steps}: {} queued)", k.pending_destruction());
        match k.destroy_step(2) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { remaining, .. }) => assert!(remaining > 0, "More with nothing queued"),
            Err(e) => panic!("{e:?}"),
        }
        steps += 1;
        assert!(steps < 500);
    }
    assert!(empty(&k) && k.pending_destruction() == 0, "after the teardown");
    assert_eq!(k.destroy_step(0), Err(CsError::Invalid));
}

/// A chain of `levels` untypeds nested one inside the other under a root, returned with the root's id and the id of the topmost chain object.
fn chain(levels: usize) -> (Kernel, u64, u64) {
    let mut k = Kernel::with_secret(SECRET);
    let total = levels * 6 + 40;
    let root = k.create_root_untyped(total).expect("a region for the chain");
    let mut ut = root;
    let mut f = total - 8;
    for _ in 0..levels {
        let c = k.retype(&ut, RetypeKind::Untyped { frames: f }, 1).expect("a nested untyped");
        ut = c[0];
        f -= 6;
    }
    let rid = k.o.objs.ids(&k.spaces).into_iter().find(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| !o.parent_is_some() && o.untyped())).expect("the root untyped");
    let top = k.o.objs.children(&k.spaces, &rid)[0];
    (k, rid, top)
}

fn ids_of(k: &Kernel) -> BTreeSet<u64> {
    k.o.objs.ids(&k.spaces).into_iter().collect()
}

/// **The descent is bounded per unit.** A chain 2,000 levels deep queued as one root is torn down in units that each take at most SUBTREE_STEP_NODES descent steps, resuming from the cursor; only the root
/// above it is left.
#[test]
/// Every `dq_expand_unit` call (counted in `dq_units_started`) stays within the step budget over the chain.
fn a_2000_level_chain_is_torn_down_in_units_within_the_step_budget() {
    let (mut k, rid, top) = chain(2000);
    assert_eq!(ids_of(&k).len(), 2001);
    k.queue_expand(top);
    assert_eq!(k.dq_len(), 1);
    let mut units = 0usize;
    while k.step_work() {
        units += 1;
        assert!(units < 20_000, "the teardown did not finish");
    }
    let budget = crate::objects::objtab::SUBTREE_STEP_NODES;
    assert!(k.c.dq_steps_max <= budget, "a unit took {} descent steps against a budget of {budget}", k.c.dq_steps_max);
    assert!(k.c.dq_units_started >= 2000 / budget, "2,000 levels cannot be walked in fewer units than that: {}", k.c.dq_units_started);
    assert_eq!(ids_of(&k), BTreeSet::from([rid]), "only the root above the chain is left");
    assert_eq!(k.pending_destruction(), 0);
}

/// **The realistic stale cursor: the node the walk stopped at is destroyed and a NEW object takes its header slot under the same parent.** The cursor must not validate (a new object has another id), so a resume
/// restarts from the root and never continues into the wrong object. PLANT `plant_dq_cursor_unvalidated` trusts the stored node: RED.
#[test]
fn a_walk_cursor_whose_node_was_destroyed_and_its_slot_reused_restarts_from_the_root() {
    use crate::objstore::{hdr_id_frame, hdr_id_slot};
    let (mut k, rid, top) = chain(1200);
    k.queue_expand(top);
    // units until the walk has stopped inside the chain (its cursor holds a node)
    let mut guard = 0;
    while k.c.dq.word(W_WALK_NODE) == 0 {
        assert!(k.step_work(), "the walk ended before it stopped inside the chain");
        guard += 1;
        assert!(guard < 50);
    }
    let x = k.c.dq.word(W_WALK_NODE);
    let par = k.object_parent(x).expect("the cursor node has a parent");
    assert_ne!(x, top);
    // the cursor node leaves by another path (unlinked, its subtree and itself removed; the parent's watermark falls as `pop_dead_tail_one` does) ...
    let charged = k.o.objs.get(&k.spaces, &x).map_or(0, |o| o.frames_charged());
    k.o.objs.unlink_child(&mut k.spaces, x);
    k.o.objs.remove_subtree_step(&mut k.spaces, x, true, crate::objects::objtab::SUBTREE_MAX);
    if let Some(mut po) = k.o.objs.get_mut(&mut k.spaces, &par) {
        po.lower_mark(charged);
    }
    // (remove_subtree does not touch the queue's cursor) ... and a new object is retyped under the same parent
    // (without the allocation-path drain: DQ-DRIVER-1 would destroy the parent, now a leaf, before the allocation; the driver has its own tests)
    let made = k.retype_in_without_drain(par, RetypeKind::Frame, 1).expect("a frame under the same parent");
    let new_id = made[0].cid;
    assert_ne!(new_id, x);
    assert_eq!((hdr_id_frame(new_id), hdr_id_slot(new_id)), (hdr_id_frame(x), hdr_id_slot(x)), "the new object took the destroyed one's header slot: the realistic reuse");
    assert_eq!(k.dq_walk_resume(top), None, "the stale cursor must not validate: a resume restarts from the root");
    // and the restarted walk finishes
    let mut units = 0usize;
    while k.step_work() {
        units += 1;
        assert!(units < 20_000, "the teardown did not finish after the interleaved destroy");
    }
    assert_eq!(ids_of(&k), BTreeSet::from([rid]), "only the root above the chain is left");
}

/// **The old stack is compiled into NO kernel**: every line that names `PendingStack`, `Popped`, `step_work_legacy` or the `pending` field must sit under `#[cfg(test)]` (the oracle). A planted production line is
/// convicted by file and line.
fn offenders_legacy(files: &[(&str, &str)]) -> Vec<String> {
    let mut v = Vec::new();
    for (name, src) in files {
        // the lines that sit under `#[cfg(test)]`: the item the attribute governs, to the end of its braces (or the one line of a field, a `use` or a constant)
        let mut pending_cfg = false;
        let mut depth: i64 = 0;
        for (i, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            let trimmed = code.trim();
            let exempt = if depth > 0 {
                depth += code.matches('{').count() as i64 - code.matches('}').count() as i64;
                true
            } else if trimmed.starts_with("#[cfg(test)]") {
                pending_cfg = true;
                true
            } else if pending_cfg && (trimmed.starts_with("#[") || trimmed.is_empty()) {
                true
            } else if pending_cfg {
                pending_cfg = false;
                let opens = code.matches('{').count() as i64 - code.matches('}').count() as i64;
                if opens > 0 {
                    depth = opens;
                }
                true
            } else {
                false
            };
            let names = code.contains("PendingStack") || code.contains("Popped") || code.contains("step_work_legacy") || code.contains("c.pending") || code.contains("pending: PendingStack");
            if names && !exempt {
                v.push(format!("{name}:{}: {}", i + 1, line.trim()));
            }
        }
    }
    v
}

#[test]
fn the_old_work_stack_is_not_compiled_outside_cfg_test() {
    let files: &[(&str, &str)] = &[
        ("cspace.rs", include_str!("../cspace.rs")),
        ("cspace/capguard.rs", include_str!("capguard.rs")),
        ("cspace/capheal.rs", include_str!("capheal.rs")),
        ("cspace/capcontain.rs", include_str!("capcontain.rs")),
    ];
    let o = offenders_legacy(files);
    // the oracle's own code in these files is what the scan allows (each under cfg(test)); anything else is a production use
    assert!(o.is_empty(), "the old stack is reachable outside cfg(test):\n{}", o.join("\n"));
}

#[test]
fn a_planted_production_use_of_the_old_stack_is_convicted_by_name() {
    let planted = [("cspace_planted.rs", "fn step_work(&mut self) -> bool {\n    let w = self.c.pending.pop();\n    true\n}\n"), ("ok.rs", "#[cfg(test)]\nfn oracle(&mut self) {\n    let w = self.c.pending.pop();\n}\n")];
    let o = offenders_legacy(&planted);
    assert_eq!(o.len(), 1, "{o:?}");
    assert!(o[0].starts_with("cspace_planted.rs:2:"), "convicted by file and line: {o:?}");
}

// ---- queue heal tests (they flip bits through the fault hooks, so they run with `--features fault_injection`) ----

/// `n` real objects (frames under a fresh root), pushed as destruction roots in id order (LIFO: the last id is the head). Returns the kernel and the ids in push order.
#[cfg(feature = "fault_injection")]
fn roots(n: usize) -> (Kernel, Vec<u64>) {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(200).expect("region");
    let mut left = n;
    while left > 0 {
        let c = left.min(crate::MAX_RETYPE);
        k.retype(&root, RetypeKind::Frame, c).expect("frames");
        left -= c;
    }
    let mut ids: Vec<u64> = k.o.objs.ids(&k.spaces).into_iter().filter(|id| k.object_parent(*id).is_some()).collect();
    ids.sort_unstable();
    for &id in &ids {
        assert!(k.dq_push_root(id));
    }
    (k, ids)
}

/// Every bit of every word of the scalar table: one flip is detected and repaired (the table reads as it did), and the queue then works as before.
#[cfg(feature = "fault_injection")]
#[test]
fn a_flipped_bit_in_the_scalar_table_is_repaired_and_the_queue_is_unchanged() {
    let (mut k, ids) = roots(5);
    let before = k.c.dq.words();
    for word in 0..before.len() {
        for bit in [0u32, 7, 33, 63] {
            assert!(k.c.dq.inject_word(word, bit));
            assert!(k.dq_scrub(), "word {word} bit {bit}: a repair");
            assert_eq!(k.c.dq.words(), before, "word {word} bit {bit}: the table reads as before");
        }
    }
    assert_eq!(k.dq_head(), ids.last().copied());
    assert_eq!(k.dq_len(), ids.len());
}

/// POP-TIME CHECK: a repairable flip in the head's header (its id word) is healed by place when the head is read, the root is destroyed normally and nothing is lost.
#[cfg(feature = "fault_injection")]
#[test]
fn a_repairable_flip_in_the_head_header_is_healed_at_pop_and_nothing_is_lost() {
    let (mut k, ids) = roots(4);
    let head = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 0, 5));
    assert!(k.o.objs.get(&k.spaces, &head).is_none(), "the flip makes the header unreadable");
    assert!(k.step_work());
    assert_eq!(k.dq_lost(), 0, "a repairable flip is not lost");
    assert!(k.c.log_killed.contains(&head), "the head was healed and destroyed");
}

/// An UNREPAIRABLE head whose link word still verifies: it is dropped and counted lost, every root after it is kept IN ORDER and destroyed; the lost object is never used (its header does not read).
#[cfg(feature = "fault_injection")]
#[test]
fn an_unrepairable_head_with_a_good_link_is_lost_alone_and_the_rest_is_destroyed_in_order() {
    let (mut k, ids) = roots(5);
    let head = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 5, 9));
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 100);
    }
    assert_eq!(k.dq_lost(), 1, "exactly the unreadable head");
    let mut want: Vec<u64> = ids[..ids.len() - 1].to_vec();
    want.reverse();
    assert_eq!(k.c.log_killed, want, "every root after the cut destroyed, in the old stack's order minus the lost one");
    assert!(k.o.objs.get(&k.spaces, &head).is_none(), "the lost object is never used: its header does not read");
}

/// **An INCREMENTAL rebuild.** The head's link word is bad too, so the roots behind it are CUT. They are re-linked a bounded number of headers per step (`DQ_REBUILD_HEADERS`) by the scrub cursor; the count never
/// reads 0 while any remain; every root but the lost head is destroyed.
#[cfg(feature = "fault_injection")]
#[test]
fn a_cut_queue_is_relinked_over_several_bounded_steps_and_the_count_never_reads_zero_while_roots_remain() {
    let (mut k, ids) = roots(40);
    let head = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 2, 45)); // the link word itself: the order of the rest cannot be read
    let mut guard = 0;
    loop {
        let alive_roots = ids.iter().filter(|&&i| i != head && !k.c.log_killed.contains(&i)).count();
        if alive_roots > 0 {
            assert!(k.pending_destruction() > 0, "{alive_roots} roots remain but the count reads 0 (cut roots must stay counted)");
        }
        if k.pending_destruction() == 0 {
            break;
        }
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 500, "the teardown did not finish");
    }
    let killed: BTreeSet<u64> = k.c.log_killed.iter().copied().collect();
    let want: BTreeSet<u64> = ids.iter().copied().filter(|&i| i != head).collect();
    assert_eq!(killed, want, "every root but the lost head was destroyed");
    assert_eq!(k.dq_lost(), 1);
    assert!(k.c.dq_rebuild_steps >= 3, "40 roots cannot be found in fewer than three bounded steps of {} headers: {} steps", super::destroyq::DQ_REBUILD_HEADERS, k.c.dq_rebuild_steps);
}

/// **Two cuts before the first rebuild has finished (the ABA a one-bit generation would have; the worker's ordering already forbids it, this is the defence in depth).** The head and its link are destroyed (cut #1); after a few bounded rebuild steps some roots are linked again and the NEW
/// queue's head is destroyed the same way (cut #2) while roots from cut #1 are still waiting, stamped with the older generation. A generation that wrapped back would make them look queued again, refuse them, and lose them.
/// Every root but the two unreadable heads is destroyed; exactly those two are lost. PLANT `plant_dq_epoch_one_bit` (a one-bit generation): the not-yet-rebuilt roots are lost too, RED.
#[cfg(feature = "fault_injection")]
#[test]
fn two_cuts_before_the_first_rebuild_finishes_lose_only_the_two_unreadable_heads() {
    let (mut k, ids) = roots(40);
    let h1 = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, h1, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, h1, 2, 45)); // cut #1
    let mut guard = 0;
    while !(k.dq_len() > 0 && k.dq_unlinked() > 0) {
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 50, "the first rebuild never linked a root while others waited");
    }
    let h2 = k.dq_head().expect("a rebuilt root heads the new queue");
    assert_ne!(h2, h1);
    let waiting = k.dq_unlinked();
    assert!(waiting > 0, "roots of cut #1 are still waiting");
    // ORDERING: a rebuild runs BEFORE any root is destroyed (`step_work`), so in the shipped worker a cut cannot start while another rebuild is running; nothing was destroyed during the first rebuild
    assert!(k.c.log_killed.is_empty(), "a root was destroyed while the rebuild was still running");
    assert!(k.o.objs.inject_slot(&mut k.spaces, h2, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, h2, 2, 45));
    // cut #2 DURING the rebuild: forced by a direct pop (the worker never would): the defence for a second cut that overlaps a running rebuild
    assert!(k.dq_pop_root(), "the head is popped, its header unreadable: dropped, the queue behind it cut again");
    assert!(k.dq_unlinked() >= waiting, "the roots of cut #1 still wait and the roots behind the new head join them");
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 800, "the teardown did not finish");
    }
    let killed: BTreeSet<u64> = k.c.log_killed.iter().copied().collect();
    let want: BTreeSet<u64> = ids.iter().copied().filter(|&i| i != h1 && i != h2).collect();
    assert_eq!(killed, want, "every root but the two unreadable heads was destroyed");
    assert_eq!(k.dq_lost(), 2, "exactly the two unreadable heads are lost");
}

/// **The cut count of one rebuild is bounded.** Cuts in a row while one rebuild is running (each destroys the new head and its link) never alias a stale root with a live member: past `MAX_CUTS_IN_REBUILD` the
/// roots not yet found are given up COUNTED as lost, and everything the rebuild did find is destroyed. No root is destroyed twice and the queue drains.
#[cfg(feature = "fault_injection")]
#[test]
fn cuts_in_a_row_past_the_generation_budget_give_up_counted_never_alias() {
    let (mut k, ids) = roots(120);
    let mut cuts = 0usize;
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        if let Some(h) = k.dq_head() {
            if cuts < 20 && k.dq_unlinked() > 0 || (cuts == 0) {
                assert!(k.o.objs.inject_slot(&mut k.spaces, h, 0, 3));
                assert!(k.o.objs.inject_slot(&mut k.spaces, h, 2, 45));
                cuts += 1;
            }
        }
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 5000, "the teardown did not finish");
    }
    assert!(cuts > super::destroyq::MAX_CUTS_IN_REBUILD as usize, "the test must exceed the budget ({cuts} cuts)");
    let mut seen = BTreeSet::new();
    for id in &k.c.log_killed {
        assert!(seen.insert(*id), "a root was destroyed twice: {id:#x}");
    }
    assert!(k.c.log_killed.len() + k.dq_lost() as usize >= ids.len() - cuts, "every root is destroyed or counted lost: killed {} lost {} cuts {cuts} of {}", k.c.log_killed.len(), k.dq_lost(), ids.len());
}

/// **A corrupted dying link.** Three CNodes are killed (each is chained as dying); one link of the chain is overwritten with an index that is no dying CNode. The chain is CUT at it, the CNodes behind it stay counted
/// (`pending_destruction` nonzero) and are found again a few CNodes at a time from the CNode table; every CNode ends unregistered and its index freed once; nothing is lost.
#[cfg(feature = "fault_injection")]
#[test]
fn a_corrupted_dying_link_cuts_the_chain_and_the_rebuild_finds_every_cnode_again() {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(256).expect("a root");
    let cns: Vec<u64> = (0..3).map(|_| k.retype(&root, RetypeKind::CNode { bits: 2 }, 1).expect("a CNode")[0].object()).collect();
    let free0 = k.c.cn_free.len();
    for &cn in &cns {
        k.kill_object(cn);
    }
    assert_eq!(k.dq_dying_pending(), 3, "all three are chained as dying");
    let head = (k.c.dq.word(super::destroyq::W_DHEAD) - 1) as u16;
    assert!(k.c.cn_free.inject_link(head, 12_345), "the head's link now names no dying CNode");
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 200, "the teardown did not finish");
    }
    assert!(cns.iter().all(|&c| !k.cn_live(c)), "every CNode ended unregistered");
    k.drain_cn_gone();
    assert_eq!(k.c.cn_free.len(), free0 + 3, "each index freed exactly once");
    assert_eq!(k.dq_lost(), 0, "none was lost: the CNode table finds them again");
}

/// **A corrupted dying link that points at a LIVE CNode.** Two CNodes are killed (chained dying) and a third is LIVE with capabilities in its slots; one dying link is overwritten with the live CNode's index. The link
/// is validated against the dying predicate before it is followed: the live CNode is NEVER touched (its capabilities are all still there), and the two real dying CNodes still finish through the bounded rebuild.
/// PLANT `plant_dq_link_unvalidated`: only "registered" is checked, the worker follows the link and deletes the live CNode's capabilities: RED.
#[cfg(feature = "fault_injection")]
#[test]
fn a_dying_link_pointing_at_a_live_cnode_never_touches_it_and_the_real_dying_cnodes_still_finish() {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(256).expect("a root");
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let live_cap = k.retype(&root, RetypeKind::CNode { bits: 2 }, 1).expect("the live CNode")[0];
    let live = live_cap.object();
    for slot in 0..2 {
        k.cnode_install_initial(&auth, &live_cap, slot, ObjKind::Memory, root.object(), Rights::ALL, 0).expect("a capability in the live CNode");
    }
    let dying: Vec<u64> = (0..2).map(|_| k.retype(&root, RetypeKind::CNode { bits: 2 }, 1).expect("a CNode")[0].object()).collect();
    for &cn in &dying {
        k.kill_object(cn);
    }
    assert_eq!(k.dq_dying_pending(), 2);
    let held = |k: &Kernel| (0..2).filter(|&s| k.next_occupied_slot(live, s).is_some_and(|(i, _)| i == s)).count();
    assert_eq!(held(&k), 2, "the live CNode holds its two capabilities");
    let head = (k.c.dq.word(super::destroyq::W_DHEAD) - 1) as u16;
    let live_idx = Kernel::cn_idx_of(live);
    assert!(k.c.cn_free.inject_link(head, live_idx), "the head's link now names the LIVE CNode");
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        assert!(k.step_work());
        guard += 1;
        assert!(guard < 200, "the teardown did not finish");
    }
    assert!(k.cn_live(live) && k.object_alive(live), "the live CNode is untouched");
    assert_eq!(held(&k), 2, "and so are its capabilities");
    assert!(dying.iter().all(|&c| !k.cn_live(c)), "the real dying CNodes finished");
    assert_eq!(k.dq_lost(), 0);
}

/// **DQ-DRIVER-1: the worker is driven by the TICK.** After the queue is CUT by corruption and with NO program deleting or revoking anything, only timer ticks run: every cut root is re-linked and destroyed in bounded
/// bursts (a tick drains at most `TICK_DESTROY_UNITS` units), and `pending_destruction` reaches 0. PLANT `plant_tick_destroy_dropped`: the tick runs no burst, the roots linger, RED.
#[cfg(feature = "fault_injection")]
#[test]
fn a_cut_queue_finishes_from_ticks_alone_with_no_program_deleting_anything() {
    let (mut k, ids) = roots(40);
    let head = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 2, 45));
    let mut ticks = 0usize;
    while k.pending_destruction() > 0 {
        let w = k.destruction_work_done();
        let _ = k.scrub_on_tick();
        let did = k.destruction_work_done() - w;
        assert!(did <= crate::selfheal_tick::TICK_DESTROY_UNITS as u64, "a tick drained {did} units against a cap of {}", crate::selfheal_tick::TICK_DESTROY_UNITS);
        ticks += 1;
        assert!(ticks < 1000, "the cut roots linger: nothing drives the worker ({} still pending)", k.pending_destruction());
    }
    let killed: BTreeSet<u64> = k.c.log_killed.iter().copied().collect();
    let want: BTreeSet<u64> = ids.iter().copied().filter(|&i| i != head).collect();
    assert_eq!(killed, want, "every root but the lost head was destroyed by ticks alone");
    assert_eq!(k.dq_lost(), 1);
}

/// The same for dying CNodes: the dying chain is cut by a corrupted link and only ticks run; every CNode still ends unregistered and its index freed once.
#[cfg(feature = "fault_injection")]
#[test]
fn a_cut_dying_chain_finishes_from_ticks_alone() {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(256).expect("a root");
    let cns: Vec<u64> = (0..3).map(|_| k.retype(&root, RetypeKind::CNode { bits: 2 }, 1).expect("a CNode")[0].object()).collect();
    let free0 = k.c.cn_free.len();
    for &cn in &cns {
        k.kill_object(cn);
    }
    let head = (k.c.dq.word(super::destroyq::W_DHEAD) - 1) as u16;
    assert!(k.c.cn_free.inject_link(head, 12_345));
    let mut ticks = 0usize;
    while k.pending_destruction() > 0 {
        let _ = k.scrub_on_tick();
        ticks += 1;
        assert!(ticks < 1000, "the dying CNodes linger: nothing drives the worker");
    }
    assert!(cns.iter().all(|&c| !k.cn_live(c)));
    k.drain_cn_gone();
    assert_eq!(k.c.cn_free.len(), free0 + 3);
}

/// **DQ-DRIVER-1, the allocation path: NO tick and NO deletes after the cut.** The queue is cut by corruption; only creations follow (a kernel of an image with no scrub tick). Each creation drains at most
/// `TICK_DESTROY_UNITS` units before it allocates; every cut root is destroyed, and `pending_destruction` reaches 0. PLANT `plant_alloc_drain_dropped`: no drain on the creation path, the roots linger, RED.
#[cfg(feature = "fault_injection")]
#[test]
fn a_cut_queue_finishes_from_creations_alone_with_no_tick_and_no_deletes() {
    let (mut k, ids) = roots(40);
    let spare = k.create_root_untyped(60).expect("a second region to create in");
    let head = *ids.last().expect("a head");
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 0, 3));
    assert!(k.o.objs.inject_slot(&mut k.spaces, head, 2, 45));
    let mut creations = 0usize;
    while k.pending_destruction() > 0 {
        let w = k.destruction_work_done();
        k.retype(&spare, RetypeKind::Frame, 1).expect("a creation");
        let did = k.destruction_work_done() - w;
        assert!(did <= crate::selfheal_tick::TICK_DESTROY_UNITS as u64, "a creation drained {did} units against a cap of {}", crate::selfheal_tick::TICK_DESTROY_UNITS);
        creations += 1;
        assert!(creations < 50, "the cut roots linger: no creation drove the worker ({} still pending)", k.pending_destruction());
    }
    let killed: BTreeSet<u64> = k.c.log_killed.iter().copied().collect();
    let want: BTreeSet<u64> = ids.iter().copied().filter(|&i| i != head).collect();
    assert_eq!(killed, want, "every root but the lost head was destroyed by creations alone");
    assert_eq!(k.dq_lost(), 1);
}
