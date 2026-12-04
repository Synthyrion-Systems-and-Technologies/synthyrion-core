// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! CONTAIN-ORPHAN-1 + KEEPER-SEEN-1 (F29-CONTAIN-PREEMPT-1, unit 2). An object whose last capability went is an ORPHAN (the header remembers that a keeper was seen, the keeper ring is empty): the object
//! scrub (`obj_scrub`'s orphan arm) finds it and queues its destruction. Four things are proven here, each with a plant.
//!
//! 1. LIVENESS: every orphan is destroyed within ONE full object-scrub pass (plus the destruction work it queues). Plant `plant_orphan_arm_off` (the arm does nothing): the objects leak, this goes RED.
//! 2. EQUIVALENCE (the key proof): over randomised capability sequences (retype, copy, mint, move, delete, revoke) the set of objects the orphan design destroys is EXACTLY the set the immediate
//!    `emptied -> Work::Expand` path destroys, just later; the frames charged are identical. Plant `plant_orphan_ring_empty_only` (the predicate loosened to "ring empty"): RED.
//! 3. NO KEEPER BY DESIGN: a root region, a sub-region, frames, tasks and notifications that never had a capability in a slot are NOT destroyed by full scrub passes; their frames are untouched.
//!    Plant `plant_orphan_ring_empty_only`: RED. Plant `plant_keeper_seen_never_set`: the equivalence and liveness tests go RED (nothing is ever collected).
//! 4. DOUBLE QUEUE: an object whose destruction is already queued is not queued a second time.
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, RevokeStep};

const SECRET: [u8; 64] = *b"synt.microkernel.selfheal.orph01synt.microkernel.selfheal.orph01";

/// A kernel with a task `t` whose CSpace is a 16-slot root CNode: slot 0 the root untyped, slot 1 a 64-slot CNode `d`. Capabilities in `d` are named `((1 << 6) | i, 10)`.
fn world() -> (Kernel, u64, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let t = k.spawn();
    let ut = k.create_root_untyped(256).expect("a region");
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 6 }, 1).expect("a CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).expect("slot 0");
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).expect("slot 1");
    k.set_task_cspace(&auth, t, &r).expect("cspace");
    (k, t, ut)
}

fn at(i: u64) -> (u64, u8) {
    ((1u64 << 6) | i, 10u8)
}

/// Run scrub steps and destruction work until `passes` full object passes have completed and the queued destruction is drained.
fn settle(k: &mut Kernel, passes: u64) {
    let start = k.selfheal_obj_passes();
    for _ in 0..400_000 {
        k.selfheal_step(16);
        for _ in 0..4 {
            let _ = k.destroy_step(256);
        }
        if k.selfheal_obj_passes() >= start + passes {
            break;
        }
    }
    for _ in 0..64 {
        if let Ok(RevokeStep::Done { deleted: 0, .. }) = k.destroy_step(256) {
            break;
        }
    }
}

fn alive_set(k: &Kernel) -> Vec<u64> {
    k.selfheal_obj_ids().into_iter().filter(|id| k.selfheal_obj_alive(*id)).collect()
}

/// Make `n` notification objects, each kept alive by ONE capability in slots 0..n of `d`; return the object ids.
fn make_notifications(k: &mut Kernel, t: u64, n: usize) -> Vec<u64> {
    let before = k.selfheal_obj_ids();
    for i in 0..n {
        k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), i).expect("a notification capability");
    }
    k.selfheal_obj_ids().into_iter().filter(|id| !before.contains(id)).collect()
}

/// 1. LIVENESS. Plant `plant_orphan_arm_off`: every orphan leaks and this goes RED.
#[test]
fn every_orphan_is_destroyed_within_one_object_scrub_pass() {
    let (mut k, t, ut) = world();
    let (mut twin, tt, tut) = world();
    let ids = make_notifications(&mut k, t, 6);
    let _ = make_notifications(&mut twin, tt, 6);
    assert_eq!(ids.len(), 6);
    k.selfheal_suppress_immediate_expand(true);
    for i in 0..6 {
        k.cs_delete(t, at(i as u64)).expect("delete the last capability");
        twin.cs_delete(tt, at(i as u64)).expect("delete the last capability (the immediate path)");
    }
    assert!(ids.iter().all(|id| k.selfheal_obj_alive(*id)), "with the immediate path suppressed the objects are ORPHANS, still alive");
    settle(&mut k, 1);
    settle(&mut twin, 1);
    let leaked: Vec<&u64> = ids.iter().filter(|id| k.selfheal_obj_alive(**id)).collect();
    assert!(leaked.is_empty(), "orphans not destroyed within one object-scrub pass (a leak): {leaked:?}");
    // the frames: exactly what the immediate path leaves charged, no more, no less (nothing lost, nothing counted twice)
    assert_eq!(k.untyped_free_frames(&ut), twin.untyped_free_frames(&tut), "the region's accounting differs from the immediate path");
    k.untyped_invariants().expect("the region's tiling audit is clean");
}

/// 4. DOUBLE QUEUE: an orphan already queued by the scrub is not queued a second time (the arm flags the header). Passes of the scrub add nothing once every orphan is queued.
/// Plant `plant_orphan_requeue` (the arm does not flag): the same orphan is queued again on every pass, the total grows, RED.
#[test]
fn an_object_already_being_destroyed_is_never_queued_twice() {
    let (mut k, t, _ut) = world();
    let ids = make_notifications(&mut k, t, 3);
    k.selfheal_suppress_immediate_expand(true);
    for i in 0..3 {
        k.cs_delete(t, at(i as u64)).expect("delete");
    }
    assert!(ids.iter().all(|id| k.selfheal_obj_alive(*id)), "orphans");
    // scrub only (no destruction work): the arm queues each orphan once into the deferred ring
    let start = k.selfheal_obj_passes();
    for _ in 0..200_000 {
        k.selfheal_step(16);
        if k.selfheal_obj_passes() >= start + 1 {
            break;
        }
    }
    let after_one_pass = k.selfheal_pending_total();
    assert_eq!(after_one_pass, ids.len(), "one pass queues each of the {} orphans exactly once", ids.len());
    for _ in 0..200_000 {
        k.selfheal_step(16);
        if k.selfheal_obj_passes() >= start + 4 {
            break;
        }
    }
    assert_eq!(k.selfheal_pending_total(), after_one_pass, "later passes queued an orphan that was already queued");
    settle(&mut k, 1);
    assert!(ids.iter().all(|id| !k.selfheal_obj_alive(*id)), "and every one is destroyed");
}

/// Tiny deterministic generator (xorshift).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// One randomised capability sequence on a kernel, in TWO PHASES so both kernels allocate identically (the immediate path destroys at delete time and frees header slots a LATER retype would reuse, the
/// orphan path destroys later: interleaving retypes after deletes would compare two different allocation histories, not the destroyed sets): first the creating operations (retype, copy,
/// mint, move, spawn), then the removing ones (delete, revoke). The last-capability and minted-then-deleted cases are all in the second phase.
fn run_ops(k: &mut Kernel, t: u64, seed: u64, ops: usize) {
    let mut rng = Rng(seed | 1);
    for _ in 0..ops {
        let a = rng.below(12);
        let b = rng.below(12);
        match rng.below(5) {
            0 | 1 => {
                let _ = k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), a as usize);
            }
            2 => {
                let _ = k.cs_copy(t, at(b), at(a), Rights::ALL);
            }
            3 => {
                let _ = k.cs_mint(t, at(b), at(a), Rights::ALL, 5);
            }
            _ => {
                let _ = k.cs_move(t, at(b), at(a));
            }
        }
        if rng.below(5) == 0 {
            let _ = k.spawn(); // a task that no capability names (a no-keeper-by-design object id)
        }
    }
    for _ in 0..ops {
        let a = rng.below(12);
        if rng.below(4) == 0 {
            let _ = k.cs_revoke_step(t, at(a), 8);
        } else {
            let _ = k.cs_delete(t, at(a));
        }
    }
}

/// How many randomised sequences the equivalence test runs (STATED in the report).
const EQUIVALENCE_CASES: u64 = 300;
const OPS_PER_CASE: usize = 28;

/// 2. EQUIVALENCE (the key proof). Plant `plant_orphan_ring_empty_only`: an object that never had a keeper reads as an orphan and is destroyed by the new path only: RED.
#[test]
fn the_orphan_design_destroys_exactly_what_the_immediate_path_destroys() {
    let mut destroyed_total = 0usize;
    let mut cases_with_destruction = 0u64;
    for case in 0..EQUIVALENCE_CASES {
        let seed = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(case + 1);
        let (mut a, ta, uta) = world();
        let (mut b, tb, utb) = world();
        a.selfheal_disable_orphan_arm(true); // A is the PURE immediate-path oracle: the scrub never queues an orphan there
        b.selfheal_suppress_immediate_expand(true);
        run_ops(&mut a, ta, seed, OPS_PER_CASE);
        run_ops(&mut b, tb, seed, OPS_PER_CASE);
        // both kernels run the same scrub and destruction schedule; only HOW an emptied object is queued differs
        settle(&mut a, 2);
        settle(&mut b, 2);
        let (sa, sb) = (alive_set(&a), alive_set(&b));
        assert_eq!(sa, sb, "case {case} (seed {seed:#x}): the orphan path left a different set of live objects than the immediate path");
        assert_eq!(a.untyped_free_frames(&uta), b.untyped_free_frames(&utb), "case {case}: the frames charged differ");
        a.untyped_invariants().expect("immediate path: tiling audit");
        b.untyped_invariants().expect("orphan path: tiling audit");
        let total = a.selfheal_obj_ids().len();
        let destroyed = total - sa.len();
        destroyed_total += destroyed;
        if destroyed > 0 {
            cases_with_destruction += 1;
        }
    }
    println!("EQUIVALENCE: {EQUIVALENCE_CASES} randomised sequences of {OPS_PER_CASE} operations; {destroyed_total} objects destroyed in {cases_with_destruction} cases; the destroyed sets and the frames are identical in every case");
    assert!(cases_with_destruction >= EQUIVALENCE_CASES / 4, "too few cases destroy anything ({cases_with_destruction}): the sequences do not exercise the last-capability path");
}

/// 3. NO KEEPER BY DESIGN: objects that never had a capability in a slot are never collected, over full passes. Plant `plant_orphan_ring_empty_only` -> RED.
#[test]
fn objects_with_no_keeper_by_design_survive_full_scrub_passes() {
    let (mut k, _t, ut) = world();
    // a root region (its header has no parent and no keeper), a sub-region, frames, a task and a notification made WITHOUT a slot (the host-level retype: no capability record, no ring)
    let sub = k.retype(&ut, RetypeKind::Untyped { frames: 4 }, 1).expect("a sub-region").remove(0);
    let frames = k.retype(&ut, RetypeKind::Frame, 3).expect("frames");
    let task = k.retype(&ut, RetypeKind::Task, 1).expect("a task object").remove(0);
    let note = k.retype(&ut, RetypeKind::Notification, 1).expect("a notification object").remove(0);
    let _spawned = k.spawn();
    let before = alive_set(&k);
    let free_before = k.untyped_free_frames(&ut);
    assert!(before.len() >= 8, "the world holds the root region, the CNodes and the objects made above: {}", before.len());
    settle(&mut k, 3);
    assert_eq!(alive_set(&k), before, "a full scrub pass destroyed an object that never had a keeper: the orphan predicate is too loose");
    assert_eq!(k.untyped_free_frames(&ut), free_before, "and its frames are untouched");
    k.untyped_invariants().expect("the region's tiling audit is clean");
    let _ = (sub, frames, task, note);
}

/// SCOPE PROOF: in a normal build (the immediate path NOT suppressed) a sequence of ordinary deletes and revokes leaves ZERO orphans for the object scrub to find: orphans arise only when the immediate
/// path is bypassed (a contained fault). The CONTROL: with the immediate path suppressed the same sequences DO produce orphans, so the counter can read nonzero.
#[test]
fn ordinary_deletes_leave_no_orphans_for_the_scrub_to_find() {
    let mut control_found = 0u64;
    for case in 0..60u64 {
        let seed = 0xD1B5_4A32_D192_ED03u64.wrapping_mul(case + 1);
        let (mut k, t, _ut) = world();
        run_ops(&mut k, t, seed, OPS_PER_CASE);
        settle(&mut k, 3);
        assert_eq!(k.selfheal_orphans_found(), 0, "case {case} (seed {seed:#x}): the scrub found an orphan after ordinary deletes");
        let (mut c, tc, _utc) = world();
        c.selfheal_suppress_immediate_expand(true);
        run_ops(&mut c, tc, seed, OPS_PER_CASE);
        settle(&mut c, 3);
        control_found += c.selfheal_orphans_found();
    }
    println!("SCOPE: 60 sequences of ordinary deletes: 0 orphans found by the scrub; the control (immediate path suppressed) found {control_found}");
    assert!(control_found > 0, "the control found no orphan: the counter could not have read nonzero");
}

/// A kernel with a region of `frames` frames (the tight regions make a retype run out of memory).
fn world_sized(frames: usize) -> (Kernel, u64, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(SECRET);
    let t = k.spawn();
    let ut = k.create_root_untyped(frames).expect("a region");
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 6 }, 1).expect("a CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).expect("slot 0");
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).expect("slot 1");
    k.set_task_cspace(&auth, t, &r).expect("cspace");
    (k, t, ut)
}

/// What one interleaved operation did on one kernel: the provenance of the objects a retype made, and whether a retype succeeded.
struct Step {
    retyped: Option<bool>,
    made: Vec<u64>,
    refusal: Option<String>,
}

/// The INTERLEAVED sequence: retypes after deletes, so the two kernels' slot reuse differs. Each step is recorded by its index (its PROVENANCE).
fn run_interleaved(k: &mut Kernel, t: u64, seed: u64, ops: usize) -> Vec<Step> {
    let mut rng = Rng(seed | 1);
    let mut out = Vec::new();
    for _ in 0..ops {
        let a = rng.below(12);
        let b = rng.below(12);
        let mut st = Step { retyped: None, made: Vec::new(), refusal: None };
        match rng.below(8) {
            0 | 1 | 2 => {
                let kind = if rng.below(3) == 0 { RetypeKind::Task } else { RetypeKind::Notification };
                let before = k.selfheal_obj_ids();
                let r = k.cs_retype(t, (0, 4), kind, 1, (1, 4), a as usize);
                st.retyped = Some(r.is_ok());
                if let Err(e) = &r {
                    st.refusal = Some(format!("{e:?}"));
                }
                st.made = k.selfheal_obj_ids().into_iter().filter(|id| !before.contains(id)).collect();
            }
            3 => {
                let _ = k.cs_copy(t, at(b), at(a), Rights::ALL);
            }
            4 => {
                let _ = k.cs_mint(t, at(b), at(a), Rights::ALL, 5);
            }
            5 => {
                let _ = k.cs_move(t, at(b), at(a));
            }
            6 => {
                let _ = k.cs_delete(t, at(a));
            }
            _ => {
                let _ = k.cs_revoke_step(t, at(a), 8);
            }
        }
        out.push(st);
    }
    out
}

const INTERLEAVED_CASES: u64 = 240;
const INTERLEAVED_OPS: usize = 40;

/// INTERLEAVED EQUIVALENCE BY PROVENANCE (the phased test cannot see retypes AFTER deletes). Objects are keyed by the step that created them, so the two kernels' differing slot reuse does not matter.
/// The live provenance keys must match on every step where BOTH kernels made the object, and, in every case where no retype outcome differed, the frames charged must match too. The retypes that
/// succeed on the immediate kernel and are refused on the orphan kernel are COUNTED and each refusal must be the typed `Exhausted` (the post-fault availability difference, REMEDY (b)).
#[test]
fn the_interleaved_orphan_design_matches_the_immediate_path_by_provenance() {
    let (mut cases, mut divergent_cases, mut lost_total, mut worst, mut gained) = (0u64, 0u64, 0usize, 0usize, 0usize);
    let mut extra_frames_max = 0usize;
    for &frames in &[256usize, 28usize] {
        for case in 0..INTERLEAVED_CASES / 2 {
            let seed = 0xA24B_AED4_963E_E407u64.wrapping_mul(case + 1 + frames as u64);
            let (mut a, ta, uta) = world_sized(frames);
            let (mut b, tb, utb) = world_sized(frames);
            let (init_a, init_b) = (a.untyped_free_frames(&uta).unwrap(), b.untyped_free_frames(&utb).unwrap());
            a.selfheal_disable_orphan_arm(true);
            b.selfheal_suppress_immediate_expand(true);
            let sa = run_interleaved(&mut a, ta, seed, INTERLEAVED_OPS);
            let sb = run_interleaved(&mut b, tb, seed, INTERLEAVED_OPS);
            settle(&mut a, 3);
            settle(&mut b, 3);
            let (mut lost, mut gain) = (0usize, 0usize);
            for (i, (x, y)) in sa.iter().zip(sb.iter()).enumerate() {
                match (x.retyped, y.retyped) {
                    (Some(true), Some(false)) => {
                        lost += 1;
                        assert!(y.refusal.as_deref().is_some_and(|r| r.contains("Exhausted")), "case {case} step {i}: the orphan kernel refused with {:?}, not the typed Exhausted", y.refusal);
                        break; // the histories differ from here on: later outcomes are a cascade of this one
                    }
                    (Some(false), Some(true)) => {
                        gain += 1;
                        break;
                    }
                    _ => {}
                }
            }
            if lost + gain == 0 {
                for (i, (x, y)) in sa.iter().zip(sb.iter()).enumerate() {
                    if x.retyped == Some(true) && y.retyped == Some(true) {
                        // the live provenance: the k-th object of step i is alive on both or on neither
                        for (ia, ib) in x.made.iter().zip(y.made.iter()) {
                            assert_eq!(a.selfheal_obj_alive(*ia), b.selfheal_obj_alive(*ib), "case {case} (seed {seed:#x}, {frames} frames) step {i}: provenance disagrees on whether the object is alive");
                        }
                    }
                }
            }
            if lost + gain != 0 {
                divergent_cases += 1;
            }
            // FRAMES, measured (found 2026-11-21: case 6, 211 vs 210 free although every retype outcome agreed): a later retype on the orphan kernel can be placed ABOVE an orphan that is destroyed only
            // later, and the tiling keeps that orphan's frame charged while a later sibling lives (the immediate kernel reused the frame). So mid-run the orphan kernel charges AT LEAST as much, never less,
            // (measured, not bounded by the objects destroyed); once everything is deleted both kernels are back to the SAME charge (nothing is lost for good).
            if lost + gain == 0 {
                let (fa, fb) = (a.untyped_free_frames(&uta).unwrap(), b.untyped_free_frames(&utb).unwrap());
                assert!(fb <= fa, "case {case}: the orphan kernel charged FEWER frames ({fb} free) than the immediate one ({fa} free)");
                // MEASURED, not bounded by the number of objects destroyed (case 14: 12 extra frames for 1 destroyed object: a later retype placed above a lingering orphan pins every frame
                // between it and the watermark); what must hold is `fb <= fa` here and EXACT equality once everything is deleted (below): nothing is lost for good.
                extra_frames_max = extra_frames_max.max(fa - fb);
            }
            for i in 0..12u64 {
                let _ = a.cs_delete(ta, at(i));
                let _ = b.cs_delete(tb, at(i));
            }
            settle(&mut a, 3);
            settle(&mut b, 3);
            assert_eq!(a.untyped_free_frames(&uta), Some(init_a), "case {case} (seed {seed:#x}, {frames} frames): the immediate kernel did not return to its initial charge");
            assert_eq!(b.untyped_free_frames(&utb), Some(init_b), "case {case} (seed {seed:#x}, {frames} frames): the orphan kernel did not return to its initial charge: something was lost for good");
            assert_eq!(alive_set(&a).len(), alive_set(&b).len(), "case {case}: after everything is deleted the live object counts differ");
            lost_total += lost;
            gained += gain;
            worst = worst.max(lost);
            cases += 1;
        }
    }
    println!("INTERLEAVED: {cases} cases ({INTERLEAVED_OPS} operations each, regions of 256 and 28 frames); retypes that succeed on the immediate kernel and are refused (Exhausted) on the orphan kernel: {lost_total} in {divergent_cases} cases, worst case {worst} in one sequence; the reverse (first divergence only): {gained}; the most frames the orphan kernel held above the immediate one mid-run: {extra_frames_max}");
    assert_eq!(gained, 0, "a retype succeeded only on the orphan kernel");
}

/// 5. SAFETY: an orphan (the capability that kept it alive is gone, the object scrub has not destroyed it yet) is UNREACHABLE by every path a capability holder has. Paths tried, each by the slot
/// the deleted capability sat in: a lookup by pointer (`cs_lookup`), a copy, a mint, a move and a mutate with that slot as the source, a delete, a revoke, and a send by pointer. NOT paths a holder
/// has (the kernel's own walks, which see the orphan on purpose): the object table and header index (the object scrub and the tiling audit), the region watermark and the destruction work.
/// A new capability retyped into the SAME slot names a DIFFERENT object: the slot does not resurrect the orphan. Afterwards the scrub destroys the orphan and the new object lives.
#[test]
fn an_orphan_is_unreachable_by_every_capability_path() {
    use synthyrion_abi::SysResult;
    let (mut k, t, _ut) = world();
    let ids = make_notifications(&mut k, t, 2);
    let orphan = ids[0];
    k.selfheal_suppress_immediate_expand(true);
    // a control: before the delete, the slot is a live capability (the paths below would have worked)
    assert!(k.cs_lookup(t, at(0).0, at(0).1).expect("resolves").is_some(), "the capability is there before the delete");
    k.cs_delete(t, at(0)).expect("delete the last capability");
    assert!(k.selfheal_obj_alive(orphan), "the object is an orphan: alive, no capability names it");
    // every capability path from that slot finds nothing
    assert_eq!(k.cs_lookup(t, at(0).0, at(0).1).expect("the pointer still resolves to the slot"), None, "lookup by pointer");
    assert!(k.cs_copy(t, at(5), at(0), Rights::ALL).is_err(), "copy from the slot");
    assert!(k.cs_mint(t, at(5), at(0), Rights::ALL, 7).is_err(), "mint from the slot");
    assert!(k.cs_move(t, at(5), at(0)).is_err(), "move from the slot");
    assert!(k.cs_mutate(t, at(5), at(0), Rights::ALL, None).is_err(), "mutate from the slot");
    assert!(k.cs_delete(t, at(0)).is_err(), "delete the slot again");
    assert!(k.cs_revoke_step(t, at(0), 8).is_err(), "revoke from the slot");
    assert!(!matches!(k.cs_send(t, at(0).0, at(0).1, 1), SysResult::Ok(_)), "send by pointer");
    assert!(k.cs_lookup(t, at(5).0, at(5).1).expect("resolves").is_none(), "nothing was installed by the failed attempts");
    // the slot does not resurrect it: a capability retyped into the same slot is a different object
    let before = k.selfheal_obj_ids();
    k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 0).expect("a new capability in the same slot");
    let fresh: Vec<u64> = k.selfheal_obj_ids().into_iter().filter(|id| !before.contains(id)).collect();
    assert_eq!(fresh.len(), 1);
    assert_ne!(fresh[0], orphan, "the new capability names a new object");
    settle(&mut k, 2);
    assert!(!k.selfheal_obj_alive(orphan), "the scrub destroys the orphan");
    assert!(k.selfheal_obj_alive(fresh[0]), "and the new object, which has a keeper, lives");
}
