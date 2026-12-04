// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! SELF-HEAL of the REST of the kernel's object state (L5-PREFREEZE-1, selfheal_2): the task roots, the region bookkeeping (`born`), the queued destruction work (`pending`),
//! the OBJECT HEADERS (`objs`) and the scheduling contexts (`scs`). Every table is a working copy beside a guarded copy that must agree; a planted flip in every field class and
//! every bit position must be caught (a read fails closed or the scrubber finds it) and repaired to the exact old state; two faults that disagree must be CONTAINED and the
//! kernel must keep working (a revoke of the region still finishes). Plants turn these RED: `plant_cap_read_unchecked`, `plant_cap_restore_wrong`, `plant_obj_no_contain`,
//! `plant_cap_no_contain`.
use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use synthyrion_kheal::Target;
use microkernel::{Kernel, RetypeKind, RevokeStep, SlotView};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.selfheal.aux.t1synt.microkernel.selfheal.aux.t1")
}

/// Root slot 0 holds the untyped (all rights), slot 1 the destination CNode D (READ|WRITE). D's slots are reached with 7 bits: `(1 << 3) | i`.
const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

/// The retyped (framed) task of `world()`: slot 3 of the second CNode names it.
fn framed(k: &Kernel, t: u64) -> u64 {
    k.cs_lookup(t, in_d(3), 7).unwrap().unwrap().object
}

/// A task `t` with a two-level CSpace and objects made from the region by pointer: three frames (D0..2), a task (D3), a notification (D4), a scheduling context (D5).
fn world() -> (Kernel, u64, SealedCap) {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped(32).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 3, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Task, 1, (1, 4), 3), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 4), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::SchedContext { budget: 5, period: 10 }, 1, (1, 4), 5), Ok(()));
    // F6F7: the retyped task (D3) is a FRAMED row: its CSpace root is a word of its own sealed core, so it shares the root CNode (the spawned task `t` is a heap row with no frame to damage)
    let f = k.cs_lookup(t, in_d(3), 7).unwrap().unwrap().object;
    assert_eq!(k.set_task_cspace(&auth, f, &r), Ok(()));
    // two more capabilities for the first frame (copies keep the object alive: its bookkeeping list has three members)
    assert_eq!(k.cs_copy(t, (in_d(6), 7), (in_d(0), 7), Rights::ALL), Ok(()));
    assert_eq!(k.cs_copy(t, (in_d(7), 7), (in_d(0), 7), Rights::ALL), Ok(()));
    k.cspace_invariants().unwrap();
    k.untyped_invariants().unwrap();
    (k, t, ut)
}

type Obs = (Vec<Option<SlotView>>, Vec<Option<(Option<u64>, usize, usize, usize, usize, Vec<u64>, bool)>>, Vec<Option<(u64, u64, Vec<u64>, Option<u64>, Option<u64>, Option<u64>)>>, Vec<Vec<u64>>, Option<u64>, usize);

/// Everything the tables say: both CNodes' slots, every object header, every scheduling context, the region bookkeeping, the task root, the queued work.
fn obs(k: &Kernel, t: u64) -> Obs {
    let mut slots: Vec<Option<SlotView>> = (0..16u64).map(|i| k.cs_lookup(t, i, 4).ok().flatten()).collect();
    slots.extend((0..8u64).map(|i| k.cs_lookup(t, in_d(i), 7).ok().flatten()));
    let objs = k.selfheal_obj_ids().into_iter().map(|id| k.selfheal_obj_view(id)).collect();
    let scs = k.selfheal_sc_ids().into_iter().map(|s| k.selfheal_sc_view(s)).collect();
    // a ring's members as a SET: a rebuilt ring starts at another member (the order is the scan's), the capabilities are the same
    let born = k.selfheal_born_objects().into_iter().map(|o| { let mut m = k.selfheal_born_members(o); m.sort_unstable(); m }).collect();
    (slots, objs, scs, born, k.selfheal_root_of_task(t), k.pending_destruction())
}

/// Drive the scrub through THREE more complete passes of the capability and object tables (the end state asked for), under a cap DERIVED from the jobs' bounds: a pass costs at most one call per ring head and per
/// parent header (the cursor waits for the one job slot and each job runs in the next call), +2 for the call that wraps; three passes. The steps taken are asserted under the cap.
fn heal_all(k: &mut Kernel) {
    let (c0, o0) = (k.selfheal_cap_passes(), k.selfheal_obj_passes());
    let per_pass = k.selfheal_born_objects().len() + k.selfheal_obj_ids().len() + 2;
    let cap = 3 * per_pass * 2;
    let mut n = 0;
    while (k.selfheal_cap_passes() < c0 + 3 || k.selfheal_obj_passes() < o0 + 3) && n < cap {
        k.selfheal_step(8192);
        n += 1;
    }
    assert!(n < cap, "three complete passes did not finish inside the derived cap {cap} steps");
}

/// One planted flip: caught (the next read fails closed where the table has a read path, and the scrubber finds it), repaired to the exact old state, nothing contained.
fn expect_repaired(label: &str, mut k: Kernel, t: u64, pristine: &Obs) {
    heal_all(&mut k);
    assert_eq!(&obs(&k, t), pristine, "{label}: state differs after repair");
    k.cspace_invariants().unwrap_or_else(|e| panic!("{label}: {e}"));
    k.untyped_invariants().unwrap_or_else(|e| panic!("{label}: {e}"));
    let (d, r, c) = k.selfheal_counters();
    assert!(d >= 1 && r >= 1 && c == 0, "{label}: counters {d} {r} {c} (not caught, or contained)");
}

/// Guarded-copy flips of one table: every word and check word of `words` words, the parity and the parity check.
fn guard_targets(words: usize) -> Vec<(Target, u32)> {
    let mut v = vec![];
    for w in 0..words {
        v.extend((0..64).map(|b| (Target::Word(w), b)));
        v.extend((0..32).map(|b| (Target::Sum(w), b)));
    }
    v.extend((0..64).map(|b| (Target::Parity, b)));
    v.extend((0..32).map(|b| (Target::ParitySum, b)));
    v
}

#[test]
fn a_clean_world_scrubs_clean_in_every_table() {
    let (mut k, t, _) = world();
    let before = obs(&k, t);
    heal_all(&mut k);
    assert_eq!(k.selfheal_counters(), (0, 0, 0));
    assert_eq!(obs(&k, t), before);
    assert!(k.selfheal_cap_passes() >= 1 && k.selfheal_obj_passes() >= 1 && k.selfheal_passes() >= 1);
    assert_eq!(k.selfheal_cap_read_faults() + k.selfheal_obj_read_faults(), 0);
    let mut roots = k.selfheal_root_tasks();
    roots.sort_unstable();
    let mut want = vec![t, framed(&k, t)];
    want.sort_unstable();
    assert_eq!(roots, want, "the spawned task and the retyped task are bound");
    assert_eq!(k.selfheal_born_objects().len(), 6, "three frames, a task, a notification, a scheduling context");
    assert_eq!(k.selfheal_sc_ids().len(), 1);
    assert!(k.selfheal_obj_ids().len() >= 9, "the region, two CNodes and six made objects: {}", k.selfheal_obj_ids().len());
}

/// THE TABLE, task roots (F6F7 task-row family, unit 2: the binding is a word of the task's own sealed core, not a heap map): every bit of every word of the task's sealed core block, the root word, the flags word
/// that says a root is present, the check words, the parity word and the block check. One flip is repaired ON READ (the task never reads a different root, and its CSpace still names what it named) and then
/// REPAIRED IN ITS FRAME by the scrubber, to exactly the undisturbed state, nothing contained.
const CORE_BLOCK_WORDS: usize = 18;

#[test]
fn every_flip_in_a_task_root_binding_is_caught_and_repaired() {
    let (k0, t0, _) = world();
    let f = framed(&k0, t0);
    let pristine = obs(&k0, f);
    assert!(pristine.4.is_some(), "the task has a root to damage");
    drop(k0);
    let mut cells = 0;
    for word in 0..CORE_BLOCK_WORDS {
        for bit in 0..64u32 {
            let (mut k, t0, _) = world();
            let f = framed(&k, t0);
            assert!(k.selfheal_inject_task_core(f, word, bit));
            assert_eq!(k.selfheal_root_of_task(f), pristine.4, "word {word} bit {bit}: one flip in the sealed core never reads as another root, nor as none");
            assert_eq!(obs(&k, f), pristine, "word {word} bit {bit}: the task's CSpace still names what it named");
            expect_repaired(&format!("root core word {word} bit {bit}"), k, f, &pristine);
            cells += 1;
        }
    }
    assert_eq!(cells, CORE_BLOCK_WORDS * 64);
    eprintln!("AUX ROOTS COVERAGE: {cells} flips caught+repaired");
}

/// Two flips in two data words of one core are past the repair: the task's core reads as a DEAD task (no root: the task has no CSpace and names nothing, FAIL CLOSED), the scrubber counts it contained and
/// never invents a root.
#[test]
fn an_unrepairable_core_leaves_the_task_with_no_root() {
    let (mut k, t0, _) = world();
    let f = framed(&k, t0);
    assert!(k.selfheal_root_of_task(f).is_some());
    assert!(k.selfheal_inject_task_core(f, 9, 3));
    assert!(k.selfheal_inject_task_core(f, 2, 5));
    assert_eq!(k.selfheal_root_of_task(f), None, "a core that does not read has no root");
    assert!(k.cs_lookup(f, 0, 4).is_err(), "and the task's CSpace names nothing");
    heal_all(&mut k);
    assert_eq!(k.selfheal_root_of_task(f), None, "the scrubber does not invent a root");
    let (d, _, c) = k.selfheal_counters();
    assert!(d >= 1 && c >= 1, "counters {d} {c}: the unrepairable core was counted contained");
}

/// THE TABLE, region bookkeeping (HEAP-C unit 2b: the ring of capability slots, `cspace/bornring.rs`): every capability's sidecar cell, every bit of both its words. A flipped cell is a SEAL FAILURE:
/// it reads as no member (fail closed, the ring does not walk), the scrubber finds it and REBUILDS the object's ring from the capability records' own `obj` words, and the state is exactly the
/// undisturbed one. Two cells of one ring flipped at once are rebuilt too. Planted fault: `plant_born_cell_unchecked` (a cell is read without its check words) -> RED.
#[test]
fn every_flip_in_the_born_ring_cells_is_caught_and_repaired() {
    let (k0, t, _) = world();
    let pristine = obs(&k0, t);
    let objs = k0.selfheal_born_objects();
    let members: Vec<Vec<u64>> = objs.iter().map(|o| k0.selfheal_born_members(*o)).collect();
    assert!(members.iter().any(|m| m.len() == 3), "one object has three capabilities: {members:?}");
    drop(k0);
    let mut cells = 0u64;
    for (n, &o) in objs.iter().enumerate() {
        for &nid in &members[n] {
            for w in 0..2usize {
                for bit in 0..64u32 {
                    let (mut k, t, _) = world();
                    assert!(k.selfheal_inject_born_cell(nid, w, bit));
                    assert_eq!(k.selfheal_born_cell(nid), None, "a flipped cell fails its check words (fail closed): word {w} bit {bit}");
                    assert!(k.selfheal_born_members(o).is_empty(), "a ring with a bad cell does not walk");
                    expect_repaired(&format!("born {o:#x} cell of {nid:#x} word {w} bit {bit}"), k, t, &pristine);
                    cells += 1;
                }
            }
        }
    }
    assert_eq!(cells, members.iter().map(|m| m.len() as u64).sum::<u64>() * 128);
    // two cells of the same ring flipped together: the records' own `obj` words rebuild it
    let (mut k, t, _) = world();
    let big = members.iter().position(|m| m.len() == 3).unwrap();
    assert!(k.selfheal_inject_born_cell(members[big][0], 0, 3));
    assert!(k.selfheal_inject_born_cell(members[big][1], 1, 40));
    expect_repaired("born ring rebuilt from the mirror", k, t, &pristine);
    eprintln!("AUX BORN COVERAGE: {cells} flips caught+repaired, {} rings, plus the mirror rebuild", objs.len());
}

/// A world with queued destruction work: 16 notifications in a CNode, the CNode's only capability deleted (one call does at most CASCADE_PER_CALL units, the rest stays queued).
fn cascade_world() -> (Kernel, u64, usize, usize) {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped(64).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 4 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 16, (in_d(0), 7), 0), Ok(()));
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    let queued = k.pending_destruction();
    assert!(queued >= 1, "the cascade left work queued: {queued}");
    let free = k.untyped_free_frames(&ut).unwrap();
    (k, t, queued, free)
}

/// Finish the queued destruction and report how much room the region has afterwards (the BEHAVIOUR the queue stands for).
fn finish(k: &mut Kernel) -> (u64, usize) {
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        let _ = k.destroy_step(4);
        guard += 1;
        assert!(guard < 10_000, "destruction never finished");
    }
    (k.destruction_work_done(), k.task_count())
}

/// THE TABLE, queued destruction roots (U-B2b: the queue is an intrusive list through the roots' header slots plus a guarded scalar table). Every bit of every data word of every queued root's header slot
/// (the link word included) and every bit of every word of the scalar table: the scrub catches and repairs it, and the destruction FINISHES with the same work done as an undisturbed run (a wrong link or
/// head would destroy the wrong object, skip a root, or loop).
#[test]
fn every_flip_in_a_queued_destruction_root_is_caught_and_repaired() {
    let (mut base, _t, queued, _free) = cascade_world();
    let roots: Vec<u64> = (0..queued).filter_map(|at| base.selfheal_dq_root_at(at)).collect();
    assert!(!roots.is_empty(), "the cascade left no destruction root queued ({queued} units pending)");
    let want = finish(&mut base);
    let mut cells = 0u64;
    for &id in roots.iter() {
        for word in 0..13usize {
            for bit in 0..64u32 {
                let (mut k, _t, _q, _f) = cascade_world();
                assert!(k.selfheal_inject_obj_slot(id, word, bit), "root {id:#x} word {word} bit {bit}: the injection is refused");
                heal_all(&mut k);
                let (d, r, c) = k.selfheal_counters();
                assert!(d >= 1 && r >= 1 && c == 0, "root {id:#x} word {word} bit {bit}: counters {d} {r} {c}");
                assert_eq!(finish(&mut k), want, "root {id:#x} word {word} bit {bit}: the destruction differs from an undisturbed run");
                cells += 1;
            }
        }
    }
    for word in 0..13usize {
        for bit in 0..64u32 {
            let (mut k, _t, _q, _f) = cascade_world();
            assert!(k.selfheal_inject_dq_table(word, bit), "table word {word} bit {bit}: the injection is refused");
            heal_all(&mut k);
            let (d, r, c) = k.selfheal_counters();
            assert!(d >= 1 && r >= 1 && c == 0, "table word {word} bit {bit}: counters {d} {r} {c}");
            assert_eq!(finish(&mut k), want, "table word {word} bit {bit}: the destruction differs from an undisturbed run");
            cells += 1;
        }
    }
    assert_eq!(cells, (roots.len() as u64 + 1) * 13 * 64);
    eprintln!("AUX DESTROY-QUEUE COVERAGE: {cells} flips caught+repaired over {} queued roots and the 13-word table; the destruction outcome equals an undisturbed run in every one", roots.len());
}

/// A queued root whose header slot neither copy of can be trusted (two data words wrong, so the parity cannot repair either) is dropped and counted, never used: the destruction it stood for does not
/// happen (a leak), the queue still drains, and nothing else changes.
#[test]
fn an_unrepairable_queued_root_is_neutralised_and_counted_never_used() {
    let (mut k, _t, queued, _f) = cascade_world();
    let head = k.selfheal_dq_root_at(0).expect("a queued root");
    assert!(k.selfheal_inject_obj_slot(head, 4, 2));
    assert!(k.selfheal_inject_obj_slot(head, 5, 4));
    heal_all(&mut k);
    assert!(queued >= 1);
    let (_, _, c) = k.selfheal_counters();
    assert!(c >= 1, "the unrepairable header was not counted");
    let mut guard = 0;
    while k.pending_destruction() > 0 {
        let _ = k.destroy_step(4);
        guard += 1;
        assert!(guard < 10_000, "the queue never drained");
    }
    k.cspace_invariants().unwrap();
}

/// THE TABLE, object headers (HEAP-C unit 4: a header is a SEALED SLOT of a header frame: 13 data words, their check words, the parity word, a zero tail). Every bit that matters of every
/// word of every header: a read fails closed (the header reads as absent, NEVER as a different header or another object), and the scrubber repairs it to the exact old state. DETECTION LATENCY,
/// stated honestly: a flip is seen by the next READ of that header (a read verifies every data word, every check word, the parity and the zero tail) or, for a header nobody reads, by the next scrub
/// step that reaches it; the scrub cursor visits every header once per pass, one header per unit of the step budget.
/// Planted faults (`plant_objhdr_skip_id`, `plant_objhdr_skip_mark`, `plant_objhdr_skip_parity`): the read no longer checks word 0 (the id), word 7 (the watermark) or the parity word ->
/// the flip of that word is read as a header (RED).
#[test]
fn every_flip_in_an_object_header_slot_is_caught_and_repaired() {
    let (k0, t, _) = world();
    let pristine = obs(&k0, t);
    let ids = k0.selfheal_obj_ids();
    drop(k0);
    let (mut data, mut checks, mut tail) = (0u64, 0u64, 0u64);
    for &id in ids.iter() {
        for word in 0..32usize {
            let bits: Vec<u32> = match word {
                0..=13 => (0..64).collect(),
                14..=22 => vec![0, 1, 31, 32, 33, 63],
                _ => vec![0, 63],
            };
            for bit in bits {
                let (mut k, t, _) = world();
                assert!(k.selfheal_inject_obj_slot(id, word, bit), "object {id:#x} word {word} bit {bit}: the injection is refused");
                assert!(!k.selfheal_obj_reads(id), "object {id:#x} word {word} bit {bit}: a read used a header with a flipped slot word");
                // no OTHER header changed, and none answers for this id
                let after = obs(&k, t);
                assert_eq!(after.1.len(), pristine.1.len());
                expect_repaired(&format!("object {id:#x} slot word {word} bit {bit}"), k, t, &pristine);
                match word {
                    0..=13 => data += 1,
                    14..=22 => checks += 1,
                    _ => tail += 1,
                }
            }
        }
    }
    eprintln!("AUX OBJECT SLOT COVERAGE: {} headers, {data} data-word flips, {checks} check/parity-word flips, {tail} tail flips: all refused by a read, all repaired", ids.len());
    assert!(data > 0 && checks > 0 && tail > 0);
}

/// **A flipped ID word never returns another object:** the id of every header is flipped bit by bit; the read of the original id refuses, and no other id's header is read in its place.
#[test]
fn a_flipped_id_word_is_refused_never_answered_by_another_header() {
    let (k0, t, _) = world();
    let ids = k0.selfheal_obj_ids();
    drop(k0);
    for &id in ids.iter() {
        for bit in 0..64u32 {
            let (mut k, t2, _) = world();
            let before: Vec<_> = ids.iter().map(|i| k.selfheal_obj_view(*i)).collect();
            assert!(k.selfheal_inject_obj_slot(id, 0, bit));
            assert!(!k.selfheal_obj_reads(id), "id {id:#x} bit {bit}: the flipped id was read as a header");
            for (n, other) in ids.iter().enumerate() {
                if *other != id {
                    // the parent's CHILD LIST is a walk of the ring, which stops at the unreadable child: compare the header's own words (parent, first, frames, pad, mark, dead)
                    let own = |v: Option<(Option<u64>, usize, usize, usize, usize, Vec<u64>, bool)>| v.map(|v| (v.0, v.1, v.2, v.3, v.4, v.6));
                    assert_eq!(own(k.selfheal_obj_view(*other)), own(before[n].clone()), "id {id:#x} bit {bit}: another header changed");
                }
            }
            let _ = t2;
        }
    }
    let _ = t;
}

/// THE TABLE, scheduling contexts.
#[test]
fn every_flip_in_a_scheduling_context_is_caught_and_repaired() {
    let (k0, t, _) = world();
    let pristine = obs(&k0, t);
    let sid = k0.selfheal_sc_ids()[0];
    drop(k0);
    let (mut working, mut guard) = (0u64, 0u64);
    for word in 0..9usize {
        for bit in 0..64u32 {
            let (mut k, t, _) = world();
            if !k.selfheal_inject_sc_working(sid, word, bit) {
                continue;
            }
            assert!(k.selfheal_sc_view(sid).is_none(), "sc working word {word} bit {bit}: a read did not notice the flip");
            expect_repaired(&format!("sc working word {word} bit {bit}"), k, t, &pristine);
            working += 1;
        }
    }
    for (tg, bit) in guard_targets(32) {
        let (mut k, t, _) = world();
        assert!(k.selfheal_inject_sc_guard(sid, tg, bit));
        expect_repaired(&format!("sc guard {tg:?} bit {bit}"), k, t, &pristine);
        guard += 1;
    }
    assert_eq!(working, 9 * 64, "every flip of the nine words 0..8 is representable in the sealed block (word 7 too, which the old record could not hold); eight guarded fields: budget, period, (F10 consumed, word 2) the consumed count, (F10 per-core, word 3) the core, holder, (F10 MCS 2/n) owner, (F10 MCS 4/n) the bound notification (word 6) and (F10 MCS 3/n) the refill queue, word 8 of the hook: its first stored word");
    eprintln!("AUX SC COVERAGE: {working} working-copy and {guard} guarded-copy flips caught+repaired");
}

/// The child list of an untyped region is checked on READ: a flipped child id makes the region read as absent at once (it used to be seen only by the scrubber).
#[test]
fn a_flipped_child_list_is_seen_by_the_next_read_not_only_by_the_scrubber() {
    let (mut k, t, ut) = world();
    let pristine = obs(&k, t);
    let id = ut.object();
    assert!(k.selfheal_obj_reads(id));
    assert!(k.selfheal_inject_obj_working(id, 8, 6));
    assert!(!k.selfheal_obj_reads(id), "the region reads as absent: its child list disagrees with its content guard");
    assert!(k.selfheal_obj_read_faults() >= 1);
    heal_all(&mut k);
    assert_eq!(obs(&k, t), pristine);
}

/// CONTAIN an object header: two disagreeing faults in a frame's header. The capability for it is withdrawn, the siblings and the rest are untouched, the parent no longer names
/// it, the capability audit holds, and REVOKING THE REGION STILL FINISHES (a header that vanished must not make the revoke spin).
#[test]
fn an_unrepairable_object_header_is_condemned_and_the_region_can_still_be_revoked() {
    let (mut k, t, ut) = world();
    let frame = k.cs_lookup(t, in_d(1), 7).unwrap().unwrap().object;
    let others: Vec<_> = [0u64, 2, 3, 4, 5].iter().map(|i| k.cs_lookup(t, in_d(*i), 7).unwrap().map(|v| (v.kind, v.object))).collect();
    assert!(k.selfheal_inject_obj_guard(frame, Target::Word(4), 3));
    assert!(k.selfheal_inject_obj_guard(frame, Target::Word(5), 5));
    assert!(k.selfheal_inject_obj_working(frame, 6, 2)); // the working copy is ALSO wrong (a word the guard still verifies)
    heal_all(&mut k);
    assert!(!k.selfheal_obj_ids().contains(&frame), "the header was removed");
    assert!(k.cs_lookup(t, in_d(1), 7).unwrap().is_none(), "the capability for it was withdrawn");
    let after: Vec<_> = [0u64, 2, 3, 4, 5].iter().map(|i| k.cs_lookup(t, in_d(*i), 7).unwrap().map(|v| (v.kind, v.object))).collect();
    assert_eq!(after, others, "siblings untouched");
    assert!(k.selfheal_obj_view(ut.object()).is_some_and(|v| !v.5.contains(&frame)), "the parent no longer names it");
    k.cspace_invariants().unwrap();
    let (_, _, c) = k.selfheal_counters();
    assert!(c >= 1 && k.selfheal_obj_contained() >= 1);
    // the region can still be revoked, to the end
    let mut done = false;
    for _ in 0..200 {
        if let Ok(RevokeStep::Done { .. }) = k.revoke_untyped_step(&ut, 4) {
            done = true;
            break;
        }
    }
    assert!(done, "revoking the region never finished after a header was condemned");
    assert_eq!(k.untyped_free_frames(&ut), Some(31), "the whole region is free again, less the root's own header frame (ROOT-HEADER-SELF-1: 1 of 32)");
    k.untyped_invariants().unwrap();
    // acted on once
    let before = k.selfheal_counters();
    heal_all(&mut k);
    assert_eq!(k.selfheal_counters(), before);
    let _: Option<SysResult> = None;
}

/// An unrepairable scheduling context is removed and its task unbound; nothing else changes.
#[test]
fn an_unrepairable_scheduling_context_is_removed() {
    let (mut k, t, _) = world();
    let sid = k.selfheal_sc_ids()[0];
    assert!(k.selfheal_inject_sc_guard(sid, Target::Word(0), 3));
    assert!(k.selfheal_inject_sc_guard(sid, Target::Word(1), 5));
    assert!(k.selfheal_inject_sc_working(sid, 4, 2)); // the holder word: its guarded copies verify, so with two other guarded words bad this is two faults
    heal_all(&mut k);
    assert!(k.selfheal_sc_ids().is_empty());
    assert!(k.selfheal_obj_contained() >= 1);
    assert!(k.cs_lookup(t, in_d(0), 7).unwrap().is_some(), "the frames are untouched");
}

/// **A contained heap-created scheduling context gives its ALLOCATOR FRAME back** (F6/F7 gap 1): a context made before the seal owns one frame taken from the frame allocator; an
/// unrepairable one is removed by the scrubber and the frame returns to the allocator, so containment cannot leak frames.
/// Planted fault: the contained context's frame is not freed -> `frames_in_use` stays one above `before` and this goes RED.
#[test]
fn a_contained_heap_created_context_gives_its_allocator_frame_back() {
    let (mut k, _t, _) = world();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let before = k.frames_in_use();
    let ids_before = k.selfheal_sc_ids();
    let sc = k.create_sched_context(&auth, 2, 7).expect("a heap-created context");
    let sid = sc.object();
    assert_eq!(k.frames_in_use(), before + 1, "it took one allocator frame");
    assert!(!k.sched_context_in_charged_frame(sid));
    assert!(k.selfheal_inject_sc_guard(sid, Target::Word(0), 3));
    assert!(k.selfheal_inject_sc_guard(sid, Target::Word(1), 5));
    assert!(k.selfheal_inject_sc_working(sid, 4, 2));
    heal_all(&mut k);
    assert_eq!(k.selfheal_sc_ids(), ids_before, "only the unrepairable context went");
    assert_eq!(k.frames_in_use(), before, "and its allocator frame is back in the allocator");
}

/// The budgeted step spreads its budget over the tables and never exceeds it; every table is visited within a few calls even at budget 1.
#[test]
fn the_step_spreads_a_tiny_budget_over_every_table_and_never_exceeds_it() {
    let (mut k, _t, _) = world();
    for budget in [1usize, 2, 3, 5, 8, 13] {
        for _ in 0..30 {
            let jobs_before = k.selfheal_job_steps();
            let st = k.selfheal_step(budget);
            // SCRUB-BUDGET-1: a call's TOTAL work is table units plus job steps, and it never exceeds the budget
            let job = k.selfheal_job_steps() - jobs_before;
            assert!(st.checked + job <= budget as u64, "budget {budget}: a step checked {} units and took {job} job steps", st.checked);
        }
    }
    // a flip in the LAST table of each kind is found by budget-2 steps alone (budget 1 spends nothing on task rows)
    let (mut k, t, _) = world();
    let pristine = obs(&k, t);
    let sid = k.selfheal_sc_ids()[0];
    let o = *k.selfheal_born_objects().last().unwrap();
    assert!(k.selfheal_inject_sc_guard(sid, Target::Parity, 7));
    let first = k.selfheal_born_members(o)[0];
    assert!(k.selfheal_inject_born_cell(first, 0, 2));
    assert!(k.selfheal_inject_task_core(framed(&k, t), 16, 1));
    let mut fixed = 0;
    for _ in 0..3000 {
        fixed += k.selfheal_step(2).repaired; // budget 2: a task row takes `budget / 2` of the budget (selfheal_step, ruling 2026-11-10), so a budget of 1 scrubs no task row; the root binding is a task-core word now
        if fixed >= 3 {
            break;
        }
    }
    assert!(fixed >= 3, "budget-2 steps found only {fixed} of 3 flips");
    assert_eq!(obs(&k, t), pristine);
}

/// A queued destruction root is checked when it is POPPED, with no scrub in between: a repairable flip (any data word of its header slot, link word included) is repaired and the destruction is exactly an
/// undisturbed run; a root whose header cannot be trusted is dropped and counted (never obeyed). Plants: `plant_dq_cursor_unvalidated`, `plant_dq_link_unvalidated` and `plant_dq_unguarded` go RED.
#[test]
fn a_queued_root_is_checked_when_it_is_popped_not_only_by_the_scrubber() {
    let (mut base, _t, queued, _free) = cascade_world();
    let roots: Vec<u64> = (0..queued).filter_map(|at| base.selfheal_dq_root_at(at)).collect();
    assert!(!roots.is_empty());
    let want = finish(&mut base);
    for &id in roots.iter() {
        for word in 0..13usize {
            for bit in [0u32, 7, 20, 41, 62] {
                let (mut k, _t, _q, _f) = cascade_world();
                assert!(k.selfheal_inject_obj_slot(id, word, bit));
                assert_eq!(finish(&mut k), want, "root {id:#x} word {word} bit {bit}: the corrupt root was obeyed (or the repair was wrong)");
                assert_eq!(k.selfheal_pending_lost(), 0, "a repairable root is not lost");
            }
        }
    }
    // unrepairable at the head: dropped and counted
    let (mut k, _t, _queued, _f) = cascade_world();
    let head = k.selfheal_dq_root_at(0).expect("a queued root");
    assert!(k.selfheal_inject_obj_slot(head, 4, 2));
    assert!(k.selfheal_inject_obj_slot(head, 5, 4));
    let _ = finish(&mut k);
    assert_eq!(k.selfheal_pending_lost(), 1, "the head root could not be trusted and was dropped");
}
