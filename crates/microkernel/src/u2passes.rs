// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29-HEAL 2b-iii part B, U2: the retirement-path passes are counted, closure-free loops, and they do what the closure forms did.
//!
//! Planted faults (cargo features, never shipped), each RED in its own named test: `plant_run_queue_yield_drops_all`, `plant_share_keep_keeps_all`, `plant_smp_forget_noop`, `plant_retire_frame_one_frame`.
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; these tests are about the retirement passes, not admission
use crate::*;

/// The text of `fn <sig>` through its closing brace.
fn fn_body(source: &str, sig: &str) -> String {
    let start = source.find(sig).unwrap_or_else(|| panic!("{sig} exists"));
    let rest = &source[start..];
    let (mut depth, mut end, mut opened) = (0i32, rest.len(), false);
    for (i, c) in rest.char_indices() {
        match c {
            '{' => {
                depth += 1;
                opened = true;
            }
            '}' => {
                depth -= 1;
                if opened && depth == 0 {
                    end = i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    rest[..end].to_string()
}

/// A yield takes the FIRST occurrence of the caller to the back and nothing else moves; a retired task leaves every place it held; an id that is not queued changes nothing.
/// Planted fault `plant_run_queue_yield_drops_all`: the yield drops every occurrence -> RED.
#[test]
fn the_run_queue_pass_drops_the_first_or_every_occurrence_and_keeps_the_order() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u2.passes.k0001synt.microkernel.u2.passes.k0001");
    k.run_queue.clear();
    for x in [1u64, 2, 1, 3, 1] {
        k.run_queue.push_back(x);
    }
    assert!(k.run_queue_drop(1, true), "the first occurrence was dropped");
    assert_eq!(k.run_queue.iter().copied().collect::<Vec<_>>(), [2, 1, 3, 1], "only the FIRST occurrence left, the order of the rest kept");
    assert!(k.run_queue_drop(1, false));
    assert_eq!(k.run_queue.iter().copied().collect::<Vec<_>>(), [2, 3], "every occurrence left");
    assert!(!k.run_queue_drop(9, false), "an id that is not queued drops nothing");
    assert_eq!(k.run_queue.iter().copied().collect::<Vec<_>>(), [2, 3]);
}

/// **The pass never grows the queue** (the claim `wcet_collections.tsv` states for `Kernel::run_queue_drop`: it pushes back only an id it has just popped, so a push never grows the ring built at MAX_TASKS).
/// A drop that finds nothing leaves the length AND the capacity as they were; a drop that finds something shortens it; neither ever exceeds the starting length. A queue FULL at MAX_TASKS survives a drop unchanged.
/// Planted fault `plant_run_queue_drop_pushes_twice`: a kept id is pushed back twice -> RED.
#[test]
fn the_run_queue_pass_never_grows_the_queue() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u2.passes.k0004synt.microkernel.u2.passes.k0004");
    k.run_queue.clear();
    for x in 0..50u64 {
        k.run_queue.push_back(100 + x);
    }
    let (len0, cap0) = (k.run_queue.len(), k.run_queue.capacity());
    assert!(!k.run_queue_drop(7, false), "nothing named 7");
    assert_eq!((k.run_queue.len(), k.run_queue.capacity()), (len0, cap0), "a drop that finds nothing changes neither the length nor the capacity");
    assert!(!k.run_queue_drop(7, true));
    assert_eq!((k.run_queue.len(), k.run_queue.capacity()), (len0, cap0));
    assert!(k.run_queue_drop(120, true));
    assert_eq!(k.run_queue.len(), len0 - 1, "a drop that finds something shortens the queue by exactly one");
    assert_eq!(k.run_queue.capacity(), cap0, "the capacity did not move");
    // a queue full at MAX_TASKS survives a drop that finds nothing, unchanged and without growing
    k.run_queue.clear();
    for x in 0..MAX_TASKS as u64 {
        k.run_queue.push_back(1_000_000 + x);
    }
    let cap_full = k.run_queue.capacity();
    assert!(!k.run_queue_drop(7, false));
    assert_eq!(k.run_queue.len(), MAX_TASKS);
    assert_eq!(k.run_queue.capacity(), cap_full, "a full queue did not reallocate");
    assert_eq!(k.run_queue.front().copied(), Some(1_000_000), "and kept its order");
}

/// **A yield never grows the queue** (the claim `wcet_collections.tsv` states for `Kernel::dispatch_yield`): the caller is pushed back only when the drop took that very id out, so the length is unchanged
/// whether the caller was queued (it moves to the back, every other task keeping its place) or not (nothing happens), and the capacity never moves.
/// Planted fault `plant_yield_pushes_twice`: the caller is queued twice -> RED.
#[test]
fn a_yield_moves_the_caller_to_the_back_and_never_grows_the_queue() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u2.passes.k0005synt.microkernel.u2.passes.k0005");
    k.run_queue.clear();
    for x in [5u64, 6, 7] {
        k.run_queue.push_back(x);
    }
    let cap0 = k.run_queue.capacity();
    assert_eq!(k.dispatch_yield(6), SysResult::Ok(0));
    assert_eq!(k.run_queue.iter().copied().collect::<Vec<_>>(), [5, 7, 6], "the caller went to the back, the others kept their order");
    assert_eq!(k.dispatch_yield(99), SysResult::Ok(0));
    assert_eq!(k.run_queue.iter().copied().collect::<Vec<_>>(), [5, 7, 6], "a caller that is not queued changes nothing");
    assert_eq!(k.run_queue.capacity(), cap0, "the capacity did not move");
    k.run_queue.clear();
    for x in 0..MAX_TASKS as u64 {
        k.run_queue.push_back(1_000_000 + x);
    }
    let cap_full = k.run_queue.capacity();
    assert_eq!(k.dispatch_yield(1_000_000), SysResult::Ok(0));
    assert_eq!((k.run_queue.len(), k.run_queue.capacity()), (MAX_TASKS, cap_full), "a yield on a queue full at MAX_TASKS neither grows nor reallocates it");
    assert_eq!(k.run_queue.back().copied(), Some(1_000_000));
}

/// A retired task leaves the share table both ways it can be named: the offers naming it as their peer are pruned and the others stay in key order.
/// Planted fault `plant_share_keep_keeps_all`: the rule is never applied -> RED.
#[test]
fn the_share_prune_by_rule_keeps_exactly_what_the_rule_keeps_in_key_order() {
    use crate::bindings::Share;
    use crate::objmem::ObjRam;
    use crate::sharetab::{ShareKeep, ShareTab};
    use core::num::NonZeroU64;
    let sh = |n: u64| Share { owner_root: n % 3, owner_virt: 4096 * (n % 5), len: 4096, peer: NonZeroU64::new(1 + n % 4).expect("nonzero") };
    let mut ram = ObjRam::new();
    let mut t = ShareTab::new(0x1000_0000);
    for i in 0..20u64 {
        let _ = t.insert(&mut ram, 1 + i, sh(i));
    }
    // peer rule: drop the offers naming peer 2
    t.retain_by(&mut ram, &ShareKeep::Peer(NonZeroU64::new(2).expect("nonzero")));
    let kept: Vec<u64> = (0..t.len()).filter_map(|i| t.nth(&ram, i)).map(|(k, _)| k).collect();
    let model: Vec<u64> = (0..20u64).filter(|i| sh(*i).peer.get() != 2).map(|i| 1 + i).collect();
    assert_eq!(kept, model, "the peer rule keeps exactly the offers that do not name the peer, in key order");
    // mapping rule: drop the offers of one (root, virt)
    t.retain_by(&mut ram, &ShareKeep::Mapping { root: 1, virt: 4096 });
    let kept: Vec<u64> = (0..t.len()).filter_map(|i| t.nth(&ram, i)).map(|(k, _)| k).collect();
    let model: Vec<u64> = (0..20u64).filter(|i| sh(*i).peer.get() != 2 && !(sh(*i).owner_root == 1 && sh(*i).owner_virt == 4096)).map(|i| 1 + i).collect();
    assert_eq!(kept, model, "the mapping rule keeps exactly the offers of other mappings");
    assert!(t.nth(&ram, t.len()).is_none(), "nothing past the count");
}

/// A retired task stops being the current task of EVERY core that ran it, and no other core is touched.
/// Planted fault `plant_smp_forget_noop`: the core keeps its task -> RED.
#[test]
fn a_retired_task_is_no_core_s_current_task_any_more() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.u2.passes.k0002synt.microkernel.u2.passes.k0002");
    assert!(k.set_core_count(4));
    k.test_set_current(0, 7);
    k.test_set_current(1, 8);
    k.test_set_current(3, 7);
    k.smp_forget(7);
    assert_eq!((k.core_current(0), k.core_current(1), k.core_current(2), k.core_current(3)), (None, Some(8), None, None));
}

/// The frames a retired task gives back are ALL of them: a retire leaves no frame of its object behind (`retire_frame` frees every layout frame; the dense host block is released).
/// Planted faults `plant_retire_frame_one_frame` -> RED; `plant_taskframe_undercount` (the layout one short) -> the capacity pin below is RED.
#[test]
fn a_retired_task_gives_back_every_frame_of_its_object() {
    assert_eq!(crate::tasktable::RETIRE_FRAMES, crate::taskframe::task_frames(), "the capacity is the layout's frame count");
    assert_eq!(crate::tasktable::RETIRE_WORDS, crate::taskframe::task_frames() * crate::taskframe::FRAME_WORDS);
    let mut k = Kernel::with_secret(*b"synt.microkernel.u2.passes.k0003synt.microkernel.u2.passes.k0003");
    let id = k.spawn();
    assert!(k.spaces.obj_ram.has_dense(), "the host kernel keeps task objects in a dense block");
    let claimed_before = k.spaces.obj_ram.dense_claimed();
    k.retire_task(id);
    assert_eq!(claimed_before - k.spaces.obj_ram.dense_claimed(), crate::taskframe::task_frames(), "every frame of the task object was released from the dense block");
}

/// **The passes are counted and closure-free (pinned at the source).** None of the five functions uses `retain`, an iterator adaptor over the whole table, or a closure; each loops over a named capacity.
/// The checker is convicted on the old shape.
fn counted_and_closure_free(body: &str, cap: &str) -> bool {
    body.contains(cap) && !body.contains(".retain(") && !body.contains(".iter_mut()") && !body.contains("|_, s|") && !body.contains("|&x|")
}

#[test]
fn the_retirement_path_passes_are_counted_and_closure_free() {
    let st = fn_body(include_str!("sharetab.rs"), "pub(crate) fn retain_by(");
    let sf = fn_body(include_str!("smpcore.rs"), "pub(crate) fn smp_forget(");
    let rf = fn_body(include_str!("tasktable.rs"), "pub(crate) fn retire_frame(");
    let rq = fn_body(include_str!("lib.rs"), "pub(crate) fn run_queue_drop(");
    assert!(counted_and_closure_free(&st, "0..MAX_SHARES") && st.contains("w..MAX_SHARES"), "retain_by is two counted passes over MAX_SHARES");
    assert!(counted_and_closure_free(&sf, "0..MAX_CORES"), "smp_forget is a counted pass over MAX_CORES");
    assert!(counted_and_closure_free(&rf, "0..RETIRE_FRAMES") && rf.contains("0..RETIRE_WORDS"), "retire_frame loops over RETIRE_FRAMES and RETIRE_WORDS");
    assert!(counted_and_closure_free(&rq, "0..MAX_TASKS") && !rq.contains(".remove("), "run_queue_drop is a counted pass over MAX_TASKS, no remove");
    // the callers no longer hand the table a closure, and the yield/retire sites use the pass
    assert!(!include_str!("lib.rs").contains("self.shares.retain("), "no closure retain of the share table in lib.rs");
    assert!(!include_str!("space.rs").contains("self.shares.retain(") && !include_str!("taskstate.rs").contains("self.shares.retain("));
    assert!(!include_str!("ipcx.rs").contains("run_queue.retain("), "retire_task drops the run-queue entry through the pass");
    // the old shapes are convicted
    assert!(!counted_and_closure_free(&sf.replace("for i in 0..MAX_CORES", "for c in self.s.current.iter_mut()").replace("self.s.current.get_mut(i)", "Some(c).iter_mut()"), "0..MAX_CORES"));
    assert!(!counted_and_closure_free(&rq.replace("0..MAX_TASKS", "0..n").replace("pop_front()", "retain(|&x| x != id) /*"), "0..MAX_TASKS"));
}
