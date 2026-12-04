// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-EQUIV (owner rulings SEL4-SUPERSET-1/-2, SEL4-FEATURES-1 #4 and #7): fail-first tests for the features the equivalence table
//! (`docs/kernel/SYNTHYRION_SEL4_EQUIVALENCE_2026-10-19.md`) found missing: untyped memory and retype, the preemptible (budgeted) revoke, moving a
//! task between time partitions, and scheduling contexts. Each test names the planted fault that turns it RED
//! (`90_support/parity/sel4test/plants_equiv.py` runs every plant and restores the exact bytes, checked by SHA-512). The refinement of the
//! untyped tree against a model is `synthyrion_kmath::untyped` (run from `synthyrion_kmath`); the move-between-partitions sweep is below.
#![forbid(unsafe_code)]
//! (The binary literals below are grouped by FIELD (guard bits / index bits of a capability pointer), not in equal digit runs: the grouping is the meaning.)
#![allow(clippy::unusual_byte_groupings)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{window_at, CallResult, Dispatch, Kernel, ObjError, Received, RetypeKind, RevokeStep, Window, KERNEL_ASPACE_ROOT};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.sel4equiv.test1synt.microkernel.sel4equiv.test1")
}

// ── SUITE-SPEED-2: how the exhaustive sweeps below run ────────────────────────────────────────────────────────────────────────────────────────
// A sweep builds a fresh kernel for every sequence (up to 1,048,576 of them) and the default model arena (65,536 frames) allocates and fills about 5 MiB of
// per-frame columns on EVERY build; these worlds hold a few dozen frames. So the sweeps use `lean_kernel` (the smallest legal arena plus a stated margin: a
// configuration of the MODEL, as in b13_objects), and the sequence space is cut into disjoint contiguous shards, one per core, by `sharded`, which PROVES the
// union is the whole space (count and index sum). Each sweep is a function of (depth, threads, lean) returning its counters, so `the_sharded_lean_sweeps_equal_the_serial_default_arena_sweeps`
// can pin that one thread on the default arena and many threads on the lean one agree exactly. A failing sequence panics its shard with its own message.
const SWEEP_ARENA_FRAMES: usize = microkernel::MIN_MODEL_ARENA_FRAMES + 512;
/// BOOT-SCENARIO-NOSTD-1 (SUITE-SPEED review): the host runs the exhaustive sweeps on the LEAN arena (SUITE-SPEED-3); the bare-metal images (target_os = "none") run them on the default arena, exactly as before af19a633b.
const LEAN_SWEEPS: bool = cfg!(not(target_os = "none"));
/// RV64-SCEN95-LEAN-1: the slot-tree sweep (scenario 95) runs on the lean arena ON THE IMAGES TOO, because its 1,048,576 sequences each build a kernel and that dominated its TCG time; that is sound only
/// while `the_slot_tree_sweep_on_the_lean_arena_behaves_exactly_as_on_the_default_arena` (ignored by default, run by the nightly roll call) keeps the behaviour digests of the two arenas identical. Per sweep, not global:
/// the other five sweeps keep `LEAN_SWEEPS` (lean on the host, default on the images) until each has its own digest proof (LEAN-HOST-DIGEST-1).
const LEAN_SLOT_TREE: bool = true;

fn lean_kernel() -> Kernel {
    Kernel::with_secret_and_arena(*b"synt.microkernel.sel4equiv.test1synt.microkernel.sel4equiv.test1", lean_frames())
}

// LEAN-HOST-DIGEST-1: the behaviour digest of a sweep. Every sweep body calls `tr_begin()`, `tr(&value)` for each result / snapshot it observes and `tr_end(n)`; on the host, with a digest run switched on,
// that records Debug text per sequence for `the_five_host_sweeps_on_the_lean_arena_behave_exactly_as_on_the_default_arena` to hash. Off (every normal run) the hooks do nothing, and on a bare-metal image
// they are empty functions. `lean_frames` is the lean arena's size: SWEEP_ARENA_FRAMES, except in a digest run that plants a too-small arena.
#[cfg(not(target_os = "none"))]
mod lean_trace {
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::Mutex;
    pub static ON: AtomicBool = AtomicBool::new(false);
    pub static ARENA: AtomicUsize = AtomicUsize::new(0);
    pub static MUTATE: AtomicBool = AtomicBool::new(false);
    pub static LOG: Mutex<Vec<(usize, Vec<u8>)>> = Mutex::new(Vec::new());
    thread_local! {
        pub static BUF: RefCell<String> = const { RefCell::new(String::new()) };
    }
    pub fn on() -> bool {
        ON.load(Ordering::Relaxed)
    }
}

#[cfg(not(target_os = "none"))]
fn tr_begin() {
    if lean_trace::on() {
        lean_trace::BUF.with(|b| b.borrow_mut().clear());
    }
}

#[cfg(not(target_os = "none"))]
fn tr<T: core::fmt::Debug>(v: &T) {
    if lean_trace::on() {
        lean_trace::BUF.with(|b| {
            use core::fmt::Write;
            let _ = write!(b.borrow_mut(), "{v:?}|");
        });
    }
}

#[cfg(not(target_os = "none"))]
fn tr_end(n: usize) {
    if lean_trace::on() {
        let mut text = lean_trace::BUF.with(|b| std::mem::take(&mut *b.borrow_mut()));
        if n == 1 && lean_trace::MUTATE.load(std::sync::atomic::Ordering::Relaxed) {
            text.push('!'); // the plant of the digest comparison (a record altered), switched on only by the test that shows the comparison can fail
        }
        lean_trace::LOG.lock().expect("trace log").push((n, text.into_bytes()));
    }
}

#[cfg(not(target_os = "none"))]
fn lean_frames() -> usize {
    match lean_trace::ARENA.load(std::sync::atomic::Ordering::Relaxed) {
        0 => SWEEP_ARENA_FRAMES,
        planted => planted,
    }
}

#[cfg(target_os = "none")]
fn tr_begin() {}

#[cfg(target_os = "none")]
fn tr<T: core::fmt::Debug>(_v: &T) {}

#[cfg(target_os = "none")]
fn tr_end(_n: usize) {}

#[cfg(target_os = "none")]
fn lean_frames() -> usize {
    SWEEP_ARENA_FRAMES
}

/// ARM-SLOTTREE-SHARD-1: the first-operation digits of the slot-tree sweep this build runs: all of them on the host, the image's SYNTHYRION_SLOT_SHARD slice on a bare-metal image.
#[cfg(not(target_os = "none"))]
fn slot_slice(first_ops: usize) -> (usize, usize) {
    (0, first_ops)
}

#[cfg(target_os = "none")]
fn slot_slice(first_ops: usize) -> (usize, usize) {
    super::slot_slice(first_ops)
}

fn sweep_kernel(lean: bool) -> Kernel {
    if lean {
        lean_kernel()
    } else {
        kernel()
    }
}

// BOOT-SCENARIO-NOSTD-1: the bare-metal images (boot_aarch64, boot_riscv64) run this file's scenarios as no_std code (boot_aarch64/build.rs copies it, B17), and a bare-metal core has no `std::thread`:
// the sharding helpers below have a sequential variant for `target_os = "none"` (one shard, the same tally contract). SUITE-SPEED-3 added the threaded form inline and both images stopped building
// (E0433 `std`); the host build is unchanged.
#[cfg(target_os = "none")]
fn all_cores() -> usize {
    1
}

/// The bare-metal variant of [`sharded`]: one shard over the whole sequence space, in order, on the one core; a failing sequence panics as the threaded form's does.
#[cfg(target_os = "none")]
fn sharded<T: Default + Send>(total: usize, _threads: usize, body: impl Fn(usize, &mut T) + Sync) -> Vec<T> {
    // RV64-SCEN95-1: a long image sweep prints `<arch>-SCEN-PROGRESS <scenario> <states done> of <total>` every PROGRESS_EVERY states (and once at the end of a sweep longer than that), so a log
    // tells a slow sweep from a stuck one. COUNT-based: the line holds no time and no other value that varies from run to run, so the serial output stays deterministic. The image's
    // `scen::progress` prints it (each image names its own prefix).
    const PROGRESS_EVERY: u64 = 16_384;
    let mut tally = T::default();
    let (mut count, mut index_sum) = (0u64, 0u64);
    for n in 0..total {
        body(n, &mut tally);
        count += 1;
        index_sum += n as u64;
        if count % PROGRESS_EVERY == 0 {
            super::progress(count, total as u64);
        }
    }
    if total as u64 > PROGRESS_EVERY && count % PROGRESS_EVERY != 0 {
        super::progress(count, total as u64);
    }
    let total64 = total as u64;
    assert_eq!(count, total64, "the shard covers exactly the whole sequence space (count)");
    assert_eq!(index_sum, total64 * total64.saturating_sub(1) / 2, "the shard visits every sequence index exactly once (index sum)");
    alloc::vec![tally]
}

#[cfg(not(target_os = "none"))]
fn all_cores() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16)
}

/// Run `body(n, &mut tally)` for every sequence index `n` in `0..total`, cut into `threads` disjoint contiguous shards, and return the per-shard tallies. Asserts the shards
/// covered exactly `total` indices (count) and each exactly once (index sum).
#[cfg(not(target_os = "none"))]
fn sharded<T: Default + Send>(total: usize, threads: usize, body: impl Fn(usize, &mut T) + Sync) -> Vec<T> {
    let threads = threads.max(1);
    let shard = total.div_ceil(threads).max(1);
    let body = &body;
    // the first failing sequence stops every shard (a planted fault is convicted in seconds, not after the slowest shard finishes); its own panic message is the one re-raised
    let failed = std::sync::atomic::AtomicBool::new(false);
    let failed = &failed;
    let out: Vec<(T, u64, u64)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                sc.spawn(move || {
                    let mut tally = T::default();
                    let (mut count, mut index_sum) = (0u64, 0u64);
                    for n in (t * shard).min(total)..((t + 1) * shard).min(total) {
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| body(n, &mut tally)));
                        if let Err(payload) = ran {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            std::panic::resume_unwind(payload);
                        }
                        count += 1;
                        index_sum += n as u64;
                    }
                    (tally, count, index_sum)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
    });
    let total64 = total as u64;
    assert_eq!(out.iter().map(|o| o.1).sum::<u64>(), total64, "the shards cover exactly the whole sequence space (count)");
    assert_eq!(out.iter().map(|o| o.2).sum::<u64>(), total64 * total64.saturating_sub(1) / 2, "the shards visit every sequence index exactly once (index sum)");
    out.into_iter().map(|o| o.0).collect()
}

// ───────────────────────────────────────── untyped memory and retype (F6, F7) ─────────────────────────────────────────

/// **Retype charges the region and objects never overlap.** A root of 8 frames: three frames, then a 4-frame untyped split off, then a request
/// for 2 more frames is `Exhausted` (1 left) and changes nothing. Every frame has its own physical address, in order, inside the root.
/// Planted fault: `retype` leaves the watermark where it was -> the second object lands on the first's frame and this goes RED.
#[test]
fn retype_charges_the_region_and_two_live_objects_never_share_a_frame() {
    let mut k = kernel();
    // HEADER-PLACEMENT-1 (HEAP-C unit 4): a region carves its children's header frames out of its own frames, so a region that pins a frame count is created with `create_root_untyped_for`
    // (its frames plus `hdr_frames_for(children + 1)`), and the 4-frame child, which holds 4 frames of its own, is charged its own header frame too: `child_hdr`.
    let child_hdr = microkernel::hdr_frames_for(4 + 1);
    let root = k.create_root_untyped_for(8 + child_hdr, 4).expect("room for 8 frames");
    let base = k.untyped_phys(&root).expect("a live untyped has an address");
    assert_eq!(k.untyped_free_frames(&root), Some(8 + child_hdr));

    let frames = k.retype(&root, RetypeKind::Frame, 3).expect("3 of 8");
    assert_eq!(k.untyped_free_frames(&root), Some(5 + child_hdr), "three frames were charged to the region");
    let phys: Vec<u64> = frames.iter().map(|c| k.retyped_frame_phys(c).expect("live frame")).collect();
    assert_eq!(phys, vec![base, base + 4096, base + 8192], "frames are laid end to end from the region start, none shared");

    let child = k.retype(&root, RetypeKind::Untyped { frames: 4 + child_hdr }, 1).expect("4 of the 5 left").remove(0);
    assert_eq!(k.untyped_free_frames(&root), Some(1));
    assert_eq!(k.untyped_free_frames(&child), Some(4 + child_hdr), "the child is a region of its own (its header frame is carved when its first child is made)");
    assert_eq!(k.untyped_phys(&child), Some(base + 3 * 4096), "the split starts where the frames ended");
    let inner = k.retype(&child, RetypeKind::Frame, 4).expect("the child can retype its own frames");
    let inner_phys: Vec<u64> = inner.iter().map(|c| k.retyped_frame_phys(c).unwrap()).collect();
    assert_eq!(inner_phys, vec![base + 12288, base + 16384, base + 20480, base + 24576]);

    assert_eq!(k.retype(&root, RetypeKind::Frame, 2), Err(ObjError::Exhausted), "1 free, 2 wanted");
    assert_eq!(k.untyped_free_frames(&root), Some(1), "a refused retype changes nothing");
    assert_eq!(k.untyped_descendants(&root), Some(8), "3 frames + 1 child + the child's 4 frames");
    k.untyped_invariants().expect("the tree is well formed");
}

/// **Retype needs a genuine WRITE capability for a live untyped.** A READ-only copy, a capability from another kernel, a frame capability
/// presented as an untyped, and a zero or oversize count are all refused and change nothing.
/// Planted fault: the rights test is dropped -> the READ-only cap retypes and this goes RED.
#[test]
fn retype_is_refused_without_a_genuine_write_capability_for_an_untyped() {
    let mut k = kernel();
    let root = k.create_root_untyped_for(4, 1).unwrap();
    let ro = k.sealed_endpoint_cap(0, Rights::READ); // wrong kind AND rights: must not pass
    assert_eq!(k.retype(&ro, RetypeKind::Frame, 1), Err(ObjError::Denied));

    let mut other = Kernel::with_secret(*b"synt.microkernel.other.kernel.01synt.microkernel.other.kernel.01");
    let foreign = other.create_root_untyped(4).unwrap();
    assert_eq!(k.retype(&foreign, RetypeKind::Frame, 1), Err(ObjError::Denied), "another kernel's capability does not verify");

    // a READ-only copy of a real untyped: minted by this kernel, so it verifies, but it lacks WRITE.
    let weak: SealedCap = root.attenuate(Rights::READ);
    assert_eq!(k.retype(&weak, RetypeKind::Frame, 1), Err(ObjError::Denied), "READ alone cannot retype");

    let frame = k.retype(&root, RetypeKind::Frame, 1).unwrap().remove(0);
    assert_eq!(k.retype(&frame, RetypeKind::Frame, 1), Err(ObjError::Invalid), "a frame capability is not an untyped");
    assert_eq!(k.retype(&root, RetypeKind::Frame, 0), Err(ObjError::Invalid));
    assert_eq!(k.retype(&root, RetypeKind::Untyped { frames: 0 }, 1), Err(ObjError::Invalid));
    assert_eq!(k.untyped_free_frames(&root), Some(3), "only the one genuine retype was charged");
}

// ───────────────────────────────────────── preemptible revoke (F5, SEL4-FEATURES-1 #7) ─────────────────────────────────────────

/// **A revoke runs in budgeted steps.** A tree of 10 live objects below the root is revoked with a budget of 3: each call deletes at most 3 and
/// reports what is left (3, 3, 3, 1); between the calls retype is refused as `Revoking`, a deleted object's capability is refused, one not yet
/// reached still works, and the region is whole again after the last. The root capability stays valid throughout.
/// Planted fault: the step ignores its budget and deletes everything -> the first step reports 10 and this goes RED.
#[test]
fn a_revoke_deletes_at_most_its_budget_per_step_and_blocks_retype_until_it_is_done() {
    let mut k = kernel();
    // HEADER-PLACEMENT-1: 5 children in the root (4 frames and the 6-frame child); the child holds 5 frames of its own, so it is charged its own header frame (`ch`) and the root is enlarged by it
    let ch = microkernel::hdr_frames_for(5 + 1);
    let root = k.create_root_untyped_for(16 + ch, 5).unwrap();
    let frames = k.retype(&root, RetypeKind::Frame, 4).unwrap(); // 4 objects
    let child = k.retype(&root, RetypeKind::Untyped { frames: 6 + ch }, 1).unwrap().remove(0); // +1
    let inner = k.retype(&child, RetypeKind::Frame, 5).unwrap(); // +5
    assert_eq!(k.untyped_descendants(&root), Some(10));

    let mut steps = Vec::new();
    loop {
        match k.revoke_untyped_step(&root, 3).expect("the root capability stays valid") {
            RevokeStep::More { deleted, remaining, work } => {
                assert!(deleted <= 3, "a step deleted {deleted}, over its budget of 3");
                assert!(work <= 3, "a step charged {work} units, over its budget of 3 (descent steps are charged too)");
                steps.push((deleted, remaining));
                assert_eq!(k.retype(&root, RetypeKind::Frame, 1), Err(ObjError::Revoking), "no retype while a revoke is under way");
                assert_eq!(k.untyped_descendants(&root), Some(remaining));
                k.untyped_invariants().expect("the tree is well formed between steps");
            }
            RevokeStep::Done { deleted, work } => {
                assert!(deleted <= 3);
                assert!(work <= 3, "the last step charged {work} units, over its budget of 3");
                steps.push((deleted, 0));
                break;
            }
        }
    }
    // DESCENT-CHARGE-1 (d579bd123) + REVOKE-CURSOR-INTERLEAVE-1: every descent step is one unit of the budget and every deletion one unit; the descent starts from a cursor KEPT IN THE REGION'S HEADER (the node a cut-short
    // descent stopped at, or the parent of a leaf deleted as the budget ended). The seven calls, derived (R = the region, C = its youngest child holding i1..i5, f1..f4 = R's four older frames, budget 3):
    //   1: R->C (1), C->i5 (2), delete i5 (3); the budget ended after a deletion: cursor = C. 1 object, 9 left.
    //   2: resume at C: C->i4 (1), delete i4 (2); C->i3 (3) stops the descent: cursor = i3. 1 object, 8 left.
    //   3: resume at i3, a leaf and C's youngest: delete i3 (1); C->i2 (2), delete i2 (3); cursor = C. 2 objects, 6 left.
    //   4: resume at C: C->i1 (1), delete i1 (2); C is now a leaf and R's youngest: delete C (3); the parent is R itself, no cursor. 2 objects, 4 left.
    //   5: R->f4 (1), delete f4 (2); R->f3 (3) stops the descent: cursor = f3. 1 object, 3 left.
    //   6: resume at f3: delete f3 (1); R->f2 (2), delete f2 (3). 2 objects, 1 left.
    //   7: R->f1 (1), delete f1 (2); R has no child left: the region is empty, the tombstone tail is cleared: Done. 1 object.
    // (Without the kept cursor the descent restarted from R every call: [(1,9),(1,8),(1,7),(1,6),(1,5),(1,4),(2,2),(1,1),(1,0)], DESCENT-CHARGE-1's first count.) `deleted <= 3` and `work <= 3` hold at every call.
    assert_eq!(steps, vec![(1, 9), (1, 8), (2, 6), (2, 4), (1, 3), (2, 1), (1, 0)], "10 objects, budget 3");
    assert_eq!(steps.iter().map(|s| s.0).sum::<usize>(), 10, "every object was deleted exactly once");
    assert!(frames.iter().chain(inner.iter()).all(|c| k.retyped_frame_phys(c).is_none()), "every deleted object's capability is refused");
    assert_eq!(k.untyped_free_frames(&child), None, "the deleted child is gone");
    assert_eq!(k.untyped_free_frames(&root), Some(16 + ch), "the region is whole again");
    assert!(k.retype(&root, RetypeKind::Frame, 16 / 4).is_ok(), "and usable again");
}

/// A revoke with budget zero is refused, a deleted-then-presented capability is refused, and revoking a region with nothing in it is `Done(0)`.
/// Planted fault: budget 0 is accepted -> this goes RED.
#[test]
fn a_revoke_needs_a_positive_budget_and_a_live_capability() {
    let mut k = kernel();
    let root = k.create_root_untyped(4).unwrap();
    assert_eq!(k.revoke_untyped_step(&root, 0), Err(ObjError::Invalid));
    assert_eq!(k.revoke_untyped_step(&root, 1), Ok(RevokeStep::Done { deleted: 0, work: 0 }));
    let child = k.retype(&root, RetypeKind::Untyped { frames: 2 }, 1).unwrap().remove(0);
    assert_eq!(k.revoke_untyped_step(&root, 5), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.revoke_untyped_step(&child, 1), Err(ObjError::Denied), "a deleted untyped's capability is refused");
    let weak = root.attenuate(Rights::READ);
    assert_eq!(k.revoke_untyped_step(&weak, 1), Err(ObjError::Denied), "revoke needs WRITE");
}

/// **A deleted frame is scrubbed.** Data written through a frame capability does not survive the revoke: the frame handed out next at the same
/// address reads zero.
/// Planted fault: the revoke skips the scrub -> the reissued frame still holds the old word and this goes RED.
#[test]
fn a_revoked_frame_is_scrubbed_before_it_can_be_handed_out_again() {
    let mut k = kernel();
    let root = k.create_root_untyped(2).unwrap();
    let f = k.retype(&root, RetypeKind::Frame, 1).unwrap().remove(0);
    assert!(k.retyped_frame_write(&f, 0xDEAD_BEEF_CAFE));
    assert_eq!(k.retyped_frame_read(&f), Some(0xDEAD_BEEF_CAFE));
    let old_phys = k.retyped_frame_phys(&f).unwrap();

    assert_eq!(k.revoke_untyped_step(&root, 8), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert!(!k.retyped_frame_write(&f, 1), "the old capability is dead");
    let g = k.retype(&root, RetypeKind::Frame, 1).unwrap().remove(0);
    assert_eq!(k.retyped_frame_phys(&g), Some(old_phys), "the same frame is handed out again");
    assert_eq!(k.retyped_frame_read(&g), Some(0), "and it holds nothing of its previous owner");
}

/// **A root region goes back to the allocator.** Destroying a root frees its frames (the kernel's frame accounting returns to where it was); a
/// region with objects in it, or a split-off child, is refused.
/// Planted fault: the destroy forgets to free -> the accounting stays high and this goes RED.
#[test]
fn destroying_a_root_returns_its_frames_to_the_allocator_and_refuses_a_region_in_use() {
    let mut k = kernel();
    let before = k.frames_in_use();
    let root = k.create_root_untyped(5).unwrap();
    assert_eq!(k.frames_in_use(), before + 5, "the region is taken out of the allocator");
    let child = k.retype(&root, RetypeKind::Untyped { frames: 2 }, 1).unwrap().remove(0);
    assert_eq!(k.destroy_root_untyped(&child), Err(ObjError::Invalid), "a child is reclaimed by its parent's revoke, not destroyed");
    assert_eq!(k.destroy_root_untyped(&root), Err(ObjError::Invalid), "a region with objects in it is not destroyed");
    assert_eq!(k.revoke_untyped_step(&root, 4), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.destroy_root_untyped(&root), Ok(5));
    assert_eq!(k.frames_in_use(), before, "the frames are back");
    assert_eq!(k.untyped_free_frames(&root), None, "and the capability is dead");
}

// ───────────────────────────────────────── move a task between partitions (F12, SEL4-FEATURES-1 #4) ─────────────────────────────────────────

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

/// **DOMAINS0001/0003/0005 -- move a task to another time partition.** Tasks that are unconfined (home partition: the kernel's) are moved into
/// P1 and P2 by the schedule authority. A window then runs only the tasks moved into it, a window with nobody in it IDLES (it is never lent), and
/// moving a task again moves it out of its old window.
/// Planted fault: the dispatcher keeps using the home partition -> the moved task never runs in its window and this goes RED.
#[test]
fn domains0001_a_moved_task_runs_only_in_the_windows_of_its_new_partition() {
    let mut k = kernel();
    let (t1, t2) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    for _ in 0..4 {
        assert_eq!(k.schedule_partitioned(), Dispatch::Idle, "control: nobody lives in P1 or P2 yet");
    }

    assert_eq!(k.move_task_partition_sealed(&auth, t1, P1), SysResult::Ok(KERNEL_ASPACE_ROOT), "the answer is the previous scheduling partition");
    assert_eq!(k.sched_partition_of(t1), Some(P1));
    assert_eq!(k.partition_of(t1), Some(KERNEL_ASPACE_ROOT), "memory isolation does not move with the schedule");
    assert_eq!(k.move_task_partition_sealed(&auth, t2, P2), SysResult::Ok(KERNEL_ASPACE_ROOT));
    // ticks 4.. : windows alternate P1, P2, P1, P2 (the tick counter kept running while idle)
    let mut seen = Vec::new();
    for _ in 0..6 {
        seen.push(k.schedule_partitioned());
    }
    assert_eq!(seen, vec![Dispatch::BestEffort(t1), Dispatch::BestEffort(t2), Dispatch::BestEffort(t1), Dispatch::BestEffort(t2), Dispatch::BestEffort(t1), Dispatch::BestEffort(t2)]);

    assert_eq!(k.move_task_partition_sealed(&auth, t1, P2), SysResult::Ok(P1));
    let mut p1_windows = 0;
    for i in 0..8 {
        let d = k.schedule_partitioned();
        if i % 2 == 0 {
            p1_windows += 1;
            assert_eq!(d, Dispatch::Idle, "P1 has nobody left, and its window is not lent to P2's tasks");
        } else {
            assert!(matches!(d, Dispatch::BestEffort(_)));
        }
    }
    assert_eq!(p1_windows, 4);
    assert_eq!(k.ran(t1) + k.ran(t2), 6 + 4, "10 dispatches in all");
}

/// **The move is a privileged act and a refusal changes nothing.** No capability, a READ-only one, a forged one, an unknown task, a partition
/// that owns no window, and an unscheduled kernel are all refused.
/// Planted fault: the authority test is skipped -> an unauthorised move succeeds and this goes RED.
#[test]
fn domains0003_moving_a_task_needs_the_schedule_authority_and_a_real_window_to_move_into() {
    let mut k = kernel();
    let t = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.move_task_partition_sealed(&auth, t, P1), SysResult::Invalid, "no schedule installed: nothing to move into");
    assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: P1, ticks: 1 }]), SysResult::Ok(1));

    let weak = k.sealed_schedule_cap(Rights::READ);
    assert_eq!(k.move_task_partition_sealed(&weak, t, P1), SysResult::Denied, "READ alone cannot move a task");
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.02synt.microkernel.other.kernel.02");
    let forged = other.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.move_task_partition_sealed(&forged, t, P1), SysResult::Denied);
    assert_eq!(k.move_task_partition_sealed(&auth, 9999, P1), SysResult::Invalid, "no such task");
    assert_eq!(k.move_task_partition_sealed(&auth, t, P2), SysResult::Invalid, "P2 owns no window: the task could never run");
    assert_eq!(k.sched_partition_of(t), Some(KERNEL_ASPACE_ROOT), "every refusal left the task where it was");
}

/// **A move does not outlive its window.** A schedule that no longer names the task's partition (or a reset) returns the task to its home
/// partition, so it is never stranded where it can never run.
/// Planted fault: the pruning is skipped -> the task is stranded in P2 under the new schedule and this goes RED.
#[test]
fn a_move_is_forgotten_when_the_schedule_no_longer_has_the_partition() {
    let mut k = kernel();
    let t = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }]), SysResult::Ok(2));
    assert!(matches!(k.move_task_partition_sealed(&auth, t, P2), SysResult::Ok(_)));
    assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: P1, ticks: 1 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]), SysResult::Ok(2));
    assert_eq!(k.sched_partition_of(t), Some(KERNEL_ASPACE_ROOT), "P2 has no window any more: back home");
    assert!(matches!(k.move_task_partition_sealed(&auth, t, P1), SysResult::Ok(_)));
    assert_eq!(k.reset_partition_schedule_sealed(&auth), SysResult::Ok(2));
    assert_eq!(k.sched_partition_of(t), Some(KERNEL_ASPACE_ROOT), "a reset forgets every move");
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(t), "and the task runs under the 2-tier path again");
}

/// **BOUNDED-EXHAUSTIVE: a dispatch is always in the window owner's partition, whatever moves came before.** Three tasks, three partitions,
/// every sequence of five operations drawn from {move task i to partition p (9), one tick}: after each tick the dispatched task is scheduled in
/// the partition that owns the window, and an idle tick means nobody scheduled in that partition is runnable. 10^5 sequences (50,000 dispatches) on the REAL kernel.
/// Planted fault: the dispatcher uses the home partition -> the first sequence that moves a task then ticks goes RED.
#[test]
fn bounded_exhaustive_a_dispatch_is_always_in_the_window_owners_partition_whatever_was_moved() {
    const DEPTH: usize = 5;
    let (checked, ticks_seen) = sweep_windows(DEPTH, all_cores(), LEAN_SWEEPS);
    let total = 10usize.pow(DEPTH as u32);
    assert_eq!(checked, (total * DEPTH) as u64);
    assert_eq!(ticks_seen, 50_000, "every digit value is equally common, so one operation in ten is a tick");
}

/// The windows sweep to `depth` on `threads` shards: `(operations checked, ticks seen)`.
fn sweep_windows(depth: usize, threads: usize, lean: bool) -> (u64, u64) {
    const PARTS: [u64; 3] = [P1, P2, KERNEL_ASPACE_ROOT];
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 2 }, Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }];
    // op index 0..9 = move (task = i / 3, partition = i % 3); 9 = tick
    let total = 10usize.pow(depth as u32);
    let tallies = sharded::<(u64, u64)>(total, threads, |n, tally| {
        tr_begin();
        let mut k = sweep_kernel(lean);
        let tasks = [k.spawn(), k.spawn(), k.spawn()];
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        assert_eq!(k.set_partition_schedule_sealed(&auth, sched.clone()), SysResult::Ok(3));
        let mut tick = 0u64;
        let mut m = n;
        for _ in 0..depth {
            let op = m % 10;
            m /= 10;
            if op < 9 {
                let r = k.move_task_partition_sealed(&auth, tasks[op / 3], PARTS[op % 3]);
                tr(&r);
                assert!(matches!(r, SysResult::Ok(_)), "every partition owns a window: {r:?}");
            } else {
                let owner = window_at(&sched, tick).expect("a window");
                let dispatched = k.schedule_partitioned();
                tr(&dispatched);
                match dispatched {
                    Dispatch::BestEffort(id) | Dispatch::RealTime(id) => {
                        assert_eq!(k.sched_partition_of(id), Some(owner), "sequence {n}, tick {tick}: task {id} ran in another partition's window");
                    }
                    Dispatch::Idle => {
                        let someone = tasks.iter().any(|&t| k.sched_partition_of(t) == Some(owner));
                        assert!(!someone, "sequence {n}, tick {tick}: the window of {owner:#x} idled with a runnable task in it");
                    }
                }
                tick += 1;
                tally.1 += 1;
            }
            tally.0 += 1;
        }
        for t in tasks {
            tr(&k.sched_partition_of(t));
        }
        tr_end(n);
    });
    (tallies.iter().map(|t| t.0).sum(), tallies.iter().map(|t| t.1).sum())
}

// ───────────────────────────────────────── scheduling contexts (F10, MCS budget) ─────────────────────────────────────────

/// **A bound task runs at most its budget in each window.** Budget 2 per period 5; a budgeted task and a free task share the core. Over 50 ticks
/// (the clock advances one tick per dispatch) the budgeted task is dispatched at most twice in every aligned window of 5 ticks and at least
/// once (it is throttled, not starved), and the free task takes every other tick.
/// Planted fault: dispatch is never charged to the context -> the budgeted task takes half of every window and this goes RED.
#[test]
fn a_task_with_a_scheduling_context_is_dispatched_at_most_its_budget_in_each_window() {
    let mut k = kernel();
    let (limited, free) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sc = k.create_sched_context(&auth, 2, 5).expect("2 of every 5 ticks");
    let task_cap = k.sealed_task_cap(limited, Rights::WRITE);
    assert_eq!(k.bind_sched_context(&sc, &task_cap), Ok(()));
    assert_eq!(k.sched_context_remaining(limited), Some(2));
    assert_eq!(k.sched_context_remaining(free), None);

    let mut per_window = [0u32; 10];
    let mut free_runs = 0u32;
    for tick in 0..50u64 {
        match k.schedule_2tier() {
            Dispatch::BestEffort(id) if id == limited => per_window[(tick / 5) as usize] += 1,
            Dispatch::BestEffort(id) if id == free => free_runs += 1,
            other => panic!("tick {tick}: {other:?}"),
        }
        k.sched_context_advance(1);
    }
    for (w, n) in per_window.iter().enumerate() {
        assert!(*n <= 2, "window {w}: the budgeted task ran {n} times, over its budget of 2");
        assert!(*n >= 1, "window {w}: the budgeted task was starved");
    }
    assert_eq!(per_window.iter().sum::<u32>() + free_runs, 50, "every tick was used: the free task took the slack");
    assert!(free_runs >= 30, "the free task ran {free_runs} times");
}

/// **An exhausted budget idles a lone task until the window changes** (all four dispatch paths honour it), and an unbound task is untouched.
/// Planted fault: one dispatch path ignores the throttle -> that path keeps running the task and this goes RED.
#[test]
fn an_exhausted_scheduling_context_stops_dispatch_on_every_path_until_the_next_window() {
    for path in 0..4 {
        let mut k = kernel();
        let t = k.spawn();
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        let sc = k.create_sched_context(&auth, 1, 4).unwrap();
        k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::WRITE)).unwrap();
        if path == 3 {
            assert_eq!(k.set_partition_schedule_sealed(&auth, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }]), SysResult::Ok(1));
        }
        let dispatch = |k: &mut Kernel| -> bool {
            match path {
                0 => k.schedule().is_some(),
                1 => k.schedule_weighted().is_some(),
                2 => k.schedule_2tier() != Dispatch::Idle,
                _ => k.schedule_partitioned() != Dispatch::Idle,
            }
        };
        assert!(dispatch(&mut k), "path {path}: the first dispatch uses the budget");
        for _ in 0..3 {
            assert!(!dispatch(&mut k), "path {path}: the budget is spent, the lone task must not run");
        }
        k.sched_context_advance(4);
        assert!(dispatch(&mut k), "path {path}: a new window refills the budget");
        assert!(!dispatch(&mut k));
        // unbound: runs freely again
        k.unbind_sched_context(&sc).unwrap();
        assert!(dispatch(&mut k) && dispatch(&mut k), "path {path}: an unbound task is not throttled");
    }
}

/// **Creating and binding a context are privileged and checked.** No authority, a bad budget, a second bind, a bind to a task that does not
/// exist, and an unbind of an unbound context are all refused and change nothing.
/// Planted fault: the budget test is dropped -> a budget above the period is accepted and this goes RED.
#[test]
fn scheduling_contexts_need_authority_a_sane_budget_and_a_one_to_one_binding() {
    let mut k = kernel();
    let t = k.spawn();
    let u = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.create_sched_context(&k.sealed_schedule_cap(Rights::READ), 1, 2), Err(ObjError::Denied));
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.03synt.microkernel.other.kernel.03");
    assert_eq!(k.create_sched_context(&other.sealed_schedule_cap(Rights::WRITE), 1, 2), Err(ObjError::Denied));
    assert_eq!(k.create_sched_context(&auth, 0, 5), Err(ObjError::Invalid));
    assert_eq!(k.create_sched_context(&auth, 3, 0), Err(ObjError::Invalid));
    assert_eq!(k.create_sched_context(&auth, 6, 5), Err(ObjError::Invalid), "a budget above the period is more than the whole window");

    let sc = k.create_sched_context(&auth, 5, 5).unwrap();
    let sc2 = k.create_sched_context(&auth, 1, 5).unwrap();
    let tcap = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(t, Rights::READ)), Err(ObjError::Denied), "binding needs WRITE on the task");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(9999, Rights::WRITE)), Err(ObjError::Invalid), "no such task");
    assert_eq!(k.bind_sched_context(&sc, &tcap), Ok(()));
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(u, Rights::WRITE)), Err(ObjError::Invalid), "a context serves one task");
    assert_eq!(k.bind_sched_context(&sc2, &tcap), Err(ObjError::Invalid), "a task has one context");
    assert_eq!(k.unbind_sched_context(&sc2), Err(ObjError::Invalid), "sc2 is not bound");
    assert_eq!(k.unbind_sched_context(&sc), Ok(()));
    assert_eq!(k.sched_context_remaining(t), None);
}

// ───────────────────────────────────────── badged endpoint capabilities (F15, B10) ─────────────────────────────────────────

fn own_ep(k: &Kernel, who: u64) -> SealedCap {
    k.sealed_endpoint_cap(who, Rights::READ)
}

/// **A badge identifies which capability a message came through.** Two clients hold badged capabilities (badges 7 and 9) for the same server.
/// The server's `receive` returns each message with the badge of the capability used, in order; a message over the plain capability arrives
/// unbadged. The sender has no way to pass a badge: it is whatever the minter fixed.
/// Planted fault: the badge is delivered as 0 -> the badged message comes out as a plain `Msg` and this goes RED.
#[test]
fn a_badge_fixed_at_mint_time_reaches_the_receiver_with_the_message() {
    let mut k = kernel();
    let (srv, c1, c2) = (k.spawn(), k.spawn(), k.spawn());
    let b7 = k.mint_badged_endpoint(srv, 7, Rights::WRITE).expect("a badged endpoint");
    let b9 = k.mint_badged_endpoint(srv, 9, Rights::WRITE).expect("a second badge");
    assert_eq!(k.send_caps(c1, &b7, 100, &[]), SysResult::Ok(0));
    assert_eq!(k.send_caps(c2, &b9, 200, &[]), SysResult::Ok(0));
    assert_eq!(k.send_caps(c1, &k.sealed_endpoint_cap(srv, Rights::WRITE), 300, &[]), SysResult::Ok(0));
    let ep = own_ep(&k, srv);
    assert_eq!(k.receive(srv, &ep), Ok(Received::BadgedMsg { badge: 7, from: c1, msg: 100, caps: [].into() }));
    assert_eq!(k.receive(srv, &ep), Ok(Received::BadgedMsg { badge: 9, from: c2, msg: 200, caps: [].into() }));
    assert_eq!(k.receive(srv, &ep), Ok(Received::Msg { from: c1, msg: 300, caps: [].into() }), "the plain capability carries no badge");
    assert_eq!(k.receive(srv, &ep), Ok(Received::Empty));
    assert_eq!(k.mint_badged_endpoint(srv, 7, Rights::WRITE).map(|c| c.object()), Some(b7.object()), "one (task, badge) pair is one object");
}

/// **A call over a badged capability delivers the badge with the call, and the reply goes back as for any call.**
/// Planted fault: the call forgets the badge -> the server sees a plain `Call` and this goes RED.
#[test]
fn a_call_over_a_badged_capability_carries_the_badge_and_is_answered_normally() {
    let mut k = kernel();
    let (srv, cl) = (k.spawn(), k.spawn());
    let b = k.mint_badged_endpoint(srv, 42, Rights::WRITE).unwrap();
    assert_eq!(k.call(cl, &b, 5, &[]), SysResult::Ok(0));
    assert!(k.is_waiting_reply(cl));
    let (badge, reply) = match k.receive(srv, &own_ep(&k, srv)) {
        Ok(Received::BadgedCall { badge, from, msg, reply, .. }) => {
            assert_eq!((from, msg), (cl, 5));
            (badge, reply)
        }
        other => panic!("expected a badged call, got {other:?}"),
    };
    assert_eq!(badge, 42);
    assert_eq!(k.reply(srv, &reply, 6, &[]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(cl), Some(CallResult::Replied { msg: 6, caps: [].into() }));
}

/// **Refusals change nothing.** Badge 0 is not a badge; an unknown target has none; a badged capability cannot receive (it does not name the
/// receiver's own endpoint), cannot send without WRITE, and a capability from another kernel does not verify.
/// Planted fault: badge 0 is accepted -> this goes RED.
#[test]
fn badged_endpoint_refusals_change_nothing() {
    let mut k = kernel();
    let (srv, c) = (k.spawn(), k.spawn());
    assert!(k.mint_badged_endpoint(srv, 0, Rights::WRITE).is_none(), "badge 0 is the unbadged capability");
    assert!(k.mint_badged_endpoint(9999, 1, Rights::WRITE).is_none(), "no such task");
    let ro = k.mint_badged_endpoint(srv, 3, Rights::READ).unwrap();
    assert_eq!(k.send_caps(c, &ro, 1, &[]), SysResult::Denied, "a READ-only badged capability cannot send");
    assert_eq!(k.receive(srv, &ro), Err(SysResult::Denied), "a badged capability does not name the receiver's own endpoint");
    let mut other = Kernel::with_secret(*b"synt.microkernel.other.kernel.04synt.microkernel.other.kernel.04");
    let osrv = other.spawn();
    let foreign = other.mint_badged_endpoint(osrv, 3, Rights::WRITE).unwrap();
    assert_eq!(k.send_caps(c, &foreign, 1, &[]), SysResult::Denied);
    assert_eq!(k.receive(srv, &own_ep(&k, srv)), Ok(Received::Empty), "nothing was queued by any refusal");
}

/// **Revocation reaches badged capabilities.** Revoking one badge withdraws that badge only; revoking the target task withdraws them all.
/// Planted fault: `revoke_object_caps` leaves badged capabilities alone -> the send after the target's revoke still works and this goes RED.
#[test]
fn revoking_the_target_withdraws_every_badged_capability_and_revoking_one_badge_only_that_one() {
    let mut k = kernel();
    let (srv, c) = (k.spawn(), k.spawn());
    let b1 = k.mint_badged_endpoint(srv, 1, Rights::WRITE).unwrap();
    let b2 = k.mint_badged_endpoint(srv, 2, Rights::WRITE).unwrap();
    k.revoke_object_caps(b1.object());
    assert_eq!(k.send_caps(c, &b1, 1, &[]), SysResult::Denied, "badge 1 withdrawn");
    assert_eq!(k.send_caps(c, &b2, 2, &[]), SysResult::Ok(0), "badge 2 untouched");
    k.revoke_object_caps(srv);
    assert_eq!(k.send_caps(c, &b2, 3, &[]), SysResult::Denied, "revoking the target withdraws its badged capabilities");
}

/// **BOUNDED-EXHAUSTIVE: what the receiver sees is exactly what a FIFO-with-badges model says.** Three clients hold badged capabilities
/// (badges 11, 22, 33) for one server. Every sequence of six operations from {client i sends tag, server receives, badge i is revoked}
/// (3 + 1 + 3 = 7 operations, 117,649 sequences) on the REAL kernel: a send over a live badge is queued with that badge and sender, over a
/// revoked one it is Denied and nothing is queued, a receive returns the queue front exactly (revocation does not unqueue what was
/// already sent) or Empty.
/// Planted fault: the badge is delivered as 0 -> the first receive after a send goes RED.
#[test]
fn bounded_exhaustive_the_receiver_sees_the_badge_of_the_capability_each_message_used() {
    const DEPTH: usize = 6;
    let receives = sweep_badges(DEPTH, all_cores(), LEAN_SWEEPS);
    assert_eq!(receives, (DEPTH * 7usize.pow(DEPTH as u32 - 1)) as u64, "every digit value is equally common, so one operation in seven is a receive");
    assert!(receives > 50_000, "{receives} receives were checked");
}

/// The badge sweep to `depth` on `threads` shards: the number of receives checked.
fn sweep_badges(depth: usize, threads: usize, lean: bool) -> u64 {
    const BADGES: [u64; 3] = [11, 22, 33];
    let total = 7usize.pow(depth as u32);
    let tallies = sharded::<u64>(total, threads, |n, receives| {
        tr_begin();
        let mut k = sweep_kernel(lean);
        let srv = k.spawn();
        let cl = [k.spawn(), k.spawn(), k.spawn()];
        let caps: Vec<SealedCap> = BADGES.iter().map(|&b| k.mint_badged_endpoint(srv, b, Rights::WRITE).unwrap()).collect();
        let ep = own_ep(&k, srv);
        let mut live = [true; 3];
        let mut queue: std::collections::VecDeque<(u64, u64, u64)> = Default::default(); // (badge, from, tag)
        let mut tag = 0u64;
        let mut m = n;
        for step in 0..depth {
            let op = m % 7;
            m /= 7;
            match op {
                0..=2 => {
                    tag += 1;
                    let r = k.send_caps(cl[op], &caps[op], tag, &[]);
                    tr(&r);
                    if live[op] {
                        assert_eq!(r, SysResult::Ok(0), "sequence {n} step {step}");
                        queue.push_back((BADGES[op], cl[op], tag));
                    } else {
                        assert_eq!(r, SysResult::Denied, "sequence {n} step {step}: a revoked badge must not send");
                    }
                }
                3 => {
                    *receives += 1;
                    let got = k.receive(srv, &ep);
                    tr(&got);
                    match queue.pop_front() {
                        Some((badge, from, msg)) => {
                            assert_eq!(got, Ok(Received::BadgedMsg { badge, from, msg, caps: [].into() }), "sequence {n} step {step}")
                        }
                        None => assert_eq!(got, Ok(Received::Empty), "sequence {n} step {step}"),
                    }
                }
                _ => {
                    let i = op - 4;
                    k.revoke_object_caps(caps[i].object());
                    live[i] = false;
                }
            }
            tr(&k.inbox_snapshot(srv));
        }
        tr_end(n);
    });
    tallies.iter().sum()
}

// ───────────────────────────────────────── reply-and-receive (F14, B9) ─────────────────────────────────────────

/// Take a call from `cl` to `srv` through to the point where the server holds its reply capability.
fn serve_call(k: &mut Kernel, srv: u64, cl: u64, tag: u64) -> SealedCap {
    assert_eq!(k.call(cl, &k.sealed_endpoint_cap(srv, Rights::WRITE), tag, &[]), SysResult::Ok(0));
    match k.receive(srv, &own_ep(k, srv)) {
        Ok(Received::Call { reply, .. }) => reply,
        other => panic!("expected a call, got {other:?}"),
    }
}

/// **A server answers one client and takes the next request in one call.** Two clients call; the server receives the first, then
/// `reply_recv`s: the first client is woken with the answer AND the second client's call comes back from the same step.
/// Planted fault: `reply_recv` skips the reply -> the first client stays blocked and this goes RED.
#[test]
fn replyrecv_answers_the_caller_and_returns_the_next_request_in_one_step() {
    let mut k = kernel();
    let (srv, a, b) = (k.spawn(), k.spawn(), k.spawn());
    let ep = own_ep(&k, srv);
    assert_eq!(k.call(a, &k.sealed_endpoint_cap(srv, Rights::WRITE), 1, &[]), SysResult::Ok(0));
    assert_eq!(k.call(b, &k.sealed_endpoint_cap(srv, Rights::WRITE), 2, &[]), SysResult::Ok(0));
    let r1 = match k.receive(srv, &ep) {
        Ok(Received::Call { from, msg, reply, .. }) => {
            assert_eq!((from, msg), (a, 1));
            reply
        }
        other => panic!("{other:?}"),
    };
    match k.reply_recv(srv, &r1, 100, &[], &ep) {
        Ok(Received::Call { from, msg, .. }) => assert_eq!((from, msg), (b, 2), "the next request comes back from the same call"),
        other => panic!("expected the second call, got {other:?}"),
    }
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 100, caps: [].into() }), "the first client was answered");
    assert!(k.is_waiting_reply(b), "the second client still waits for its answer");
}

/// **ReplyRecv is all or nothing.** A forged or already-used reply capability is refused AND the queued request stays queued; a receive
/// capability that is not the server's own is refused AND the reply is NOT made (the caller stays blocked, the reply capability stays good).
/// Planted fault: the receive capability is checked after the reply -> the caller is answered although the call is refused and this goes RED.
#[test]
fn replyrecv_is_refused_as_a_whole_and_a_refusal_consumes_nothing() {
    let mut k = kernel();
    let (srv, a, b) = (k.spawn(), k.spawn(), k.spawn());
    let ep = own_ep(&k, srv);
    let r = serve_call(&mut k, srv, a, 1);
    assert_eq!(k.call(b, &k.sealed_endpoint_cap(srv, Rights::WRITE), 2, &[]), SysResult::Ok(0));

    let mut other = Kernel::with_secret(*b"synt.microkernel.other.kernel.05synt.microkernel.other.kernel.05");
    let (osrv, oa) = (other.spawn(), other.spawn());
    let forged = serve_call(&mut other, osrv, oa, 1);
    assert_eq!(k.reply_recv(srv, &forged, 9, &[], &ep), Err(SysResult::Denied));
    assert_eq!(k.inbox_snapshot(srv), Some(vec![2]), "the queued request was not taken by the refused call");

    let not_mine = own_ep(&k, a);
    assert_eq!(k.reply_recv(srv, &r, 9, &[], &not_mine), Err(SysResult::Denied), "a receive capability for someone else's endpoint");
    assert!(k.is_waiting_reply(a), "the reply was not made");
    assert_eq!(k.inbox_snapshot(srv), Some(vec![2]));

    assert!(matches!(k.reply_recv(srv, &r, 9, &[], &ep), Ok(Received::Call { .. })), "the reply capability was still good");
    assert_eq!(k.reply_recv(srv, &r, 9, &[], &ep), Err(SysResult::Invalid), "a used reply capability is dead");
}

/// **DIFFERENTIAL, BOUNDED-EXHAUSTIVE: `reply_recv` equals reply-then-receive.** Two identical kernels run the same operation sequence; one
/// uses `reply_recv`, the other the pair `reply` then (only if the reply was made) `receive`. After every step the results, the server's
/// queue, and both clients' blocked state and call results must be equal. Operations: client A calls, client B calls, the server receives,
/// the server reply_recvs on its oldest held reply capability, the server reply_recvs on one already used (a refusal). 5 operations,
/// depth 7: 78,125 sequences, two kernels each. This is the property a hand-optimised fastpath must keep.
/// Planted fault: `reply_recv` returns Empty instead of the next message -> the first sequence that has one queued goes RED.
#[test]
fn differential_replyrecv_equals_reply_then_receive_over_every_sequence() {
    const DEPTH: usize = 7;
    let compared = sweep_replyrecv(DEPTH, all_cores(), LEAN_SWEEPS);
    assert!(compared > 300_000, "{compared} steps were compared (a reply_recv with no reply capability to use is skipped)");
}

/// The reply-and-receive sweep to `depth` on `threads` shards: the number of steps compared.
fn sweep_replyrecv(depth: usize, threads: usize, lean: bool) -> u64 {
    let total = 5usize.pow(depth as u32);
    let tallies = sharded::<u64>(total, threads, |n, compared| {
        tr_begin();
        let (mut k1, mut k2) = (sweep_kernel(lean), sweep_kernel(lean));
        let ids: Vec<[u64; 3]> = [&mut k1, &mut k2].into_iter().map(|k| [k.spawn(), k.spawn(), k.spawn()]).collect();
        assert_eq!(ids[0], ids[1]);
        let [srv, a, b] = ids[0];
        let ep = own_ep(&k1, srv);
        let (mut held1, mut held2): (Vec<SealedCap>, Vec<SealedCap>) = (vec![], vec![]);
        let mut used: Option<(SealedCap, SealedCap)> = None;
        let mut m = n;
        for step in 0..depth {
            let op = m % 5;
            m /= 5;
            match op {
                0 | 1 => {
                    let who = if op == 0 { a } else { b };
                    let r1 = k1.call(who, &k1.sealed_endpoint_cap(srv, Rights::WRITE), step as u64, &[]);
                    let r2 = k2.call(who, &k2.sealed_endpoint_cap(srv, Rights::WRITE), step as u64, &[]);
                    tr(&(&r1, &r2));
                    assert_eq!(r1, r2, "sequence {n} step {step}");
                }
                2 => {
                    let (r1, r2) = (k1.receive(srv, &ep), k2.receive(srv, &ep));
                    tr(&(&r1, &r2));
                    assert_eq!(r1, r2, "sequence {n} step {step}");
                    if let Ok(Received::Call { reply, .. }) = r1 {
                        held1.push(reply);
                    }
                    if let Ok(Received::Call { reply, .. }) = r2 {
                        held2.push(reply);
                    }
                }
                3 | 4 => {
                    let pick = if op == 3 && !held1.is_empty() {
                        let (c1, c2) = (held1.remove(0), held2.remove(0));
                        used = Some((c1, c2));
                        Some((c1, c2))
                    } else {
                        used
                    };
                    let Some((c1, c2)) = pick else { continue };
                    let r1 = k1.reply_recv(srv, &c1, 1000 + step as u64, &[], &ep);
                    // the twin: the pair, the reply half first, the receive only if the reply was made
                    let r2 = match k2.reply(srv, &c2, 1000 + step as u64, &[]) {
                        SysResult::Ok(_) => k2.receive(srv, &ep),
                        refused => Err(refused),
                    };
                    tr(&(&r1, &r2));
                    assert_eq!(r1, r2, "sequence {n} step {step}");
                }
                _ => unreachable!(),
            }
            tr(&(k1.inbox_snapshot(srv), k2.inbox_snapshot(srv)));
            assert_eq!(k1.inbox_snapshot(srv), k2.inbox_snapshot(srv), "sequence {n} step {step}: server queue");
            for who in [a, b] {
                tr(&(k1.is_waiting_reply(who), k2.is_waiting_reply(who), k1.call_result(who), k2.call_result(who)));
                assert_eq!(k1.is_waiting_reply(who), k2.is_waiting_reply(who), "sequence {n} step {step}: client {who} blocked");
                assert_eq!(k1.call_result(who), k2.call_result(who), "sequence {n} step {step}: client {who} result");
            }
            *compared += 1;
        }
        tr_end(n);
    });
    tallies.iter().sum()
}

// ───────────────────────────────────────── strict priorities and the maximum controlled priority (F9, B6, SCHED-PRIO-1) ─────────────────────────────────────────

/// A kernel with a root task (blocked forever, MCP 255) that stands for the boot-time authority, and `n` workers.
fn prio_world(n: usize) -> (Kernel, u64, Vec<u64>) {
    prio_world_in(kernel(), n)
}

fn prio_world_in(mut k: Kernel, n: usize) -> (Kernel, u64, Vec<u64>) {
    let root = k.spawn();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&sched, root, 255), SysResult::Ok(0));
    k.set_blocked(root);
    let ws = (0..n).map(|_| k.spawn()).collect();
    (k, root, ws)
}

fn set_prio(k: &mut Kernel, auth: u64, target: u64, p: u8) -> SysResult {
    let a = k.sealed_task_cap(auth, Rights::WRITE);
    let t = k.sealed_task_cap(target, Rights::WRITE);
    k.set_task_priority(auth, &a, &t, p)
}

fn id_of(d: Dispatch) -> Option<u64> {
    match d {
        Dispatch::BestEffort(i) | Dispatch::RealTime(i) => Some(i),
        Dispatch::Idle => None,
    }
}

/// **Strict priority.** Workers a, b at priority 5, c at 3, d with none. While a or b can run, only they run, taking turns; with both blocked
/// c runs every time; with c blocked too the unprioritised d gets the stride tier; the moment a wakes it runs again, ahead of everything.
/// Planted fault: the tier picks the LOWEST priority -> c runs while a and b are runnable and this goes RED.
#[test]
fn a_higher_priority_task_always_runs_before_a_lower_one_and_equals_take_turns() {
    let (mut k, root, w) = prio_world(4);
    let (a, b, c, d) = (w[0], w[1], w[2], w[3]);
    assert_eq!(set_prio(&mut k, root, a, 5), SysResult::Ok(5));
    assert_eq!(set_prio(&mut k, root, b, 5), SysResult::Ok(5));
    assert_eq!(set_prio(&mut k, root, c, 3), SysResult::Ok(3));
    let seq: Vec<Option<u64>> = (0..6).map(|_| id_of(k.schedule_2tier())).collect();
    assert_eq!(seq, vec![Some(a), Some(b), Some(a), Some(b), Some(a), Some(b)], "equal priorities take turns, nothing lower runs");
    k.set_blocked(a);
    k.set_blocked(b);
    assert!((0..4).all(|_| id_of(k.schedule_2tier()) == Some(c)), "with both blocked the next priority runs");
    k.set_blocked(c);
    assert_eq!(id_of(k.schedule_2tier()), Some(d), "no priority task is runnable: the stride tier runs the unprioritised one");
    k.set_runnable(a);
    assert_eq!(id_of(k.schedule_2tier()), Some(a), "a woken high-priority task runs at once");
    assert_eq!(k.ran(c), 4);
}

/// **The maximum controlled priority bounds what a task can confer.** A task with MCP 100 may give priority up to 100 and MCP up to 100, no
/// more; a task that was given MCP 50 cannot then pass on 51; a new task's MCP is 0; a capability for another task, a READ-only one, a forged
/// one, and an unknown target are refused. Every refusal changes nothing.
/// Planted fault: the MCP bound is not checked -> priority 101 is conferred and this goes RED.
#[test]
fn the_maximum_controlled_priority_bounds_what_a_task_may_confer() {
    let (mut k, root, w) = prio_world(3);
    let (boss, mid, low) = (w[0], w[1], w[2]);
    assert_eq!(k.task_mcp(boss), Some(0), "a new task controls nothing");
    assert_eq!(set_prio(&mut k, boss, low, 1), SysResult::Denied, "MCP 0 cannot confer priority 1");
    assert_eq!(set_prio(&mut k, boss, low, 0), SysResult::Ok(0), "priority 0 is within MCP 0");
    assert_eq!(k.task_priority(low), Some(0));

    let at = k.sealed_task_cap(root, Rights::WRITE);
    let bt = k.sealed_task_cap(boss, Rights::WRITE);
    assert_eq!(k.set_task_mcp(root, &at, &bt, 100), SysResult::Ok(100), "the root (MCP 255) delegates 100");
    assert_eq!(set_prio(&mut k, boss, mid, 100), SysResult::Ok(100));
    assert_eq!(set_prio(&mut k, boss, mid, 101), SysResult::Denied, "101 is above the boss's MCP");
    assert_eq!(k.task_priority(mid), Some(100), "a refusal changed nothing");
    let (bossc, midc) = (k.sealed_task_cap(boss, Rights::WRITE), k.sealed_task_cap(mid, Rights::WRITE));
    assert_eq!(k.set_task_mcp(boss, &bossc, &midc, 50), SysResult::Ok(50));
    assert_eq!(k.set_task_mcp(boss, &bossc, &midc, 101), SysResult::Denied, "an MCP above one's own cannot be delegated");
    assert_eq!(set_prio(&mut k, mid, low, 51), SysResult::Denied, "mid was given 50 and cannot pass on 51");
    assert_eq!(set_prio(&mut k, mid, low, 50), SysResult::Ok(50));

    // the capabilities themselves
    let t = k.sealed_task_cap(low, Rights::WRITE);
    let mids_cap_used_by_boss = k.sealed_task_cap(mid, Rights::WRITE);
    assert_eq!(k.set_task_priority(boss, &mids_cap_used_by_boss, &t, 1), SysResult::Denied, "a task cannot borrow another task's MCP");
    assert_eq!(k.set_task_priority(boss, &k.sealed_task_cap(boss, Rights::READ), &t, 1), SysResult::Denied, "READ is not authority");
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.06synt.microkernel.other.kernel.06");
    assert_eq!(k.set_task_priority(boss, &other.sealed_task_cap(boss, Rights::WRITE), &t, 1), SysResult::Denied, "a forged capability");
    assert_eq!(set_prio(&mut k, boss, 9999, 1), SysResult::Invalid, "no such target");
    let sched = k.sealed_schedule_cap(Rights::READ);
    assert_eq!(k.set_task_mcp_sealed(&sched, boss, 1), SysResult::Denied, "the root MCP act needs the schedule authority with WRITE");
}

/// **The real-time tier stays above the priority tier, and the tier works inside a time partition.** An admitted real-time task runs before a
/// priority-255 task. Under a partition schedule the highest priority of the WINDOW'S partition runs, a higher priority in another partition
/// never borrows the window, and a real-time task of the partition still comes first.
/// Planted fault: the priority tier runs even when a real-time task is runnable in the window -> the RT assertion goes RED.
#[test]
fn the_priority_tier_sits_between_real_time_and_stride_and_respects_partitions() {
    let (mut k, root, w) = prio_world(3);
    let (hi, lo, rt) = (w[0], w[1], k.spawn_rt(10, 100));
    assert_eq!(set_prio(&mut k, root, hi, 255), SysResult::Ok(255));
    assert_eq!(set_prio(&mut k, root, lo, 1), SysResult::Ok(1));
    assert_eq!(k.schedule_2tier(), Dispatch::RealTime(rt), "real-time first, whatever the priorities");

    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    assert!(matches!(k.move_task_partition_sealed(&auth, hi, P1), SysResult::Ok(_)));
    assert!(matches!(k.move_task_partition_sealed(&auth, lo, P2), SysResult::Ok(_)));
    assert!(matches!(k.move_task_partition_sealed(&auth, rt, P1), SysResult::Ok(_)));
    // P1's window: the real-time task of P1 first; P2's window: its own (lower) priority task, never hi.
    assert_eq!(k.schedule_partitioned(), Dispatch::RealTime(rt), "the partition's real-time task precedes its priority tasks");
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(lo), "P2's window runs P2's task; priority 255 in P1 does not borrow it");
    k.set_blocked(rt);
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(hi), "with the real-time task blocked, P1's highest priority runs");
    assert_eq!(k.schedule_partitioned(), Dispatch::BestEffort(lo));
}

/// **BOUNDED-EXHAUSTIVE (the pure decision): `priority_next` equals its specification over every candidate list of up to 3.** Each candidate
/// is a priority (none, 0, 1, 2), an eligible flag and a stamp (0 or 1): 4,369 lists. The specification sorts the eligible prioritised candidates
/// by (highest priority, lowest stamp, lowest index) and takes the first.
/// Planted fault: ties go to the HIGHER stamp -> a tie list goes RED.
#[test]
fn bounded_exhaustive_priority_next_equals_its_specification() {
    use microkernel::priority_next;
    let one: Vec<(Option<u8>, bool, u64)> = [None, Some(0u8), Some(1), Some(2)]
        .into_iter()
        .flat_map(|p| [false, true].into_iter().flat_map(move |e| [0u64, 1].into_iter().map(move |s| (p, e, s))))
        .collect();
    assert_eq!(one.len(), 16);
    let mut lists: Vec<Vec<(Option<u8>, bool, u64)>> = vec![vec![]];
    let mut frontier = lists.clone();
    for _ in 0..3 {
        let mut next = vec![];
        for l in &frontier {
            for c in &one {
                let mut m = l.clone();
                m.push(*c);
                next.push(m);
            }
        }
        lists.extend(next.iter().cloned());
        frontier = next;
    }
    assert_eq!(lists.len(), 1 + 16 + 256 + 4096);
    for l in &lists {
        let mut elig: Vec<(u8, u64, usize)> = l.iter().enumerate().filter_map(|(i, &(p, e, s))| if e { p.map(|p| (p, s, i)) } else { None }).collect();
        elig.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
        assert_eq!(priority_next(l), elig.first().map(|x| x.2), "{l:?}");
    }
}

/// **BOUNDED-EXHAUSTIVE (the real kernel): a dispatch is always the highest-priority runnable task.** A root and three workers; every sequence
/// of five operations from {worker i gets priority p in 0..=2 (9), worker i blocks or wakes (3 toggles), one tick}: 13 operations, 371,293
/// sequences. At each tick the dispatched task must be the one a shadow model names: the runnable prioritised task with the highest
/// priority, equal priorities in least-recently-run order; and when none is prioritised and runnable, a runnable unprioritised task (stride)
/// or Idle when nothing is runnable.
/// Planted fault: the priority stamp is never updated -> equal priorities stop taking turns and this goes RED.
#[test]
fn bounded_exhaustive_the_kernel_dispatches_the_highest_priority_runnable_task() {
    const DEPTH: usize = 5;
    let ticks = sweep_dispatch(DEPTH, all_cores(), LEAN_SWEEPS);
    assert_eq!(ticks, (DEPTH * 13usize.pow(DEPTH as u32 - 1)) as u64, "every digit value is equally common, so one operation in thirteen is a tick");
    assert!(ticks > 50_000, "{ticks} dispatches were checked");
}

/// The priority-dispatch sweep to `depth` on `threads` shards: the number of dispatches checked.
fn sweep_dispatch(depth: usize, threads: usize, lean: bool) -> u64 {
    let total = 13usize.pow(depth as u32);
    let tallies = sharded::<u64>(total, threads, |n, ticks| {
        tr_begin();
        let (mut k, root, w) = prio_world_in(sweep_kernel(lean), 3);
        let mut prio: [Option<u8>; 3] = [None; 3];
        let mut runnable = [true; 3];
        let mut stamp = [0u64; 3];
        let mut clock = 0u64;
        let mut m = n;
        for step in 0..depth {
            let op = m % 13;
            m /= 13;
            match op {
                0..=8 => {
                    let (i, p) = (op / 3, (op % 3) as u8);
                    let r = set_prio(&mut k, root, w[i], p);
                    tr(&r);
                    assert_eq!(r, SysResult::Ok(u64::from(p)));
                    prio[i] = Some(p);
                }
                9..=11 => {
                    let i = op - 9;
                    runnable[i] = !runnable[i];
                    if runnable[i] {
                        k.set_runnable(w[i]);
                    } else {
                        k.set_blocked(w[i]);
                    }
                }
                _ => {
                    *ticks += 1;
                    let want = (0..3)
                        .filter(|&i| runnable[i] && prio[i].is_some())
                        .max_by(|&x, &y| prio[x].cmp(&prio[y]).then(stamp[y].cmp(&stamp[x])).then(y.cmp(&x)));
                    let got = id_of(k.schedule_2tier());
                    tr(&got);
                    match want {
                        Some(i) => {
                            assert_eq!(got, Some(w[i]), "sequence {n} step {step}: prio {prio:?} runnable {runnable:?}");
                            clock += 1;
                            stamp[i] = clock;
                        }
                        None => {
                            let any_plain = (0..3).any(|i| runnable[i]);
                            match got {
                                None => assert!(!any_plain, "sequence {n} step {step}: idle with a runnable task"),
                                Some(id) => {
                                    let i = w.iter().position(|&x| x == id).expect("a worker");
                                    assert!(runnable[i] && prio[i].is_none(), "sequence {n} step {step}: stride ran {id}");
                                }
                            }
                        }
                    }
                }
            }
        }
        tr_end(n);
    });
    tallies.iter().sum()
}

// ───────────────────────────────────────── CNodes, slots and the derivation tree (F2, F3, F4, F5; B2, B3; CAPS-SEL4-MODEL-1) ─────────────────────────────────────────

use synthyrion_caps::ObjKind;
use microkernel::CsError;

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// A kernel with a server, a client, a root untyped, an 8-slot CNode, and slot 0 holding an unbadged endpoint capability for the server.
fn cs_world() -> (Kernel, SealedCap, SealedCap, u64, u64, SealedCap) {
    let mut k = kernel();
    let (srv, cl) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped(8).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("an 8-slot CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).expect("the initial capability");
    (k, cn, auth, srv, cl, ut)
}

/// **A copy is a child with no more rights.** Slot 0 holds READ|WRITE|GRANT; a copy masked to WRITE has exactly WRITE, names slot 0 as its parent,
/// and slot 0 lists it. A mask asking for more than the source has still yields only what the source has.
/// Planted fault: the mask is ignored -> the copy has all of its parent's rights and this goes RED.
#[test]
fn a_copy_is_a_child_of_its_source_with_at_most_its_rights() {
    let (mut k, cn, _a, srv, _c, _u) = cs_world();
    assert_eq!(k.cnode_copy((&cn, 1), (&cn, 0), Rights::WRITE), Ok(()));
    let v = k.cnode_lookup(&cn, 1).unwrap().expect("the copy");
    assert_eq!((v.kind, v.object, v.rights, v.badge), (ObjKind::Endpoint, srv, Rights::WRITE, 0));
    let cnid = v.parent.map(|p| p.0).unwrap();
    assert_eq!(v.parent, Some((cnid, 0)));
    assert_eq!(k.cnode_lookup(&cn, 0).unwrap().unwrap().children, vec![(cnid, 1)]);
    assert_eq!(k.cnode_copy((&cn, 2), (&cn, 1), Rights::ALL), Ok(()));
    assert_eq!(k.cnode_lookup(&cn, 2).unwrap().unwrap().rights, Rights::WRITE, "a copy of a WRITE-only capability cannot gain rights");
    k.cspace_invariants().expect("a well formed tree");
}

/// **A badge is minted once, from an unbadged endpoint, and every descendant keeps it.**
/// Planted fault: a badged capability may be re-badged -> the second mint succeeds and this goes RED.
#[test]
fn a_badge_is_minted_once_and_inherited_by_every_descendant() {
    let (mut k, cn, _a, _s, _c, _u) = cs_world();
    assert_eq!(k.cnode_mint((&cn, 1), (&cn, 0), Rights::ALL, 5), Ok(()));
    assert_eq!(k.cnode_lookup(&cn, 1).unwrap().unwrap().badge, 5);
    assert_eq!(k.cnode_mint((&cn, 2), (&cn, 1), Rights::ALL, 6), Err(CsError::Invalid), "a badged capability cannot be re-badged");
    assert_eq!(k.cnode_mint((&cn, 2), (&cn, 0), Rights::ALL, 0), Err(CsError::Invalid), "badge 0 is no badge");
    assert_eq!(k.cnode_copy((&cn, 2), (&cn, 1), Rights::ALL), Ok(()));
    assert_eq!(k.cnode_lookup(&cn, 2).unwrap().unwrap().badge, 5, "a copy of a badged capability carries the badge");
    k.cspace_invariants().unwrap();
}

/// **A slot capability drives real authority, with the slot's badge.** The client sends through a badged slot and the server receives the
/// badge; a slot whose capability lacks WRITE, an empty slot and a slot holding no endpoint refuse.
/// Planted fault: `slot_send` ignores the WRITE right -> the READ-only slot sends and this goes RED.
#[test]
fn a_message_sent_through_a_slot_carries_that_slots_badge_and_needs_write() {
    let (mut k, cn, _a, srv, cl, _u) = cs_world();
    assert_eq!(k.cnode_mint((&cn, 1), (&cn, 0), Rights::ALL, 5), Ok(()));
    assert_eq!(k.cnode_copy((&cn, 2), (&cn, 0), Rights::READ), Ok(()));
    assert_eq!(k.slot_send(cl, &cn, 1, 77), SysResult::Ok(0));
    assert_eq!(k.slot_send(cl, &cn, 0, 78), SysResult::Ok(0), "the unbadged slot sends a plain message");
    assert_eq!(k.slot_send(cl, &cn, 2, 79), SysResult::Denied, "READ-only: no WRITE, no send");
    assert_eq!(k.slot_send(cl, &cn, 5, 80), SysResult::Denied, "an empty slot");
    let ep = k.sealed_endpoint_cap(srv, Rights::READ);
    assert_eq!(k.receive(srv, &ep), Ok(Received::BadgedMsg { badge: 5, from: cl, msg: 77, caps: [].into() }));
    assert_eq!(k.receive(srv, &ep), Ok(Received::Msg { from: cl, msg: 78, caps: [].into() }));
    assert_eq!(k.receive(srv, &ep), Ok(Received::Empty));
}

/// **A move keeps the capability's place in the tree.** 0 -> 1 -> 2, then slot 1 is moved to slot 3: slot 3 is still the child of 0 and the
/// parent of 2, and slot 1 is empty. Mutate narrows or badges only a capability with no children.
/// Planted fault: a mutate that narrows a capability WITH children is allowed -> the children could outrank their parent and this goes RED.
#[test]
fn move_keeps_the_place_in_the_tree_and_mutate_will_not_narrow_a_parent() {
    let (mut k, cn, _a, _s, _c, _u) = cs_world();
    k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL).unwrap();
    k.cnode_copy((&cn, 2), (&cn, 1), Rights::ALL).unwrap();
    assert_eq!(k.cnode_move((&cn, 3), (&cn, 1)), Ok(()));
    assert!(k.cnode_lookup(&cn, 1).unwrap().is_none(), "the old slot is empty");
    let v3 = k.cnode_lookup(&cn, 3).unwrap().unwrap();
    let id = v3.parent.unwrap().0;
    assert_eq!(v3.parent, Some((id, 0)));
    assert_eq!(v3.children, vec![(id, 2)]);
    assert_eq!(k.cnode_lookup(&cn, 2).unwrap().unwrap().parent, Some((id, 3)));
    assert_eq!(k.cnode_mutate((&cn, 4), (&cn, 3), Rights::READ, None), Err(CsError::Invalid), "slot 3 has a child: narrowing it is refused");
    assert_eq!(k.cnode_mutate((&cn, 4), (&cn, 2), Rights::READ, None), Ok(()), "slot 2 has none: narrowing is fine");
    assert_eq!(k.cnode_lookup(&cn, 4).unwrap().unwrap().rights, Rights::READ);
    assert_eq!(k.cnode_mutate((&cn, 5), (&cn, 4), Rights::ALL, Some(9)), Ok(()), "a mutate may badge a childless unbadged endpoint capability");
    assert_eq!(k.cnode_lookup(&cn, 5).unwrap().unwrap().badge, 9);
    k.cspace_invariants().unwrap();
}

/// **Delete re-parents the children, so revoking the grandparent still reaches them.** A chain 0 -> 1 -> 2; slot 1 is deleted; slot 2 is now a
/// child of slot 0; a revoke of slot 0 removes slot 2 and leaves slot 0.
/// Planted fault: a deleted capability's children become parentless -> the revoke of slot 0 misses slot 2 and this goes RED.
#[test]
fn delete_reparents_children_so_a_later_revoke_of_the_grandparent_still_reaches_them() {
    let (mut k, cn, _a, _s, _c, _u) = cs_world();
    k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL).unwrap();
    k.cnode_copy((&cn, 2), (&cn, 1), Rights::ALL).unwrap();
    assert_eq!(k.cnode_delete(&cn, 1), Ok(()));
    let v2 = k.cnode_lookup(&cn, 2).unwrap().unwrap();
    let id = v2.parent.unwrap().0;
    assert_eq!(v2.parent, Some((id, 0)), "the orphan is adopted by its grandparent");
    assert_eq!(k.cnode_revoke_step(&cn, 0, 5), Ok(RevokeStep::Done { deleted: 1, work: 1 }));
    assert!(k.cnode_lookup(&cn, 2).unwrap().is_none());
    assert!(k.cnode_lookup(&cn, 0).unwrap().is_some(), "revoke leaves the capability itself");
    assert_eq!(k.cnode_delete(&cn, 0), Ok(()));
    assert_eq!(k.cnode_delete(&cn, 0), Err(CsError::Empty));
    k.cspace_invariants().unwrap();
}

/// **Revoke is preemptible.** Seven capabilities derived from slot 0 (two chains) are revoked with budget 3: each call deletes at most 3, the
/// root stays, and the last call reports Done.
/// Planted fault: the budget is ignored -> the first call deletes all seven and this goes RED.
#[test]
fn the_cnode_revoke_deletes_at_most_its_budget_per_call_and_leaves_the_root() {
    let (mut k, cn, _a, _s, _c, _u) = cs_world();
    for s in 1..=3 {
        k.cnode_copy((&cn, s), (&cn, 0), Rights::ALL).unwrap();
    }
    for (d, s) in [(4, 1), (5, 1), (6, 2), (7, 4)] {
        k.cnode_copy((&cn, d), (&cn, s), Rights::ALL).unwrap();
    }
    let mut steps = vec![];
    loop {
        match k.cnode_revoke_step(&cn, 0, 3).unwrap() {
            RevokeStep::More { deleted, remaining, .. } => {
                assert!(deleted <= 3);
                steps.push((deleted, remaining));
                k.cspace_invariants().unwrap();
            }
            RevokeStep::Done { deleted, .. } => {
                steps.push((deleted, 0));
                break;
            }
        }
    }
    assert_eq!(steps, vec![(3, 4), (3, 1), (1, 0)]);
    assert!(k.cnode_lookup(&cn, 0).unwrap().is_some());
    assert!((1..8).all(|s| k.cnode_lookup(&cn, s).unwrap().is_none()));
    assert_eq!(k.cnode_revoke_step(&cn, 0, 0), Err(CsError::Invalid), "a zero budget");
}

/// **Authority and shape.** A READ-only CNode capability cannot change a slot; a capability from another kernel, an untyped capability, and a
/// frame capability are not CNode capabilities; an index past the end is `Range`; an occupied destination and an empty source are refused;
/// installing an initial capability needs the schedule authority. Every refusal changes nothing.
/// Planted fault: the rights check on the CNode capability is dropped -> the READ-only copy succeeds and this goes RED.
#[test]
fn cnode_calls_need_a_genuine_cnode_capability_with_the_right_and_a_sane_slot() {
    let (mut k, cn, auth, _s, _c, ut) = cs_world();
    let ro = cn.attenuate(Rights::READ);
    assert_eq!(k.cnode_copy((&ro, 1), (&cn, 0), Rights::ALL), Err(CsError::Denied), "WRITE is needed on the destination CNode");
    assert_eq!(k.cnode_delete(&ro, 0), Err(CsError::Denied));
    assert!(k.cnode_lookup(&ro, 0).is_ok(), "READ is enough to look");
    let mut other = Kernel::with_secret(*b"synt.microkernel.other.kernel.07synt.microkernel.other.kernel.07");
    let oun = other.create_root_untyped(2).unwrap();
    let foreign = other.retype(&oun, RetypeKind::CNode { bits: 1 }, 1).unwrap().remove(0);
    assert_eq!(k.cnode_delete(&foreign, 0), Err(CsError::Denied), "another kernel's CNode capability does not verify");
    assert_eq!(k.cnode_delete(&ut, 0), Err(CsError::Denied), "an untyped capability is not a CNode capability");
    assert_eq!(k.cnode_copy((&cn, 99), (&cn, 0), Rights::ALL), Err(CsError::Range));
    assert_eq!(k.cnode_copy((&cn, 1), (&cn, 6), Rights::ALL), Err(CsError::Empty));
    k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL).unwrap();
    assert_eq!(k.cnode_copy((&cn, 1), (&cn, 0), Rights::ALL), Err(CsError::Occupied));
    let weak = k.sealed_schedule_cap(Rights::READ);
    assert_eq!(k.cnode_install_initial(&weak, &cn, 7, ObjKind::Endpoint, 1, rwg(), 0), Err(CsError::Denied));
    assert_eq!(k.cnode_install_initial(&auth, &cn, 1, ObjKind::Endpoint, 1, rwg(), 0), Err(CsError::Occupied));
    assert_eq!(k.retype(&ut, RetypeKind::CNode { bits: 0 }, 1), Err(ObjError::Invalid), "a CNode needs at least 2 slots");
    assert_eq!(k.retype(&ut, RetypeKind::CNode { bits: 9 }, 1), Err(ObjError::Invalid), "and at most 256");
    k.cspace_invariants().unwrap();
}

/// **Destroying a CNode deletes what it holds.** The untyped the CNode was made from is revoked: the CNode capability dies, the capabilities in
/// its slots are deleted from the tree, and a capability in ANOTHER CNode that was derived from one of them is adopted by its grandparent
/// (here: no parent, a root).
/// Planted fault: the revoke forgets to destroy the CNode -> its capabilities stay alive and this goes RED.
#[test]
fn revoking_the_untyped_destroys_a_cnode_and_what_it_holds() {
    let mut k = kernel();
    let (srv, _c) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped_for(4, 1).unwrap();
    let ut2 = k.create_root_untyped_for(4, 1).unwrap();
    let a = k.retype(&ut, RetypeKind::CNode { bits: 2 }, 1).unwrap().remove(0);
    let b = k.retype(&ut2, RetypeKind::CNode { bits: 2 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &a, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    k.cnode_copy((&a, 1), (&a, 0), Rights::ALL).unwrap();
    k.cnode_copy((&b, 0), (&a, 1), Rights::ALL).unwrap(); // b0 derived from a1, in another CNode
    assert_eq!(k.untyped_free_frames(&ut), Some(3), "the CNode is charged one frame");
    assert!(k.cnode_lookup(&b, 0).unwrap().unwrap().parent.is_some());
    // `deleted` counts units of work: the CNode object (1) and its queued slot walk (two capabilities and the end of the walk: 3)
    assert_eq!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { deleted: 4, work: 5 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.cnode_lookup(&a, 0), Err(CsError::Denied), "the destroyed CNode's capability is dead");
    assert_eq!(k.cnode_lookup(&b, 0).unwrap().unwrap().parent, None, "b0 survives and is now a root of derivation");
    k.cspace_invariants().expect("no dangling capability or link is left");
}

// ───────────────────────────────────────── regions_overlap: an empty region overlaps nothing (outside-tool catch) ─────────────────────────────────────────

/// **An empty region overlaps nothing.** Kani found that a zero-length region strictly inside a non-empty one was reported as overlapping it
/// (`regions_overlap(5, 0, 0, 10)`), while symmetry held. Non-empty answers are unchanged.
/// Planted fault: the old line is restored -> the zero-length cases report an overlap and this goes RED.
#[test]
fn an_empty_region_overlaps_nothing_whatever_it_lies_inside() {
    use microkernel::regions_overlap;
    assert!(!regions_overlap(1, 0, 0, 2), "the exact Kani witness: an empty region strictly inside [0, 2)");
    assert!(!regions_overlap(0, 2, 1, 0), "and its mirror");
    assert!(!regions_overlap(5, 0, 0, 10), "the Kani counter-example shape: empty strictly inside non-empty");
    assert!(!regions_overlap(0, 10, 5, 0), "and the symmetric order");
    assert!(!regions_overlap(5, 0, 5, 0), "two empty regions");
    assert!(!regions_overlap(0, 0, 0, 10), "empty at the start of a non-empty one");
    assert!(!regions_overlap(10, 0, 0, 10), "empty at the end of a non-empty one");
    assert!(regions_overlap(0, 10, 5, 10), "non-empty overlapping regions still overlap");
    assert!(!regions_overlap(0, 10, 10, 10), "adjacent non-empty regions do not");
    assert!(regions_overlap(0, u64::MAX, u64::MAX - 1, 1), "the saturation edge is unchanged");
}

// ───────────────────────────────────────── a Notification capability kind (PROOF-LEAN gap) ─────────────────────────────────────────

/// **Signal and wait need a NOTIFICATION capability.** A capability to send messages to a task (kind Endpoint) is not a capability to signal or wait on
/// a notification, even when its object id is that of a notification capability; and a notification capability cannot send a message to a task.
/// seL4 and the Lean spec both have the distinct kind; before this the kernel told them apart only by tag bits in the object id.
/// Planted fault: `signal_target` accepts an Endpoint-kind capability again -> the forged Endpoint capability signals and this goes RED.
#[test]
fn signal_and_wait_need_a_notification_capability_and_an_endpoint_one_is_refused() {
    let mut k = kernel();
    let (srv, cl) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let wait = k.sealed_wait_cap(n);
    let signal = k.sealed_signal_cap(n, 3).expect("a signal capability");
    assert_eq!(wait.kind(), ObjKind::Notification);
    assert_eq!(signal.kind(), ObjKind::Notification);
    assert_eq!(k.signal(cl, &signal), SysResult::Ok(0), "the genuine Notification capability signals");
    assert_eq!(k.notification_word(n), Some(3));
    // the same object ids, but minted as ENDPOINT capabilities
    let fake_signal = k.sealed_endpoint_cap(signal.object(), Rights::WRITE);
    let fake_wait = k.sealed_endpoint_cap(wait.object(), Rights::READ);
    assert_eq!(k.signal(cl, &fake_signal), SysResult::Denied, "an Endpoint capability cannot signal");
    assert_eq!(k.notification_word(n), Some(3), "and the word is unchanged");
    assert_eq!(k.wait(srv, &fake_wait), SysResult::Denied, "an Endpoint capability cannot wait");
    assert_eq!(k.bind_notification(&k.sealed_task_cap(srv, Rights::WRITE), &fake_wait), SysResult::Denied, "nor bind");
    // and the other way: a Notification capability is not an endpoint
    assert_eq!(k.send_caps(cl, &signal, 1, &[]), SysResult::Denied, "a Notification capability cannot send a message");
    assert_eq!(k.wait(srv, &wait), SysResult::Ok(3), "the genuine wait capability collects the word");
}

// ───────────────────────────────────────── B0: the kernel asks for spawn AUTHORITY, not an admission token ─────────────────────────────────────────

/// **Spawning needs the kernel's spawn authority.** A capability from another kernel, a READ-only one, and one for a different object all create
/// nothing; the genuine one creates a task. The verdict the holder passes is recorded and enforced: a CONFINED verdict parks the task awaiting a
/// sandbox placement, a real-time spawn is real-time. The `&Admitted` form is still available through `synthyrion_appreg::KernelAdmit`, and means the same.
/// Planted fault: the authority check is dropped -> a forged capability spawns a task and this goes RED.
#[test]
fn spawning_needs_the_spawn_authority_and_records_the_holders_confinement_verdict() {
    use synthyrion_appreg::{Admitted, KernelAdmit};
    let mut k = kernel();
    let before = k.task_count();
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.08synt.microkernel.other.kernel.08");
    assert_eq!(k.spawn_authorized(&other.sealed_spawn_cap(Rights::WRITE), false, 1), Err(SysResult::Denied), "another kernel's capability");
    assert_eq!(k.spawn_authorized(&k.sealed_spawn_cap(Rights::READ), false, 1), Err(SysResult::Denied), "READ is not authority to spawn");
    assert_eq!(k.spawn_authorized(&k.sealed_schedule_cap(Rights::WRITE), false, 1), Err(SysResult::Denied), "the schedule authority is not the spawn authority");
    assert_eq!(k.spawn_authorized_rt(&other.sealed_spawn_cap(Rights::WRITE), false, 10, 100), Err(SysResult::Denied));
    assert_eq!(k.task_count(), before, "every refusal created nothing");

    let auth = k.sealed_spawn_cap(Rights::WRITE);
    let free = k.spawn_authorized(&auth, false, 1).unwrap();
    let confined = k.spawn_authorized(&auth, true, 1).unwrap();
    let rt = k.spawn_authorized_rt(&auth, false, 10, 100).unwrap();
    assert_eq!((k.requires_sandbox(free), k.requires_sandbox(confined)), (Some(false), Some(true)));
    assert!(!k.awaiting_placement(free) && k.awaiting_placement(confined), "a confined verdict parks the task");
    assert!(k.is_realtime(rt) && !k.is_realtime(free));

    // the token form, from synthyrion_appreg
    let via_token = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert_eq!(k.requires_sandbox(via_token), Some(true));
    assert!(k.awaiting_placement(via_token));
    let via_first = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1);
    assert_eq!(k.requires_sandbox(via_first), Some(false));
    // revoking the spawn authority withdraws it
    k.revoke_object_caps(Kernel::SPAWN_OBJECT);
    assert_eq!(k.spawn_authorized(&auth, false, 1), Err(SysResult::Denied), "a revoked spawn authority spawns nothing");
}

// ───────────────────────────────────────── weights above STRIDE1 (PROOF-VERUS finding, lemma_spawn_lead) ─────────────────────────────────────────

/// **A weight above STRIDE1 is rejected and can never be stored.** For a weight past 2^20 the stride `STRIDE1 / weight` is 0: a newcomer started at the
/// virtual time (the crash-loop starvation the spawn rule prevents) and a task that ran never fell behind. Reachability, measured: no in-tree caller
/// passes more than a small weight, but every weight-taking entry point is a public API taking a `u64`. Now: `spawn_authorized` and `set_weight_checked`
/// REJECT it (named errors, nothing changes), the legacy forms with no error channel CLAMP to STRIDE1, and the pure `stride_advance` is total.
/// Planted faults (one per boundary): each old path restored -> this goes RED.
#[test]
fn a_weight_above_stride1_is_rejected_at_the_boundary_and_the_pure_stride_is_total() {
    use microkernel::{stride_advance, stride_spawn_pass, WeightError, MAX_WEIGHT, STRIDE1};
    assert_eq!(MAX_WEIGHT, STRIDE1);
    let mut k = kernel();
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    let before = k.task_count();
    assert_eq!(k.spawn_authorized(&auth, false, STRIDE1 + 1), Err(SysResult::Invalid), "a weight past STRIDE1 is an invalid argument");
    assert_eq!(k.spawn_authorized(&auth, false, u64::MAX), Err(SysResult::Invalid));
    assert_eq!(k.task_count(), before, "and creates nothing");
    let a = k.spawn_authorized(&auth, false, STRIDE1).expect("STRIDE1 itself is the largest valid weight");
    assert_eq!(k.weight(a), STRIDE1);

    assert_eq!(k.set_weight_checked(a, STRIDE1 + 1), Err(WeightError::AboveMaximum));
    assert_eq!(k.weight(a), STRIDE1, "a refused retune changed nothing");
    assert_eq!(k.set_weight_checked(9999, 5), Err(WeightError::UnknownTask));
    assert_eq!(k.set_weight_checked(a, 0), Ok(()), "0 is floored at 1, as it always was");
    assert_eq!(k.weight(a), 1);

    // the legacy forms have no error channel: they clamp
    k.set_weight(a, u64::MAX);
    assert_eq!(k.weight(a), STRIDE1, "the legacy set_weight clamps");
    let b = k.spawn_weighted(u64::MAX);
    assert_eq!(k.weight(b), STRIDE1, "the legacy spawn_weighted clamps");

    // the pure functions are total: no weight makes a stride of 0, so a newcomer always starts strictly ahead of the virtual time
    for w in [0u64, 1, 2, STRIDE1 - 1, STRIDE1, STRIDE1 + 1, 1 << 40, u64::MAX] {
        assert!(stride_advance(0, w) >= 1, "weight {w}: the stride is at least 1");
        assert!(stride_spawn_pass(1000, w) > 1000, "weight {w}: a newcomer starts ahead of vtime");
    }
    assert_eq!(stride_advance(7, u64::MAX), 8, "an oversize weight behaves as STRIDE1");
}

// ───────────────────────────────────────── B0-2: the kernel asks for sandbox-controller AUTHORITY, not a placement token ─────────────────────────────────────────

/// **Placing and disposing need the sandbox-controller authority.** A parked confined task is bound to a box's address-space root only by the holder of the
/// sandbox-controller capability; a forged, READ-only or wrong-object capability binds nothing and tears nothing down. The `Placement` / `Disposal` token
/// forms are still available through `synthyrion_sandbox::KernelPlace` (the syscall-confinement tests use them).
/// Planted fault: the authority check is dropped from `place_authorized` / `dispose_authorized` -> a forged capability places and disposes and this goes RED.
#[test]
fn placing_and_disposing_need_the_sandbox_controller_authority() {
    let mut k = kernel();
    let spawn = k.sealed_spawn_cap(Rights::WRITE);
    let confined = k.spawn_authorized(&spawn, true, 1).unwrap();
    assert!(k.awaiting_placement(confined));
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.09synt.microkernel.other.kernel.09");
    let root = 0x1_0000u64;

    assert_eq!(k.place_authorized(&other.sealed_sandbox_cap(Rights::WRITE), confined, root), Err(SysResult::Denied), "another kernel's capability");
    assert_eq!(k.place_authorized(&k.sealed_sandbox_cap(Rights::READ), confined, root), Err(SysResult::Denied), "READ is not authority");
    assert_eq!(k.place_authorized(&spawn, confined, root), Err(SysResult::Denied), "the spawn authority is not the sandbox-controller authority");
    assert!(k.awaiting_placement(confined), "every refusal left the task parked");

    let auth = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.place_authorized(&auth, 9999, root), Ok(false), "no such task");
    assert_eq!(k.place_authorized(&auth, confined, root), Ok(true));
    assert!(!k.awaiting_placement(confined));
    assert_eq!(k.partition_of(confined), Some(root), "the task now lives in the box's address space");
    assert_eq!(k.place_authorized(&auth, confined, root), Ok(false), "a task that is not parked cannot be placed again");

    assert_eq!(k.dispose_authorized(&other.sealed_sandbox_cap(Rights::WRITE), root), Err(SysResult::Denied));
    assert!(k.task_count() >= 1 && k.partition_of(confined).is_some(), "a refused dispose reaped nothing");
    assert_eq!(k.dispose_authorized(&auth, root), Ok(false), "no tree was materialised, so none was collected (the return value's old meaning)");
    assert_eq!(k.partition_of(confined), None, "but the box's tasks are reaped");
    k.revoke_object_caps(Kernel::SANDBOX_OBJECT);
    assert_eq!(k.place_authorized(&auth, confined, root), Err(SysResult::Denied), "a revoked sandbox authority places nothing");
}

// ───────────────────────────────────────── B0-3: the kernel holds a VaultService, not a key vault ─────────────────────────────────────────

struct StubVault {
    script: std::collections::VecDeque<microkernel::VaultOutcome>,
    granted: Vec<u64>,
    revoked: u32,
    asked: usize,
}

impl microkernel::VaultService for StubVault {
    fn grant(&mut self, id: u64, _rights: Rights) -> bool {
        self.granted.push(id);
        true
    }
    fn revoke_all(&mut self) -> u32 {
        self.revoked += 1;
        self.revoked
    }
    fn operate(&mut self, _caller: u64, _request: &[u8; 40]) -> microkernel::VaultOutcome {
        self.asked += 1;
        self.script.pop_front().unwrap_or(microkernel::VaultOutcome::NoGrant)
    }
}

/// **The kernel maps a vault service's answers onto the syscall, and only a performed operation counts.** With no service `VaultOp` is `Invalid`; a
/// confined task awaiting placement is `Denied` before the service is asked; `NoGrant` and `Refused` are `Denied`, `NoSuchKey` is `Invalid`, and none
/// of them moves the audit counter or records evidence; `Done` advances the counter and keeps the evidence. Grant and revoke are forwarded.
/// Planted faults: a refusal advances the counter; `NoSuchKey` reported as `Denied`; revoke not forwarded -> this goes RED.
#[test]
fn the_kernel_maps_a_vault_services_answers_and_counts_only_performed_operations() {
    use microkernel::{VaultEvidence, VaultOutcome};
    let mut k = kernel();
    let t = k.spawn();
    let req = |k: &Kernel, who: u64| synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::VaultOp, cap: k.sealed_endpoint_cap(who, Rights::SIGN), args: [1, 2, 3, 4] };

    assert!(!k.vault_attached());
    assert!(!k.grant_vault(t, Rights::SIGN), "no service: nothing to grant");
    assert_eq!(k.revoke_vault_caps(), None);
    let r = req(&k, t);
    assert_eq!(k.syscall_sealed(t, r), SysResult::Invalid, "no service attached: the operation did not happen, and says so");

    let script = [
        VaultOutcome::NoGrant,
        VaultOutcome::Refused,
        VaultOutcome::NoSuchKey,
        VaultOutcome::Done(VaultEvidence::Mac([7u8; 32])),
        VaultOutcome::Done(VaultEvidence::MlDsa87(vec![9u8; 5])),
    ];
    k.attach_vault_service(Box::new(StubVault { script: script.into_iter().collect(), granted: vec![], revoked: 0, asked: 0 }));
    assert!(k.vault_attached());
    assert!(k.grant_vault(t, Rights::SIGN), "the grant is forwarded to the service");

    let confined = {
        let spawn = k.sealed_spawn_cap(Rights::WRITE);
        k.spawn_authorized(&spawn, true, 1).unwrap()
    };
    let rc = req(&k, confined);
    assert_eq!(k.syscall_sealed(confined, rc), SysResult::Denied, "a parked confined task never reaches the service");

    let (r1, r2, r3) = (req(&k, t), req(&k, t), req(&k, t));
    assert_eq!(k.syscall_sealed(t, r1), SysResult::Denied, "NoGrant");
    assert_eq!(k.syscall_sealed(t, r2), SysResult::Denied, "Refused");
    assert_eq!(k.syscall_sealed(t, r3), SysResult::Invalid, "NoSuchKey: nothing to be authorised against");
    assert_eq!(k.vault_ops(t), Some(0), "no refusal moved the audit counter");
    assert!(k.last_vault_evidence(t).is_none());

    let (r4, r5) = (req(&k, t), req(&k, t));
    assert_eq!(k.syscall_sealed(t, r4), SysResult::Ok(1));
    assert_eq!(k.last_vault_evidence(t).map(|e| e.version()), Some(1));
    assert_eq!(k.last_vault_tag(t), Some([7u8; 32]));
    assert_eq!(k.syscall_sealed(t, r5), SysResult::Ok(2));
    assert_eq!(k.last_vault_evidence(t).map(|e| (e.version(), e.is_post_quantum())), Some((2, true)));
    assert_eq!(k.vault_ops(t), Some(2));
    assert_eq!(k.revoke_vault_caps(), Some(1), "revoke is forwarded and answers the service's generation");
}

// ───────────────────────────────────────── KERNEL-EXEC-MAP-1: executable mappings only by capability, W^X in the call ─────────────────────────────────────────

use microkernel::MapError;

/// A kernel with a loader-side frame (written, not yet frozen), two ordinary unconfined tasks and the untyped it came from.
fn exec_world() -> (Kernel, SealedCap, u64, u64, SealedCap) {
    exec_world_in(kernel())
}

fn exec_world_in(mut k: Kernel) -> (Kernel, SealedCap, u64, u64, SealedCap) {
    let (a, b) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped_for(4, 2).unwrap();
    let f = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    assert!(k.retyped_frame_write(&f, 0xC0DE), "the loader writes the code while the frame is still writable");
    (k, f, a, b, ut)
}

const VA: u64 = 0x4000_0000;
const VB: u64 = 0x4000_1000;

fn exec_cap(k: &Kernel) -> SealedCap {
    k.sealed_exec_map_cap(Rights::MAP.union(Rights::EXECUTE))
}

/// **An unprivileged task cannot create an executable mapping.** With no authority, with another kernel's, with the right object but only MAP, with the
/// schedule or spawn authority (wrong objects), every attempt is `Denied` and nothing is mapped; the genuine map-exec authority maps it. The `MapMemory`
/// syscall, which every task has, can only ever produce data pages.
/// Planted fault: the authority check is dropped (or does not look at EXECUTE) -> an unprivileged executable mapping appears and this goes RED.
#[test]
fn an_unprivileged_task_cannot_create_an_executable_mapping() {
    let (mut k, f, a, _b, _ut) = exec_world();
    assert_eq!(k.freeze_frame(&f), Ok(()));
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.10synt.microkernel.other.kernel.10");
    assert_eq!(k.map_frame(a, &f, VA, false, true, None), Err(MapError::Denied), "no authority at all");
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&exec_cap(&other))), Err(MapError::Denied), "another kernel's authority");
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&k.sealed_exec_map_cap(Rights::MAP))), Err(MapError::Denied), "the right object but without EXECUTE");
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&k.sealed_schedule_cap(Rights::WRITE))), Err(MapError::Denied), "the schedule authority");
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&k.sealed_spawn_cap(Rights::MAP.union(Rights::EXECUTE)))), Err(MapError::Denied), "the spawn authority");
    assert!(!k.is_executable(a, VA).0 && k.translate(a, VA).0.is_none(), "every refusal mapped nothing");
    // what the ordinary syscall gives: a data page, never executable
    let req = |k: &Kernel, who: u64| synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::MapMemory, cap: k.sealed_endpoint_cap(who, Rights::MAP), args: [VB, 4096, 0, 0] };
    let r = req(&k, a);
    assert_eq!(k.syscall_sealed(a, r), SysResult::Ok(VB));
    assert!(k.is_writable(a, VB).0 && !k.is_executable(a, VB).0, "MapMemory maps data pages: writable, never executable");

    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&exec_cap(&k))), Ok(()), "the genuine authority maps it");
    assert!(k.is_executable(a, VA).0 && !k.is_writable(a, VA).0);
}

/// **A frame must lose its write right before it can become executable.** An executable mapping of a frame that still has WRITE is `NotFrozen`; after
/// `freeze_frame` it maps, the capability can no longer write the frame, and a writable mapping of it is `Frozen`. The frame keeps what was written.
/// Planted fault: the frozen test is dropped from the executable path (or the write refusal from a frozen frame) -> this goes RED.
#[test]
fn a_frame_must_lose_its_write_right_before_it_can_become_executable() {
    let (mut k, f, a, b, _ut) = exec_world();
    let auth = exec_cap(&k);
    assert_eq!(k.frame_frozen(&f), Some(false));
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&auth)), Err(MapError::NotFrozen), "still writable: not executable");
    assert_eq!(k.freeze_frame(&f), Ok(()));
    assert_eq!(k.frame_frozen(&f), Some(true));
    assert!(!k.retyped_frame_write(&f, 1), "the write right is gone");
    assert_eq!(k.retyped_frame_read(&f), Some(0xC0DE), "and the contents are what the loader wrote");
    assert_eq!(k.map_frame(b, &f, VB, true, false, None), Err(MapError::Frozen), "a frozen frame is never mapped writable");
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&auth)), Ok(()));
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 1)));
}

/// **A frame is never writable and executable at once.** Both flags in one call is refused even for the loader with a frozen frame; a frame with a writable
/// mapping cannot be frozen (so cannot become executable) until that mapping is gone; once executable it cannot be mapped writable anywhere.
/// Planted fault: the both-flags check is dropped from `map_frame` -> a W+X page is installed and this goes RED.
#[test]
fn a_frame_is_never_writable_and_executable_at_once() {
    let (mut k, f, a, b, _ut) = exec_world();
    let auth = exec_cap(&k);
    assert_eq!(k.map_frame(a, &f, VA, true, true, Some(&auth)), Err(MapError::WriteXorExecute), "W and X in one call");
    assert_eq!(k.freeze_frame(&f), Ok(()));
    assert_eq!(k.map_frame(a, &f, VA, true, true, Some(&auth)), Err(MapError::WriteXorExecute), "even frozen, even with the authority");
    assert!(k.translate(a, VA).0.is_none());

    let (mut k2, f2, a2, _b2, _u2) = exec_world();
    assert_eq!(k2.map_frame(a2, &f2, VA, true, false, None), Ok(()), "a writable data mapping is fine");
    assert_eq!(k2.frame_mapping_counts(&f2), Some((1, 0)));
    assert_eq!(k2.freeze_frame(&f2), Err(MapError::WriteXorExecute), "cannot drop the write right under a live writer, so cannot go executable");
    assert_eq!(k2.map_frame(a2, &f2, VB, false, true, Some(&exec_cap(&k2))), Err(MapError::NotFrozen));

    // executable in one task, writable nowhere else
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&auth)), Ok(()));
    assert_eq!(k.map_frame(b, &f, VB, true, false, None), Err(MapError::Frozen));
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 1)));
}

/// **A task cannot write to an executable page.** The executable mapping has no WRITABLE bit, so a store through it is refused and the word is unchanged;
/// the frame capability cannot write it either.
/// Planted fault: the page is installed writable as well -> the store succeeds and this goes RED.
#[test]
fn a_task_cannot_write_to_an_executable_page() {
    let (mut k, f, a, _b, _ut) = exec_world();
    assert_eq!(k.freeze_frame(&f), Ok(()));
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&exec_cap(&k))), Ok(()));
    assert!(!k.is_writable(a, VA).0, "no WRITABLE bit on an executable page");
    assert!(!k.write_frame_word(a, VA, 0xBAD), "a store through the mapping is refused");
    assert_eq!(k.frame_word(a, VA).0, Some(0xC0DE), "the code is unchanged");
    assert!(!k.retyped_frame_write(&f, 0xBAD) && k.retyped_frame_read(&f) == Some(0xC0DE));
}

/// **Unmapping and deletion cannot leave a page pointing at re-issued memory, and an unmap cannot free memory the untyped owns.** The `Unmap` syscall on
/// a frame mapping leaves the frame alive (the object holds a reference); revoking the untyped deletes the frame, removes EVERY mapping of it from every
/// address space, scrubs it, and a frame re-issued at the same place maps writable again with nothing of the old code in it.
/// Planted fault: deletion leaves the mapping in place -> the dangling executable page survives the revoke and this goes RED.
#[test]
fn deleting_a_frame_removes_its_mappings_and_unmapping_never_frees_it() {
    let (mut k, f, a, b, ut) = exec_world();
    let auth = exec_cap(&k);
    assert_eq!(k.freeze_frame(&f), Ok(()));
    assert_eq!(k.map_frame(a, &f, VA, false, true, Some(&auth)), Ok(()));
    assert_eq!(k.map_frame(b, &f, VB, false, true, Some(&auth)), Ok(()));
    let phys = k.retyped_frame_phys(&f).unwrap();

    let unmap = synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Unmap, cap: k.sealed_endpoint_cap(a, Rights::MAP), args: [VA, 0, 0, 0] };
    assert!(matches!(k.syscall_sealed(a, unmap), SysResult::Ok(_)));
    assert!(k.translate(a, VA).0.is_none(), "the mapping is gone");
    assert_eq!(k.retyped_frame_phys(&f), Some(phys), "but the frame is alive: the untyped still owns it");
    assert_eq!(k.frame_mapping_counts(&f), Some((0, 1)), "and b still maps it");
    assert_eq!(k.untyped_free_frames(&ut), Some(3));

    // the frame was destroyed (1 object); the one mapping record b still held was unlinked on the way: a budget unit, not an object (REVOKE-DELETED-SPLIT-1)
    assert_eq!(k.revoke_untyped_step(&ut, 8), Ok(RevokeStep::Done { deleted: 1, work: 3 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert!(k.translate(b, VB).0.is_none() && !k.is_executable(b, VB).0, "no page table points at the deleted frame");
    let g = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    assert_eq!(k.retyped_frame_phys(&g), Some(phys), "the same memory is issued again");
    assert_eq!(k.retyped_frame_read(&g), Some(0), "with none of the old code in it");
    assert_eq!(k.map_frame(b, &g, VB, true, false, None), Ok(()), "and it maps writable: the old frozen state did not follow the memory");
    assert!(k.write_frame_word(b, VB, 7) && k.retyped_frame_read(&g) == Some(7));
}

/// **A mapper's mapping-record frame is charged to the mapper and comes back to the arena when the mapper's space is disposed** (HEAP-UC-RULINGS-1 B). A task placed in a box maps a frame: the mapping
/// draws its record frame (and its table frames) from the arena, which the UNTYPED's free count does not see; disposing the box returns every one of them, so the arena's free count is exactly what it was
/// before the mapping. Written for the sel4eq_fix unit: the tests above pin the untyped's counts, this one pins the arena's, where the record frame lives.
/// Planted fault: `plant_uc_drop_root_keeps_records` (the dead space's record frames are not returned) -> the arena stays short and this goes RED.
#[test]
fn a_boxed_mappers_record_frame_comes_back_to_the_arena_when_its_space_is_disposed() {
    const BOX: u64 = 0xA000_0000;
    let mut k = kernel();
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, BOX), Ok(true));
    let ut = k.create_root_untyped_for(2, 1).unwrap();
    let f = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    let (arena_before, untyped_before) = (k.frames_free(), k.untyped_free_frames(&ut));
    assert_eq!(k.map_frame(t, &f, VA, true, false, None), Ok(()));
    assert!(k.frames_free() < arena_before, "the mapping drew its record frame (and tables) from the arena: charged to the mapper");
    assert_eq!(k.untyped_free_frames(&ut), untyped_before, "the untyped region is not charged for its mapper's record frame");
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.frames_free(), arena_before, "disposing the mapper's space returned its record frame and its tables to the arena");
    assert_eq!(k.untyped_free_frames(&ut), untyped_before, "and the frame the box mapped is still the untyped's");
}

/// **BOUNDED-EXHAUSTIVE: W^X holds in every state.** One frame, two tasks. Every sequence of five operations from {freeze, map writable in task 1 or 2,
/// map executable in task 1 or 2 (with the authority), map executable with NO authority, map W+X, unmap in task 1 or 2, write through the capability}
/// (10 operations, 10^5 sequences) on the REAL kernel; after every step, from the real page tables: no live mapping is both writable and executable; if any
/// mapping is executable the frame is frozen and nothing maps it writable; a frozen frame has no writable mapping; and an operation without the authority
/// never produced an executable mapping.
/// Planted faults: any one of the W^X, authority, frozen or freeze-under-writer checks removed -> the first sequence that reaches it goes RED.
#[test]
fn bounded_exhaustive_wx_holds_in_every_state_whatever_the_order_of_operations() {
    let maps_done = sweep_wx(5, all_cores(), LEAN_SWEEPS);
    assert!(maps_done >= 50_000, "{maps_done} successful mappings were exercised");
}

/// The W^X sweep to `depth` on `threads` shards: the number of successful mappings.
fn sweep_wx(depth: usize, threads: usize, lean: bool) -> u64 {
    const OPS: usize = 10;
    let total = OPS.pow(depth as u32);
    let tallies = sharded::<u64>(total, threads, |n, maps_done| {
        tr_begin();
        let (mut k, f, a, b, _ut) = exec_world_in(sweep_kernel(lean));
        let auth = exec_cap(&k);
        let tasks = [a, b];
        let mut m = n;
        for step in 0..depth {
            let op = m % OPS;
            m /= OPS;
            let (va, vb) = (VA + 0x10_0000 * step as u64, VB + 0x10_0000 * step as u64);
            let exec_before = k.frame_mapping_counts(&f).unwrap().1;
            match op {
                0 => {
                    tr(&k.freeze_frame(&f));
                }
                1 | 2 => {
                    let t = tasks[op - 1];
                    let r = k.map_frame(t, &f, va, true, false, None);
                    tr(&r);
                    *maps_done += r.is_ok() as u64;
                }
                3 | 4 => {
                    let t = tasks[op - 3];
                    let r = k.map_frame(t, &f, vb, false, true, Some(&auth));
                    tr(&r);
                    *maps_done += r.is_ok() as u64;
                }
                5 => {
                    let r = k.map_frame(a, &f, vb, false, true, None);
                    tr(&r);
                    assert!(r.is_err(), "sequence {n} step {step}: an executable mapping without the authority");
                }
                6 => {
                    let r = k.map_frame(a, &f, va, true, true, Some(&auth));
                    tr(&r);
                    assert_eq!(r, Err(MapError::WriteXorExecute), "sequence {n} step {step}: a W+X request must be refused AS a W^X violation");
                }
                7 | 8 => {
                    // unmap the most recent mapping of the task, if any, through the real syscall
                    let t = tasks[op - 7];
                    let last = (0..=step as u64).rev().flat_map(|s| [VA + 0x10_0000 * s, VB + 0x10_0000 * s]).find(|&v| k.translate(t, v).0.is_some());
                    if let Some(v) = last {
                        let u = synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Unmap, cap: k.sealed_endpoint_cap(t, Rights::MAP), args: [v, 0, 0, 0] };
                        tr(&k.syscall_sealed(t, u));
                    }
                }
                _ => {
                    tr(&k.retyped_frame_write(&f, 0xAA));
                }
            }
            let (w, x) = k.frame_mapping_counts(&f).unwrap();
            let frozen = k.frame_frozen(&f).unwrap();
            tr(&(w, x, frozen));
            for &t in &tasks {
                for s in 0..=step as u64 {
                    for v in [VA + 0x10_0000 * s, VB + 0x10_0000 * s] {
                        assert!(!(k.is_writable(t, v).0 && k.is_executable(t, v).0 && k.translate(t, v).0.is_some()), "sequence {n} step {step}: a page is both writable and executable");
                    }
                }
            }
            assert!(!(w > 0 && x > 0), "sequence {n} step {step}: the frame is mapped both writable and executable");
            assert!(x == 0 || frozen, "sequence {n} step {step}: an executable mapping of a frame that is not frozen");
            assert!(!(frozen && w > 0), "sequence {n} step {step}: a frozen frame has a writable mapping");
            assert!(op != 5 || x == exec_before, "sequence {n} step {step}: the authority-less operation changed the executable mappings");
        }
        tr_end(n);
    });
    tallies.iter().sum()
}

// ───────────────────────────────────────── multi-level CNode addressing and the per-task CSpace root ─────────────────────────────────────────

use microkernel::LookupFault;

/// A two-level CSpace: root R (4 slots, no guard) whose slot 1 holds a capability for child C (8 slots, 1-bit guard 1). A task `t` has R as its CSpace root.
/// Pointer for C's slot `i`: `[01][1][i]` read as 6 bits, `0b01_1_iii`.
fn cs_tree() -> (Kernel, SealedCap, SealedCap, u64, u64, u64) {
    let mut k = kernel();
    let (t, srv, other) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(8).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 2 }, 1).unwrap().remove(0);
    let c = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    assert_eq!(k.cnode_set_guard(&c, 1, 1), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, c.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    k.cnode_install_initial(&auth, &c, 5, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    (k, r, c, t, srv, other)
}

const fn cptr_in_child(i: u64) -> u64 {
    0b01_1_000 | i
}

/// **A pointer resolves through nested CNodes, guards and all.** Slot 5 of the child is `0b011101` at depth 6; the wrong guard bit is `GuardMismatch`; too few
/// bits for the next level is `DepthMismatch`; stopping at depth 2 names the root slot that holds the child's CNode capability; a slot that holds no CNode
/// capability cannot be descended into; depth 0 or above 64 is `BadDepth`; a task with no root has `NoRoot`.
/// Planted faults: the guard check dropped / an off-by-one index / descent into a non-CNode / the depth check dropped -> this goes RED.
#[test]
fn a_capability_pointer_resolves_through_nested_cnodes_and_every_bad_pointer_names_its_fault() {
    let (k, r, c, t, srv, other) = cs_tree();
    let v = k.cs_lookup(t, cptr_in_child(5), 6).expect("resolves").expect("holds the endpoint capability");
    assert_eq!((v.kind, v.object), (ObjKind::Endpoint, srv));
    assert_eq!(k.resolve_cptr(r.object(), cptr_in_child(5), 6), Ok((c.object(), 5)));
    assert_eq!(k.cs_lookup(t, 0b01_0_101, 6), Err(CsError::Lookup(LookupFault::GuardMismatch)), "the child's guard bit is 1");
    assert_eq!(k.cs_lookup(t, 0b01_1_101, 5), Err(CsError::Lookup(LookupFault::DepthMismatch)), "5 bits cannot cover 2 + (1 + 3)");
    assert_eq!(k.cs_lookup(t, 0b01_1_101, 3), Err(CsError::Lookup(LookupFault::DepthMismatch)), "3 bits reach the child but not its guard and index");
    let at_child = k.cs_lookup(t, 0b01, 2).unwrap().expect("the root slot that holds the child's CNode capability");
    assert_eq!((at_child.kind, at_child.object), (ObjKind::Memory, c.object()));
    assert_eq!(k.cs_lookup(t, 0b00_1_101, 6), Err(CsError::Lookup(LookupFault::DepthMismatch)), "root slot 0 is empty: nothing to descend into");
    assert_eq!(k.cs_lookup(t, 0b01_1_101_0, 7), Err(CsError::Lookup(LookupFault::DepthMismatch)), "the child's slot 5 is an endpoint, not a CNode, and a bit remains");
    assert_eq!(k.cs_lookup(t, 1, 0), Err(CsError::Lookup(LookupFault::BadDepth)));
    assert_eq!(k.cs_lookup(t, 1, 65), Err(CsError::Lookup(LookupFault::BadDepth)));
    assert_eq!(k.cs_lookup(other, 0b01, 2), Err(CsError::Lookup(LookupFault::NoRoot)), "a task with no CSpace root names nothing");
}

/// **The `cs_*` calls act in the calling task's OWN CSpace.** Copy, mint, move, delete and a budgeted revoke by pointer across the two levels behave as the
/// `cnode_*` calls do; a message sent through a pointer carries the badge of the capability found; a second task with a different CSpace cannot reach the
/// first task's slots with the same pointer; and destroying a CNode takes it out of every task's CSpace.
/// Planted fault: `cs_send` ignores the resolved slot's WRITE right, or a task's pointer resolves in the wrong task's root -> this goes RED.
#[test]
fn the_cs_calls_act_in_the_calling_tasks_own_cspace_across_levels() {
    let (mut k, r, c, t, srv, other) = cs_tree();
    // root slot 0 <- a copy of child slot 5 (a different level, by pointer)
    assert_eq!(k.cs_copy(t, (0b00, 2), (cptr_in_child(5), 6), Rights::ALL), Ok(()));
    assert_eq!(k.cs_mint(t, (0b10, 2), (0b00, 2), Rights::ALL, 5), Ok(()), "a badge can be minted once from the unbadged copy");
    let v = k.cs_lookup(t, 0b10, 2).unwrap().unwrap();
    assert_eq!((v.object, v.badge), (srv, 5));

    // send through the pointer: the badge travels
    assert_eq!(k.cs_send(t, 0b10, 2, 99), SysResult::Ok(0));
    let ep = k.sealed_endpoint_cap(srv, Rights::READ);
    assert_eq!(k.receive(srv, &ep), Ok(Received::BadgedMsg { badge: 5, from: t, msg: 99, caps: [].into() }));
    assert_eq!(k.cs_send(t, 0b11, 2, 1), SysResult::Denied, "an empty slot");
    assert_eq!(k.cs_send(other, 0b10, 2, 1), SysResult::Denied, "a task with no CSpace sends through nothing");

    // another task, another CSpace: the same pointer reaches ITS slots, not the first task's
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let ut2 = k.create_root_untyped(2).unwrap();
    let r2 = k.retype(&ut2, RetypeKind::CNode { bits: 2 }, 1).unwrap().remove(0);
    assert_eq!(k.set_task_cspace(&auth, other, &r2), Ok(()));
    assert!(k.cs_lookup(other, 0b10, 2).unwrap().is_none(), "the other task's slot 2 is empty");
    assert!(k.cs_lookup(t, 0b10, 2).unwrap().is_some());
    assert_eq!(k.cs_send(other, 0b10, 2, 1), SysResult::Denied);

    // move by pointer, then a budgeted revoke by pointer
    assert_eq!(k.cs_move(t, (0b11, 2), (0b10, 2)), Ok(()));
    assert!(k.cs_lookup(t, 0b10, 2).unwrap().is_none() && k.cs_lookup(t, 0b11, 2).unwrap().is_some());
    assert_eq!(k.cs_revoke_step(t, (cptr_in_child(5), 6), 5), Ok(RevokeStep::Done { deleted: 2, work: 2 }), "the copy and its minted child are derived from child slot 5");
    assert!(k.cs_lookup(t, 0b00, 2).unwrap().is_none() && k.cs_lookup(t, 0b11, 2).unwrap().is_none());
    assert!(k.cs_lookup(t, cptr_in_child(5), 6).unwrap().is_some(), "revoke leaves the capability it was called on");
    k.cspace_invariants().unwrap();

    // destroying the CNode that is a task's root removes the root binding
    let ut3 = k.create_root_untyped(2).unwrap();
    let r3 = k.retype(&ut3, RetypeKind::CNode { bits: 1 }, 1).unwrap().remove(0);
    assert_eq!(k.set_task_cspace(&auth, srv, &r3), Ok(()));
    assert!(k.cs_lookup(srv, 0b1, 1).is_ok());
    assert_eq!(k.revoke_untyped_step(&ut3, 4), Ok(RevokeStep::Done { deleted: 2, work: 3 }), "the CNode object and the end of its (empty) slot walk"); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.cs_lookup(srv, 0b1, 1), Err(CsError::Lookup(LookupFault::NoRoot)), "the destroyed root is no longer the task's CSpace");
    let _ = (r, c);
}

/// A guard that does not fit its bits, or that makes the level wider than 64 bits, is refused; binding a root needs the schedule authority and a READ CNode
/// capability; an unknown task is refused. Every refusal changes nothing.
#[test]
fn guards_and_roots_are_set_only_with_the_right_authority_and_a_sane_shape() {
    let (mut k, r, c, t, _srv, _other) = cs_tree();
    assert_eq!(k.cnode_set_guard(&c, 0b10, 1), Err(CsError::Invalid), "2 does not fit in 1 bit");
    assert_eq!(k.cnode_set_guard(&c, 0, 62), Err(CsError::Invalid), "62 + 3 radix > 64");
    assert_eq!(k.cnode_set_guard(&c.attenuate(Rights::READ), 1, 1), Err(CsError::Denied), "WRITE is needed to set a guard");
    assert_eq!(k.cs_lookup(t, cptr_in_child(5), 6).map(|v| v.is_some()), Ok(true), "the refusals left the guard as it was");
    let weak = k.sealed_schedule_cap(Rights::READ);
    assert_eq!(k.set_task_cspace(&weak, t, &r), Err(CsError::Denied));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_cspace(&auth, 9999, &r), Err(CsError::Invalid));
    assert_eq!(k.set_task_cspace(&auth, t, &c.attenuate(Rights::EMPTY)), Err(CsError::Denied), "a CNode capability with no READ");
}

// ───────────────────────────────────────── SCHED-DOMAIN-1: non-interference needs the partitioned scheduler ─────────────────────────────────────────

/// **The unscheduled kernel is not non-interfering; the status says so and arming makes it unreachable.** Without a partition schedule the dispatcher
/// is the global `schedule_2tier`, which lets one partition's ready set decide what another partition sees. Control: an UNARMED kernel with a task in the
/// kernel partition and one placed in a box is `Unprotected`. Armed: placing a second partition is `Denied` while no schedule is installed (the task stays
/// parked), the legacy spawn path is refused only when it would add a second partition, arming needs the schedule authority and cannot repair an
/// `Unprotected` kernel, and a schedule that separates partitions cannot be reset away.
/// Planted faults: a refusal is dropped / the status always says `Partitioned` / the reset guard is dropped -> this goes RED.
#[test]
fn an_armed_kernel_never_holds_tasks_of_two_partitions_without_a_partition_schedule() {
    use microkernel::DomainIsolation;
    // control: unarmed, two partitions, no schedule = Unprotected, and arming is refused
    let mut c = kernel();
    let (sp, sb) = (c.sealed_spawn_cap(Rights::WRITE), c.sealed_sandbox_cap(Rights::WRITE));
    let _kernel_task = c.spawn();
    assert_eq!(c.domain_isolation(), DomainIsolation::SingleDomain);
    let b = c.spawn_authorized(&sp, true, 1).unwrap();
    assert_eq!(c.place_authorized(&sb, b, P1), Ok(true), "unarmed: nothing refuses");
    assert_eq!(c.domain_isolation(), DomainIsolation::Unprotected, "two partitions and no schedule");
    assert_eq!(c.arm_domain_isolation(&c.sealed_schedule_cap(Rights::WRITE)), Err(SysResult::Invalid), "arming cannot repair it");
    assert!(!c.domain_isolation_armed());
    // RELEASE-1.0.0-FIXFWD-1: the control kernel is finished; dropped here so the scenario never holds more than one default-arena kernel (on the 32 MiB
    // riscv64 / aarch32 image heap, three alive at once ran out: RV64-PANIC alloc.rs:573). The heap is never grown (ARCH-ARENA-1).
    drop(c);

    // armed from SingleDomain
    let mut k = kernel();
    let (sp, sb, sched) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE), k.sealed_schedule_cap(Rights::WRITE));
    // A FOREIGN kernel only lends a schedule capability sealed under another secret; its arena size plays no part, so it takes the named lean arena (RELEASE-1.0.0-FIXFWD-1).
    let other = Kernel::with_secret_and_arena(*b"synt.microkernel.other.kernel.13synt.microkernel.other.kernel.13", SWEEP_ARENA_FRAMES);
    let kt = k.spawn();
    assert_eq!(k.arm_domain_isolation(&other.sealed_schedule_cap(Rights::WRITE)), Err(SysResult::Denied));
    assert_eq!(k.arm_domain_isolation(&k.sealed_spawn_cap(Rights::WRITE)), Err(SysResult::Denied), "the spawn authority is not the schedule authority");
    assert!(!k.domain_isolation_armed());
    assert_eq!(k.arm_domain_isolation(&sched), Ok(()));
    assert!(k.domain_isolation_armed());
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);

    // a second partition without a schedule is refused, the task stays parked
    let b = k.spawn_authorized(&sp, true, 1).expect("a parked task is in no partition yet");
    assert_eq!(k.place_authorized(&sb, b, P1), Err(SysResult::Denied));
    assert!(k.awaiting_placement(b), "the refused placement left it parked");
    assert_eq!(k.place_authorized(&sb, b, KERNEL_ASPACE_ROOT), Ok(true), "the SAME partition is fine");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);
    assert!(k.spawn_authorized(&sp, false, 1).is_ok(), "another kernel-partition task adds no partition");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);

    // with a schedule the kernel is Partitioned and a box may be placed
    let b2 = k.spawn_authorized(&sp, true, 1).unwrap();
    assert_eq!(k.set_partition_schedule_sealed(&sched, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: P1, ticks: 1 }]), SysResult::Ok(2));
    assert_eq!(k.domain_isolation(), DomainIsolation::Partitioned);
    assert_eq!(k.place_authorized(&sb, b2, P1), Ok(true));
    assert_eq!(k.reset_partition_schedule_sealed(&sched), SysResult::Denied, "resetting would leave two partitions on the global scheduler");
    assert_eq!(k.domain_isolation(), DomainIsolation::Partitioned);
    let _ = kt;
}

/// **The legacy spawn path obeys the same rule.** Armed and unscheduled, `spawn()` adds a kernel-partition task only while the kernel is single-domain.
/// Planted fault: `spawn_weighted` ignores the rule -> this goes RED.
#[test]
fn the_legacy_spawn_path_cannot_split_an_armed_unscheduled_kernel() {
    use microkernel::DomainIsolation;
    let mut k = kernel();
    let (sp, sb, sched) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE), k.sealed_schedule_cap(Rights::WRITE));
    let b = k.spawn_authorized(&sp, true, 1).unwrap();
    assert_eq!(k.place_authorized(&sb, b, P1), Ok(true), "the only task, in P1");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);
    assert_eq!(k.arm_domain_isolation(&sched), Ok(()));
    let before = k.task_count();
    assert_eq!(k.spawn(), 0, "a kernel-partition task would be the second partition");
    assert_eq!(k.spawn_authorized(&sp, false, 1), Err(SysResult::Denied));
    assert_eq!(k.task_count(), before, "nothing was created");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);
}

/// Frames a retyped task object is charged: its row and its whole inbox (F6/F7-a2).
const TF: usize = microkernel::TASK_OBJECT_FRAMES;

// ───────────────────────────────────────── B1: tasks and notifications are objects charged to an untyped region ─────────────────────────────────────────

/// **A retyped task or notification is charged, born safe, and refused when the region is full.** Two tasks and a notification out of a 4-frame region
/// leave one frame; asking for two more is `Exhausted` and creates NOTHING. A retyped task starts PARKED and confined (no address space): holding the
/// region is the right to make the object, not to run it; the spawn authority admits it (a forged or wrong authority does not), once.
/// Planted faults: the region is not charged / the task is born unconfined / the authority check is dropped -> this goes RED.
#[test]
fn retyped_tasks_and_notifications_are_charged_born_parked_and_admitted_only_by_the_spawn_authority() {
    let mut k = kernel();
    let ut = k.create_root_untyped_for(2 * TF + 2, 3).unwrap();
    let before = k.task_count();
    let tasks = k.retype(&ut, RetypeKind::Task, 2).expect("two task objects");
    let notif = k.retype(&ut, RetypeKind::Notification, 1).expect("a notification object").remove(0);
    assert_eq!(k.untyped_free_frames(&ut), Some(1), "a task object is charged TASK_OBJECT_FRAMES (its row and its whole inbox), a notification one frame");
    assert_eq!(k.task_count(), before + 2);
    let (t1, t2) = (k.retyped_task_id(&tasks[0]).unwrap(), k.retyped_task_id(&tasks[1]).unwrap());
    assert_ne!(t1, t2);
    let n = k.retyped_notification(&notif).expect("the notification the object holds");
    assert_eq!(k.notification_word(n), Some(0));
    assert_eq!(k.retyped_task_id(&notif), None, "a notification object is not a task");
    assert_eq!(k.retyped_frame_phys(&tasks[0]), None, "and neither is a frame");
    assert!(k.awaiting_placement(t1) && k.requires_sandbox(t1) == Some(true), "born parked and confined");

    assert_eq!(k.retype(&ut, RetypeKind::Task, 2), Err(ObjError::Exhausted), "1 frame left, 2 wanted");
    assert_eq!(k.task_count(), before + 2, "the refused retype created no task");

    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.11synt.microkernel.other.kernel.11");
    assert_eq!(k.admit_task_object(&other.sealed_spawn_cap(Rights::WRITE), t1, false), Err(SysResult::Denied));
    assert_eq!(k.admit_task_object(&k.sealed_spawn_cap(Rights::READ), t1, false), Err(SysResult::Denied));
    assert_eq!(k.admit_task_object(&k.sealed_sandbox_cap(Rights::WRITE), t1, false), Err(SysResult::Denied), "the sandbox authority is not the spawn authority");
    assert!(k.awaiting_placement(t1), "every refusal left it parked");
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    assert_eq!(k.admit_task_object(&auth, t1, false), Ok(()));
    assert!(!k.awaiting_placement(t1) && k.requires_sandbox(t1) == Some(false));
    assert_eq!(k.admit_task_object(&auth, t1, false), Err(SysResult::Invalid), "admitted once");
    assert_eq!(k.admit_task_object(&auth, 9999, false), Err(SysResult::Invalid), "not a retyped task");
    assert_eq!(k.admit_task_object(&auth, t2, true), Ok(()), "a confined verdict leaves it parked for place_authorized");
    assert!(k.awaiting_placement(t2));
    assert!(matches!(k.schedule_2tier(), Dispatch::BestEffort(id) if id == t1), "only the admitted, unconfined task runs");
}

/// **Revoking the region deletes what was made from it.** The tasks are retired (gone from the table, their queued messages bounced), the notification is
/// destroyed (its waiter is woken, its binding dropped, its capabilities die), and the frames are scrubbed and free again.
/// Planted fault: the revoke forgets to retire the task / destroy the notification -> the object survives its region and this goes RED.
#[test]
fn revoking_the_untyped_deletes_the_tasks_and_notifications_made_from_it() {
    let mut k = kernel();
    let ut = k.create_root_untyped_for(TF + 2, 3).unwrap();
    let before = k.task_count();
    let t = k.retype(&ut, RetypeKind::Task, 1).unwrap().remove(0);
    let nobj = k.retype(&ut, RetypeKind::Notification, 1).unwrap().remove(0);
    let (tid, n) = (k.retyped_task_id(&t).unwrap(), k.retyped_notification(&nobj).unwrap());
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    assert_eq!(k.admit_task_object(&auth, tid, false), Ok(()));
    let (wait, task_cap) = (k.sealed_wait_cap(n), k.sealed_task_cap(tid, Rights::WRITE));
    assert_eq!(k.bind_notification(&task_cap, &wait), SysResult::Ok(0));
    assert_eq!(k.bound_notification(tid), Some(n));

    assert_eq!(k.revoke_untyped_step(&ut, 8), Ok(RevokeStep::Done { deleted: 2, work: 4 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.task_count(), before, "the task is retired");
    assert_eq!(k.partition_of(tid), None);
    assert_eq!(k.notification_word(n), None, "the notification is destroyed");
    assert!(matches!(k.wait(tid, &wait), SysResult::Denied | SysResult::Invalid), "its wait capability reaches nothing");
    assert_eq!(k.untyped_free_frames(&ut), Some(TF + 2), "the frames are free again");
    assert_eq!(k.retyped_task_id(&t), None, "the object capabilities are dead too");
    assert_eq!(k.retype(&ut, RetypeKind::Notification, 1).map(|c| c.len()), Ok(1), "and the region can make new objects");
}

/// **Sealing closes the heap creators, and only `retype` makes objects afterwards.** Before the seal everything works as it always did; the seal needs the
/// spawn authority and is one-way; after it `spawn` / `spawn_weighted` / `spawn_rt` and `create_notification` return 0 (never an id), `spawn_authorized` is
/// `Denied`, and creating nothing changes no count; `retype` still makes tasks and notifications.
/// Planted faults: a creator ignores the seal / the seal skips the authority check -> this goes RED.
#[test]
fn sealing_object_creation_leaves_retype_as_the_only_way_to_make_a_task_or_a_notification() {
    let mut k = kernel();
    let ut = k.create_root_untyped(TF + 2).unwrap();
    let legacy = k.spawn();
    let legacy_n = k.create_notification();
    assert!(legacy != 0 && legacy_n != 0 && !k.object_creation_sealed());
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.12synt.microkernel.other.kernel.12");
    assert_eq!(k.seal_object_creation(&other.sealed_spawn_cap(Rights::WRITE)), Err(SysResult::Denied));
    assert_eq!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::READ)), Err(SysResult::Denied));
    assert!(!k.object_creation_sealed(), "a refused seal sealed nothing");
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    assert_eq!(k.seal_object_creation(&auth), Ok(()));
    assert!(k.object_creation_sealed());

    let count = k.task_count();
    assert_eq!(k.spawn(), 0);
    assert_eq!(k.spawn_weighted(3), 0);
    assert_eq!(k.spawn_rt(10, 100), 0);
    assert_eq!(k.create_notification(), 0);
    assert_eq!(k.spawn_authorized(&auth, false, 1), Err(SysResult::Denied));
    assert_eq!(k.spawn_authorized_rt(&auth, false, 10, 100), Err(SysResult::Denied));
    assert_eq!(k.task_count(), count, "nothing was created");
    assert!(k.notification_word(legacy_n).is_some() && k.partition_of(legacy).is_some(), "what existed before the seal is untouched");

    let t = k.retype(&ut, RetypeKind::Task, 1).expect("retype still makes tasks");
    let n = k.retype(&ut, RetypeKind::Notification, 1).expect("and notifications");
    assert_eq!(k.task_count(), count + 1);
    assert!(k.retyped_task_id(&t[0]).is_some() && k.retyped_notification(&n[0]).is_some());
    assert_eq!(k.seal_object_creation(&auth), Ok(()), "sealing twice is harmless; there is no unseal");
}

/// **A retyped task is subject to the same domain rule.** Armed and unscheduled, with a task already in P1, releasing a retyped task as an unconfined
/// (kernel-partition) task would be the second partition and is `Denied`; it stays parked and can still be released for placement (confined).
/// Planted fault: `admit_task_object` skips the rule -> this goes RED.
#[test]
fn an_armed_kernel_refuses_to_admit_a_retyped_task_into_a_second_partition() {
    use microkernel::DomainIsolation;
    let mut k = kernel();
    let ut = k.create_root_untyped(TF + 2).unwrap();
    let (sp, sb, sched) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE), k.sealed_schedule_cap(Rights::WRITE));
    let b = k.spawn_authorized(&sp, true, 1).unwrap();
    assert_eq!(k.place_authorized(&sb, b, P1), Ok(true));
    assert_eq!(k.arm_domain_isolation(&sched), Ok(()));
    let t = k.retype(&ut, RetypeKind::Task, 1).unwrap().remove(0);
    let tid = k.retyped_task_id(&t).unwrap();
    assert_eq!(k.admit_task_object(&sp, tid, false), Err(SysResult::Denied), "an unconfined task would be the second partition");
    assert!(k.awaiting_placement(tid), "refused, so still parked");
    assert_eq!(k.admit_task_object(&sp, tid, true), Ok(()), "a confined verdict leaves it parked for placement");
    assert_eq!(k.place_authorized(&sb, tid, P1), Ok(true), "into the existing partition");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);
}

// ───────────────────────────────────────── B-INVOKE: invocations by pointer, and one revoke over the slot tree ─────────────────────────────────────────

use microkernel::SlotRetypeError;

/// Frames a CNode of `bits` bits is charged: EVERY slot is charged full since F6/F7 gap 6 (`cnode_frames`), not the one frame the empty slots used to cost.
fn cn(bits: u8) -> usize {
    microkernel::cnode_frames(bits).expect("a size")
}

/// What the two CNodes of `invoke_world` (16 and 8 slots) cost beyond the one frame each they cost before every slot was charged full. A region that pins a frame count is enlarged by
/// exactly this, so every count it pins holds unchanged and says what it always said.
fn extra_rd() -> usize {
    cn(4) + cn(3) - 2
}

/// A task `t` with a CSpace of 16 slots (pointer depth 4): slot 0 holds the root untyped region (all rights), slot 1 a destination CNode `D` of 8 slots
/// (READ|WRITE). D's own slots are reached with 7 bits: `(1 << 3) | i`. The region has 16 frames after the two CNodes took theirs (`extra_rd` more than 16 before them).
fn invoke_world() -> (Kernel, SealedCap, SealedCap, SealedCap, u64) {
    invoke_world_n(0)
}

/// `invoke_world` with `room` more frames in the region: a test that retypes a Task (TF frames, `TASK_OBJECT_FRAMES`: its row, reply slot and whole inbox ring in frames) enlarges the region by exactly TF, so the 14 frames the
/// other objects were counted against are still there and every count it pins says what it always said (IPC-INFRAME3: TF grew past what the 14-frame region could hold).
fn invoke_world_n(room: usize) -> (Kernel, SealedCap, SealedCap, SealedCap, u64) {
    invoke_world_in(kernel(), room)
}

fn invoke_world_in(mut k: Kernel, room: usize) -> (Kernel, SealedCap, SealedCap, SealedCap, u64) {
    let t = k.spawn();
    let ut = k.create_root_untyped_for(16 + extra_rd() + room, microkernel::HEADERS_PER_FRAME - 1).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    (k, ut, r, d, t)
}

/// The pointer for slot `i` of D, reached through the root's slot 1 (4 bits) then D's 3-bit index.
const fn in_d(i: u64) -> u64 {
    (1 << 3) | i
}

/// **RETYPE by pointer** installs one capability per object in the destination CNode, as CHILDREN of the untyped's capability, and is atomic. A frame, a
/// task and a notification get the capability of their own kind. Refusals: a range past the CNode, an occupied slot, a region that is too small, an untyped
/// capability without WRITE, a destination that does not hold a CNode capability, an empty slot, a pointer that does not resolve: each creates NOTHING.
/// Planted faults: the new capabilities are not children of the untyped's / a refusal still creates the objects / the WRITE check is dropped -> this goes RED.
#[test]
fn retype_by_pointer_installs_child_capabilities_of_the_untyped_slot_and_refuses_atomically() {
    let (mut k, ut, r, d, t) = invoke_world_n(TF);
    assert_eq!(k.untyped_free_frames(&ut), Some(14 + TF));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 3, (1, 4), 0), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(11 + TF));
    for i in 0..3u64 {
        let v = k.cs_lookup(t, in_d(i), 7).unwrap().expect("a capability was installed");
        assert_eq!((v.kind, v.rights.contains(Rights::MAP)), (ObjKind::Memory, true));
        assert_eq!(v.parent.map(|p| p.1), Some(0), "a child of the untyped's capability in root slot 0");
    }
    let root_view = k.cs_lookup(t, 0, 4).unwrap().unwrap();
    assert_eq!(root_view.children.len(), 3, "the three frames (the CNode capability in slot 1 was installed at boot, not derived)");

    // a task and a notification get a capability of their own kind
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Task, 1, (1, 4), 3), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 4), Ok(()));
    let (tv, nv) = (k.cs_lookup(t, in_d(3), 7).unwrap().unwrap(), k.cs_lookup(t, in_d(4), 7).unwrap().unwrap());
    assert_eq!((tv.kind, nv.kind), (ObjKind::Task, ObjKind::Notification));
    assert!(k.awaiting_placement(tv.object), "the retyped task is born parked");
    assert_eq!(k.notification_word(nv.object), Some(0));
    assert_eq!(k.untyped_free_frames(&ut), Some(14 - 3 - 1));

    // refusals create nothing
    let (free, tasks) = (k.untyped_free_frames(&ut), k.task_count());
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 2, (1, 4), 4), Err(SlotRetypeError::Cs(CsError::Occupied)), "slot 4 is taken");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 2, (1, 4), 7), Err(SlotRetypeError::Cs(CsError::Range)), "7 and 8: past the CNode");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, usize::MAX, (1, 4), 5), Err(SlotRetypeError::Cs(CsError::Range)));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Untyped { frames: 100 }, 1, (1, 4), 5), Err(SlotRetypeError::Obj(ObjError::Exhausted)));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 3, (1, 4), 5), Ok(()), "control: the same call at a free place works");
    assert_eq!(k.untyped_free_frames(&ut), Some(free.unwrap() - 3), "only the control call consumed frames");
    assert_eq!(k.task_count(), tasks);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 0, (1, 4), 7), Err(SlotRetypeError::Obj(ObjError::Invalid)));
    assert_eq!(k.cs_retype(t, (9, 4), RetypeKind::Frame, 1, (1, 4), 7), Err(SlotRetypeError::Cs(CsError::Empty)));
    assert_eq!(k.cs_retype(t, (0, 0), RetypeKind::Frame, 1, (1, 4), 7), Err(SlotRetypeError::Cs(CsError::Lookup(LookupFault::BadDepth))));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (9, 4), 7), Err(SlotRetypeError::Cs(CsError::Empty)), "an empty destination slot");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (0, 4), 7), Err(SlotRetypeError::Cs(CsError::Denied)), "slot 0 holds the region, not a CNode");
    // an untyped capability that cannot write: refused at a FREE destination slot (so a missing WRITE check would SUCCEED here, not fail some other way), and nothing is charged
    assert_eq!(k.cs_delete(t, (in_d(7), 7)), Ok(()), "make room: the newest frame");
    // a READ-only untyped capability, installed directly: the region already has children (the two CNodes), and a copy of an untyped with children is refused (ISABELLE-AUDIT-RULINGS-1, derive_ids)
    assert_eq!(k.cnode_install_initial(&k.sealed_schedule_cap(Rights::WRITE), &r, 2, ObjKind::Memory, ut.object(), Rights::READ, 0), Ok(()));
    let (free_now, tasks_now) = (k.untyped_free_frames(&ut), k.task_count());
    assert_eq!(k.cs_retype(t, (2, 4), RetypeKind::Frame, 1, (1, 4), 7), Err(SlotRetypeError::Cs(CsError::Denied)));
    assert!(k.cs_lookup(t, in_d(7), 7).unwrap().is_none(), "no capability was installed");
    assert_eq!(k.untyped_free_frames(&ut), free_now, "nothing was charged");
    assert_eq!(k.task_count(), tasks_now);
    // a frame is not an untyped
    assert_eq!(k.cs_retype(t, (in_d(0), 7), RetypeKind::Frame, 1, (1, 4), 7), Err(SlotRetypeError::Obj(ObjError::Invalid)), "a frame is not an untyped");
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));
    let _ = d;
}

/// **The last capability to an object destroys it.** A copy keeps the object alive; deleting the last capability destroys it, and a destroyed CNode takes the
/// capabilities inside it down too (so the object they held can die in the same cascade). The region's watermark falls when the NEWEST objects die: an
/// object that dies in the middle leaves its frames accounted (a tombstone) until everything after it is gone.
/// Planted faults: the destroy on the last capability is dropped / a copy is not counted / the tombstone reclaim is dropped -> this goes RED.
#[test]
fn the_last_capability_to_an_object_destroys_it_and_the_watermark_falls_when_the_newest_objects_die() {
    let (mut k, ut, _r, _d, t) = invoke_world();
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 0), Ok(()));
    let n = k.cs_lookup(t, in_d(0), 7).unwrap().unwrap().object;
    assert_eq!(k.cs_copy(t, (in_d(1), 7), (in_d(0), 7), Rights::ALL), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(13));
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    assert_eq!(k.notification_word(n), Some(0), "a copy still keeps it alive");
    assert_eq!(k.cs_delete(t, (in_d(1), 7)), Ok(()));
    assert_eq!(k.notification_word(n), None, "the last capability went: the notification is destroyed");
    assert_eq!(k.untyped_free_frames(&ut), Some(14), "it was the newest object, so its frame is free again");

    // out of order: three frames, the middle one dies first
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 3, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_delete(t, (in_d(1), 7)), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(11), "a tombstone in the middle keeps its frame accounted");
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(11), "the newest is still alive");
    assert_eq!(k.cs_delete(t, (in_d(2), 7)), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(14), "the newest died: it and the tombstones before it are reclaimed");
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));

    // a destroyed CNode takes its capabilities with it: the notification inside dies in the same cascade
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 2 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (in_d(0), 7), 0), Ok(()));
    let inner = k.cs_lookup(t, in_d(0) << 2, 9).unwrap().expect("the notification capability inside the born CNode");
    assert_eq!(inner.kind, ObjKind::Notification);
    assert!(k.notification_word(inner.object).is_some());
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "the CNode's last capability");
    assert_eq!(k.notification_word(inner.object), None, "the CNode went, so the last capability to the notification went, so it is destroyed");
    assert_eq!(k.untyped_free_frames(&ut), Some(14));
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));
}

/// **MAP by pointer** obeys every rule of the sealed `map_frame` (MAP right, WRITE for a writable page, W^X, an occupied address, an exec mapping needs the
/// authority), a capability of another kind maps nothing, and the mapping dies with the LAST capability to the frame: no page table points at memory that
/// was destroyed.
/// Planted faults: the MAP right is not required / the mapping outlives the frame / the WRITE right is not checked -> this goes RED.
#[test]
fn map_frame_by_pointer_obeys_the_same_rules_and_the_mapping_dies_with_the_last_capability() {
    const VA: u64 = 0x5000_0000;
    const VB: u64 = 0x5000_1000;
    let (mut k, ut, _r, _d, t) = invoke_world();
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 5), Ok(()));
    assert_eq!(k.cs_map_frame(t, in_d(0), 7, t, VA, true, true, None), Err(MapError::WriteXorExecute));
    assert!(k.translate(t, VA).0.is_none());
    assert_eq!(k.cs_map_frame(t, in_d(0), 7, t, VA, false, true, None), Err(MapError::Denied), "an executable mapping needs the authority");
    assert_eq!(k.cs_map_frame(t, in_d(0), 7, t, VA, true, false, None), Ok(()));
    assert!(k.translate(t, VA).0.is_some());
    assert_eq!(k.cs_map_frame(t, in_d(0), 7, t, VA, true, false, None), Err(MapError::Occupied));
    // copies with fewer rights
    assert_eq!(k.cs_copy(t, (in_d(1), 7), (in_d(0), 7), Rights::READ.union(Rights::WRITE)), Ok(()), "no MAP");
    assert_eq!(k.cs_copy(t, (in_d(2), 7), (in_d(0), 7), Rights::READ.union(Rights::MAP)), Ok(()), "no WRITE");
    assert_eq!(k.cs_map_frame(t, in_d(1), 7, t, VB, false, false, None), Err(MapError::Denied));
    assert_eq!(k.cs_map_frame(t, in_d(2), 7, t, VB, true, false, None), Err(MapError::Denied));
    assert!(k.translate(t, VB).0.is_none(), "every refusal mapped nothing");
    assert_eq!(k.cs_map_frame(t, in_d(2), 7, t, VB, false, false, None), Ok(()));
    // other kinds and other slots map nothing
    assert_eq!(k.cs_map_frame(t, in_d(5), 7, t, VB + 0x1000, false, false, None), Err(MapError::Denied), "a notification capability");
    assert_eq!(k.cs_map_frame(t, 0, 4, t, VB + 0x1000, false, false, None), Err(MapError::Invalid), "an untyped is not a frame");
    assert_eq!(k.cs_map_frame(t, in_d(7), 7, t, VB + 0x1000, false, false, None), Err(MapError::Denied), "an empty slot");
    // the mapping lives as long as ANY capability to the frame
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()));
    assert_eq!(k.cs_delete(t, (in_d(1), 7)), Ok(()));
    assert!(k.translate(t, VA).0.is_some() && k.translate(t, VB).0.is_some(), "a capability remains");
    assert_eq!(k.cs_delete(t, (in_d(2), 7)), Ok(()));
    assert!(k.translate(t, VA).0.is_none() && k.translate(t, VB).0.is_none(), "the last capability went: no page table points at the frame");
    assert_eq!(k.cs_map_frame(t, in_d(0), 7, t, VA, false, false, None), Err(MapError::Denied), "the capability is gone");
    assert_eq!(k.untyped_free_frames(&ut), Some(12), "the frame died before the notification made after it: a tombstone keeps its frame accounted");
    assert_eq!(k.cs_delete(t, (in_d(5), 7)), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(14), "the newest died: both are reclaimed");
    assert_eq!(k.cspace_invariants(), Ok(()));
}

/// **SIGNAL by pointer**: a notification capability with WRITE and a badge raises the badge; an unbadged capability signals nothing (`Denied`), the badge is set
/// once (minting a notification capability is allowed, as for an endpoint), a read-only capability, a capability of another kind and an empty slot are `Denied`,
/// and a destroyed notification cannot be signalled.
/// Planted faults: the WRITE right is not checked / the badge is not ORed in / minting a badge on a notification is refused -> this goes RED.
#[test]
fn signal_by_pointer_raises_the_badge_of_the_capability_found() {
    let (mut k, ut, _r, _d, t) = invoke_world();
    let waiter = k.spawn();
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 0), Ok(()));
    let n = k.cs_lookup(t, in_d(0), 7).unwrap().unwrap().object;
    assert_eq!(k.cs_signal(t, in_d(0), 7), SysResult::Denied, "unbadged: nothing to raise");
    assert_eq!(k.cs_mint(t, (in_d(1), 7), (in_d(0), 7), Rights::ALL, 0b0101), Ok(()));
    assert_eq!(k.cs_mint(t, (in_d(2), 7), (in_d(1), 7), Rights::ALL, 0b1000), Err(CsError::Invalid), "a badge is set once");
    assert_eq!(k.cs_mint(t, (in_d(2), 7), (in_d(0), 7), Rights::ALL, 0b0010), Ok(()));
    assert_eq!(k.cs_signal(t, in_d(1), 7), SysResult::Ok(0));
    assert_eq!(k.cs_signal(t, in_d(2), 7), SysResult::Ok(0));
    assert_eq!(k.notification_word(n), Some(0b0111), "the badges were ORed");
    assert_eq!(k.wait(waiter, &k.sealed_wait_cap(n)), SysResult::Ok(0b0111));
    // refusals
    assert_eq!(k.cs_copy(t, (in_d(3), 7), (in_d(1), 7), Rights::READ), Ok(()));
    assert_eq!(k.cs_signal(t, in_d(3), 7), SysResult::Denied, "no WRITE");
    assert_eq!(k.cs_signal(t, in_d(6), 7), SysResult::Denied, "an empty slot");
    assert_eq!(k.cs_signal(t, 0, 4), SysResult::Denied, "an untyped capability is not a notification");
    assert_eq!(k.cs_signal(waiter, in_d(1), 7), SysResult::Denied, "a task with no CSpace names nothing");
    assert_eq!(k.notification_word(n), Some(0), "none of the refusals raised anything");
    // destroyed
    for i in [0u64, 1, 2, 3] {
        assert_eq!(k.cs_delete(t, (in_d(i), 7)), Ok(()));
    }
    assert_eq!(k.notification_word(n), None);
    assert_eq!(k.cs_signal(t, in_d(1), 7), SysResult::Denied);
    assert_eq!(k.untyped_free_frames(&ut), Some(14));
}

/// **CALL by pointer**: the call carries the badge of the endpoint capability found, is answered normally, and is refused (`Denied`, nothing queued) for a
/// capability without WRITE, a capability of another kind, an empty slot, or a task with no CSpace.
/// Planted faults: the badge is dropped / the WRITE right is not checked -> this goes RED.
#[test]
fn call_by_pointer_carries_the_badge_of_the_capability_found() {
    let (mut k, _ut, _r, d, t) = invoke_world();
    let (srv, other) = (k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &d, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    assert_eq!(k.cs_mint(t, (in_d(1), 7), (in_d(0), 7), Rights::ALL, 42), Ok(()));
    assert_eq!(k.cs_copy(t, (in_d(2), 7), (in_d(1), 7), Rights::READ), Ok(()));
    assert_eq!(k.cs_call(t, in_d(2), 7, 5, &[]), SysResult::Denied, "no WRITE");
    assert_eq!(k.cs_call(t, in_d(5), 7, 5, &[]), SysResult::Denied, "an empty slot");
    assert_eq!(k.cs_call(t, 0, 4, 5, &[]), SysResult::Denied, "an untyped is not an endpoint");
    assert_eq!(k.cs_call(other, in_d(1), 7, 5, &[]), SysResult::Denied, "a task with no CSpace names nothing");
    assert!(!k.is_waiting_reply(t) && !k.is_waiting_reply(other), "no refusal blocked anyone");
    assert_eq!(k.cs_call(t, in_d(1), 7, 5, &[]), SysResult::Ok(0));
    assert!(k.is_waiting_reply(t));
    let (badge, reply) = match k.receive(srv, &own_ep(&k, srv)) {
        Ok(Received::BadgedCall { badge, from, msg, reply, .. }) => {
            assert_eq!((from, msg), (t, 5));
            (badge, reply)
        }
        other => panic!("expected a badged call, got {other:?}"),
    };
    assert_eq!(badge, 42, "the badge of the slot capability");
    assert_eq!(k.reply(srv, &reply, 6, &[]), SysResult::Ok(0));
    assert_eq!(k.take_call_result(t), Some(CallResult::Replied { msg: 6, caps: [].into() }));
}

/// **ONE REVOKE over the slot tree destroys what was made from the region**, a few at a time. Revoking the untyped's capability by pointer deletes every
/// capability derived from it (deepest first, `budget` per call), and the last capability to each object destroys it: frames, a task, a notification, a CNode,
/// a sub-region and what was made from the sub-region. Deleting the last capability to a region that still has live objects is refused (revoke first). The
/// region's own capability survives and can retype again, and the watermark is back where it was.
/// Planted faults: revoke leaves the objects alive / the budget is ignored / the refusal to delete a populated region is dropped -> this goes RED.
#[test]
fn revoking_the_untyped_capability_by_pointer_destroys_what_was_made_from_it_a_few_at_a_time() {
    let (mut k, ut, _r, _d, t) = invoke_world_n(TF);
    let tasks = k.task_count();
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 3, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Task, 1, (1, 4), 3), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 4), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 2 }, 1, (1, 4), 5), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Untyped { frames: 4 }, 1, (1, 4), 6), Ok(()));
    assert_eq!(k.cs_retype(t, (in_d(6), 7), RetypeKind::Frame, 2, (1, 4), 7), Err(SlotRetypeError::Cs(CsError::Range)), "7 and 8");
    assert_eq!(k.cs_retype(t, (in_d(6), 7), RetypeKind::Frame, 1, (1, 4), 7), Ok(()), "a frame made from the sub-region, a child of the sub-region's capability");
    let (tid, n) = (k.cs_lookup(t, in_d(3), 7).unwrap().unwrap().object, k.cs_lookup(t, in_d(4), 7).unwrap().unwrap().object);
    assert_eq!(k.task_count(), tasks + 1);
    assert_eq!(k.untyped_free_frames(&ut), Some(14 - 3 - 1 - 1 - 4));
    // a copy in another CNode, for the cascade
    assert_eq!(k.cs_copy(t, (2, 4), (in_d(0), 7), Rights::ALL), Ok(()));

    // the sub-region's only capability cannot be deleted while it has a live object
    assert_eq!(k.cs_delete(t, (in_d(6), 7)), Err(CsError::Invalid), "revoke first");
    assert!(k.cs_lookup(t, in_d(6), 7).unwrap().is_some());

    // revoke, two capabilities per call: it takes several calls and ends Done
    let mut calls = 0;
    loop {
        calls += 1;
        match k.cs_revoke_step(t, (0, 4), 2) {
            Ok(RevokeStep::More { remaining, .. }) => {
                assert!(remaining > 0);
                assert_eq!(k.cspace_invariants(), Ok(()), "consistent between steps");
                assert_eq!(k.untyped_invariants(), Ok(()), "consistent between steps");
            }
            Ok(RevokeStep::Done { .. }) => break,
            other => panic!("unexpected {other:?}"),
        }
        assert!(calls < 20);
    }
    assert!(calls >= 3, "a budget of 2 over nine capabilities and a copy is several calls ({calls})");
    for i in 0..8u64 {
        assert!(k.cs_lookup(t, in_d(i), 7).unwrap().is_none(), "slot {i} of the destination CNode is empty again");
    }
    assert!(k.cs_lookup(t, 2, 4).unwrap().is_none(), "and so is the copy");
    assert_eq!(k.task_count(), tasks, "the task was retired");
    assert_eq!(k.partition_of(tid), None);
    assert_eq!(k.notification_word(n), None);
    assert_eq!(k.untyped_free_frames(&ut), Some(14 + TF), "the watermark is back");
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));
    assert!(k.cs_lookup(t, 0, 4).unwrap().is_some(), "the region's own capability stays");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0), Ok(()), "and can make objects again");
}

/// **Revoking the region by its SEALED capability reaches the slot tree too**: every capability in a slot that names an object made from the region goes
/// with the object, so no slot holds a capability for destroyed memory. The CNodes here are made from a DIFFERENT region, so they survive the revoke and the
/// capabilities in them must be withdrawn by it (not merely die with their CNode).
/// Planted fault: the sealed revoke leaves the slot capabilities behind -> this goes RED (the cross-check of the two trees).
#[test]
fn the_sealed_revoke_withdraws_the_slot_capabilities_of_the_objects_it_destroys() {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped_for(8, 3).unwrap();
    let hold = k.create_root_untyped_for(4 + extra_rd(), 2).unwrap();
    let r = k.retype(&hold, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&hold, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 2, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 2), Ok(()));
    let n = k.cs_lookup(t, in_d(2), 7).unwrap().unwrap().object;
    assert_eq!(k.cnode_dump(&d).unwrap().iter().flatten().count(), 3);
    assert_eq!(k.revoke_untyped_step(&ut, 100), Ok(RevokeStep::Done { deleted: 3, work: 6 }), "two frames and a notification"); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.notification_word(n), None);
    for i in 0..3u64 {
        assert!(k.cs_lookup(t, in_d(i), 7).unwrap().is_none(), "slot {i} of D (a CNode of another region) holds nothing for destroyed memory");
    }
    assert_eq!(k.cspace_invariants(), Ok(()), "no slot names a destroyed object, and the reference counts agree");
    assert_eq!(k.untyped_invariants(), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(8));
}

/// **Every short operation sequence on the slot tree keeps both trees consistent, and a full revoke returns everything.** 16 operations (retype a frame, a
/// notification, a sub-region and a frame from the sub-region by pointer; copy; delete the first, second, fourth and copied capabilities; a one-capability
/// revoke step; a mapping; a CNode, a notification inside it, a one-unit destroy step, deleting the CNode's capability) in every order up to length 5 (1,048,576 sequences). After EVERY operation both audits hold (the slot tree: every capability's
/// object is alive and the reference counts agree; the untyped tree: the children still tile the watermark), and at the end of each sequence a budgeted revoke
/// of the region's capability runs to `Done` and leaves every slot empty and every frame free.
/// Planted faults: the last-capability destroy / the tombstone reclaim / the refcount of a copy / the unmap on destroy are dropped -> this goes RED.
#[test]
fn every_short_sequence_on_the_slot_tree_keeps_both_trees_consistent_and_a_full_revoke_returns_everything() {
    const LEN: usize = 5;
    const OPS: usize = 16;
    let total = sweep_slot_tree(LEN, all_cores(), LEAN_SLOT_TREE);
    let (lo, hi) = slot_slice(OPS);
    assert_eq!(total, ((hi - lo) as u64) * (OPS as u64).pow(LEN as u32 - 1), "the slice this image runs");
}

/// The slot-tree sweep over every sequence of length `len` (16 operations, the first operation the most significant digit, as the odometer it replaces counted) on `threads` shards:
/// the number of sequences checked.
fn sweep_slot_tree(len: usize, threads: usize, lean: bool) -> u64 {
    const OPS: usize = 16;
    const VA: u64 = 0x6000_0000;
    // ARM-SLOTTREE-SHARD-1: an image row may run one slice of the sequence space (cut by first-operation digit); the host and an unsharded image run it all
    let block = OPS.pow(len as u32 - 1);
    let (lo, hi) = slot_slice(OPS);
    let (base, count) = (lo * block, (hi - lo) * block);
    let tallies = sharded::<u64>(count, threads, |m, tally| {
        let n = base + m;
        // the digits of `n`, most significant first: the odometer's order
        let seq: Vec<usize> = (0..len).map(|i| (n / OPS.pow((len - 1 - i) as u32)) % OPS).collect();
        let (mut k, ut, _r, _d, t) = invoke_world_in(sweep_kernel(lean), 0);
        for (step, &op) in seq.iter().enumerate() {
            let _ = match op {
                0 => k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0).is_ok(),
                1 => k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 1).is_ok(),
                2 => k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 2).is_ok(),
                3 => k.cs_retype(t, (0, 4), RetypeKind::Untyped { frames: 2 }, 1, (1, 4), 3).is_ok(),
                4 => k.cs_retype(t, (in_d(3), 7), RetypeKind::Frame, 1, (1, 4), 4).is_ok(),
                5 => k.cs_copy(t, (in_d(5), 7), (in_d(0), 7), Rights::ALL).is_ok(),
                6 => k.cs_delete(t, (in_d(0), 7)).is_ok(),
                7 => k.cs_delete(t, (in_d(3), 7)).is_ok(),
                8 => k.cs_delete(t, (in_d(5), 7)).is_ok(),
                9 => k.cs_revoke_step(t, (0, 4), 1).is_ok(),
                10 => k.cs_map_frame(t, in_d(0), 7, t, VA, true, false, None).is_ok(),
                11 => k.cs_delete(t, (in_d(1), 7)).is_ok(),
                12 => k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 1 }, 1, (1, 4), 6).is_ok(),
                13 => k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (in_d(6), 7), 0).is_ok(),
                14 => k.destroy_step(1).is_ok(),
                _ => k.cs_delete(t, (in_d(6), 7)).is_ok(),
            };
            assert_eq!(k.cspace_invariants(), Ok(()), "sequence {seq:?} step {step}: slot tree");
            assert_eq!(k.untyped_invariants(), Ok(()), "sequence {seq:?} step {step}: untyped tree");
        }
        // a full revoke returns everything
        let mut guard = 0;
        loop {
            guard += 1;
            assert!(guard < 1000, "sequence {seq:?}: the revoke did not finish");
            match k.cs_revoke_step(t, (0, 4), 1) {
                Ok(RevokeStep::Done { .. }) => break,
                Ok(RevokeStep::More { .. }) => {}
                other => panic!("sequence {seq:?}: revoke gave {other:?}"),
            }
        }
        assert_eq!(k.pending_destruction(), 0, "sequence {seq:?}: destruction still queued after a full revoke");
        for i in 0..8u64 {
            assert!(k.cs_lookup(t, in_d(i), 7).unwrap().is_none(), "sequence {seq:?}: slot {i} not empty after a full revoke");
        }
        assert_eq!(k.untyped_free_frames(&ut), Some(14), "sequence {seq:?}: frames not returned");
        assert!(k.translate(t, VA).0.is_none(), "sequence {seq:?}: a mapping outlived its frame");
        *tally += 1;
    });
    tallies.iter().sum()
}

// SYNTHYRION-HOST-ONLY: compares one-thread runs with 8-, 7- and 16-shard runs (std::thread on the host); on bare metal `sharded` is the same one-core loop for every thread count, so this scenario would only repeat the sweeps and add image time
/// **SUITE-SPEED-2: the sharded sweeps on the lean arena equal the serial sweeps on the default arena, counter for counter.** Each exhaustive sweep above runs here to a reduced depth twice: one
/// thread on the default model arena (the sweep exactly as it was before the change) and 8 shards on the lean arena (as the full test runs it); every counter must be identical. Equal counters
/// mean the same sequences took the same branches (the counters include the skipped and the successful operations), and each sweep's own assertions held on both. Planted fault: a shard
/// boundary that drops or repeats a sequence changes a counter (and `sharded` refuses it by name); a lean arena too small for a world fails its own retype assertions -> RED.
#[test]
fn the_sharded_lean_sweeps_equal_the_serial_default_arena_sweeps() {
    assert_eq!(sweep_windows(3, 1, false), sweep_windows(3, 8, true), "windows");
    assert_eq!(sweep_badges(4, 1, false), sweep_badges(4, 8, true), "badges");
    assert_eq!(sweep_replyrecv(4, 1, false), sweep_replyrecv(4, 8, true), "reply-recv");
    assert_eq!(sweep_dispatch(3, 1, false), sweep_dispatch(3, 8, true), "priority dispatch");
    assert_eq!(sweep_wx(3, 1, false), sweep_wx(3, 8, true), "W^X");
    assert_eq!(sweep_slot_tree(3, 1, false), sweep_slot_tree(3, 8, true), "slot tree");
    // and a shard count that does not divide the space, or exceeds it
    assert_eq!(sweep_windows(2, 1, true), sweep_windows(2, 7, true), "windows, 7 shards");
    assert_eq!(sweep_slot_tree(1, 1, true), sweep_slot_tree(1, 16, true), "slot tree, more shards than sequences needs");
}

// SYNTHYRION-HOST-ONLY: runs the whole slot-tree sweep twice on host threads with std::time and a SHA-512 (synthyrion_kcrypto) and panics on purpose to prove a too-small arena is caught; about 40 minutes, so ignored by default and run by the nightly roll call, never on an image
/// **RV64-SCEN95-LEAN-1: the slot-tree sweep BEHAVES the same on the lean model arena as on the default one, at the image's depth.** The bare-metal images run scenario 95 on the lean arena
/// (`LEAN_SLOT_TREE`) because building a default-arena kernel per sequence (about 3 ms against 0.23 ms) dominated its 1,048,576 sequences on TCG. That is only sound while the lean arena changes NO
/// behaviour, so this test keeps it enforced: for every sequence it records each operation's result (ok or refused, with the error), the invariants after each step and the slot tree's whole
/// state before and after the full revoke, hashes that per sequence with SHA-512, and folds the hashes in sequence order into ONE SHA-512 per arena. At depth 5 (all 1,048,576 sequences) the two
/// digests, the number of operations and the number of refused operations must be IDENTICAL, and both sweeps passed their own assertions. A COUNT of sequences could never fail (it is 16^5 whatever
/// the arena does); the digest can: a lean arena of `MIN_MODEL_ARENA_FRAMES + 16` frames (27) is too small for some retype that the default arena allows, and at depth 3 its refused count and its
/// digest DIFFER (6,826 refused against 6,782), which this test requires, so the digest is known able to fail. First measured 2026-11-21: identical digest at depth 5, 2,856,928 of 5,242,880
/// operations refused on both, default arena 1,376 s and lean 902 s on 16 threads. If a kernel change ever makes the lean arena diverge, the nightly turns RED here.
#[test]
#[ignore = "about 40 minutes: depth 5 (1,048,576 sequences) on both arenas; run by the nightly roll call (proofs/arena_equality.sh), never on an image"]
fn the_slot_tree_sweep_on_the_lean_arena_behaves_exactly_as_on_the_default_arena() {
    use synthyrion_kcrypto::sha512::Sha512Hasher;
    type Rec = Vec<(usize, [u8; 64], u32, u32)>;

    /// The slot-tree sweep of `sweep_slot_tree`, instrumented. Returns (digest, operations run, operations refused, sequences).
    fn digest_sweep(len: usize, threads: usize, arena: Option<usize>) -> ([u8; 64], u64, u64, u64) {
        const OPS: usize = 16;
        const VA: u64 = 0x6000_0000;
        let count = OPS.pow(len as u32);
        let tallies = sharded::<Rec>(count, threads, |n, tally| {
            let seq: Vec<usize> = (0..len).map(|i| (n / OPS.pow((len - 1 - i) as u32)) % OPS).collect();
            let kern = match arena {
                Some(frames) => Kernel::with_secret_and_arena(*b"synt.microkernel.sel4equiv.test1synt.microkernel.sel4equiv.test1", frames),
                None => kernel(),
            };
            let (mut k, ut, _r, _d, t) = invoke_world_in(kern, 0);
            let mut rec = String::new();
            let (mut ran, mut refused) = (0u32, 0u32);
            for &op in seq.iter() {
                let res: String = match op {
                    0 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0)),
                    1 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 1)),
                    2 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 2)),
                    3 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::Untyped { frames: 2 }, 1, (1, 4), 3)),
                    4 => format!("{:?}", k.cs_retype(t, (in_d(3), 7), RetypeKind::Frame, 1, (1, 4), 4)),
                    5 => format!("{:?}", k.cs_copy(t, (in_d(5), 7), (in_d(0), 7), Rights::ALL)),
                    6 => format!("{:?}", k.cs_delete(t, (in_d(0), 7))),
                    7 => format!("{:?}", k.cs_delete(t, (in_d(3), 7))),
                    8 => format!("{:?}", k.cs_delete(t, (in_d(5), 7))),
                    9 => format!("{:?}", k.cs_revoke_step(t, (0, 4), 1)),
                    10 => format!("{:?}", k.cs_map_frame(t, in_d(0), 7, t, VA, true, false, None)),
                    11 => format!("{:?}", k.cs_delete(t, (in_d(1), 7))),
                    12 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 1 }, 1, (1, 4), 6)),
                    13 => format!("{:?}", k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (in_d(6), 7), 0)),
                    14 => format!("{:?}", k.destroy_step(1)),
                    _ => format!("{:?}", k.cs_delete(t, (in_d(6), 7))),
                };
                ran += 1;
                if res.starts_with("Err") {
                    refused += 1;
                }
                rec.push_str(&res);
                rec.push('|');
                rec.push_str(&format!("{:?}{:?}", k.cspace_invariants(), k.untyped_invariants()));
                rec.push('|');
            }
            for i in 0..8u64 {
                rec.push_str(&format!("{:?};", k.cs_lookup(t, in_d(i), 7)));
            }
            rec.push_str(&format!("free={:?} pending={} mapped={}|", k.untyped_free_frames(&ut), k.pending_destruction(), k.translate(t, VA).0.is_some()));
            let mut guard = 0;
            loop {
                guard += 1;
                assert!(guard < 1000, "the revoke did not finish");
                let r = k.cs_revoke_step(t, (0, 4), 1);
                rec.push_str(&format!("{r:?},"));
                match r {
                    Ok(RevokeStep::Done { .. }) => break,
                    Ok(RevokeStep::More { .. }) => {}
                    other => panic!("revoke gave {other:?}"),
                }
            }
            for i in 0..8u64 {
                rec.push_str(&format!("{:?};", k.cs_lookup(t, in_d(i), 7)));
            }
            rec.push_str(&format!("free={:?} pending={} mapped={} inv={:?}{:?}", k.untyped_free_frames(&ut), k.pending_destruction(), k.translate(t, VA).0.is_some(), k.cspace_invariants(), k.untyped_invariants()));
            let mut h = Sha512Hasher::new();
            h.update(rec.as_bytes());
            tally.push((n, h.finalize(), ran, refused));
        });
        let mut all: Rec = tallies.into_iter().flatten().collect();
        all.sort_by_key(|e| e.0);
        let mut fold = Sha512Hasher::new();
        let (mut ops, mut refused) = (0u64, 0u64);
        for (n, d, r, x) in &all {
            fold.update(&(*n as u64).to_le_bytes());
            fold.update(d);
            ops += u64::from(*r);
            refused += u64::from(*x);
        }
        (fold.finalize(), ops, refused, all.len() as u64)
    }
    fn hex(d: &[u8; 64]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    let cores = all_cores();
    let started = std::time::Instant::now();
    // the image depth is 5; `SYNTHYRION_ARENA_EQ_DEPTH` lowers it for a plant run only (the plant of this test would otherwise cost the whole 40 minutes before it fails)
    let depth: usize = std::env::var("SYNTHYRION_ARENA_EQ_DEPTH").ok().and_then(|v| v.parse().ok()).unwrap_or(5);
    println!("ARENA-EQ-DEPTH {depth}");
    let default = digest_sweep(depth, cores, None);
    let t_default = started.elapsed().as_secs_f64();
    let started = std::time::Instant::now();
    let lean = digest_sweep(depth, cores, Some(SWEEP_ARENA_FRAMES));
    let t_lean = started.elapsed().as_secs_f64();
    println!("DEPTH{depth} default arena: {} sequences, {} ops, {} refused, SHA-512 {} in {t_default:.0} s on {cores} threads", default.3, default.1, default.2, hex(&default.0));
    println!("DEPTH{depth} lean arena ({SWEEP_ARENA_FRAMES} frames): {} sequences, {} ops, {} refused, SHA-512 {} in {t_lean:.0} s on {cores} threads", lean.3, lean.1, lean.2, hex(&lean.0));
    assert_eq!(default.3, 16u64.pow(depth as u32), "every sequence of the depth was swept");
    assert_eq!(default.0, lean.0, "the lean arena changes the slot-tree sweep's behaviour (the SHA-512 over every operation result and every final state differs)");
    assert_eq!((default.1, default.2), (lean.1, lean.2), "the lean arena changes the number of operations run or refused");

    // the plant: an arena too small for what the default arena allows MUST be caught by the same digest (depth 3 is enough to show it)
    let small = microkernel::MIN_MODEL_ARENA_FRAMES + 16;
    let base = digest_sweep(3, cores, None);
    let planted = digest_sweep(3, cores, Some(small));
    println!("PLANT arena {small} frames, depth 3: refused {} against {} on the default arena; digests differ = {}", planted.2, base.2, planted.0 != base.0);
    assert!(planted.2 > base.2, "a lean arena of {small} frames must refuse a retype the default arena allows ({} against {})", planted.2, base.2);
    assert_ne!(planted.0, base.0, "the digest must differ for a lean arena that is too small, or it proves nothing");
}

// SYNTHYRION-HOST-ONLY: hashes five sweeps' behaviour with a SHA-512 (synthyrion_kcrypto) on host threads, times them with std::time and catches a planted too-small arena's panic with std::panic; ignored by default and run by the nightly roll call, never on an image
/// **LEAN-HOST-DIGEST-1: each of the five host sweeps BEHAVES the same on the lean model arena as on the default one, at the depth the images run.** The host suite runs windows, badges, reply-recv,
/// priority dispatch and W^X on the lean arena (`LEAN_SWEEPS`) on the strength of a depth-3/4 comparison of COUNTERS only, which could never fail for a sweep whose counter is a function of the sweep's own
/// shape. Here each sweep body records, per sequence, every result and snapshot it observes (`tr`), hashes each sequence's record with SHA-512, and folds the hashes in sequence order into ONE SHA-512
/// per arena, run at the IMAGE depth (windows 5, badges 6, reply-recv 7, dispatch 5, W^X 5). The two digests, the sequences recorded (exactly the whole space: a contaminated log, e.g. another
/// sweep running at once, is refused) and the sweep's counters must be identical. Each sweep also has a planted too-small arena (`MIN_MODEL_ARENA_FRAMES`, the smallest legal) at a reduced depth, which must
/// either panic on a sweep's own assertion or change the digest: otherwise the digest could not fail for that sweep and its proof would be empty. A sweep that differs goes back to the default arena
/// on the host (`LEAN_SWEEPS` becomes per sweep) and is reported. Run it alone: `cargo test -p microkernel --test sel4_equiv -- --ignored --nocapture the_five_host_sweeps` (the nightly row does).
#[test]
#[ignore = "about 5 minutes (291 s measured on 16 threads): five sweeps at the image depth on both arenas; run by the nightly roll call (proofs/arena_equality.sh), never on an image"]
fn the_five_host_sweeps_on_the_lean_arena_behave_exactly_as_on_the_default_arena() {
    use synthyrion_kcrypto::sha512::Sha512Hasher;
    use std::sync::atomic::Ordering;

    type Counters = String;
    /// A sweep run with the trace on: (its counters, the folded SHA-512, sequences recorded), or the panic text.
    fn digest(sweep: &dyn Fn(usize, usize, bool) -> Counters, depth: usize, lean: bool, planted: usize, total: usize) -> Result<(Counters, [u8; 64]), String> {
        lean_trace::LOG.lock().unwrap_or_else(|p| p.into_inner()).clear();
        lean_trace::ARENA.store(planted, Ordering::Relaxed);
        lean_trace::ON.store(true, Ordering::Relaxed);
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sweep(depth, all_cores(), lean)));
        lean_trace::ON.store(false, Ordering::Relaxed);
        lean_trace::ARENA.store(0, Ordering::Relaxed);
        let mut log = std::mem::take(&mut *lean_trace::LOG.lock().unwrap_or_else(|p| p.into_inner()));
        let counters = match ran {
            Ok(c) => c,
            Err(e) => return Err(e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_else(|| "a panic".to_string())),
        };
        log.sort_by_key(|e| e.0);
        assert!(log.len() == total && log.iter().enumerate().all(|(i, e)| e.0 == i), "the trace holds {} records for {total} sequences (or an index is repeated): another sweep ran at the same time; run this test alone", log.len());
        let mut fold = Sha512Hasher::new();
        for (n, text) in &log {
            let mut h = Sha512Hasher::new();
            h.update(text);
            fold.update(&(*n as u64).to_le_bytes());
            fold.update(&h.finalize());
        }
        Ok((counters, fold.finalize()))
    }
    fn hex(d: &[u8; 64]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    // (name, image depth, base of the sequence space, plant depth, the sweep)
    #[allow(clippy::type_complexity)]
    let sweeps: [(&str, usize, usize, usize, &dyn Fn(usize, usize, bool) -> Counters); 5] = [
        ("windows", 5, 10, 3, &|d, t, l| format!("{:?}", sweep_windows(d, t, l))),
        ("badges", 6, 7, 3, &|d, t, l| format!("{:?}", sweep_badges(d, t, l))),
        ("reply-recv", 7, 5, 4, &|d, t, l| format!("{:?}", sweep_replyrecv(d, t, l))),
        ("priority dispatch", 5, 13, 3, &|d, t, l| format!("{:?}", sweep_dispatch(d, t, l))),
        ("W^X", 5, 10, 3, &|d, t, l| format!("{:?}", sweep_wx(d, t, l))),
    ];
    let only = std::env::var("SYNTHYRION_LEAN_DIGEST_ONLY").ok();
    let plant_frames = microkernel::MIN_MODEL_ARENA_FRAMES;
    let (mut differing, mut unconvicted) = (Vec::new(), Vec::new());
    for (name, depth, base, plant_depth, sweep) in sweeps {
        if only.as_deref().is_some_and(|o| o != name) {
            continue;
        }
        // SYNTHYRION_LEAN_DIGEST_DEPTH lowers the depth for a quick plant run only; the nightly row leaves it unset and the script refuses a depth other than the image's
        let depth = std::env::var("SYNTHYRION_LEAN_DIGEST_DEPTH").ok().and_then(|v| v.parse().ok()).unwrap_or(depth);
        println!("LEAN-DIGEST-DEPTH {name} {depth}");
        let total = base.pow(depth as u32);
        let t0 = std::time::Instant::now();
        let def = digest(sweep, depth, false, 0, total).unwrap_or_else(|e| panic!("{name}: the DEFAULT arena sweep panicked: {e}"));
        let t_def = t0.elapsed().as_secs_f64();
        let t0 = std::time::Instant::now();
        let lean = digest(sweep, depth, true, 0, total);
        let t_lean = t0.elapsed().as_secs_f64();
        println!("LEAN-DIGEST {name} depth {depth}: {total} sequences, counters {}, default SHA-512 {} in {t_def:.0} s", def.0, hex(&def.1));
        match &lean {
            Ok((c, h)) => {
                println!("LEAN-DIGEST {name} depth {depth}: {total} sequences, counters {c}, lean ({SWEEP_ARENA_FRAMES} frames) SHA-512 {} in {t_lean:.0} s", hex(h));
                if (c, h) != (&def.0, &def.1) {
                    println!("LEAN-DIGEST-DIFFERS {name}: the lean arena changes this sweep's behaviour; it goes back to the default arena on the host");
                    differing.push(name);
                }
            }
            Err(e) => {
                println!("LEAN-DIGEST-DIFFERS {name}: the lean arena sweep PANICKED ({e}); it goes back to the default arena on the host");
                differing.push(name);
            }
        }
        // the plant: an arena too small for the world must be caught, by a panic or by a different digest
        let pd = depth.min(plant_depth);
        let ptotal = base.pow(pd as u32);
        let base_run = digest(sweep, pd, false, 0, ptotal).unwrap_or_else(|e| panic!("{name}: the default arena sweep panicked at the plant depth: {e}"));
        let planted = digest(sweep, pd, true, plant_frames, ptotal);
        let caught = match &planted {
            Err(e) => {
                println!("LEAN-DIGEST-PLANT {name}: arena of {plant_frames} frames, depth {pd}: CAUGHT by a panic ({})", e.lines().next().unwrap_or(""));
                true
            }
            Ok((c, h)) if (c, h) != (&base_run.0, &base_run.1) => {
                println!("LEAN-DIGEST-PLANT {name}: arena of {plant_frames} frames, depth {pd}: CAUGHT by the digest (counters {c} against {})", base_run.0);
                true
            }
            Ok(_) => {
                // The smallest legal arena changes nothing: this sweep never draws a frame from the arena (its worlds are tasks, partitions and queues), so NO arena size can change its behaviour and there is
                // no too-small arena to plant. What can still be shown is that the digest comparison itself can fail: the same lean run with ONE sequence's record altered must differ.
                lean_trace::MUTATE.store(true, Ordering::Relaxed);
                let altered = digest(sweep, pd, true, 0, ptotal);
                lean_trace::MUTATE.store(false, Ordering::Relaxed);
                let differs = altered.is_ok_and(|(c, h)| (c, h) != (base_run.0.clone(), base_run.1));
                println!("LEAN-DIGEST-PLANT {name}: the smallest legal arena ({plant_frames} frames) gives the SAME digest at depth {pd}: this sweep draws no frame from the arena, so it is arena-independent and no too-small arena exists to plant; the digest comparison with one record altered: {}", if differs { "DIFFERS (caught)" } else { "SAME (NOT CAUGHT)" });
                differs
            }
        };
        if !caught {
            unconvicted.push(name);
        }
    }
    assert!(differing.is_empty(), "the lean arena changes the behaviour of: {differing:?} (they go back to the default arena on the host: LEAN_SWEEPS per sweep)");
    assert!(unconvicted.is_empty(), "the too-small-arena plant was NOT caught for {unconvicted:?}: the digest could not fail for them, so it proves nothing there");
}

/// **Destroying a CNode that holds the last capability to a populated region destroys the region's objects too** (the cascade path; an explicit delete of
/// that capability is refused, but a CNode going down takes it with it). A sub-region's capability sits in a born CNode; a frame was made from the
/// sub-region and its capability sits elsewhere; deleting the CNode's last capability destroys the CNode, then the sub-region, then the frame and the
/// frame's capability, and the frames are free again.
/// Planted fault: the destruction stops at the first object of the subtree -> this goes RED.
#[test]
fn destroying_a_cnode_destroys_the_populated_region_whose_last_capability_it_held() {
    let (mut k, ut, _r, _d, t) = invoke_world();
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 2 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Untyped { frames: 2 }, 1, (in_d(0), 7), 0), Ok(()), "the sub-region's capability lives in the born CNode");
    let via_c = in_d(0) << 2;
    assert_eq!(k.cs_retype(t, (via_c, 9), RetypeKind::Frame, 1, (1, 4), 4), Ok(()), "a frame from the sub-region, its capability in D");
    assert_eq!(k.untyped_free_frames(&ut), Some(14 - 1 - 2));
    assert!(k.cs_lookup(t, in_d(4), 7).unwrap().is_some());
    assert_eq!(k.cs_delete(t, (via_c, 9)), Err(CsError::Invalid), "an explicit delete of the populated region's last capability is refused");
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "but the CNode may go");
    assert!(k.cs_lookup(t, in_d(4), 7).unwrap().is_none(), "the frame's capability went with the frame");
    assert_eq!(k.untyped_free_frames(&ut), Some(14), "everything is free again");
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));
}

// ───────────────────────────────────────── B-INVOKE-OPEN-1: the last-capability cascade is budgeted ─────────────────────────────────────────

use microkernel::CASCADE_PER_CALL;

/// **Destroying a CNode that holds many capabilities is done in budgeted pieces.** A born CNode (16 slots) holds 16 notification capabilities, each the last one to its
/// notification. Deleting the CNode's only capability performs AT MOST `CASCADE_PER_CALL` units of work and leaves the rest queued (`pending_destruction`); `destroy_step(b)`
/// then performs at most `b` units per call; both audits hold between every step; the number of live notifications never rises and ends at 0; every frame is free again.
/// Planted faults: the per-call cap / the step budget is ignored / the CNode's slots are not walked / an object is destroyed before what was made from it -> this goes RED.
#[test]
fn destroying_a_populated_cnode_is_done_in_budgeted_steps() {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped_for(64 + extra_rd() + cn(4) - 1, 19).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 4 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 16, (in_d(0), 7), 0), Ok(()));
    let ns: Vec<u64> = (0..16u64).map(|i| k.cs_lookup(t, (in_d(0) << 4) | i, 11).unwrap().unwrap().object).collect();
    let alive = |k: &Kernel| ns.iter().filter(|&&n| k.notification_word(n).is_some()).count();
    assert_eq!(alive(&k), 16);
    assert_eq!(k.untyped_free_frames(&ut), Some(64 - 2 - 1 - 16));
    // the region was enlarged by the extra CNode frames (see `extra_rd`) and by what the CNode made below costs beyond its old single frame; that CNode is destroyed, so it is free again
    let free_before = 64 - 2 + cn(4) - 1;

    let w0 = k.destruction_work_done();
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "the CNode's only capability");
    let first = k.destruction_work_done() - w0;
    assert!(first <= CASCADE_PER_CALL as u64, "one delete did {first} units of work, cap {CASCADE_PER_CALL}");
    assert!(k.pending_destruction() > 0, "16 notifications are more than one call's worth: the rest is queued");
    assert!(alive(&k) > 0, "not everything was destroyed in that one call");
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));

    let (mut calls, mut last_alive) = (0, alive(&k));
    loop {
        calls += 1;
        assert!(calls < 200, "the drain did not finish");
        let w = k.destruction_work_done();
        let r = k.destroy_step(3);
        let did = k.destruction_work_done() - w;
        assert!(did <= 3, "destroy_step(3) did {did} units");
        assert_eq!(k.cspace_invariants(), Ok(()), "slot tree consistent between steps");
        assert_eq!(k.untyped_invariants(), Ok(()), "untyped tree consistent between steps");
        let now = alive(&k);
        assert!(now <= last_alive, "a notification came back to life");
        last_alive = now;
        match r {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { remaining, .. }) => assert_eq!(remaining, k.pending_destruction()),
            other => panic!("unexpected {other:?}"),
        }
    }
    assert!(calls > 3, "a budget of 3 over this cascade is several calls ({calls})");
    assert_eq!(alive(&k), 0);
    assert_eq!(k.pending_destruction(), 0);
    assert_eq!(k.untyped_free_frames(&ut), Some(free_before), "the CNode and every notification are free again");
    assert_eq!(k.destroy_step(0), Err(CsError::Invalid), "a zero budget is refused");
}

/// **A revoke pays for queued destruction out of its own budget.** Revoking the region's capability with a budget of 2 never does more than 2 units per call, whatever the
/// cascade it triggers, and `Done` means nothing is left queued.
/// Planted fault: the revoke ignores queued work (reports Done with work pending) -> this goes RED.
#[test]
fn a_revoke_step_bounds_the_cascade_it_triggers_by_its_budget() {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped_for(64 + extra_rd(), 15).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 4 }, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 12, (in_d(0), 7), 0), Ok(()));
    let mut calls = 0;
    loop {
        calls += 1;
        assert!(calls < 300);
        let w = k.destruction_work_done();
        let step = k.cs_revoke_step(t, (0, 4), 2);
        assert!(k.destruction_work_done() - w <= 2, "a revoke step of budget 2 did more than 2 units");
        match step {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            other => panic!("unexpected {other:?}"),
        }
    }
    assert_eq!(k.pending_destruction(), 0, "Done means nothing is queued");
    assert_eq!(k.untyped_free_frames(&ut), Some(64 - 2));
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_invariants(), Ok(()));
}

// ───────────────────────────────────────── F6/F7-a: scheduling contexts are objects charged to an untyped region ─────────────────────────────────────────

const SC_LIMIT: usize = microkernel::MAX_SCHED_CONTEXTS;

/// **A retyped scheduling context is charged one frame, throttles its task exactly like a created one, and dies with its region.** Refusals create nothing: a zero budget or
/// period and a budget above the period are `Invalid`, more than `MAX_SCHED_CONTEXTS` is `Exhausted`. Binding needs the context capability derived from the object capability
/// (READ and WRITE on it). Revoking the region destroys the context and unthrottles its task.
/// Planted faults: the context is not charged / not destroyed with its region / the throttle is not applied / a bad budget is accepted -> this goes RED.
#[test]
fn a_retyped_scheduling_context_is_charged_throttles_its_task_and_dies_with_its_region() {
    let mut k = kernel();
    let (limited, free) = (k.spawn(), k.spawn());
    // HEADER-PLACEMENT-1: the region is sized for SC_LIMIT contexts (`hdr_frames_for(SC_LIMIT + 1)` header frames) but carves a header frame only when the children need one, so while it is empty or has few children
    // the frames of the headers not yet carved read as free: `spare` (once the region is empty again the carved ones return)
    let spare = microkernel::hdr_frames_for(SC_LIMIT + 1) - microkernel::hdr_frames_for(1);
    let ut = k.create_root_untyped_for(SC_LIMIT + 4, SC_LIMIT).unwrap();
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 0, period: 5 }, 1), Err(ObjError::Invalid));
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 2, period: 0 }, 1), Err(ObjError::Invalid));
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 6, period: 5 }, 1), Err(ObjError::Invalid), "a budget above the period");
    assert_eq!(k.untyped_free_frames(&ut), Some(SC_LIMIT + 4 + spare), "refusals charged nothing");
    let obj = k.retype(&ut, RetypeKind::SchedContext { budget: 2, period: 5 }, 1).unwrap().remove(0);
    assert_eq!(k.untyped_free_frames(&ut), Some(SC_LIMIT + 3 + spare), "one frame");
    assert_eq!(k.sched_context_count(), 1);
    assert!(k.sched_context_cap(&k.sealed_task_cap(limited, Rights::WRITE)).is_none(), "a task capability is not a context object");
    let sc = k.sched_context_cap(&obj).expect("the context capability");
    let tcap = k.sealed_task_cap(limited, Rights::WRITE);
    assert_eq!(k.bind_sched_context(&sc, &tcap), Ok(()));
    assert_eq!(k.sched_context_remaining(limited), Some(2));
    let mut per_window = [0u32; 6];
    for tick in 0..30u64 {
        match k.schedule_2tier() {
            Dispatch::BestEffort(id) if id == limited => per_window[(tick / 5) as usize] += 1,
            Dispatch::BestEffort(id) if id == free => {}
            other => panic!("tick {tick}: {other:?}"),
        }
        k.sched_context_advance(1);
    }
    assert!(per_window.iter().all(|&n| (1..=2).contains(&n)), "the retyped context throttles to its budget: {per_window:?}");

    // the region goes: the context is destroyed and the task is unthrottled
    assert_eq!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.sched_context_count(), 0);
    assert_eq!(k.sched_context_remaining(limited), None, "unthrottled again");
    assert!(k.sched_context_cap(&obj).is_none(), "the object capability is dead");
    assert_eq!(k.untyped_free_frames(&ut), Some(SC_LIMIT + 4 + spare));

    // the limit on the number of contexts is a named refusal
    let per_call = SC_LIMIT.min(microkernel::MAX_RETYPE);
    let many = k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 1 }, per_call).expect("up to the limit");
    assert_eq!(many.len(), per_call);
    assert_eq!(k.sched_context_count(), per_call);
    if SC_LIMIT <= microkernel::MAX_RETYPE {
        assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 1 }, 1), Err(ObjError::Exhausted), "the table is full");
    }
}

/// **Sealing closes the heap creator for scheduling contexts too.** After `seal_object_creation` the schedule authority can no longer `create_sched_context`; `retype` still makes them.
/// Planted fault: the seal does not reach `create_sched_context` -> this goes RED.
#[test]
fn sealing_object_creation_closes_create_sched_context() {
    let mut k = kernel();
    let ut = k.create_root_untyped(2).unwrap();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert!(k.create_sched_context(&sched, 1, 2).is_ok(), "before the seal the heap path works");
    assert_eq!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::WRITE)), Ok(()));
    assert_eq!(k.create_sched_context(&sched, 1, 2).err(), Some(ObjError::Denied), "after the seal it is closed");
    assert_eq!(k.sched_context_count(), 1, "nothing was created");
    // F10 SchedControl (2026-10-29): after the seal a retype makes only an UNCONFIGURED context; a budget needs the schedule authority (`configure_sched_context`)
    assert_eq!(k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 2 }, 1), Err(ObjError::Denied), "a retype cannot grant CPU time after the seal");
    assert!(k.retype(&ut, RetypeKind::SchedContext { budget: 0, period: 0 }, 1).is_ok(), "an unconfigured one is still made");
    assert_eq!(k.sched_context_count(), 2);
}

/// **By pointer: retype a context into a slot, bind it, and the LAST capability destroys it (unthrottling the task).** The context capability is a `Task`-kind slot capability; binding names
/// the task by a `Task` capability of its own; a context cannot be bound as a task and a task cannot be bound as a context.
/// Planted faults: the slot bind ignores WRITE / a deleted context stays bound -> this goes RED.
#[test]
fn a_context_by_pointer_binds_and_dies_with_its_last_capability() {
    let (mut k, ut, _r, d, t) = invoke_world();
    let victim = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::SchedContext { budget: 1, period: 4 }, 1, (1, 4), 0), Ok(()));
    k.cnode_install_initial(&auth, &d, 1, ObjKind::Task, victim, Rights::READ.union(Rights::WRITE), 0).unwrap();
    k.cnode_install_initial(&auth, &d, 2, ObjKind::Task, victim, Rights::READ, 0).unwrap();
    assert_eq!(k.cs_bind_sched_context(t, (in_d(0), 7), (in_d(2), 7)), Err(SlotRetypeError::Cs(CsError::Denied)), "the task capability lacks WRITE");
    assert_eq!(k.cs_copy(t, (in_d(3), 7), (in_d(0), 7), Rights::READ), Ok(()));
    assert_eq!(k.cs_bind_sched_context(t, (in_d(3), 7), (in_d(1), 7)), Err(SlotRetypeError::Cs(CsError::Denied)), "a read-only context capability cannot bind");
    assert_eq!(k.cs_unbind_sched_context(t, (in_d(3), 7)), Err(SlotRetypeError::Cs(CsError::Denied)), "nor unbind");
    assert_eq!(k.cs_delete(t, (in_d(3), 7)), Ok(()));
    assert_eq!(k.cs_bind_sched_context(t, (in_d(1), 7), (in_d(1), 7)), Err(SlotRetypeError::Cs(CsError::Denied)), "a task is not a context");
    assert_eq!(k.cs_bind_sched_context(t, (in_d(0), 7), (in_d(0), 7)), Err(SlotRetypeError::Cs(CsError::Denied)), "a context is not a task");
    assert_eq!(k.cs_bind_sched_context(t, (in_d(0), 7), (in_d(1), 7)), Ok(()));
    assert_eq!(k.sched_context_remaining(victim), Some(1));
    assert_eq!(k.cs_bind_sched_context(t, (in_d(0), 7), (in_d(1), 7)), Err(SlotRetypeError::Obj(ObjError::Invalid)), "bound once");
    assert_eq!(k.cs_unbind_sched_context(t, (in_d(0), 7)), Ok(()));
    assert_eq!(k.sched_context_remaining(victim), None);
    assert_eq!(k.cs_bind_sched_context(t, (in_d(0), 7), (in_d(1), 7)), Ok(()));
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "the context's only capability");
    assert_eq!(k.sched_context_count(), 0, "the last capability destroyed it");
    assert_eq!(k.sched_context_remaining(victim), None, "and the task is unthrottled");
    assert_eq!(k.untyped_free_frames(&ut), Some(14));
    assert_eq!(k.cspace_invariants(), Ok(()));
}

/// **Destroying a bound TASK object leaves its scheduling context alive and unbound** (not dangling on a dead task): the context can be bound to another task afterwards.
/// Planted fault: a destroyed task keeps its binding -> the context cannot be rebound and this goes RED.
#[test]
fn destroying_a_bound_task_object_leaves_its_context_unbound_and_reusable() {
    let (mut k, _ut, _r, _d, t) = invoke_world();
    let spawn = k.sealed_spawn_cap(Rights::WRITE);
    let other = k.spawn();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Task, 1, (1, 4), 0), Ok(()));
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::SchedContext { budget: 1, period: 4 }, 1, (1, 4), 1), Ok(()));
    k.cnode_install_initial(&auth, &_d, 2, ObjKind::Task, other, Rights::READ.union(Rights::WRITE), 0).unwrap();
    let tid = k.cs_lookup(t, in_d(0), 7).unwrap().unwrap().object;
    assert_eq!(k.admit_task_object(&spawn, tid, false), Ok(()));
    assert_eq!(k.cs_bind_sched_context(t, (in_d(1), 7), (in_d(0), 7)), Ok(()));
    assert_eq!(k.sched_context_remaining(tid), Some(1));
    assert_eq!(k.cs_delete(t, (in_d(0), 7)), Ok(()), "the task object's only capability");
    assert_eq!(k.partition_of(tid), None, "the task is gone");
    assert_eq!(k.sched_context_count(), 1, "its context is not");
    assert_eq!(k.cs_bind_sched_context(t, (in_d(1), 7), (in_d(2), 7)), Ok(()), "and can serve another task");
    assert_eq!(k.sched_context_remaining(other), Some(1));
    assert_eq!(k.cspace_invariants(), Ok(()));
}

// ───────────────────────────────────────── F6/F7-b: badged endpoints and signal slots are objects charged to an untyped region ─────────────────────────────────────────

/// **A retyped badged endpoint is charged one frame, needs a GRANTING source, and dies with its region.** The source must be a genuine, unbadged endpoint capability with GRANT; a region
/// capability without WRITE, a badge of 0 and a badged source are refused and charge nothing; the new capability never carries more rights than its source; two retypes of the same
/// `(target, badge)` are two objects; a plain `retype` / `cs_retype` of the kind is refused (it could name any target); revoking the region kills the capability and the table entry.
/// Planted faults: the source's GRANT is not required / the kind is constructible through `retype` / the entry is not destroyed with the region / the rights ceiling is dropped / the object is not charged -> this goes RED.
#[test]
fn a_retyped_badged_endpoint_is_charged_needs_a_granting_source_and_dies_with_its_region() {
    let mut k = kernel();
    let (srv, cl) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped_for(8, 3).unwrap();
    let src = k.sealed_endpoint_cap(srv, Rights::WRITE.union(Rights::GRANT));
    assert_eq!(k.retype(&ut, RetypeKind::BadgedEndpoint { target: srv, badge: 7 }, 1), Err(ObjError::Invalid), "a plain retype could name any target");
    assert_eq!(k.retype_badged_endpoint(&ut, &k.sealed_endpoint_cap(srv, Rights::WRITE), 7, Rights::WRITE), Err(ObjError::Denied), "no GRANT on the source");
    assert_eq!(k.retype_badged_endpoint(&ut.attenuate(Rights::READ), &src, 7, Rights::WRITE), Err(ObjError::Denied), "no WRITE on the region");
    assert_eq!(k.retype_badged_endpoint(&ut, &src, 0, Rights::WRITE), Err(ObjError::Invalid), "badge 0 is the unbadged capability");
    let other = Kernel::with_secret(*b"synt.microkernel.other.kernel.21synt.microkernel.other.kernel.21");
    assert_eq!(k.retype_badged_endpoint(&ut, &other.sealed_endpoint_cap(srv, rwg()), 7, Rights::WRITE), Err(ObjError::Denied), "a source from another kernel");
    let already = k.mint_badged_endpoint(srv, 5, rwg()).unwrap();
    assert_eq!(k.retype_badged_endpoint(&ut, &already, 9, Rights::WRITE), Err(ObjError::Invalid), "a badge cannot be changed once set");
    assert_eq!((k.untyped_free_frames(&ut), k.badged_endpoint_count()), (Some(8), 1), "refusals charged nothing (the one entry is the kernel-minted `already`)");

    let cap = k.retype_badged_endpoint(&ut, &src, 7, rwg()).expect("the badged endpoint");
    assert_eq!(k.untyped_free_frames(&ut), Some(7), "one frame");
    assert!(cap.allows(Rights::WRITE) && cap.allows(Rights::GRANT) && !cap.allows(Rights::READ), "never more than the source holds");
    assert_eq!(k.send_caps(cl, &cap, 11, &[]), SysResult::Ok(0));
    match k.receive(srv, &own_ep(&k, srv)) {
        Ok(Received::BadgedMsg { badge, from, msg, .. }) => assert_eq!((badge, from, msg), (7, cl, 11)),
        other => panic!("expected a badged message, got {other:?}"),
    }
    let twin = k.retype_badged_endpoint(&ut, &src, 7, Rights::WRITE).unwrap();
    assert_ne!(cap.object(), twin.object(), "the same pair retyped twice is two objects");
    assert_eq!(k.untyped_free_frames(&ut), Some(6));

    assert_eq!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { deleted: 2, work: 4 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.send_caps(cl, &cap, 12, &[]), SysResult::Denied, "the capability is dead with its object");
    assert_eq!(k.send_caps(cl, &twin, 12, &[]), SysResult::Denied);
    assert_eq!(k.badged_endpoint_count(), 1, "only the kernel-minted entry remains");
    assert_eq!(k.untyped_free_frames(&ut), Some(8));
    assert_eq!(k.send_caps(cl, &src, 13, &[]), SysResult::Ok(0), "the plain endpoint of the server is untouched");
}

/// **The badged-endpoint table is bounded and a full table is a named refusal.** `MAX_BADGED_ENDPOINTS` objects fit, the next is `Exhausted` and charges nothing.
/// Planted fault: the table limit is not applied to retyped entries -> this goes RED.
#[test]
fn the_badged_endpoint_table_limit_is_a_named_refusal_for_retyped_entries() {
    let mut k = kernel();
    let srv = k.spawn();
    let ut = k.create_root_untyped_for(microkernel::MAX_BADGED_ENDPOINTS + 8, microkernel::MAX_BADGED_ENDPOINTS).unwrap();
    let src = k.sealed_endpoint_cap(srv, rwg());
    for b in 1..=microkernel::MAX_BADGED_ENDPOINTS as u64 {
        assert!(k.retype_badged_endpoint(&ut, &src, b, Rights::WRITE).is_ok(), "entry {b}");
    }
    let free = k.untyped_free_frames(&ut);
    assert_eq!(k.retype_badged_endpoint(&ut, &src, 9999, Rights::WRITE), Err(ObjError::Exhausted), "the table is full");
    assert_eq!(k.untyped_free_frames(&ut), free, "the refusal charged nothing");
    assert_eq!(k.badged_endpoint_count(), microkernel::MAX_BADGED_ENDPOINTS);
}

/// **A retyped signal slot is charged one frame, needs WRITE on the notification OBJECT, and dies with its region.** A read-only object capability, a capability that is not a
/// notification and badge 0 are refused; a plain `retype` of the kind is refused; the capability ORs its badge into the notification; revoking the region kills the capability
/// and the slot; the table is bounded.
/// Planted faults: WRITE on the object is not required / the kind is constructible through `retype` / the slot outlives its region / the badge is not applied -> this goes RED.
#[test]
fn a_retyped_signal_slot_is_charged_needs_write_on_the_notification_object_and_dies_with_its_region() {
    let mut k = kernel();
    let t = k.spawn();
    // HEADER-PLACEMENT-1: sized for MAX_SIGNAL_SLOTS slots; the header frames beyond the first are carved only as slots appear and are free again once the region is empty: `spare`
    let spare = microkernel::hdr_frames_for(microkernel::MAX_SIGNAL_SLOTS + 1) - microkernel::hdr_frames_for(1);
    let ut = k.create_root_untyped_for(microkernel::MAX_SIGNAL_SLOTS + 8, microkernel::MAX_SIGNAL_SLOTS).unwrap();
    // the notification and a frame live in ANOTHER region, so revoking the slot region shows the slot dying on its own (a notification's destruction also removes its slots)
    let home = k.create_root_untyped_for(4, 2).unwrap();
    let nobj = k.retype(&home, RetypeKind::Notification, 1).unwrap().remove(0);
    let frame = k.retype(&home, RetypeKind::Frame, 1).unwrap().remove(0);
    let n = k.retyped_notification(&nobj).unwrap();
    assert_eq!(k.retype(&ut, RetypeKind::SignalSlot { notification: n, badge: 1 }, 1), Err(ObjError::Invalid), "a plain retype could name any notification");
    assert_eq!(k.retype_signal_slot(&ut, &nobj.attenuate(Rights::READ), 0b11), Err(ObjError::Denied), "no WRITE on the notification object");
    assert_eq!(k.retype_signal_slot(&ut, &frame, 0b11), Err(ObjError::Invalid), "a frame is not a notification");
    assert_eq!(k.retype_signal_slot(&ut, &nobj, 0), Err(ObjError::Invalid), "badge 0 signals nothing");
    let free = k.untyped_free_frames(&ut);
    assert_eq!(k.signal_slot_count(), 0);

    let sig = k.retype_signal_slot(&ut, &nobj, 0b101).expect("the signal slot");
    assert_eq!(k.untyped_free_frames(&ut), free.map(|f| f - 1), "one frame");
    assert_eq!(k.signal(t, &sig), SysResult::Ok(0));
    assert_eq!(k.notification_word(n), Some(0b101), "the badge was ORed in");
    assert_eq!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { deleted: 1, work: 2 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    assert_eq!(k.signal_slot_count(), 0, "the slot died with its region");
    assert_eq!(k.signal(t, &sig), SysResult::Denied, "and so did the capability");
    assert!(k.notification_word(n).is_some(), "while the notification, in another region, lives on");
    assert_eq!(k.untyped_free_frames(&ut), Some(microkernel::MAX_SIGNAL_SLOTS + 8 + spare));

    // the table limit
    for b in 1..=microkernel::MAX_SIGNAL_SLOTS as u64 {
        assert!(k.retype_signal_slot(&ut, &nobj, b).is_ok(), "slot {b}");
    }
    assert_eq!(k.retype_signal_slot(&ut, &nobj, 9999), Err(ObjError::Exhausted), "the table is full");
}

/// **Sealing closes the heap creators of badged endpoints and signal slots too**, and a slot-path retype of the two kinds is refused.
/// Planted fault: the seal does not reach `mint_badged_endpoint` / `sealed_signal_cap` -> this goes RED.
#[test]
fn sealing_object_creation_closes_the_badged_endpoint_and_signal_slot_creators() {
    let mut k = kernel();
    let srv = k.spawn();
    let n = k.create_notification();
    assert!(k.mint_badged_endpoint(srv, 1, Rights::WRITE).is_some() && k.sealed_signal_cap(n, 1).is_some(), "before the seal the heap paths work");
    assert_eq!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::WRITE)), Ok(()));
    assert!(k.mint_badged_endpoint(srv, 2, Rights::WRITE).is_none(), "after the seal a badged endpoint comes only from retype");
    assert!(k.sealed_signal_cap(n, 2).is_none(), "and so does a signal slot");
    let (mut k2, _ut, _r, _d, t) = invoke_world();
    assert_eq!(k2.cs_retype(t, (0, 4), RetypeKind::BadgedEndpoint { target: t, badge: 3 }, 1, (1, 4), 0), Err(SlotRetypeError::Obj(ObjError::Invalid)));
    assert_eq!(k2.cs_retype(t, (0, 4), RetypeKind::SignalSlot { notification: 1, badge: 3 }, 1, (1, 4), 0), Err(SlotRetypeError::Obj(ObjError::Invalid)));
    let _ = k;
}

// ───────────────────────────────────────── F6/F7-d: anonymous memory is charged to a named untyped region ─────────────────────────────────────────

const ANON_VA: u64 = 0x7000_0000;

/// **Anonymous memory names its region.** `map_anonymous_from` maps fresh, zeroed, writable, never-executable pages whose frames are retyped Frame objects charged to the named untyped:
/// all or nothing (an occupied, unaligned, empty or over-long range is refused, a region too small is `Exhausted`, and a refusal maps and charges nothing, including when the first of two
/// chunks of frames was already taken), the region needs WRITE, the task must be able to map, and revoking the region unmaps every page and returns every frame.
/// Planted faults: the pages are not charged / a refusal leaves frames charged / the range check is dropped / the pages are executable / the region's WRITE right is not required -> this goes RED.
#[test]
fn anonymous_memory_named_from_an_untyped_is_charged_mapped_writable_never_executable_and_returned_with_the_region() {
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped_for(8, 8).unwrap();
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA, 3 * 4096), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(5), "three frames charged");
    let mut phys = Vec::new();
    for p in 0..3u64 {
        let (pa, flags) = k.translate(t, ANON_VA + p * 4096).0.expect("mapped");
        assert!(flags & 0x2 != 0, "writable");
        assert!(!k.is_executable(t, ANON_VA + p * 4096).0, "and never executable");
        assert_eq!(k.physical_frame_word(pa), 0, "zeroed");
        phys.push(pa);
    }
    phys.sort_unstable();
    phys.dedup();
    assert_eq!(phys.len(), 3, "three distinct frames");

    // refusals map nothing and charge nothing
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA, 4096), Err(MapError::Occupied), "already mapped");
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x10_0000 + 1, 4096), Err(MapError::Invalid), "unaligned");
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x10_0000, 100), Err(MapError::Invalid), "not a page multiple");
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x10_0000, 0), Err(MapError::Invalid), "empty");
    assert_eq!(k.map_anonymous_from(t, &ut, 0x0000_8000_0000_0000, 4096), Err(MapError::Invalid), "non-canonical");
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x10_0000, 6 * 4096), Err(MapError::Exhausted), "5 frames left, 6 wanted");
    assert!(k.translate(t, ANON_VA + 0x10_0000).0.is_none());
    assert_eq!(k.untyped_free_frames(&ut), Some(5), "every refusal charged nothing");
    assert_eq!(k.map_anonymous_from(t, &ut.attenuate(Rights::READ), ANON_VA + 0x10_0000, 4096), Err(MapError::Denied), "no WRITE on the region");
    assert_eq!(k.map_anonymous_from(9999, &ut, ANON_VA + 0x10_0000, 4096), Err(MapError::Denied), "an unknown task");
    let too_long = (microkernel::MAX_MAP_PAGES + 1) * 4096;
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x4000_0000, too_long), Err(MapError::Invalid), "over MAX_MAP_PAGES");

    // a refusal after the first chunk of frames was taken gives them back
    let big = k.create_root_untyped_for(microkernel::MAX_RETYPE, 1).unwrap();
    assert_eq!(k.map_anonymous_from(t, &big, ANON_VA + 0x2000_0000, (microkernel::MAX_RETYPE as u64 + 1) * 4096), Err(MapError::Exhausted));
    assert_eq!(k.untyped_free_frames(&big), Some(microkernel::MAX_RETYPE), "the frames of the first chunk went back");
    assert!(k.translate(t, ANON_VA + 0x2000_0000).0.is_none());
    assert_eq!(k.untyped_invariants(), Ok(()));

    // the region goes: every page is unmapped and every frame is free
    // three frames destroyed (the original expectation: 3 objects); the three mapping records unlinked are 3 more budget units (REVOKE-DELETED-SPLIT-1)
    assert_eq!(k.revoke_untyped_step(&ut, 10), Ok(RevokeStep::Done { deleted: 3, work: 9 })); // DESCENT-CHARGE-1: the old work plus one unit per object the descent entered (d579bd123)
    for p in 0..3u64 {
        assert!(k.translate(t, ANON_VA + p * 4096).0.is_none(), "page {p} is unmapped");
    }
    assert_eq!(k.untyped_free_frames(&ut), Some(8));
}

/// **ANON-ROLLBACK-TEST-1: anonymous memory that fails part-way leaves nothing behind.** `map_anonymous_from` takes its frames in chunks of `MAX_RETYPE` and then maps them one by one. No test reached
/// the chunk rollback until now (the old "first chunk went back" check used a region too small for its own headers, so the FIRST chunk failed and there was nothing to roll back).
/// (1) CHUNK failure: a region of 20 frames asked for 32 pages hands out the first chunk of 16 and fails on the second; the 16 objects are destroyed and their frames are free again (and the header frame the call carved
/// goes back too: ANON-LEAK-FIX-1, exactly 0 lost over five failures), nothing is mapped, and a repeat takes no further arena frame.
/// (2) ARENA exhaustion: the arena is filled until the page tables a mapping needs no longer fit, across the point where it flips from mapped to refused. A refusal is `Exhausted`, maps nothing, leaves no
/// object, charges nothing and takes no arena frame. NOTE: this refusal is decided by the range check BEFORE any frame is taken; the rollback inside the per-page map loop (objects.rs, "unreachable
/// after the range check") is NOT reachable through the public API (a plant on it stays green), so it has no test and no plant.
/// Planted faults: the chunk rollback does not destroy what it made / does not return the header frame the failed call carved -> this goes RED.
#[test]
fn a_mapping_that_fails_part_way_leaves_no_frame_no_mapping_and_no_charge_behind() {
    // (1) the second chunk fails
    let mut k = kernel();
    let t = k.spawn();
    let sibling = k.create_root_untyped_for(20, 32).unwrap();
    assert_eq!(k.map_anonymous_from(t, &sibling, ANON_VA, microkernel::MAX_RETYPE as u64 * 4096), Ok(()), "the first chunk alone is takeable from such a region, so the failure below IS after a chunk was taken");
    let ut = k.create_root_untyped_for(20, 32).unwrap();
    let free_before = k.frames_free();
    let used_before = k.frames_in_use();
    let va = ANON_VA + 0x2000_0000;
    let ut_free = k.untyped_free_frames(&ut);
    assert_eq!(k.map_anonymous_from(t, &ut, va, 32 * 4096), Err(MapError::Exhausted), "20 frames, 32 wanted: the second chunk fails");
    // ANON-LEAK-FIX-1: a refusal charges the region NOTHING. Before the fix every failed call lost one frame for good (22, 21, 20, 19, 18 over five calls): the 16 headers of the first chunk carved a
    // header frame off the top of the region and the rollback destroyed the objects but kept that frame. (ANON-ROLLBACK-TEST-1 first pinned the loss as "at most one"; that bound stood only until the fix.)
    assert_eq!(k.untyped_free_frames(&ut), ut_free, "the first failed call charged the region nothing: 16 object frames AND the header frame went back");
    assert_eq!(k.untyped_descendants(&ut), Some(0), "no object of the failed call is alive");
    for p in 0..32u64 {
        assert!(k.translate(t, va + p * 4096).0.is_none(), "page {p} is not mapped");
    }
    // the kernel's own object tables grew once to hold the 16 objects of the first chunk (the arena shows 4 more frames in use after the first failure than before it), and they are reused: the
    // same failure again takes no further arena frame
    assert!(k.frames_in_use() >= used_before && k.frames_free() <= free_before);
    let (free_once, used_once) = (k.frames_free(), k.frames_in_use());
    for again in 0..4 {
        assert_eq!(k.map_anonymous_from(t, &ut, va, 32 * 4096), Err(MapError::Exhausted), "and again ({again})");
        assert_eq!(k.untyped_free_frames(&ut), ut_free, "failure {} of five: exactly 0 frames lost", again + 2);
    }
    assert_eq!((k.frames_free(), k.frames_in_use()), (free_once, used_once), "the repeats take no arena frame");
    assert_eq!(k.untyped_descendants(&ut), Some(0));
    assert_eq!(k.untyped_invariants(), Ok(()));
    // the region is whole: the same 16 pages map from it now
    assert_eq!(k.map_anonymous_from(t, &ut, va, microkernel::MAX_RETYPE as u64 * 4096), Ok(()));

    // (2) the map of a retyped frame fails: sweep how many arena frames are left, across the point where the page tables no longer fit
    let (mut refused, mut mapped) = (0, 0);
    for left in 0..24usize {
        let mut k = lean_kernel();
        let t = k.spawn();
        let ut = k.create_root_untyped_for(4, 4).unwrap();
        while k.frames_free() > left {
            let n = (k.frames_free() - left).min(64);
            if k.create_root_untyped(n).is_none() {
                break;
            }
        }
        let free_before = k.frames_free();
        let used_before = k.frames_in_use();
        let va = 0x8000_0000u64 - 2 * 4096; // two pages on each side of a 1 GiB boundary: the tables of both sides are needed
        match k.map_anonymous_from(t, &ut, va, 4 * 4096) {
            Ok(()) => {
                mapped += 1;
                assert_eq!(k.untyped_free_frames(&ut), Some(0), "left={left}: mapped, charged");
                for p in 0..4u64 {
                    assert!(k.translate(t, va + p * 4096).0.is_some(), "left={left}: page {p} mapped");
                }
            }
            Err(e) => {
                refused += 1;
                assert_eq!(e, MapError::Exhausted, "left={left}");
                assert_eq!(k.untyped_free_frames(&ut), Some(4), "left={left}: every frame charged for the failed call is free again");
                assert_eq!(k.untyped_descendants(&ut), Some(0), "left={left}: no object of the failed call is alive");
                for p in 0..4u64 {
                    assert!(k.translate(t, va + p * 4096).0.is_none(), "left={left}: page {p} is not mapped");
                }
                assert_eq!((k.frames_free(), k.frames_in_use()), (free_before, used_before), "left={left}: the arena holds exactly what it held");
            }
        }
        assert_eq!(k.untyped_invariants(), Ok(()), "left={left}");
    }
    assert!(refused >= 8 && mapped >= 4, "the sweep must cross the failure point on both sides (refused {refused}, mapped {mapped})");
}

/// **The same by pointer**: the region is the untyped capability `(cptr, depth)` names; a read-only copy and a CNode capability are refused.
/// Planted fault: the slot path ignores the WRITE right -> this goes RED.
#[test]
fn anonymous_memory_by_pointer_needs_a_writable_region_capability_in_the_callers_cspace() {
    let (mut k, ut, r, _d, t) = invoke_world();
    assert_eq!(k.cs_map_anonymous(t, (0, 4), ANON_VA, 2 * 4096), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), Some(12), "two frames charged");
    // a READ-only untyped capability, installed directly: the region already has children (the two CNodes), and a copy of an untyped with children is refused (ISABELLE-AUDIT-RULINGS-1, derive_ids)
    assert_eq!(k.cnode_install_initial(&k.sealed_schedule_cap(Rights::WRITE), &r, 2, ObjKind::Memory, ut.object(), Rights::READ, 0), Ok(()));
    assert_eq!(k.cs_map_anonymous(t, (2, 4), ANON_VA + 0x10_0000, 4096), Err(MapError::Denied), "a read-only region capability");
    assert_eq!(k.cs_map_anonymous(t, (1, 4), ANON_VA + 0x10_0000, 4096), Err(MapError::Denied), "a CNode capability is not a region");
    assert_eq!(k.cs_map_anonymous(t, (9, 4), ANON_VA + 0x10_0000, 4096), Err(MapError::Denied), "an empty slot");
    assert!(k.translate(t, ANON_VA + 0x10_0000).0.is_none());
    assert_eq!(k.untyped_free_frames(&ut), Some(12));
}

/// **Sealing closes the uncharged paths.** Before the seal `MapMemory` mode 0 (anonymous) still works; after it, anonymous and file mappings are `Denied` and the allocator hands out no frame.
/// Planted fault: the seal does not reach the anonymous path -> this goes RED.
#[test]
fn sealing_object_creation_closes_the_uncharged_anonymous_mapping_path() {
    use synthyrion_abi::Request;
    use synthyrion_abi::Syscall;
    use synthyrion_caps::Cap;
    let mut k = kernel();
    let t = k.spawn();
    let ut = k.create_root_untyped(4).unwrap();
    let req = |va: u64| Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [va, 4096, 0, 0] };
    assert_eq!(k.syscall(t, req(ANON_VA)), SysResult::Ok(ANON_VA), "before the seal the allocator path works");
    let filereq = |va: u64| Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [va, 4096, 3, 1] };
    assert_eq!(k.syscall(t, filereq(ANON_VA + 0x20_0000)), SysResult::Invalid, "before the seal a file map with no volume attached is Invalid");
    let used = k.frames_in_use();
    assert_eq!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::WRITE)), Ok(()));
    assert_eq!(k.syscall(t, req(ANON_VA + 0x10_0000)), SysResult::Denied, "after it, no frame comes from the allocator");
    assert_eq!(k.frames_in_use(), used, "and none was taken");
    assert_eq!(k.syscall(t, filereq(ANON_VA + 0x20_0000)), SysResult::Denied, "a file map takes page-cache frames from the allocator too, so it is closed as well");
    assert_eq!(k.map_anonymous_from(t, &ut, ANON_VA + 0x10_0000, 4096), Ok(()), "the charged path still works");
}

/// **A destroyed CNode's frames are not re-issued while its slots are still being torn down** (review of sched_2b2d, finding 1, found by `every_short_sequence_on_the_slot_tree...` at the sequence
/// `[12, 9, 9, 9, 2]`): a CNode is retyped, the revoke destroys it (its slot teardown is queued work, one capability per unit), and the next retype from the same untyped was handed the CNode's
/// frames while the CNode's header and records, which live IN those frames, were still registered: the notification's words overwrote the header and the audit reported
/// "a header that does not verify". The tombstone of a CNode stays (its frames stay charged) until its teardown has finished.
/// Planted fault `plant_cnode_frames_reclaimed_early` (the tombstone is reclaimed at the kill, as before) -> RED.
#[test]
fn a_destroyed_cnodes_frames_are_not_reissued_before_its_teardown_has_finished() {
    let (mut k, ut, _r, _d, t) = invoke_world();
    let free0 = k.untyped_free_frames(&ut);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 1 }, 1, (1, 4), 6), Ok(()));
    for step in 0..3 {
        let _ = k.cs_revoke_step(t, (0, 4), 1);
        assert_eq!(k.cspace_invariants(), Ok(()), "revoke step {step}: slot tree");
        assert_eq!(k.untyped_invariants(), Ok(()), "revoke step {step}: untyped tree");
    }
    // the next object made from the untyped must not land on the destroyed CNode's header
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 2), Ok(()));
    assert_eq!(k.cspace_invariants(), Ok(()), "after the notification took its frame: slot tree");
    assert_eq!(k.untyped_invariants(), Ok(()), "after the notification took its frame: untyped tree");
    // and once everything is torn down and revoked, every frame is free again
    let mut guard = 0;
    loop {
        guard += 1;
        assert!(guard < 1000, "the revoke did not finish");
        match k.cs_revoke_step(t, (0, 4), 1) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            other => panic!("revoke gave {other:?}"),
        }
    }
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), free0, "every frame came back");
}

/// **CNODE-HDR-1 (a): a CNode's table index has ONE lifetime.** Found by `every_short_sequence_on_the_slot_tree...` at the sequence `[12, 0, 15, 12, 2]` once its count assertion was fixed: a CNode (A) is retyped,
/// a frame is retyped after it, A's capability is DELETED (its slots are torn down at once, its tombstone stays because the frame sits after it), and a second CNode (B) is retyped. The slot-tree side had
/// given A's table index back at the end of the teardown while the object table still filed A's tombstone under it, so B took the same index and the filing was refused (`Dup`, reported `Exhausted`).
/// The index now goes back only when the tombstone's header is gone too. Asserts: B is made, the slot tree and the untyped tree audit clean, and once everything is revoked every frame is free again.
/// Planted fault `plant_cnode_hdr_idx_early` (the teardown gives the index back at once, as before) -> RED (B is refused).
#[test]
fn a_cnodes_table_index_is_not_reused_while_its_tombstone_is_still_filed() {
    let (mut k, ut, _r, _d, t) = invoke_world();
    let free0 = k.untyped_free_frames(&ut);
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 1 }, 1, (1, 4), 6), Ok(()), "A");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0), Ok(()), "the frame after A");
    assert_eq!(k.cs_delete(t, (in_d(6), 7)), Ok(()), "A's last capability goes: A is a tombstone that is not at the end of the region");
    assert_eq!(k.cspace_invariants(), Ok(()), "after the delete: slot tree");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::CNode { bits: 1 }, 1, (1, 4), 6), Ok(()), "B must be made: its index is not A's while A's tombstone is filed");
    assert_eq!(k.cspace_invariants(), Ok(()), "after B: slot tree");
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Notification, 1, (1, 4), 2), Ok(()), "a notification after B");
    assert_eq!(k.cspace_invariants(), Ok(()), "after the notification: slot tree");
    assert_eq!(k.untyped_invariants(), Ok(()), "after the notification: untyped tree");
    let mut guard = 0;
    loop {
        guard += 1;
        assert!(guard < 1000, "the revoke did not finish");
        match k.cs_revoke_step(t, (0, 4), 1) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            other => panic!("revoke gave {other:?}"),
        }
    }
    assert_eq!(k.cspace_invariants(), Ok(()));
    assert_eq!(k.untyped_free_frames(&ut), free0, "every frame came back");
}
