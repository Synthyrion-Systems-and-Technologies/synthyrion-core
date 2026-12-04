// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29-SYSCALL: `dispatch_unmap` takes its pages in BATCHES of `UNMAP_BATCH` (64), and batching must not let a frame of an earlier batch be REUSED before the shootdown that covers it has completed.**
//!
//! What makes "queued" enough, stated at the mechanism (`src/tlbcores.rs`, rule 2): with SMP TLB tracking on, `Spaces::free_frame` HOLDS a freed frame (validated and scrubbed, but kept out of the allocator) under
//! the open epoch; only the shootdown that drains the epoch (`tlb_shootdown_begin` ... `tlb_shootdown_complete`) releases it. That is independent of how many pages one kernel call frees and of the order the
//! frames are freed in: the batch loop frees each batch's frames through the SAME `release_frame_kernel` -> `free_frame` as the old single loop, so a batch-1 frame is held while batch 2 is still being walked and
//! after the call returns, until the shootdown completes.
//!
//! The test: a region of 70 pages (two batches: 64 + 6) is mapped and unmapped on a kernel with SMP tracking on and the shootdown NOT yet begun; all 70 frames are held, none is back in the allocator, and a
//! fresh allocation of 70 pages gets none of them; after `tlb_shootdown_begin` (still open) the same holds; only after `tlb_shootdown_complete` are the 70 frames released.
//! Plant `plant_shoot_hold_off` (a freed frame goes straight back to the allocator) turns it RED: `cargo test -p microkernel --test f29_unmap_batches --features plant_shoot_hold_off`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the legacy `syscall` path carries `MapMemory` / `Unmap`

use std::collections::BTreeSet;

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_capauth::SealedCap;
use microkernel::{Kernel, RetypeKind, TlbInval};

const PAGE: u64 = 4096;
const V: u64 = 0x5000_0000;
const V2: u64 = 0x6000_0000;
/// Two batches: the first takes 64 pages, the second 6.
const PAGES: u64 = 70;
const ROOT: u64 = 0xA000_0000;

fn setup() -> (Kernel, u64) {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.f29.unmap.batches.test.1synt.microkernel.f29.un", 8192);
    let ut = k.create_root_untyped(4096).expect("region");
    let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0];
    let (sp, sb): (SealedCap, SealedCap) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert!(k.place_authorized(&sb, t, ROOT).is_ok(), "placed");
    assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()), "the anchor makes the space exist");
    assert_eq!(k.smp_tlb_enable(2), Ok(()));
    (k, t)
}

fn map(k: &mut Kernel, t: u64, v: u64, pages: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, pages * PAGE, 0, 0] })
}

fn unmap(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}

fn frames_of(k: &Kernel, t: u64, v: u64, pages: u64) -> BTreeSet<u64> {
    (0..pages).map(|p| k.translate(t, v + p * PAGE).0.expect("mapped").0 & !0xfff).collect()
}

#[test]
fn a_frame_of_the_first_batch_is_not_reusable_before_the_shootdown_completes() {
    let (mut k, t) = setup();
    assert!(matches!(map(&mut k, t, V, PAGES), SysResult::Ok(_)), "70 pages mapped");
    let victims = frames_of(&k, t, V, PAGES);
    assert_eq!(victims.len() as u64, PAGES, "70 distinct frames");
    let in_use = k.frames_in_use();
    let held_before = k.tlb_held_frames();

    assert_eq!(unmap(&mut k, t, V), SysResult::Ok(PAGES * PAGE), "the whole region is unmapped, in two batches");
    assert_eq!(k.tlb_held_frames(), held_before + PAGES as usize, "all 70 frames, those of batch 1 included, are HELD");
    assert_eq!(k.frames_in_use(), in_use, "and none is back in the allocator");

    // an allocation now (the shootdown has not begun) must not get a held frame
    assert!(matches!(map(&mut k, t, V2, PAGES), SysResult::Ok(_)), "70 more pages mapped");
    let fresh = frames_of(&k, t, V2, PAGES);
    assert!(fresh.is_disjoint(&victims), "a held frame was handed out again: {:?}", fresh.intersection(&victims).collect::<Vec<_>>());

    // the shootdown is open but not complete: still held, still not reusable
    let mut buf = [TlbInval::default(); 16];
    let plan = k.tlb_shootdown_begin(0, &mut buf).expect("a shootdown opens");
    assert_eq!(k.tlb_held_frames(), held_before + PAGES as usize, "still held while the acknowledgements are pending");
    assert!(matches!(map(&mut k, t, V2 + PAGES * PAGE, 1), SysResult::Ok(_)));
    let one = frames_of(&k, t, V2 + PAGES * PAGE, 1);
    assert!(one.is_disjoint(&victims), "a held frame was handed out while the shootdown was open");

    // only the completion releases them
    assert_eq!(k.tlb_shootdown_complete(plan.ticket), Ok(PAGES as usize), "the open ticket completes and releases the 70 frames");
    assert_eq!(k.tlb_held_frames(), held_before, "nothing is held after the completion");
}
