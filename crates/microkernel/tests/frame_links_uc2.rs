// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! **HEAP-UC unit 1: the frames a kernel exit frees while a TLB shootdown is open are HELD in dense per-frame columns, not in a heap list with two index maps** (F6/F7: no kernel table keeps state that grows
//! with what happened to the frames; F29: the free and hold paths cost a fixed number of steps).
//! Before: `FrameHold` was a `VecDeque<HeldFrame>` plus two `BTreeMap<frame, count>` indexes, and a colour domain's free frames were a `Vec` scanned by `contains` and `retain`.
//! After: `framelink.rs`: columns sized once with the arena, an intrusive FIFO for the held frames and an intrusive stack per domain pool.
//! Plants (cargo features, never shipped): `plant_uc2_hold_side_list` (the heap list comes back beside the columns), `plant_uc2_release_ignores_epoch`, `plant_uc2_reheld_keeps_old_epoch`, `plant_uc2_pool_double_free`.
//! Strength: HOST-TESTED.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, TlbInval};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const V0: u64 = 0x5000_0000;
const PAGE: u64 = 4096;
const RA: u64 = 0xA000_0000;
const P1: u64 = 0xB000_0000;
const ARENA: u64 = 0x1000_0000;

fn map_anon(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, PAGE, 0, 0] })
}
fn unmap(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}
fn begin(k: &mut Kernel) -> u64 {
    let mut buf = [TlbInval::default(); 16];
    k.tlb_shootdown_begin(0, &mut buf).expect("begin").ticket
}
fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// A kernel with one task placed in the space `root`, and an anchor frame mapped so the page tables exist before anything is measured.
fn world(secret: &[u8; 64], root: u64) -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*secret);
    let ut = k.create_root_untyped(64).expect("region");
    let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0];
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert!(k.place_authorized(&sb, t, root).is_ok());
    assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    (k, t)
}

/// **RED on the pre-unit tree: freeing 300 frames while SMP tracking is on keeps NO bytes on the kernel heap.** Before, every held frame added two entries to the `BTreeMap` indexes of `FrameHold`
/// (nodes of about 200 B each, one per 11 entries) and a slot of the `VecDeque`; the queue is now the frames' own `next` column. Plant `plant_uc2_hold_side_list` -> RED (a heap list beside the columns).
#[test]
fn a_frame_held_for_a_shootdown_is_not_a_kernel_heap_entry() {
    let (mut k, t) = world(b"synt.microkernel.heap.uc2.hold.1synt.microkernel.heap.uc2.hold.1", RA);
    let n = 300u64;
    for i in 0..n {
        assert!(matches!(map_anon(&mut k, t, V0 + i * PAGE), SysResult::Ok(_)), "page {i}");
    }
    assert_eq!(k.smp_tlb_enable(1), Ok(()));
    let (r, c) = synthyrion_testalloc::measure(|| (0..n).all(|i| unmap(&mut k, t, V0 + i * PAGE) == SysResult::Ok(PAGE)));
    assert!(r, "every unmap succeeded");
    assert_eq!(k.tlb_held_frames(), n as usize, "every freed frame is held");
    assert!(live(&c) <= 512, "{} heap bytes kept for {n} held frames: the held frames are heap entries", live(&c));
}

/// **Enabling SMP tracking reserves nothing for the held frames** (the old enable reserved room for 1,024 `HeldFrame`s with `try_reserve`: 24 KiB of heap, and a refusal path of its own).
/// The cores' own two bit maps are the only allocation; they do not depend on how many frames will be held.
#[test]
fn enabling_smp_tracking_reserves_nothing_for_the_held_frames() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.heap.uc2.enab.1synt.microkernel.heap.uc2.enab.1");
    let (r, c) = synthyrion_testalloc::measure(|| k.smp_tlb_enable(1));
    assert_eq!(r, Ok(()));
    assert!(c.bytes_allocated < 8192, "{} bytes allocated by enable: room for the held frames is reserved", c.bytes_allocated);
}

/// **The held frames leave in the order of their epochs, a prefix at a time.** a is freed in epoch 0; the shootdown of epoch 0 begins; b is freed in epoch 1. Completing ticket 0 releases a ONLY
/// (b may still be cached on a core that has not acknowledged epoch 1); the next shootdown releases b. Plant `plant_uc2_release_ignores_epoch` -> RED (b goes with a).
#[test]
fn a_completed_shootdown_releases_only_the_frames_of_its_epoch_and_earlier() {
    let (mut k, t) = world(b"synt.microkernel.heap.uc2.epoch1synt.microkernel.heap.uc2.epoch1", RA);
    for i in 0..2u64 {
        assert!(matches!(map_anon(&mut k, t, V0 + i * PAGE), SysResult::Ok(_)));
    }
    assert_eq!(k.smp_tlb_enable(1), Ok(()));
    assert_eq!(unmap(&mut k, t, V0), SysResult::Ok(PAGE));
    let ticket = begin(&mut k);
    assert_eq!(unmap(&mut k, t, V0 + PAGE), SysResult::Ok(PAGE));
    assert_eq!(k.tlb_held_frames(), 2);
    assert_eq!(k.tlb_shootdown_complete(ticket), Ok(1), "only the frame freed in epoch 0 is released");
    assert_eq!(k.tlb_held_frames(), 1, "the frame freed in epoch 1 stays held");
    let t2 = begin(&mut k);
    assert_eq!(k.tlb_shootdown_complete(t2), Ok(1));
    assert_eq!(k.tlb_held_frames(), 0);
}

/// **A coloured domain's freed frames are held out of its pool and come back to IT at the release.** The domain donates six frames; its task maps two of them (anonymous frames come only from the domain's pool)
/// and unmaps them with SMP tracking on: the pool does not get them back until the shootdown completes, and then it does (not the shared allocator).
#[test]
fn a_coloured_domains_held_frames_return_to_its_pool_at_the_release() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.heap.uc2.pool.1synt.microkernel.heap.uc2.pool.1");
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, P1), Ok(true));
    assert!(k.set_colour_bits(2));
    assert_eq!(k.set_domain_colours(P1, 0b0011), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let frames: Vec<u64> = (0u64..).map(|i| ARENA + 0x40_0000 + i * PAGE).filter(|a| matches!((a >> 12) & 3, 0 | 1)).take(24).collect();
    assert_eq!(k.donate_colour_frames(&auth, P1, &frames), SysResult::Ok(24));
    assert_eq!(k.smp_tlb_enable(1), Ok(()));
    assert!(matches!(map_anon(&mut k, t, V0), SysResult::Ok(_)));
    assert!(matches!(map_anon(&mut k, t, V0 + PAGE), SysResult::Ok(_)));
    let before = k.colour_pool_free(P1);
    assert_eq!(unmap(&mut k, t, V0), SysResult::Ok(PAGE));
    assert_eq!(unmap(&mut k, t, V0 + PAGE), SysResult::Ok(PAGE));
    assert_eq!(k.colour_pool_free(P1), before, "held, not back on the pool yet");
    assert_eq!(k.tlb_held_frames(), 2);
    let ticket = begin(&mut k);
    assert_eq!(k.tlb_shootdown_complete(ticket), Ok(2));
    assert_eq!(k.colour_pool_free(P1), before + 2, "released to the domain's own pool");
}
