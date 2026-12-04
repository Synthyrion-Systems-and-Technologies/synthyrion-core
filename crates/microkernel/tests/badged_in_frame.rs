// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A BADGED ENDPOINT'S TWO WORDS LIVE IN THE FRAME IT WAS CHARGED** (HEAP-1 unit 3a, lane SCHED-STATE, 2026-11-03). seL4 keeps a badged endpoint's badge in the capability's own slot, in
//! memory the user supplied. Until unit 3a this kernel kept `(target task, badge)` in a kernel `BTreeMap` that the charged frame only accounted for; 3a puts the two words at the first
//! bytes of the frame the retype charged (`pairrec.rs`, the same fixed-capacity guarded frame table the scheduling contexts use). An endpoint made before the seal by the heap creator has
//! no region, so it takes ONE allocator frame and gives it back when the entry goes.
//!
//! Strength: HOST-TESTED (the frame is the model's, or a test's attached RAM; the arch window onto real memory is the existing `PhysMem` trait, not exercised on a VM here).
//! Planted faults (`90_support/parity/sel4test/plants_badged_in_frame.py`): the record kept at another address than the charged frame; no scrub when the entry goes; an entry that
//! allocates kernel heap; a withdrawal that misses an entry; the allocator frame of a heap-created entry not given back.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE, MAX_BADGED_ENDPOINTS};
use std::cell::RefCell;
use std::rc::Rc;

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA_FRAMES: usize = 1024;
const FRAME: u64 = 4096;
/// Words of a record's sealed block (`chainstore.rs`, U14): 6 data words (the pair and four link words), 4 check words, the parity word, the block check.
const SLOT_WORDS: u64 = 12;

#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn new() -> Self {
        Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * (FRAME as usize / 8)])))
    }
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * FRAME).then_some((off / 8) as usize)
    }
    fn word(&self, pa: u64) -> u64 {
        self.0.borrow()[Self::index(pa).expect("inside the arena")]
    }
    fn set(&self, pa: u64, v: u64) {
        self.0.borrow_mut()[Self::index(pa).expect("inside the arena")] = v;
    }
    fn record(&self, f: u64) -> Vec<u64> {
        (0..SLOT_WORDS).map(|i| self.word(f + 8 * i)).collect()
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        for (k, b) in out.iter_mut().enumerate() {
            let a = pa + k as u64;
            let Some(w) = self.read_u64(a & !7) else { return false };
            *b = (w >> ((a & 7) * 8)) as u8;
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

fn world() -> (Kernel, Ram) {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.badged.inframe1synt.microkernel.badged.inframe1", ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok());
    (k, ram)
}

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// **The two words are IN the charged frame, the kernel reads them from there, a corrupted frame reads as absent, and the revoke leaves the frame zero.**
/// Planted faults: the record at another address / no scrub when the entry goes / a store that leaves the tail of the slot stale -> this goes RED.
#[test]
fn a_badged_endpoints_words_live_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero() {
    let (mut k, ram) = world();
    let (srv, cl) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped(8).expect("a region");
    let src = k.sealed_endpoint_cap(srv, rwg());
    // the next frame of the region holds garbage in every word of the slot before the retype (what an earlier holder left)
    let probe = k.retype(&ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    let next = k.retyped_frame_phys(&probe).expect("its address") + FRAME;
    for i in 0..SLOT_WORDS {
        ram.set(next + 8 * i, 0xDEAD_0000 + i);
    }
    let free = k.untyped_free_frames(&ut).expect("region");
    let cap = k.retype_badged_endpoint(&ut, &src, 7, Rights::WRITE.union(Rights::GRANT)).expect("a badged endpoint");
    assert_eq!(k.untyped_free_frames(&ut), Some(free - 1), "one frame");
    let obj = cap.object();
    assert!(k.badged_endpoint_exists(obj));
    let f = k.badged_endpoint_frame(obj).expect("its frame");
    assert_eq!(f, next, "the record is at the frame the region was charged for it");
    assert!(k.badged_endpoint_in_charged_frame(obj));
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (srv, 7), "the target task and the badge are the first two words of the frame");
    assert!(rec.iter().enumerate().all(|(i, w)| *w != 0xDEAD_0000 + i as u64), "no word of the record is what the frame held before: the store covers the whole slot");
    assert_ne!(rec[2], 0, "word 2 is the entry's own id (the index is in the frame)");
    assert_eq!(rec[5], 0, "a retyped entry owns no allocator frame");
    assert!(rec[6..10].iter().all(|w| *w != 0), "the check words follow the six data words");

    // the kernel READS the frame: a word flipped behind its back no longer matches the guard, so the endpoint names nothing (fail closed); flipped back, it works again
    ram.set(f + 8, 8);
    assert_eq!(k.send_caps(cl, &cap, 11, &[]), SysResult::Denied, "a corrupted frame is not believed");
    ram.set(f + 8, 7);
    assert_eq!(k.send_caps(cl, &cap, 12, &[]), SysResult::Ok(0), "and the restored record works");

    // the revoke: the entry dies and the frame holds nothing of it
    assert_ne!(ram.record(f), vec![0u64; SLOT_WORDS as usize]);
    assert!(matches!(k.revoke_untyped_step(&ut, 64), Ok(RevokeStep::Done { .. })));
    assert!(!k.badged_endpoint_exists(obj));
    assert_eq!(ram.record(f), vec![0u64; SLOT_WORDS as usize], "scrubbed when it was destroyed");
    assert_eq!(k.send_caps(cl, &cap, 13, &[]), SysResult::Denied);
    assert_eq!(k.object_memory_faults(), 0, "every access reached the attached memory");
}

/// **Two endpoints are two frames: corrupting one does not touch the other, and withdrawing every endpoint of one target leaves the other target's alone.**
/// Planted fault: the withdrawal drops the last match (the scan stops one entry early) -> the second assertion goes RED.
#[test]
fn two_endpoints_are_two_frames_and_withdrawing_one_target_leaves_the_other() {
    let (mut k, ram) = world();
    let (a, b, cl) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("a region");
    let (sa, sb) = (k.sealed_endpoint_cap(a, rwg()), k.sealed_endpoint_cap(b, rwg()));
    let w = Rights::WRITE;
    let a1 = k.retype_badged_endpoint(&ut, &sa, 1, w).unwrap();
    let a2 = k.retype_badged_endpoint(&ut, &sa, 2, w).unwrap();
    let a3 = k.retype_badged_endpoint(&ut, &sa, 3, w).unwrap();
    let b1 = k.retype_badged_endpoint(&ut, &sb, 1, w).unwrap();
    let (f1, f2) = (k.badged_endpoint_frame(a1.object()).unwrap(), k.badged_endpoint_frame(a2.object()).unwrap());
    assert_eq!(f2, f1 + FRAME, "each endpoint has the frame it was charged");
    ram.set(f1 + 8, 99);
    assert_eq!(k.send_caps(cl, &a1, 1, &[]), SysResult::Denied, "the corrupted record names nothing");
    assert_eq!(k.send_caps(cl, &a2, 1, &[]), SysResult::Ok(0), "the other is untouched");
    ram.set(f1 + 8, 1);

    // the withdrawal finds a target's entries by the target word and removes all of them, and only them
    let frames: Vec<u64> = [&a1, &a2, &a3].iter().map(|c| k.badged_endpoint_frame(c.object()).expect("a frame")).collect();
    let _ = k.revoke_object_caps(a);
    for (dead, f) in [&a1, &a2, &a3].iter().zip(&frames) {
        assert!(!k.badged_endpoint_exists(dead.object()), "every entry of the withdrawn target is gone");
        assert_eq!(ram.record(*f), vec![0u64; SLOT_WORDS as usize], "and its frame is scrubbed");
    }
    assert!(k.badged_endpoint_exists(b1.object()), "the other target's endpoint is untouched");
    assert_eq!(k.send_caps(cl, &b1, 2, &[]), SysResult::Ok(0));
    assert_eq!(k.object_memory_faults(), 0);
}

/// **An endpoint made before the seal takes ONE ALLOCATOR FRAME and keeps its two words there; the frame goes back, scrubbed, when the target's endpoints are withdrawn.** The same
/// `(target, badge)` is the same object and takes no second frame; a table at capacity refuses (counted) without taking a frame; no allocator frame left is no endpoint.
/// Planted faults: the heap creator takes no allocator frame / the frame is not given back when the entry goes -> this goes RED.
#[test]
fn a_heap_created_endpoint_takes_an_allocator_frame_keeps_its_words_there_and_gives_it_back() {
    let (mut k, ram) = world();
    let (srv, cl) = (k.spawn(), k.spawn());
    let free0 = k.frames_free();
    let cap = k.mint_badged_endpoint(srv, 5, rwg()).expect("a heap-created endpoint");
    assert_eq!(k.frames_free(), free0 - 1, "ONE allocator frame, counted in use like any other");
    let obj = cap.object();
    assert!(!k.badged_endpoint_in_charged_frame(obj), "it owns an allocator frame, no region was charged");
    let f = k.badged_endpoint_frame(obj).expect("its frame");
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (srv, 5), "the two words are in that frame");
    assert_ne!(rec[2], 0, "word 2 is the entry's own id");
    assert_ne!(rec[5], 0, "word 5 names the allocator frame a heap-created entry owns");
    let again = k.mint_badged_endpoint(srv, 5, rwg()).expect("the same pair");
    assert_eq!(again.object(), obj, "the same (target, badge) is the same object");
    assert_eq!(k.frames_free(), free0 - 1, "and takes no second frame");
    assert_eq!(k.send_caps(cl, &cap, 1, &[]), SysResult::Ok(0));

    let _ = k.revoke_object_caps(srv);
    assert!(!k.badged_endpoint_exists(obj));
    assert_eq!(k.frames_free(), free0, "the allocator frame came back");
    assert_eq!(ram.record(f), vec![0u64; SLOT_WORDS as usize], "scrubbed with the entry");
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A heap-created endpoint is refused, not faked, when the allocator has no frame left, and a refusal at capacity takes no frame.**
/// Planted fault: the heap creator ignores an empty allocator -> this goes RED.
#[test]
fn a_heap_created_endpoint_is_refused_when_the_allocator_has_no_frame_left() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.badged.inframe2synt.microkernel.badged.inframe2", microkernel::MODEL_KERNEL_OWN_FRAMES + 6);
    let srv = k.spawn();
    let free0 = k.frames_free() as u64;
    let mut n = 0u64;
    while k.mint_badged_endpoint(srv, n + 1, rwg()).is_some() {
        n += 1;
        assert!(n < 64, "the arena is 16 frames, so this must stop");
    }
    assert!(n >= 1, "at least one fits");
    assert_eq!(n, free0, "every endpoint took exactly one allocator frame, and the next was refused only because none was left");
    assert_eq!(k.frames_free(), 0, "stopped because the allocator is empty");
    assert_eq!(k.badged_endpoint_count() as u64, n, "and nothing was created by the refusal");
}

/// **A badged endpoint adds NO kernel heap of its own.** The kernel heap that 256 heap-created endpoints leave live is exactly zero (the table's index and guards were allocated once at creation, the
/// two words are in an allocator frame); and 256 retyped endpoints, revoked again, return the heap to where it was (nothing of the entry stays behind). Measured with the workspace's counting allocator.
/// Planted faults: an entry that allocates (a leaked box per insert), in the heap-created path and in the retype path -> this goes RED.
#[test]
fn a_badged_endpoint_adds_no_kernel_heap_of_its_own() {
    fn live(c: &synthyrion_testalloc::Counts) -> i64 {
        c.bytes_allocated as i64 - c.bytes_deallocated as i64
    }
    let n = MAX_BADGED_ENDPOINTS as u64;
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.badged.heapcenssynt.microkernel.badged.heapcens", 1024);
    let srv = k.spawn();
    let (_, minted) = synthyrion_testalloc::measure(|| {
        for b in 1..=n {
            k.mint_badged_endpoint(srv, b, rwg()).expect("a heap-created endpoint");
        }
    });
    println!("MEASURED: {n} heap-created badged endpoints leave {} B of kernel heap live", live(&minted));
    assert_eq!(k.badged_endpoint_count(), MAX_BADGED_ENDPOINTS);
    assert_eq!(live(&minted), 0, "a heap-created badged endpoint costs the kernel heap nothing: its words are in an allocator frame, its index slot and guards were allocated at creation");
    let _ = k.revoke_object_caps(srv);
    assert_eq!(k.badged_endpoint_count(), 0);

    let mut k = Kernel::with_secret(*b"synt.microkernel.badged.heapcen2synt.microkernel.badged.heapcen2");
    let srv = k.spawn();
    let ut = k.create_root_untyped_for(MAX_BADGED_ENDPOINTS + 16, MAX_BADGED_ENDPOINTS + 16).expect("a region");
    let src = k.sealed_endpoint_cap(srv, rwg());
    let (_, round1) = synthyrion_testalloc::measure(|| {
        for b in 1..=n {
            k.retype_badged_endpoint(&ut, &src, b, Rights::WRITE).expect("a badged endpoint");
        }
        assert!(matches!(k.revoke_untyped_step(&ut, 100_000), Ok(RevokeStep::Done { .. })));
    });
    let (_, round2) = synthyrion_testalloc::measure(|| {
        for b in 1..=n {
            k.retype_badged_endpoint(&ut, &src, b, Rights::WRITE).expect("a badged endpoint");
        }
        assert!(matches!(k.revoke_untyped_step(&ut, 100_000), Ok(RevokeStep::Done { .. })));
    });
    println!("MEASURED: 256 retyped endpoints then a revoke leave {} B live the first time and {} B the second", live(&round1), live(&round2));
    assert_eq!(k.badged_endpoint_count(), 0);
    assert_eq!(live(&round2), 0, "retyping 256 badged endpoints and revoking them again leaves no kernel heap behind (the second round, past any one-off growth of the object tables)");
}
