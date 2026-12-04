// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A SIGNAL SLOT'S TWO WORDS LIVE IN THE FRAME IT WAS CHARGED** (HEAP-1 unit 3b, lane SCHED-STATE, 2026-11-04). A signal slot is `(notification, badge)`: the capability ORs its badge into the
//! notification. Until unit 3b this kernel kept the pair in a kernel `BTreeMap` that the charged frame only accounted for; 3b puts the two words at the first bytes of the frame the retype
//! charged (`pairrec.rs`, the same fixed-capacity guarded frame table the badged endpoints and the scheduling contexts use). A slot made before the seal by the heap creator has no region,
//! so it takes ONE allocator frame and gives it back when the slot goes.
//!
//! Strength: HOST-TESTED (the frame is the model's, or a test's attached RAM; the arch window onto real memory is the existing `PhysMem` trait, not exercised on a VM here).
//! Planted faults (`90_support/parity/sel4test/plants_signal_in_frame.py`): the record kept at another address than the charged frame; no scrub when the slot goes; a slot that allocates
//! kernel heap; a notification's death that misses a slot; the allocator frame of a heap-created slot not given back.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::SysResult;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE, MAX_SIGNAL_SLOTS};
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
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.signal.inframe1synt.microkernel.signal.inframe1", ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok());
    (k, ram)
}

/// **The two words are IN the charged frame, the kernel reads them from there, a corrupted frame reads as absent, and the revoke leaves the frame zero.**
/// Planted faults: the record at another address / no scrub when the slot goes / a store that leaves the tail of the slot stale -> this goes RED.
#[test]
fn a_signal_slots_words_live_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero() {
    let (mut k, ram) = world();
    let t = k.spawn();
    let home = k.create_root_untyped(4).expect("a region for the notification");
    let nobj = k.retype(&home, RetypeKind::Notification, 1).expect("a notification").remove(0);
    let n = k.retyped_notification(&nobj).expect("its id");
    let ut = k.create_root_untyped(8).expect("a region");
    // the next frame of the region holds garbage in every word of the slot before the retype (what an earlier holder left)
    let probe = k.retype(&ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    let next = k.retyped_frame_phys(&probe).expect("its address") + FRAME;
    for i in 0..SLOT_WORDS {
        ram.set(next + 8 * i, 0xDEAD_0000 + i);
    }
    let free = k.untyped_free_frames(&ut).expect("region");
    let sig = k.retype_signal_slot(&ut, &nobj, 0b101).expect("a signal slot");
    assert_eq!(k.untyped_free_frames(&ut), Some(free - 1), "one frame");
    let obj = sig.object();
    assert!(k.signal_slot_exists(obj));
    let f = k.signal_slot_frame(obj).expect("its frame");
    assert_eq!(f, next, "the record is at the frame the region was charged for it");
    assert!(k.signal_slot_in_charged_frame(obj));
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (n, 0b101), "the notification and the badge are the first two words of the frame");
    assert!(rec.iter().enumerate().all(|(i, w)| *w != 0xDEAD_0000 + i as u64), "no word of the record is what the frame held before: the store covers the whole slot");
    assert_ne!(rec[2], 0, "word 2 is the entry's own id (the index is in the frame)");
    assert_eq!(rec[5], 0, "a retyped entry owns no allocator frame");
    assert!(rec[6..10].iter().all(|w| *w != 0), "the check words follow the six data words");

    // the kernel READS the frame: a word flipped behind its back no longer matches the guard, so the slot names nothing (fail closed); flipped back, it works again
    ram.set(f + 8, 0b111);
    assert_eq!(k.signal(t, &sig), SysResult::Denied, "a corrupted frame is not believed");
    assert_eq!(k.notification_word(n), Some(0), "and nothing was signalled");
    ram.set(f + 8, 0b101);
    assert_eq!(k.signal(t, &sig), SysResult::Ok(0), "and the restored record works");
    assert_eq!(k.notification_word(n), Some(0b101), "the badge was ORed in from the frame's word");

    // the revoke: the slot dies and the frame holds nothing of it
    assert_ne!(ram.record(f), vec![0u64; SLOT_WORDS as usize]);
    assert!(matches!(k.revoke_untyped_step(&ut, 64), Ok(RevokeStep::Done { .. })));
    assert!(!k.signal_slot_exists(obj));
    assert_eq!(ram.record(f), vec![0u64; SLOT_WORDS as usize], "scrubbed when it was destroyed");
    assert_eq!(k.signal(t, &sig), SysResult::Denied);
    assert_eq!(k.object_memory_faults(), 0, "every access reached the attached memory");
}

/// **Two slots are two frames, corrupting one does not touch the other, and a notification's death takes every slot that raised it and only those.**
/// Planted fault: the notification's death misses the first slot (the walk starts one entry late) -> the second assertion goes RED.
#[test]
fn two_slots_are_two_frames_and_a_notifications_death_takes_exactly_its_slots() {
    let (mut k, ram) = world();
    let t = k.spawn();
    let home = k.create_root_untyped(4).expect("a region");
    let home_b = k.create_root_untyped(4).expect("another region");
    let na = k.retype(&home, RetypeKind::Notification, 1).unwrap().remove(0);
    let nb = k.retype(&home_b, RetypeKind::Notification, 1).unwrap().remove(0);
    let ut = k.create_root_untyped(16).expect("a region");
    let a1 = k.retype_signal_slot(&ut, &na, 1).unwrap();
    let a2 = k.retype_signal_slot(&ut, &na, 2).unwrap();
    let a3 = k.retype_signal_slot(&ut, &na, 4).unwrap();
    let b1 = k.retype_signal_slot(&ut, &nb, 8).unwrap();
    let (f1, f2) = (k.signal_slot_frame(a1.object()).unwrap(), k.signal_slot_frame(a2.object()).unwrap());
    assert_eq!(f2, f1 + FRAME, "each slot has the frame it was charged");
    ram.set(f1 + 8, 99);
    assert_eq!(k.signal(t, &a1), SysResult::Denied, "the corrupted record names nothing");
    assert_eq!(k.signal(t, &a2), SysResult::Ok(0), "the other is untouched");
    ram.set(f1 + 8, 1);

    // the notification `a` is destroyed (its region is revoked): every slot that raised it goes, the other notification's slot stays
    let frames: Vec<u64> = [&a1, &a2, &a3].iter().map(|c| k.signal_slot_frame(c.object()).expect("a frame")).collect();
    let fb = k.signal_slot_frame(b1.object()).expect("b's frame");
    assert!(matches!(k.revoke_untyped_step(&home, 64), Ok(RevokeStep::Done { .. })));
    for (dead, f) in [&a1, &a2, &a3].iter().zip(&frames) {
        assert!(!k.signal_slot_exists(dead.object()), "every slot of a destroyed notification is gone");
        assert_eq!(ram.record(*f), vec![0u64; SLOT_WORDS as usize], "and its frame is scrubbed");
    }
    assert!(k.signal_slot_exists(b1.object()), "the other notification's slot is untouched");
    assert_eq!((ram.word(fb), ram.word(fb + 8)), (k.retyped_notification(&nb).unwrap(), 8));
    assert_eq!(k.signal(t, &b1), SysResult::Ok(0));
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A slot made before the seal takes ONE ALLOCATOR FRAME and keeps its two words there; the frame goes back, scrubbed, when the slot goes** (here with its notification). A table
/// at capacity refuses without taking a frame.
/// Planted faults: the heap creator takes no allocator frame / the frame is not given back when the slot goes -> this goes RED.
#[test]
fn a_heap_created_slot_takes_an_allocator_frame_keeps_its_words_there_and_gives_it_back() {
    let (mut k, ram) = world();
    let t = k.spawn();
    let home = k.create_root_untyped(4).expect("a region for the notification");
    let nobj = k.retype(&home, RetypeKind::Notification, 1).expect("a notification").remove(0);
    let n = k.retyped_notification(&nobj).expect("its id");
    let free0 = k.frames_free();
    let cap = k.sealed_signal_cap(n, 0b11).expect("a heap-created slot");
    assert_eq!(k.frames_free(), free0 - 1, "ONE allocator frame, counted in use like any other");
    let obj = cap.object();
    assert!(!k.signal_slot_in_charged_frame(obj), "it owns an allocator frame, no region was charged");
    let f = k.signal_slot_frame(obj).expect("its frame");
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (n, 0b11), "the two words are in that frame");
    assert_ne!(rec[2], 0, "word 2 is the entry's own id");
    assert_ne!(rec[5], 0, "word 5 names the allocator frame a heap-created entry owns");
    assert_eq!(k.signal(t, &cap), SysResult::Ok(0));
    assert_eq!(k.notification_word(n), Some(0b11));

    assert!(matches!(k.revoke_untyped_step(&home, 64), Ok(RevokeStep::Done { .. })), "the notification is destroyed");
    assert!(!k.signal_slot_exists(obj), "the slot died with its notification");
    assert_eq!(k.frames_free(), free0, "the slot's allocator frame came back");
    assert_eq!(ram.record(f), vec![0u64; SLOT_WORDS as usize], "scrubbed with the slot");
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A heap-created slot is refused, not faked, when the allocator has no frame left.**
/// Planted fault: the heap creator ignores an empty allocator -> this goes RED.
#[test]
fn a_heap_created_slot_is_refused_when_the_allocator_has_no_frame_left() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.signal.inframe2synt.microkernel.signal.inframe2", microkernel::SHARE_TABLE_FRAMES + 6);
    let n = k.create_notification();
    assert_ne!(n, 0);
    let free0 = k.frames_free() as u64;
    let mut made = 0u64;
    while k.sealed_signal_cap(n, made + 1).is_some() {
        made += 1;
        assert!(made < 64, "the arena is 16 frames, so this must stop");
    }
    assert!(made >= 1, "at least one fits");
    assert_eq!(made, free0, "every slot took exactly one allocator frame, and the next was refused only because none was left");
    assert_eq!(k.frames_free(), 0);
    assert_eq!(k.signal_slot_count() as u64, made, "and nothing was created by the refusal");
}

/// **A signal slot adds NO kernel heap of its own.** The kernel heap that 256 heap-created slots leave live is exactly zero (the table's index and guards were allocated once at creation, the two
/// words are in an allocator frame); and 256 retyped slots, revoked again, return the heap to where it was. Measured with the workspace's counting allocator.
/// Planted faults: a slot that allocates (a leaked box per insert), in the heap-created path and in the retype path -> this goes RED.
#[test]
fn a_signal_slot_adds_no_kernel_heap_of_its_own() {
    fn live(c: &synthyrion_testalloc::Counts) -> i64 {
        c.bytes_allocated as i64 - c.bytes_deallocated as i64
    }
    let n = MAX_SIGNAL_SLOTS as u64;
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.signal.heapcenssynt.microkernel.signal.heapcens", 1024);
    let nid = k.create_notification();
    let (_, minted) = synthyrion_testalloc::measure(|| {
        for b in 1..=n {
            k.sealed_signal_cap(nid, b).expect("a heap-created slot");
        }
    });
    println!("MEASURED: {n} heap-created signal slots leave {} B of kernel heap live", live(&minted));
    assert_eq!(k.signal_slot_count(), MAX_SIGNAL_SLOTS);
    assert_eq!(live(&minted), 0, "a heap-created signal slot costs the kernel heap nothing: its words are in an allocator frame, its index slot and guards were allocated at creation");

    let mut k = Kernel::with_secret(*b"synt.microkernel.signal.heapcen2synt.microkernel.signal.heapcen2");
    let home = k.create_root_untyped(4).expect("a region");
    let nobj = k.retype(&home, RetypeKind::Notification, 1).expect("a notification").remove(0);
    let ut = k.create_root_untyped_for(MAX_SIGNAL_SLOTS + 16, MAX_SIGNAL_SLOTS + 16).expect("a region");
    let round = |k: &mut Kernel| {
        for b in 1..=n {
            k.retype_signal_slot(&ut, &nobj, b).expect("a signal slot");
        }
        assert!(matches!(k.revoke_untyped_step(&ut, 100_000), Ok(RevokeStep::Done { .. })));
    };
    let (_, round1) = synthyrion_testalloc::measure(|| round(&mut k));
    let (_, round2) = synthyrion_testalloc::measure(|| round(&mut k));
    println!("MEASURED: 256 retyped slots then a revoke leave {} B live the first time and {} B the second", live(&round1), live(&round2));
    assert_eq!(k.signal_slot_count(), 0);
    assert_eq!(live(&round2), 0, "retyping 256 signal slots and revoking them again leaves no kernel heap behind (the second round, past any one-off growth of the object tables)");
}
