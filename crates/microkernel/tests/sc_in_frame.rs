// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A SCHEDULING CONTEXT'S STATE LIVES IN THE FRAME IT WAS CHARGED** (F6/F7-h, lane SCHED-STATE, 2026-11-01). seL4 keeps a scheduling context in the untyped memory it was retyped from.
//! Until F6/F7-h step 2 this kernel kept it in a `BTreeMap` the charged frame only accounted for; step 2 moved the working copy into a kernel-reserved block; this step puts a RETYPED
//! context's 32 words (`framemap.rs`: the budget, the period, the consumed time, the binding, the refill queue and its count) at the first byte of the frame its region was charged
//! for it. A context made before the seal by the heap creator has no frame of its own and uses a slot of the reserved block.
//!
//! These tests ATTACH their own RAM and look at the frame behind the kernel's back, and write it behind the kernel's back and see the kernel read it.
//!
//! Strength: HOST-TESTED (the frame is the model's; the arch window onto real memory is the existing `PhysMem` trait, not exercised on a VM here).
//! Planted faults (`90_support/parity/sel4test/plants_sc_in_frame.py`): the record kept at another address than the charged frame; no scrub when the context is destroyed; the stored
//! record not covering the whole slot (stale words survive); a placement over another record's slot accepted.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE, SCHED_CONTEXT_BASE};
use std::cell::RefCell;
use std::rc::Rc;

const ARENA_FRAMES: usize = 1024;
const FRAME: u64 = 4096;
/// Words of a context's record (`framemap::SLOT_WORDS`).
const SLOT_WORDS: u64 = 32;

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
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.sc.inframe.0001synt.microkernel.sc.inframe.0001", ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok());
    (k, ram)
}

/// **The record is IN the charged frame, the kernel reads it from there, a corrupted frame reads as absent, and the revoke leaves the frame zero.**
/// Planted faults: the record at another address / no scrub on destroy / a store that leaves the tail of the slot stale -> this goes RED.
#[test]
fn a_contexts_state_lives_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero() {
    let (mut k, ram) = world();
    let ut = k.create_root_untyped(24).expect("a region");
    let free = k.untyped_free_frames(&ut).expect("region");
    // the next frame of the region holds garbage in every word of the slot before the retype (what an earlier holder left)
    let probe = k.retype(&ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    let next = k.retyped_frame_phys(&probe).expect("its address") + FRAME;
    for i in 0..SLOT_WORDS {
        ram.set(next + 8 * i, 0xDEAD_0000 + i);
    }
    let obj = k.retype(&ut, RetypeKind::SchedContext { budget: 3, period: 10 }, 1).expect("a context").remove(0);
    assert_eq!(k.untyped_free_frames(&ut), Some(free - 2), "a frame and the context: one frame each");
    let sid = SCHED_CONTEXT_BASE | 1;
    assert!(k.sched_context_exists(sid));
    let f = k.sched_context_frame(sid).expect("its frame");
    assert_eq!(f, next, "the record is at the frame the region was charged for it");
    assert!(k.sched_context_in_charged_frame(sid));
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (3, 10), "budget and period are the first words of the frame");
    assert_eq!((rec[8], rec[9]), (0, 3), "the refill queue starts with the whole budget available now");
    assert_eq!(rec[24], 2, "and holds one refill (release, amount)");
    assert!(rec.iter().enumerate().all(|(i, w)| *w != 0xDEAD_0000 + i as u64), "no word of the record is what the frame held before: the store covers the whole slot");
    assert_eq!(rec[25], sid, "word 25 is the context's own id (the index is in the frame: U1)");
    assert_eq!(rec[28], 0, "a retyped context owns no allocator frame");
    assert!(rec[29..].iter().all(|w| *w == 0), "and the data words no field uses are zero");
    assert_eq!(k.sched_context_budget(sid), Some(3));

    // the kernel READS the frame: a word flipped behind its back no longer matches the guard, so the context reads as absent (fail closed); flipped back, it reads again
    ram.set(f, 4);
    assert_eq!(k.sched_context_budget(sid), None, "a corrupted frame is not believed");
    ram.set(f, 3);
    assert_eq!(k.sched_context_budget(sid), Some(3));

    // the context's capability still works against the frame
    let sc = k.sched_context_cap(&obj).expect("its capability");
    let t = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
    let tid = k.retyped_task_id(&t).expect("task id");
    assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(tid, Rights::WRITE)), Ok(()));
    assert_eq!(ram.word(f + 8 * 4), tid + 1, "the binding (the running task) is word 4 of the frame");

    // the revoke: the context dies and the frame holds nothing of it
    assert_ne!(ram.record(f), vec![0u64; SLOT_WORDS as usize]);
    assert!(matches!(k.revoke_untyped_step(&ut, 64), Ok(RevokeStep::Done { .. })));
    assert!(!k.sched_context_exists(sid));
    assert_eq!(ram.record(f), vec![0u64; SLOT_WORDS as usize], "scrubbed when it was destroyed");
    assert_eq!(k.object_memory_faults(), 0, "every access reached the attached memory");
}

/// **Two contexts are two frames: corrupting one does not touch the other, and a frame is read only by the context charged for it.**
/// Planted fault: the second record placed over the first's slot -> the first assertion goes RED.
#[test]
fn two_contexts_are_two_frames_and_one_corrupt_frame_does_not_reach_the_other() {
    let (mut k, ram) = world();
    let ut = k.create_root_untyped(8).expect("a region");
    k.retype(&ut, RetypeKind::SchedContext { budget: 2, period: 8 }, 2).expect("two contexts");
    let (a, b) = (SCHED_CONTEXT_BASE | 1, SCHED_CONTEXT_BASE | 2);
    let (fa, fb) = (k.sched_context_frame(a).unwrap(), k.sched_context_frame(b).unwrap());
    assert_eq!(fb, fa + FRAME, "each context has the frame it was charged");
    ram.set(fa + 8, 99);
    assert_eq!(k.sched_context_budget(a), None, "the corrupted record reads as absent");
    assert_eq!(k.sched_context_budget(b), Some(2), "the other is untouched");
    assert_eq!(ram.word(fb + 8), 8);
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A context made before the seal by the heap creator takes ONE ALLOCATOR FRAME and keeps its record there** (F6/F7 gap 1): the frame is counted in use, holds the record's words, is not a
/// region-charged frame, and when no allocator frame is left the creator is `Exhausted` and creates nothing.
/// Planted faults: the heap creator keeps the record somewhere else (the old reserved block) / does not take a frame / takes a frame and leaks it on a refusal -> this goes RED.
#[test]
fn a_heap_created_context_takes_an_allocator_frame_and_keeps_its_record_there() {
    let (mut k, ram) = world();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let before = k.frames_in_use();
    k.create_sched_context(&auth, 3, 12).expect("a heap context");
    let heap = SCHED_CONTEXT_BASE | 1;
    assert_eq!(k.frames_in_use(), before + 1, "one allocator frame, counted in use");
    assert!(!k.sched_context_in_charged_frame(heap), "no region was charged for it");
    let f = k.sched_context_frame(heap).expect("its frame");
    assert_eq!(f % FRAME, 0, "it is a whole frame, the record at its first byte");
    let rec = ram.record(f);
    assert_eq!((rec[0], rec[1]), (3, 12), "budget and period are the first words of the frame");
    assert_eq!(k.sched_context_budget(heap), Some(3));
    ram.set(f, 9);
    assert_eq!(k.sched_context_budget(heap), None, "a corrupted frame is not believed");
    ram.set(f, 3);
    assert_eq!(k.sched_context_budget(heap), Some(3));
    // a retyped one is in its region's frame: the two are different frames
    let ut = k.create_root_untyped(8).expect("a region");
    k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 4 }, 1).expect("a retyped context");
    let typed = SCHED_CONTEXT_BASE | 2;
    assert!(k.sched_context_in_charged_frame(typed));
    assert_ne!(f / FRAME, k.sched_context_frame(typed).unwrap() / FRAME);
    assert_eq!(k.object_memory_faults(), 0);
}

/// With no allocator frame left the heap creator is `Exhausted` and creates nothing (no context, no frame taken, the id not consumed as a live context).
#[test]
fn the_heap_creator_is_exhausted_when_the_allocator_has_no_frame_left() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.sc.inframe.0002synt.microkernel.sc.inframe.0002", microkernel::SHARE_TABLE_FRAMES + 3);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let free = k.frames_free();
    assert!(free >= 1 && free <= 4, "a small arena ({free} free)");
    for _ in 0..free {
        k.create_sched_context(&auth, 1, 4).expect("a frame is left");
    }
    let n = k.sched_context_count();
    assert_eq!(k.frames_free(), 0);
    assert_eq!(k.create_sched_context(&auth, 1, 4).err(), Some(microkernel::ObjError::Exhausted), "no frame left: refused");
    assert_eq!(k.sched_context_count(), n, "nothing was created");
    assert_eq!(k.frames_free(), 0);
}
