// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A SCHEDULING CONTEXT'S GUARDS AND ITS PLACE IN THE INDEX ARE IN ITS FRAME TOO** (F6/F7 gap U1, "unit 5", lane SCHED-U5, 2026-11-10). Until now the record's 32 words were in the frame
//! it was charged but its GUARDS (a second copy of every word with check words) and its id INDEX were boxed arrays in kernel heap. These tests ATTACH their own RAM, look at the frame behind
//! the kernel's back and write it behind the kernel's back:
//!
//! * every word of the sealed block (data, check words, parity, block check) is covered: one flipped bit anywhere in it makes the context read as ABSENT and the scrubber rebuilds the exact
//!   block. (On the heap-guard table a flip past the record's 32 words changes nothing the kernel looks at, and a flip of a guard word is out of reach of the frame.)
//! * contexts are found by the links in their own frames: a context is found through 63 others, and a destroyed one leaves the chain whole.
//! * a context whose block cannot be repaired (two bad words) is CONTAINED without losing the contexts before and after it.
//! * the kernel holds no heap for the table (`tests/sc_store_scan.rs` pins the source).
//!
//! Strength: HOST-TESTED (the frame is a test's RAM; the arch window onto real memory is the `PhysMem` trait). Plants: `plants_sc_store.py`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE, SCHED_CONTEXT_BASE};
use std::cell::RefCell;
use std::rc::Rc;

const ARENA_FRAMES: usize = 1024;
const FRAME: u64 = 4096;
/// Words of a sealed context block: 32 data words, 17 check words, the parity word, the block check.
const BLOCK_WORDS: u64 = 51;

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
    fn block(&self, f: u64) -> Vec<u64> {
        (0..BLOCK_WORDS).map(|i| self.word(f + 8 * i)).collect()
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

fn world(tag: u8) -> (Kernel, Ram) {
    let mut secret = *b"synt.microkernel.sc.store.000000synt.microkernel.sc.store.000000";
    secret[31] = tag;
    let mut k = Kernel::with_secret_and_arena(secret, ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok());
    (k, ram)
}

/// Run the scrubber until two full passes of the object tables have completed.
fn scrub_two_passes(k: &mut Kernel) {
    let start = k.selfheal_obj_passes();
    for _ in 0..4096 {
        k.selfheal_step(64);
        if k.selfheal_obj_passes() >= start + 2 {
            return;
        }
    }
    panic!("the scrubber did not finish two passes");
}

/// **Every bit of every word of the sealed block is covered, IN THE FRAME.** One context; for each of the 51 words and each of the 64 bits: flip it behind the kernel's back, the context
/// reads as absent (fail closed), the scrubber rebuilds it, and the block is exactly what it was (the check words and the parity included) and the context reads again.
/// RED on the heap-guard table: a flip in a word past the record's 32 is not looked at (the context still reads), so the first assertion fails at word 32.
#[test]
fn every_bit_of_every_word_of_a_contexts_block_is_checked_in_its_frame_and_repaired() {
    let (mut k, ram) = world(1);
    let ut = k.create_root_untyped(8).expect("a region");
    k.retype(&ut, RetypeKind::SchedContext { budget: 3, period: 10 }, 1).expect("a context");
    let sid = SCHED_CONTEXT_BASE | 1;
    let f = k.sched_context_frame(sid).expect("its frame");
    let pristine = ram.block(f);
    assert!(pristine.iter().skip(32).take(17).all(|w| *w != 0), "the check words are in the frame after the data words");
    let mut flips = 0u64;
    for w in 0..BLOCK_WORDS {
        for bit in 0..64u32 {
            let before = ram.word(f + 8 * w);
            ram.set(f + 8 * w, before ^ (1u64 << bit));
            assert_eq!(k.sched_context_budget(sid), None, "word {w} bit {bit}: a flip in the frame is not believed");
            scrub_two_passes(&mut k);
            assert_eq!(ram.block(f), pristine, "word {w} bit {bit}: the scrubber rebuilt the exact block");
            assert_eq!(k.sched_context_budget(sid), Some(3), "word {w} bit {bit}: the context reads again");
            flips += 1;
        }
    }
    assert_eq!(flips, BLOCK_WORDS * 64);
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A context is found through the links in the frames, however many there are, and a destroyed one leaves the chain whole.** 64 contexts (the table's capacity) are made from one
/// region; each is found by id and reads its own budget; the 65th is refused; then the revoke destroys them all and every block is zero.
#[test]
fn sixty_four_contexts_are_found_by_their_frames_links_and_the_revoke_empties_every_block() {
    let (mut k, ram) = world(2);
    let ut = k.create_root_untyped(80).expect("a region");
    for i in 0..64u64 {
        k.retype(&ut, RetypeKind::SchedContext { budget: 1 + i, period: 100 }, 1).expect("a context");
    }
    assert_eq!(k.sched_context_count(), 64);
    assert!(k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 4 }, 1).is_err(), "the 65th is refused");
    let mut frames = Vec::new();
    for i in 0..64u64 {
        let sid = SCHED_CONTEXT_BASE | (i + 1);
        assert_eq!(k.sched_context_budget(sid), Some(1 + i), "context {i} is found and reads its own budget");
        frames.push(k.sched_context_frame(sid).expect("a frame"));
    }
    assert!(!k.sched_context_exists(SCHED_CONTEXT_BASE | 65));
    assert!(matches!(k.revoke_untyped_step(&ut, 4096), Ok(RevokeStep::Done { .. })));
    assert_eq!(k.sched_context_count(), 0);
    for f in frames {
        assert!(ram.block(f).iter().all(|w| *w == 0), "a destroyed context leaves a zero block");
    }
    assert_eq!(k.object_memory_faults(), 0);
}

/// **A context whose block cannot be repaired is contained and the others are untouched** (two bad words: parity cannot rebuild two). The contexts on both sides of it still read.
#[test]
fn an_unrepairable_block_is_contained_without_losing_the_contexts_around_it() {
    let (mut k, ram) = world(3);
    let ut = k.create_root_untyped(8).expect("a region");
    k.retype(&ut, RetypeKind::SchedContext { budget: 2, period: 8 }, 3).expect("three contexts");
    let ids = [SCHED_CONTEXT_BASE | 1, SCHED_CONTEXT_BASE | 2, SCHED_CONTEXT_BASE | 3];
    let mid = k.sched_context_frame(ids[1]).unwrap();
    ram.set(mid, ram.word(mid) ^ 1);
    ram.set(mid + 8 * 3, ram.word(mid + 8 * 3) ^ 4);
    assert_eq!(k.sched_context_budget(ids[1]), None);
    scrub_two_passes(&mut k);
    let (_, _, contained) = k.selfheal_counters();
    assert!(contained >= 1, "the unrepairable context was contained");
    assert!(ram.block(mid).iter().all(|w| *w == 0), "its block is zeroed");
    assert_eq!(k.sched_context_budget(ids[0]), Some(2), "the one before it reads");
    assert_eq!(k.sched_context_budget(ids[2]), Some(2), "the one after it reads");
    assert_eq!(k.sched_context_count(), 2);
}

/// The identity, the owned frame and the links are words of the block.
#[test]
fn the_identity_the_owned_frame_and_the_links_are_words_of_the_block() {
    let (mut k, ram) = world(4);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.create_sched_context(&auth, 3, 12).expect("a heap context");
    let heap = SCHED_CONTEXT_BASE | 1;
    let f = k.sched_context_frame(heap).expect("its frame");
    assert_ne!(ram.word(f + 8 * 28), 0, "word 28 names the allocator frame the context owns");
    assert_eq!(ram.word(f + 8 * 25), heap, "word 25 is its id");
    assert!(!k.sched_context_in_charged_frame(heap));
    let ut = k.create_root_untyped(8).expect("a region");
    k.retype(&ut, RetypeKind::SchedContext { budget: 1, period: 4 }, 1).expect("a context");
    let typed = SCHED_CONTEXT_BASE | 2;
    let ft = k.sched_context_frame(typed).unwrap();
    assert_eq!(ram.word(ft + 8 * 28), 0, "a retyped context owns no allocator frame");
    assert_eq!(ram.word(f + 8 * 27), ft, "the heap context's next link is the retyped one");
    assert_eq!(ram.word(ft + 8 * 26), f, "and its previous link is the heap one");
}
