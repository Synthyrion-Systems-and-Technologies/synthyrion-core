// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **EPOCHS-WIRE-1: THE REVOCATION-EPOCH TABLE LIVES IN THE KERNEL'S OWN RESERVED FRAMES, and moving it onto a window loses nothing.** The capability authority owns an object memory of its own over
//! the `EPOCH_TABLE_FRAMES` frames the kernel reserves right after the share table. When the arch layer attaches its window, the window hands out a second view of exactly those frames
//! (`PhysMem::sub_window`), the live slots are COPIED across, and every later mint, revoke and release goes through that view.
//!
//! The arch windows are STATELESS VIEWS of physical memory, so `Win` below is one: a shared buffer whose `sub_window` returns another handle on it. The words are read back through a third
//! handle, which proves the table is IN the frames, not merely that the kernel still works. A model-arena image's `ModelRam` owns its buffer and cannot alias: it answers with a separate zeroed
//! buffer, a MIRROR (a 328 KB heap buffer in model-arena images only; the release images run over real memory). `at_most_one_view_is_asked_for` pins that one attach asks for exactly one view and a
//! second attach is refused before it asks for another.
//!
//! Planted fault `plant_epoch_attach_no_copy`: the attach starts an empty table on the window (a mint made before the attach is forgotten) -> `slots_minted_before_the_attach_survive_it`.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::{Kernel, ModelRam, PhysMem, EPOCH_TABLE_FRAMES, FRAME_ARENA_BASE, SHARE_TABLE_FRAMES};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

const ARENA: usize = SHARE_TABLE_FRAMES + 40;
const SECRET: [u8; 64] = *b"synt.microkernel.epoch.inframes.synt.microkernel.epoch.inframes.";

/// Where the reserved block's epoch half starts: the block is the END of the arena, the share table's frames first and the epoch table's last (`RESERVED_TABLE_FRAMES`).
fn epoch_base() -> u64 {
    FRAME_ARENA_BASE + ((ARENA - EPOCH_TABLE_FRAMES) as u64) * 4096
}

/// A stateless view of one shared buffer (what an arch window is): every handle reaches the same words, and `sub_window` counts how often it was asked.
struct Win {
    words: Rc<RefCell<Vec<u64>>>,
    asked: Rc<Cell<usize>>,
}

impl Win {
    fn new() -> Self {
        Win { words: Rc::new(RefCell::new(vec![0u64; ARENA * 512])), asked: Rc::new(Cell::new(0)) }
    }
    fn handle(&self) -> Win {
        Win { words: Rc::clone(&self.words), asked: Rc::clone(&self.asked) }
    }
    fn ix(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < (ARENA as u64) * 4096).then_some((off / 8) as usize)
    }
}

impl PhysMem for Win {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        self.words.borrow().get(Self::ix(pa)?).copied()
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        let Some(i) = Self::ix(pa) else { return false };
        let w = self.words.borrow();
        for (k, b) in out.iter_mut().enumerate() {
            let Some(x) = w.get(i + k / 8) else { return false };
            *b = (*x >> ((k % 8) * 8)) as u8;
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        let Some(i) = Self::ix(pa) else { return false };
        let mut w = self.words.borrow_mut();
        for (k, b) in data.iter().enumerate() {
            let Some(x) = w.get_mut(i + k / 8) else { return false };
            let sh = (k % 8) * 8;
            *x = (*x & !(0xFFu64 << sh)) | (u64::from(*b) << sh);
        }
        true
    }
    fn sub_window(&self, _lo: u64, _len: u64) -> Option<Box<dyn PhysMem>> {
        self.asked.set(self.asked.get() + 1);
        Some(Box::new(self.handle()))
    }
}

/// A kernel whose arch-style window is attached, and an independent handle on the window's buffer.
fn attached() -> (Kernel, Win) {
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    let win = Win::new();
    let probe = win.handle();
    assert!(k.attach_object_memory(Box::new(win)).is_ok());
    (k, probe)
}

/// The slots in the frames, read word by word through the probe: `(id, kind, epoch)` for the first `n` slots.
fn slots(probe: &Win, n: usize) -> Vec<(u64, u64, u64)> {
    (0..n)
        .map(|i| {
            let id = probe.read_u64(epoch_base() + (i as u64) * 16).expect("the id word");
            let w1 = probe.read_u64(epoch_base() + (i as u64) * 16 + 8).expect("the kind and epoch word");
            (id, w1 >> 32, w1 & 0xFFFF_FFFF)
        })
        .collect()
}

#[test]
fn a_fresh_kernel_reserves_the_epoch_frames_beside_the_share_table() {
    // HEAPROW-INBOX unit 6: the subject is the reserved block alone, so the labelled NO-reserve model configuration
    let k = Kernel::with_secret_and_arena_no_boot_reserve(SECRET, ARENA);
    assert_eq!(k.frames_in_use(), SHARE_TABLE_FRAMES, "the reserved block is the share table and the epoch table");
    assert_eq!(SHARE_TABLE_FRAMES, microkernel::RESERVED_TABLE_FRAMES, "the old name is an alias of the honest one");
    assert!(EPOCH_TABLE_FRAMES >= 82, "82 frames of two-word slots for EPOCH_CAP slots");
}

#[test]
fn the_slots_are_words_in_the_reserved_frames() {
    let (mut k, probe) = attached();
    let _t = k.sealed_task_cap(9, Rights::READ); // kind Task = 5
    let _e = k.sealed_endpoint_cap(4, Rights::READ); // kind Endpoint = 2
    assert_eq!(k.epoch_slots(), 2);
    // sorted by (kind, id): the endpoint (2, 4) first, then the task (5, 9); the epoch is the floor, 0
    assert_eq!(slots(&probe, 2), vec![(4, 2, 0), (9, 5, 0)], "the table is in the frames, sorted by kind then id");
    assert_eq!(k.revoke_object_caps(9), 1, "a revoke bumps the epoch IN PLACE in the frame");
    assert_eq!(slots(&probe, 2), vec![(4, 2, 0), (9, 5, 1)]);
    assert_eq!(k.object_memory_faults(), 0, "every word was inside the window");
}

#[test]
fn slots_minted_before_the_attach_survive_it() {
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    let _t = k.sealed_task_cap(9, Rights::READ);
    assert_eq!(k.revoke_object_caps(9), 1, "before the attach: epoch 1 (host emulation)");
    let win = Win::new();
    let probe = win.handle();
    assert!(k.attach_object_memory(Box::new(win)).is_ok());
    assert_eq!(k.epoch_slots(), 1, "the slot was copied onto the window");
    assert_eq!(slots(&probe, 1), vec![(9, 5, 1)], "with its bumped epoch, in the frame");
    assert_eq!(k.revoke_object_caps(9), 2, "and the next revoke continues from it (a forgotten slot would answer the floor + 0)");
}

#[test]
fn a_release_frees_the_slot_in_the_frame_and_raises_the_floor() {
    let (mut k, probe) = attached();
    let (a, b) = (k.spawn(), k.spawn());
    let (ca, _cb) = (k.sealed_task_cap(a, Rights::EMPTY), k.sealed_task_cap(b, Rights::EMPTY));
    let before = k.epoch_slots();
    let first = slots(&probe, before);
    assert!(first.iter().any(|s| s.0 == a && s.1 == 5) && first.iter().any(|s| s.0 == b && s.1 == 5), "both tasks hold a slot in the frames: {first:?}");
    assert_eq!(k.syscall_sealed(a, SealedRequest { call: Syscall::Exit, cap: ca, args: [0; 4] }), SysResult::Ok(0));
    let after = k.epoch_slots();
    assert!(after < before, "the exit released the task's slot(s): {before} -> {after}");
    let now = slots(&probe, before);
    assert!(!now.iter().take(after).any(|s| s.0 == a && s.1 == 5), "the dead task's slot is gone from the frame: {now:?}");
    assert_eq!(now[after..], vec![(0, 0, 0); before - after][..], "the vacated tail is zeroed");
    assert!(k.epoch_floor() >= 1, "the floor rose past the dead epoch");
}

/// **At most ONE view (one mirror in a model-arena image) per kernel**: an attach asks the window for exactly one `sub_window`, and a second attach is refused BEFORE it asks again. A model-arena
/// image therefore holds at most one 328 KB mirror per kernel, never one per attach attempt.
#[test]
fn at_most_one_view_is_asked_for() {
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    let win = Win::new();
    let asked = Rc::clone(&win.asked);
    assert!(k.attach_object_memory(Box::new(win)).is_ok());
    assert_eq!(asked.get(), 1, "one attach asked for exactly one view");
    let second = Win { words: Rc::new(RefCell::new(vec![0u64; 512])), asked: Rc::clone(&asked) };
    assert!(k.attach_object_memory(Box::new(second)).is_err(), "a second attach is refused");
    assert_eq!(asked.get(), 1, "and it did not ask for another view");
}

/// A model-arena kernel (`ModelRam`, which owns its buffer) gets a MIRROR: the table works on it, a slot minted before the attach survives, and the object memory sees no fault.
#[test]
fn a_model_arena_window_gets_a_working_mirror() {
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    let _t = k.sealed_task_cap(9, Rights::READ);
    assert_eq!(k.revoke_object_caps(9), 1);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's frames"))).is_ok());
    assert_eq!(k.epoch_slots(), 1, "the slot was copied onto the mirror");
    assert_eq!(k.revoke_object_caps(9), 2, "and it continues from its epoch");
    let _u = k.sealed_task_cap(11, Rights::READ);
    assert_eq!(k.epoch_slots(), 2);
    assert_eq!(k.object_memory_faults(), 0, "no word was outside the mirror");
}
