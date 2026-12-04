// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-firmware-HEAP-1: `Kernel::init_in_with_arena` names the model arena's size.
//!
//! The legacy-firmware disk slot builds its boot kernel with a 64-frame arena instead of the 65,536-frame default, because the arena's per-frame tables are allocated once on a heap that never frees (the boot ran out of heap
//! at T41 with the default). These tests pin the contract that boot relies on: the default is unchanged, a named size is the size the kernel gets, a request below what the share table needs is RAISED (never silently honoured),
//! and a small arena is a working kernel.

#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test (TEST-WARNINGS-1)

use microkernel::{Kernel, DEFAULT_MODEL_ARENA_FRAMES, MODEL_KERNEL_OWN_FRAMES, SHARE_TABLE_FRAMES};

const SECRET: [u8; 64] = [0x5A; 64];

#[test]
fn init_in_still_gets_the_default_arena() {
    let mut slot: Option<Kernel> = None;
    let k = Kernel::init_in(&mut slot, SECRET);
    assert_eq!(k.frames_total(), DEFAULT_MODEL_ARENA_FRAMES, "every other boot keeps the 65,536-frame model");
    assert_eq!(DEFAULT_MODEL_ARENA_FRAMES, 65_536);
}

#[test]
fn a_named_arena_is_the_arena_the_kernel_gets() {
    // HEAPROW-INBOX unit 6: the kernel's own frames are the reserved block PLUS the 16-task boot reserve (MODEL_KERNEL_OWN_FRAMES), so the smallest arena that holds them and one frame is MODEL_KERNEL_OWN_FRAMES + 1
    for frames in [MODEL_KERNEL_OWN_FRAMES + 1, 384, 1024] {
        let mut slot: Option<Kernel> = None;
        let k = Kernel::init_in_with_arena(&mut slot, SECRET, frames);
        assert_eq!(k.frames_total(), frames, "the arena is exactly the size named ({frames})");
        assert_eq!(k.frames_in_use() + k.frames_free(), frames, "in use + free is the whole arena");
        assert!(k.frames_in_use() >= MODEL_KERNEL_OWN_FRAMES, "the share table and the boot-task reserve are reserved from the arena at construction");
    }
}

#[test]
fn a_request_below_the_share_table_floor_is_raised_never_honoured() {
    for frames in [0, 1, SHARE_TABLE_FRAMES - 1, SHARE_TABLE_FRAMES, MODEL_KERNEL_OWN_FRAMES] {
        let mut slot: Option<Kernel> = None;
        let k = Kernel::init_in_with_arena(&mut slot, SECRET, frames);
        assert_eq!(k.frames_total(), MODEL_KERNEL_OWN_FRAMES + 1, "a request of {frames} frames gets the floor MODEL_KERNEL_OWN_FRAMES + 1, which holds the share table, the boot-task reserve and one frame");
    }
}

#[test]
fn a_small_arena_is_a_working_kernel() {
    let mut slot: Option<Kernel> = None;
    let k = Kernel::init_in_with_arena(&mut slot, SECRET, 384);
    let a = k.spawn();
    let b = k.spawn();
    assert_ne!(a, b, "tasks are made as on any kernel");
    assert_eq!(k.frames_total(), 384);
    assert!(k.frames_free() > 0, "the arena has room left after construction");
}
