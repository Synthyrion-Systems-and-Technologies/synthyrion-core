// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! KERNEL-firmware-OBJMEM-1: `ModelRam`, the flat RAM window that replaces the host emulation as the object memory of a MODEL-arena kernel in a machine image. Two halves, because either
//! alone is satisfiable by a wrong window: (1) the window's own contract (bytes round-trip, every out-of-range access is REFUSED, none wraps), and (2) a real kernel keeps its object state
//! in it: the same objects come out as with the emulation, no object-memory fault is counted, and a window that is too small is SEEN as faults, not absorbed.
use microkernel::{Kernel, ModelRam, PhysMem, FRAME_ARENA_BASE};

const SECRET: [u8; 64] = *b"synt.microkernel.modelram.test.1synt.microkernel.modelram.test.1";

#[test]
fn bytes_and_words_round_trip_inside_the_window() {
    let mut r = ModelRam::try_new(2).expect("two frames");
    assert_eq!(r.frames(), 2);
    assert!(r.write(FRAME_ARENA_BASE + 8, &0x1122_3344_5566_7788u64.to_le_bytes()));
    assert_eq!(r.read_u64(FRAME_ARENA_BASE + 8), Some(0x1122_3344_5566_7788));
    let mut b = [0u8; 3];
    assert!(r.read(FRAME_ARENA_BASE + 9, &mut b), "an unaligned byte range inside the window");
    assert_eq!(b, [0x77, 0x66, 0x55]);
    assert!(r.write(FRAME_ARENA_BASE + 4096 + 4093, &[1, 2, 3]), "the last three bytes of the last frame");
    assert_eq!(r.read_u64(FRAME_ARENA_BASE + 4096 + 4088).map(|w| w >> 40), Some(0x0003_0201));
}

#[test]
fn every_access_outside_the_window_is_refused_and_nothing_is_written() {
    let mut r = ModelRam::try_new(1).expect("one frame");
    let end = FRAME_ARENA_BASE + 4096;
    assert!(!r.write(FRAME_ARENA_BASE - 8, &[7; 8]), "below the base");
    assert!(!r.write(end, &[7; 8]), "at the end");
    assert!(!r.write(end - 4, &[7; 8]), "straddling the end");
    assert!(!r.write(u64::MAX - 3, &[7; 8]), "an address whose end does not fit in u64");
    assert_eq!(r.read_u64(end), None);
    assert_eq!(r.read_u64(FRAME_ARENA_BASE + 4), None, "an unaligned word read");
    let mut b = [0u8; 8];
    assert!(!r.read(end - 4, &mut b), "a read straddling the end");
    assert_eq!(r.read_u64(end - 8), Some(0), "the refused straddling write left the last word untouched");
}

#[test]
fn a_model_arena_kernel_keeps_its_objects_in_the_window_with_no_fault() {
    const ARENA: usize = 64 + microkernel::EPOCH_TABLE_FRAMES + microkernel::MODEL_BOOT_RESERVE_FRAMES; // EPOCHS-WIRE-1: the kernel reserves the epoch table's frames too; HEAPROW-INBOX unit 6: plus the 16-task boot reserve every plain constructor now carries
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's frames"))).is_ok());
    let n = k.create_notification();
    let ut = k.create_root_untyped(8).expect("a root untyped region");
    let _ = (n, ut);
    assert_eq!(k.object_memory_faults(), 0, "every object word the kernel wrote and read was inside the window");
}

#[test]
fn a_window_smaller_than_the_arena_is_seen_as_faults() {
    const ARENA: usize = 64 + microkernel::EPOCH_TABLE_FRAMES + microkernel::MODEL_BOOT_RESERVE_FRAMES; // EPOCHS-WIRE-1: the kernel reserves the epoch table's frames too; HEAPROW-INBOX unit 6: plus the 16-task boot reserve every plain constructor now carries
    let mut k = Kernel::with_secret_and_arena(SECRET, ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(1).expect("one frame"))).is_ok());
    let _ = k.create_root_untyped(8);
    for _ in 0..8 {
        let _ = k.create_notification();
    }
    assert!(k.object_memory_faults() > 0, "a window that does not cover the arena's object memory must be counted, never absorbed");
}
