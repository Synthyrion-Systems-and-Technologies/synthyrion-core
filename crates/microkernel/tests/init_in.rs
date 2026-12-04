// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `Kernel::init_in` and `init_in_with_memory_or_model`: the in-slot constructors the boot roots use so no `Kernel` (about 59 KB) is ever held in a local or returned by value.
use microkernel::{Kernel, MEM_FLOOR};

const SECRET: [u8; 64] = *b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001";

#[test]
fn init_in_places_a_working_kernel_and_replaces_an_old_one() {
    let mut slot: Option<Kernel> = None;
    let k = Kernel::init_in(&mut slot, SECRET);
    #[allow(deprecated)]
    let t = k.spawn();
    assert!(t > 0);
    // a second init overwrites: the old kernel (with its task) is gone, ids restart
    let k2 = Kernel::init_in(&mut slot, SECRET);
    #[allow(deprecated)]
    let t2 = k2.spawn();
    assert_eq!(t, t2, "a fresh kernel hands out the first id again");
}

#[test]
fn init_in_is_the_same_kernel_as_with_secret() {
    let mut slot: Option<Kernel> = None;
    let placed = Kernel::init_in(&mut slot, SECRET);
    let mut direct = Kernel::with_secret(SECRET);
    #[allow(deprecated)]
    let (a, b) = (placed.spawn(), direct.spawn());
    assert_eq!(a, b);
    assert_eq!(placed.share_count(), direct.share_count());
}

#[test]
fn memory_or_model_says_which_it_built() {
    let good = [(MEM_FLOOR, 6u64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64)];
    let mut slot: Option<Kernel> = None;
    let (_, from_regions) = Kernel::init_in_with_memory_or_model(&mut slot, SECRET, &good, &[]);
    assert!(from_regions, "valid regions must be taken");

    // below the floor, empty and overlapping-the-reserved regions are all refused: the model kernel is built, and the answer is false
    let below = [(0x1000u64, 16u64)];
    let mut slot2: Option<Kernel> = None;
    let (_, r) = Kernel::init_in_with_memory_or_model(&mut slot2, SECRET, &below, &[]);
    assert!(!r);
    assert!(slot2.is_some(), "the fallback still fills the slot");
    let mut slot3: Option<Kernel> = None;
    let (_, r) = Kernel::init_in_with_memory_or_model(&mut slot3, SECRET, &[], &[]);
    assert!(!r);
    let reserved = [(MEM_FLOOR, 4096u64 * 16)];
    let mut slot4: Option<Kernel> = None;
    let (_, r) = Kernel::init_in_with_memory_or_model(&mut slot4, SECRET, &good, &reserved);
    assert!(!r);
    // and the same refusals the Result constructor gives
    assert!(Kernel::with_secret_and_memory(SECRET, &below, &[]).is_err());
    assert!(Kernel::with_secret_and_memory(SECRET, &good, &reserved).is_err());
    assert!(Kernel::with_secret_and_memory(SECRET, &good, &[]).is_ok());
}
