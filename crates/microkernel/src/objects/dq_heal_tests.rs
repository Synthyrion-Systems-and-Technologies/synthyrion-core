// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 U-B2b (PENDSTACK-INTRUSIVE-1, condition a): the destruction link `dq` lives in header word 2, which the header's check words and parity cover like every other word. One flipped link bit is DETECTED (the header
//! no longer reads) and REPAIRED (from the parity of the other words), and the link comes back unchanged. PLANT `plant_dq_unguarded` leaves the link bits out of word 2's check: the flip goes undetected and this test
//! turns RED: `cargo test -p microkernel --lib dq_heal_tests --features fault_injection,plant_dq_unguarded`.
use crate::objstore::{DqPlace, DQ_SHIFT};
use crate::{Kernel, RetypeKind};

const SECRET: [u8; 64] = *b"synt.microkernel.dq.heal.tests.01synt.microkernel.dq.heal.tests.";

#[test]
fn a_corrupted_link_bit_is_detected_repaired_and_the_link_survives() {
    let mut k = Kernel::with_secret(SECRET);
    let root = k.create_root_untyped(100).expect("region");
    k.retype(&root, RetypeKind::Frame, 2).expect("frames");
    let id = k.o.objs.ids(&k.spaces).into_iter().find(|id| k.o.objs.get(&k.spaces, id).is_some_and(|o| o.parent.is_some())).expect("a child object");
    let place = DqPlace::new(0x1234, 5).expect("a place");
    {
        let mut m = k.o.objs.get_mut(&mut k.spaces, &id).expect("the header");
        m.dq = place.raw();
    }
    let before = k.o.objs.get(&k.spaces, &id).expect("the header reads");
    assert_eq!(before.dq, place.raw(), "the link was stored");
    // one bit of the LINK field of word 2 flips
    assert!(k.o.objs.inject_slot(&mut k.spaces, id, 2, DQ_SHIFT + 7), "the injection reached the slot");
    assert!(k.o.objs.get(&k.spaces, &id).is_none(), "a corrupted link bit fails the header's check: the header does not read (fail closed)");
    assert!(k.o.objs.heal(&mut k.spaces, &id).is_some(), "the one bad word is rebuilt from the parity of the others");
    let after = k.o.objs.get(&k.spaces, &id).expect("the header reads again");
    assert_eq!((after.dq, after.born, after.parent, after.frames, after.first), (before.dq, before.born, before.parent, before.frames, before.first), "the link and every other field are as they were");
}
