// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 1: the three chains (tables, supply, supplied) live in the frames' own sidecars, and a damaged chain is a FAULT, never a smaller space.
//!
//! A blank record is legal only for a frame no chain points to. When both copies of a frame that IS on a chain are zeroed, a walk that ARRIVES at it finds a blank record: that is a fault (the tree is
//! poisoned), not "never linked, the chain ends here" -- the frames after it would be lost from membership and teardown with no fault at all. Every full walk is also checked against the stored count.
//!
//! `plant_blank_arrival_ok` (a blank record accepted on arrival, the count not checked) turns each test RED by name.
#![forbid(unsafe_code)]

use synthyrion_vmm::tablelink::{LINK_BASE, LINK_END};
use synthyrion_vmm_host::{VecMem};
use synthyrion_vmm::{AddressSpace, ChargedTables, PRESENT, USER, WRITABLE};

const ROOT: u64 = 0x1_0000;
const RW: u64 = PRESENT | WRITABLE | USER;
const FRAME: u64 = 0x1000;

fn space() -> AddressSpace<ChargedTables<VecMem>> {
    let mut mem = VecMem::default();
    mem.provide_run(ROOT, 64);
    match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    }
}

/// Zero BOTH copies of frame `f`'s link record: the whole record reads as "never written".
fn blank_both_copies(s: &mut AddressSpace<ChargedTables<VecMem>>, f: u64) {
    let sd = s.store_mut().mem_mut().sidecar_mut(f).expect("the frame has a sidecar");
    for w in &mut sd[LINK_BASE..LINK_END] {
        *w = 0;
    }
}

#[test]
fn a_blank_record_in_the_middle_of_the_supply_chain_is_a_fault_not_a_shorter_supply() {
    let mut s = space();
    let frames: Vec<u64> = (1..=6).map(|k| ROOT + k * FRAME).collect();
    s.add_table_frames(&frames);
    assert_eq!(s.table_supply_len(), Some(6));
    assert!(!s.is_poisoned());
    // control: an intact chain drains whole and clean (the test is not vacuous)
    let mut clean = space();
    clean.add_table_frames(&frames);
    assert_eq!(clean.drain_table_frames().len(), 6);
    assert!(!clean.is_poisoned(), "an intact chain is no fault");
    // the damage: frame 3's record zeroed in both copies
    blank_both_copies(&mut s, frames[3]);
    let drained = s.drain_table_frames();
    assert!(s.is_poisoned(), "a walk that arrived at a blank record on the chain must flag it (it drained {} of 6 frames)", drained.len());
}

#[test]
fn a_blank_record_in_the_middle_of_the_table_chain_is_a_fault_not_a_smaller_space() {
    let mut s = space();
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    assert_eq!(s.map(0x8000_0000, 0x71_0000, RW), Ok(()));
    let tables = s.table_frames();
    assert!(tables.len() >= 5, "root + 3 + 2 more tables");
    assert!(!s.is_poisoned());
    // the chain is newest first: damage a middle frame that is neither the root nor the head
    let mid = tables.iter().copied().filter(|t| *t != ROOT).nth(1).expect("a middle table");
    blank_both_copies(&mut s, mid);
    let _ = s.table_frames();
    assert!(s.is_poisoned(), "a walk of the table chain that arrived at a blank record must flag it");
}

#[test]
fn a_blank_record_in_the_middle_of_the_supplied_chain_is_a_fault_and_so_is_a_scrub_over_a_broken_table_chain() {
    let mut s = space();
    let frames: Vec<u64> = (1..=8).map(|k| ROOT + k * FRAME).collect();
    s.add_table_frames(&frames);
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    let supplied = s.supplied_table_frames();
    assert_eq!(supplied.len(), 3, "a map made three tables from the supply");
    assert!(!s.is_poisoned());
    blank_both_copies(&mut s, supplied[1]);
    let _ = s.supplied_table_frames();
    assert!(s.is_poisoned(), "the supplied chain broke in the middle: a fault");
    // and a scrub whose cursor arrives at a blank table record poisons the space too
    let mut t = space();
    assert_eq!(t.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    let tables = t.table_frames();
    let mid = tables.iter().copied().filter(|x| *x != ROOT).nth(1).expect("a middle table");
    blank_both_copies(&mut t, mid);
    let total = t.scrub_slots();
    let _ = t.scrub(0, total);
    assert!(t.is_poisoned(), "a scrub walking a broken table chain must poison the space");
}

// ---- a flipped link bit in a LIVE tree --------------------------------------------------------------------------------------------------------------------------------------------------

#[test]
fn one_flipped_link_bit_in_every_frame_of_a_live_tree_is_healed_and_the_tree_keeps_working() {
    let mut s = space();
    let frames: Vec<u64> = (1..=14).map(|k| ROOT + k * FRAME).collect();
    s.add_table_frames(&frames);
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    assert_eq!(s.map(0x8000_0000, 0x71_0000, RW), Ok(()));
    // one bit of copy A of EVERY frame's record (the root, the tables, the supplied, the waiting): a different word each time
    let mut all = vec![ROOT];
    all.extend(frames.iter().copied());
    for (k, f) in all.iter().enumerate() {
        let sd = s.store_mut().mem_mut().sidecar_mut(*f).expect("the frame has a sidecar");
        assert!(synthyrion_vmm::tablelink::corrupt(sd, k % 8, (k as u32 * 7) % 32));
    }
    // the tree keeps working: reads, a new mapping from the supply, a whole scrub, the supplied list
    assert_eq!(s.translate(0x4000_0000).map(|x| x.0), Some(0x70_0000));
    assert_eq!(s.map(0xC000_0000, 0x72_0000, RW), Ok(()));
    let total = s.scrub_slots();
    let _ = s.scrub(0, total);
    assert_eq!(s.supplied_table_frames().len(), 3 + 2 + 2, "every table taken from the supply is still on the supplied chain");
    let drained = s.drain_table_frames();
    assert_eq!(drained.len(), 14, "teardown hands back every donated frame, none lost to a flipped link");
    assert!(!s.is_poisoned(), "a single flipped bit per record is healed, never a reason to contain the tree");
}

#[test]
fn the_same_link_word_flipped_in_both_copies_of_a_live_frame_poisons_the_tree() {
    let mut s = space();
    let frames: Vec<u64> = (1..=6).map(|k| ROOT + k * FRAME).collect();
    s.add_table_frames(&frames);
    assert_eq!(s.map(0x4000_0000, 0x70_0000, RW), Ok(()));
    let f = frames[4];
    let sd = s.store_mut().mem_mut().sidecar_mut(f).expect("the frame has a sidecar");
    assert!(synthyrion_vmm::tablelink::corrupt(sd, 2, 9));
    assert!(synthyrion_vmm::tablelink::corrupt(sd, synthyrion_vmm::tablelink::COPY_U32S + 2, 21));
    let _ = s.drain_table_frames();
    assert!(s.is_poisoned(), "both copies of a record bad: the walk that reaches it flags it");
}
