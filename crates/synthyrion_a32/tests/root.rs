// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F25c ASIDs, unit U1: a task's derived root is the shared map except for ONE entry. Each expectation is what the boot image's self-check relies on.
#![forbid(unsafe_code)]
use synthyrion_a32::root::*;
use synthyrion_a32::{block_desc_l2, kernel_attrs, page_desc_l3, table_desc};

fn shared_l2() -> [u64; L2_ENTRIES] {
    let mut t = [0u64; L2_ENTRIES];
    for (i, e) in t.iter_mut().enumerate() {
        *e = block_desc_l2(0x4000_0000 + (i as u64) * 0x20_0000, kernel_attrs(true, false).unwrap()).unwrap();
    }
    t
}

#[test]
fn a_task_l2_differs_from_the_shared_one_only_in_the_user_slot() {
    let shared = shared_l2();
    let user = table_desc(0x4F10_0000).unwrap();
    let t = derive_task_l2(&shared, 112, user).unwrap();
    assert_eq!(t[112], user);
    assert!(differs_only_at(&t, &shared, 112));
    for i in (0..L2_ENTRIES).filter(|i| *i != 112) {
        assert_eq!(t[i], shared[i], "entry {i} is the shared descriptor");
    }
}

#[test]
fn a_user_slot_outside_the_table_is_refused_not_wrapped() {
    assert!(derive_task_l2(&shared_l2(), L2_ENTRIES, 0).is_none());
    assert!(derive_task_l2(&shared_l2(), usize::MAX, 0).is_none());
}

#[test]
fn a_task_l1_points_the_ram_entry_at_its_own_l2_and_keeps_the_other_three() {
    let l1 = [0xA0u64, table_desc(0x4000_1000).unwrap(), 0, 0];
    let t = derive_task_l1(&l1, 0x4F20_0000).unwrap();
    assert_eq!((t[0], t[2], t[3]), (l1[0], l1[2], l1[3]));
    assert_eq!(t[RAM_L1_INDEX], table_desc(0x4F20_0000).unwrap());
    assert!(differs_only_at(&t, &l1, RAM_L1_INDEX));
    assert!(derive_task_l1(&l1, 0x4F20_0010).is_err(), "an unaligned level-2 table is refused");
}

#[test]
fn the_differs_only_at_check_convicts_a_second_changed_entry_and_an_unchanged_table() {
    let shared = shared_l2();
    let mut t = derive_task_l2(&shared, 112, table_desc(0x4F10_0000).unwrap()).unwrap();
    // PLANT: a second entry changed (a task given a window onto another slot)
    t[113] = page_desc_l3(0x4000_0000, kernel_attrs(true, false).unwrap()).unwrap();
    assert!(!differs_only_at(&t, &shared, 112), "a second changed entry must convict");
    // PLANT: the user slot not replaced at all
    assert!(!differs_only_at(&shared, &shared, 112), "an unchanged table (no private slot) must convict");
    assert!(!differs_only_at(&shared, &shared[..511], 112), "different lengths must convict");
    assert!(!differs_only_at(&shared, &shared, L2_ENTRIES), "an index outside the table must convict");
}
