// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 2: the tree record in the root table frame's sidecar (`synthyrion_vmm::treerec`) is covered by the integrity guard like the rest of the sidecar.
//!
//! 1. it FITS: past the guard's 515 words and the link record's 24, inside the 1,024-word sidecar;
//! 2. every one of the 96 record words x 32 bits, flipped one at a time, is DETECTED: the verified read answers the right value from the other copy and `get` heals the bad copy;
//! 3. the same field flipped in BOTH copies has nothing to rebuild from: `Unrepairable`, refused by name, and never followed;
//! 4. the record is bound to its frame, never touches the guard's words or the link record, and a blank (all zero) region reads every field as 0.
//!
//! `plant_treerec_unchecked` (the field is trusted as written) turns part 2 RED by name.
#![forbid(unsafe_code)]

use synthyrion_vmm::tablelink::{self, Link, LinkRead, F_TABLE, LINK_BASE, LINK_END, SIDECAR_U32S};
use synthyrion_vmm::treerec::{self, corrupt, format, get, peek, set, TreeFault, TreeRead, COPY_U32S, N_FIELDS, TREE_BASE, TREE_END};

const BASE: u64 = 0x7000;

fn value(i: usize) -> u64 {
    0x0123_4567_89AB_CDEF_u64.rotate_left((i as u32) * 5) ^ (i as u64) << 40
}

fn fresh() -> Vec<u32> {
    let mut s = vec![0u32; SIDECAR_U32S];
    assert!(format(&mut s));
    for i in 0..N_FIELDS {
        assert_eq!(set(&mut s, BASE, i, value(i)), Ok(()));
    }
    s
}

#[test]
fn the_record_fits_in_the_sidecars_free_space() {
    assert!(TREE_BASE >= LINK_END, "the tree record starts past the link record");
    assert!(TREE_BASE >= 512 + 3, "the tree record starts past the guard's N+3 words");
    assert!(TREE_END <= SIDECAR_U32S, "the tree record ends inside the sidecar frame");
    assert_eq!(2 * COPY_U32S, TREE_END - TREE_BASE);
    assert_eq!(N_FIELDS, 16);
}

#[test]
fn a_flipped_tree_bit_is_detected_and_healed_from_the_other_copy() {
    let mut seen = 0;
    for w in 0..2 * COPY_U32S {
        for bit in 0..32 {
            let mut s = fresh();
            assert!(corrupt(&mut s, w, bit));
            // the field the flipped word belongs to (value low/high words then check words, per copy)
            for i in 0..N_FIELDS {
                assert_eq!(peek(&s, BASE, i).map(TreeRead::value), Ok(value(i)), "word {w} bit {bit}: field {i} was misread");
            }
            for i in 0..N_FIELDS {
                assert_eq!(get(&mut s, BASE, i).map(TreeRead::value), Ok(value(i)));
            }
            // after the healing reads every field is Clean again in both copies
            for i in 0..N_FIELDS {
                assert_eq!(peek(&s, BASE, i), Ok(TreeRead::Clean(value(i))), "word {w} bit {bit}: the bad copy of field {i} was not rewritten from the good one");
            }
            seen += 1;
        }
    }
    assert_eq!(seen, 96 * 32, "every word and bit was tried");
}

#[test]
fn a_single_flip_reports_healed_for_exactly_its_field() {
    for i in 0..N_FIELDS {
        // value low word of copy A of field i
        let mut s = fresh();
        assert!(corrupt(&mut s, 2 * i, 9));
        assert_eq!(peek(&s, BASE, i), Ok(TreeRead::Healed(value(i))), "field {i}: a flipped value bit was not reported");
        // a different field is unaffected
        let other = (i + 1) % N_FIELDS;
        assert_eq!(peek(&s, BASE, other), Ok(TreeRead::Clean(value(other))));
    }
}

#[test]
fn the_same_field_bad_in_both_copies_is_unrepairable_and_never_followed() {
    for i in 0..N_FIELDS {
        let mut s = fresh();
        assert!(corrupt(&mut s, 2 * i, 3));
        assert!(corrupt(&mut s, COPY_U32S + 2 * i, 17));
        assert_eq!(peek(&s, BASE, i), Err(TreeFault::Unrepairable), "field {i}: two bad copies must be a fault");
        assert_eq!(get(&mut s, BASE, i), Err(TreeFault::Unrepairable));
        // the other fields still read
        let other = (i + 1) % N_FIELDS;
        assert_eq!(peek(&s, BASE, other), Ok(TreeRead::Clean(value(other))));
        // a write is the rebuild
        assert_eq!(set(&mut s, BASE, i, 77), Ok(()));
        assert_eq!(peek(&s, BASE, i), Ok(TreeRead::Clean(77)));
    }
}

#[test]
fn a_blank_region_reads_zero_and_the_first_write_fills_every_field() {
    let mut s = vec![0u32; SIDECAR_U32S];
    for i in 0..N_FIELDS {
        assert_eq!(peek(&s, BASE, i), Ok(TreeRead::Clean(0)));
    }
    assert_eq!(set(&mut s, BASE, 5, 0xDEAD_BEEF_0000_0001), Ok(()));
    for i in 0..N_FIELDS {
        let want = if i == 5 { 0xDEAD_BEEF_0000_0001 } else { 0 };
        assert_eq!(peek(&s, BASE, i), Ok(TreeRead::Clean(want)), "field {i}: a zero field of a live record must carry its check word");
    }
    // out of range is refused, never clamped
    assert_eq!(peek(&s, BASE, N_FIELDS), Err(TreeFault::Short));
    assert_eq!(set(&mut s, BASE, N_FIELDS, 1), Err(TreeFault::Short));
    assert_eq!(peek(&s[..TREE_END - 1], BASE, 0), Err(TreeFault::Short), "a short sidecar is refused");
}

#[test]
fn a_record_is_bound_to_its_frame_and_the_other_words_are_never_touched() {
    let mut s = vec![0xA5A5_A5A5u32; SIDECAR_U32S];
    assert!(tablelink::write(&mut s, BASE, Link { marker: F_TABLE | 0x1_0000, next_t: 1, next_s: 2, side: 3 }));
    let link_before: Vec<u32> = s[LINK_BASE..LINK_END].to_vec();
    assert!(format(&mut s));
    for i in 0..N_FIELDS {
        assert_eq!(set(&mut s, BASE, i, value(i)), Ok(()));
    }
    assert!(s[..TREE_BASE].iter().zip(0..).all(|(w, k)| if (LINK_BASE..LINK_END).contains(&k) { true } else { *w == 0xA5A5_A5A5 }), "a tree write reached the guard's words or the gap");
    assert_eq!(s[LINK_BASE..LINK_END].to_vec(), link_before, "a tree write changed the link record");
    assert!(s[TREE_END..].iter().all(|w| *w == 0xA5A5_A5A5), "a tree write reached the words past the record");
    assert_eq!(tablelink::peek(&s, BASE), Ok(LinkRead::Clean(Link { marker: F_TABLE | 0x1_0000, next_t: 1, next_s: 2, side: 3 })));
    assert_eq!(peek(&s, BASE, 3), Ok(TreeRead::Clean(value(3))));
    assert_eq!(peek(&s, BASE + 0x1000, 3), Err(TreeFault::Unrepairable), "the same words under another frame's address must not verify");
    assert_eq!(treerec::FLAGS, 1);
}
