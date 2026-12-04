// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 1: the link record in a table frame's sidecar (`synthyrion_vmm::tablelink`) is covered by the integrity guard like the rest of the sidecar.
//!
//! 1. every one of the 24 link words x 32 bits, flipped one at a time, is DETECTED: the verified read answers the right record from the other copy and `read` heals the bad copy;
//! 2. the same logical word flipped in BOTH copies has nothing to rebuild from: `Unrepairable`;
//! 3. a record is bound to its frame (a copy of the words under another frame's address fails), and the guard's own words (0..515) are never touched by a link write or read.
//!
//! `plant_link_unchecked` (the record is trusted as written) turns part 1 RED by name.
#![forbid(unsafe_code)]

use synthyrion_vmm::tablelink::{corrupt, format, peek, read, write, Link, LinkFault, LinkRead, COPY_U32S, F_SUPPLIED, F_TABLE, LINK_BASE, LINK_END, SIDECAR_U32S};

const BASE: u64 = 0x7000;

fn record() -> Link {
    Link { marker: F_TABLE | F_SUPPLIED | 0x1_2345_6000, next_t: 0xAAAA_5555_1000, next_s: 0x1234_5678_9000, side: 0x5A5A_0000_3000 }
}

fn fresh() -> Vec<u32> {
    let mut s = vec![0u32; SIDECAR_U32S];
    assert!(format(&mut s, BASE));
    assert!(write(&mut s, BASE, record()));
    s
}

#[test]
fn a_flipped_link_bit_is_detected_and_healed_from_the_other_copy() {
    let mut seen = 0;
    for i in 0..2 * COPY_U32S {
        for bit in 0..32 {
            let mut s = fresh();
            assert!(corrupt(&mut s, i, bit));
            // the pad words are part of the record too: a flip there fails the copy's verification as well
            assert_eq!(peek(&s, BASE), Ok(LinkRead::Healed(record())), "word {i} bit {bit}: the flip was not detected (or the record was misread)");
            assert_eq!(read(&mut s, BASE), Ok(LinkRead::Healed(record())), "word {i} bit {bit}: read did not answer the good copy");
            assert_eq!(peek(&s, BASE), Ok(LinkRead::Clean(record())), "word {i} bit {bit}: the bad copy was not rewritten from the good one");
            seen += 1;
        }
    }
    assert_eq!(seen, 24 * 32, "every word and bit was tried");
}

#[test]
fn the_same_word_bad_in_both_copies_is_unrepairable_and_never_followed() {
    for w in 0..COPY_U32S {
        let mut s = fresh();
        assert!(corrupt(&mut s, w, 3));
        assert!(corrupt(&mut s, COPY_U32S + w, 17));
        assert_eq!(peek(&s, BASE), Err(LinkFault::Unrepairable), "word {w}: two bad copies must be a fault");
        assert_eq!(read(&mut s, BASE), Err(LinkFault::Unrepairable));
    }
}

#[test]
fn a_record_is_bound_to_its_frame_and_the_guards_words_are_never_touched() {
    let mut s = vec![0xA5A5_A5A5u32; SIDECAR_U32S];
    assert!(write(&mut s, BASE, record()));
    assert!(s[..LINK_BASE].iter().all(|w| *w == 0xA5A5_A5A5), "a link write reached the guard's words or the gap");
    assert!(s[LINK_END..].iter().all(|w| *w == 0xA5A5_A5A5), "a link write reached the words past the record");
    assert_eq!(peek(&s, BASE), Ok(LinkRead::Clean(record())));
    assert_eq!(peek(&s, BASE + 0x1000), Err(LinkFault::Unrepairable), "the same words under another frame's address must not verify");
    let short = vec![0u32; LINK_END - 1];
    assert_eq!(peek(&short, BASE), Err(LinkFault::Short));
}
