// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AUTHORITY512 (CRYPTO-CONSTKEY-ZERO-1 U21): every input moves the output; the output is 512 bits wide; no input is echoed.
//! A derivation that ignored the seed, the counters or the label would FAIL the matching test below (each test is its own plant).

use synthyrion_crypto::authority512::{admit, derive, source_of, CounterOnlyRefused, Source};

const SEED: [u8; 64] = [0x5A; 64];

#[test]
fn the_same_inputs_give_the_same_authority() {
    assert_eq!(derive(b"scene.a", &SEED, &[1, 2]), derive(b"scene.a", &SEED, &[1, 2]));
}

#[test]
fn the_seed_moves_the_authority() {
    let mut other = SEED;
    other[63] ^= 1;
    assert_ne!(derive(b"scene.a", &SEED, &[1, 2]), derive(b"scene.a", &other, &[1, 2]));
    assert_ne!(derive(b"scene.a", &SEED, &[1, 2]), derive(b"scene.a", &[], &[1, 2]));
}

#[test]
fn the_counters_move_the_authority() {
    assert_ne!(derive(b"scene.a", &SEED, &[1, 2]), derive(b"scene.a", &SEED, &[1, 3]));
    assert_ne!(derive(b"scene.a", &SEED, &[1, 2]), derive(b"scene.a", &SEED, &[1, 2, 0]));
}

#[test]
fn the_label_separates_scenes_from_one_boot() {
    assert_ne!(derive(b"scene.a", &SEED, &[1]), derive(b"scene.b", &SEED, &[1]));
    // a label that is a prefix of another must not collide
    assert_ne!(derive(b"scene", &SEED, &[1]), derive(b"scene.", &SEED, &[1]));
}

#[test]
fn all_sixty_four_bytes_are_used_and_nothing_is_echoed() {
    let a = derive(b"scene.a", &SEED, &[7]);
    assert_ne!(a, [0u8; 64]);
    assert_ne!(&a[..32], &a[32..], "the two halves must not repeat");
    assert_ne!(a, SEED, "the seed must not come back verbatim");
    // changing one counter bit changes bytes in BOTH halves (the whole 512 bits depend on every input)
    let b = derive(b"scene.a", &SEED, &[6]);
    assert_ne!(&a[..32], &b[..32]);
    assert_ne!(&a[32..], &b[32..]);
}

#[test]
fn the_source_is_named_honestly() {
    assert_eq!(source_of(&SEED), Source::FirmwareSeed);
    assert_eq!(source_of(&[]), Source::CountersOnly);
}

// SEED-FAILCLOSED-1 (safe by default): each assertion is its own plant (an `admit` that ignored the opt-out or the source fails exactly one of them).
#[test]
fn the_default_build_refuses_a_counter_only_authority() {
    assert_eq!(admit(false, source_of(&[])), Err(CounterOnlyRefused));
}

#[test]
fn the_default_build_accepts_a_firmware_seeded_authority() {
    assert_eq!(admit(false, source_of(&SEED)), Ok(Source::FirmwareSeed));
}

#[test]
fn an_explicit_opt_out_continues_counter_only_with_the_warning() {
    assert_eq!(admit(true, source_of(&[])), Ok(Source::CountersOnly));
    assert_eq!(admit(true, source_of(&SEED)), Ok(Source::FirmwareSeed));
}
