// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The :9999 challenge (DRV-MOVE-NET follow-up, 2026-10-23): it comes from the seeded generator and from nothing else. Before this the kernel hashed two TSC reads and a counter,
//! which an attacker who can guess the boot time and the packet timing can reproduce. The tests state the properties that distinguish a seeded draw from a clock chain.
//! The plant `plant_challenge_tsc` puts the clock chain back; it must turn the tests below RED.
#![forbid(unsafe_code)]
use synthyrion_csprng::*;

/// A source that delivers a fixed pattern with a clean, high claim: seeds are chosen by the test, so what the output depends on can be varied one thing at a time.
struct Fixed {
    name: &'static str,
    pattern: u8,
}
impl EntropySource for Fixed {
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        for (i, b) in out.iter_mut().enumerate() {
            *b = self.pattern.wrapping_add((i as u8).wrapping_mul(7));
        }
        Ok(Contribution { source: self.name, bytes: SEED_BYTES, min_entropy_millibits: 512_000, raw_millibits_per_unit: 8000, basis: EntropyBasis::VendorAsserted, longest_repeated_span: 0 })
    }
}
struct Absent;
impl EntropySource for Absent {
    fn gather(&mut self, _out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        Err(Refusal::HardwareAbsent)
    }
}

fn gen(hw: u8, jt: u8) -> Csprng {
    Csprng::from_sources(&mut Fixed { name: "hw", pattern: hw }, &mut Fixed { name: "jt", pattern: jt }).expect("clean sources are accepted")
}

fn ham(a: &[u8; 32], b: &[u8; 32]) -> u32 {
    a.iter().zip(b).map(|(x, y)| (x ^ y).count_ones()).sum()
}

#[test]
fn a_challenge_is_a_function_of_the_seed_and_never_of_the_clock() {
    // two generators seeded from identical sources, drawn at different moments (the second after a delay and after other work): the sequences are IDENTICAL.
    // A TSC chain gives different bytes each time, so it cannot satisfy this.
    let mut a = gen(0x11, 0x22);
    let first_a: Vec<[u8; 32]> = (0..8).map(|_| a.challenge()).collect();
    let mut burn = 0u64;
    for i in 0..200_000u64 {
        burn = burn.wrapping_add(i * i);
    }
    std::hint::black_box(burn);
    let mut b = gen(0x11, 0x22);
    let first_b: Vec<[u8; 32]> = (0..8).map(|_| b.challenge()).collect();
    assert_eq!(first_a, first_b, "same seed, same challenges, whatever the clock said");
}

#[test]
fn challenges_never_repeat() {
    let mut g = gen(0x5A, 0xA5);
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..20_000 {
        assert!(seen.insert(g.challenge()), "a challenge repeated");
    }
}

#[test]
fn a_one_bit_change_in_either_seed_source_changes_about_half_of_every_challenge() {
    let base: Vec<[u8; 32]> = {
        let mut g = gen(0x30, 0x40);
        (0..64).map(|_| g.challenge()).collect()
    };
    for (hw, jt) in [(0x31u8, 0x40u8), (0x30, 0x41)] {
        let mut g = gen(hw, jt);
        let other: Vec<[u8; 32]> = (0..64).map(|_| g.challenge()).collect();
        let total: u32 = base.iter().zip(&other).map(|(a, b)| ham(a, b)).sum();
        let mean = f64::from(total) / 64.0;
        assert!((112.0..=144.0).contains(&mean), "mean Hamming distance {mean} of 256 bits: the challenge does not depend on the seed like a hash does");
    }
}

#[test]
fn consecutive_challenges_are_uncorrelated() {
    let mut g = gen(0x77, 0x88);
    let xs: Vec<[u8; 32]> = (0..256).map(|_| g.challenge()).collect();
    let total: u32 = xs.windows(2).map(|w| ham(&w[0], &w[1])).sum();
    let mean = f64::from(total) / 255.0;
    assert!((116.0..=140.0).contains(&mean), "mean distance between neighbours {mean}");
}

#[test]
fn without_the_hardware_source_there_is_no_challenge_at_all() {
    // the timing source alone (the TSC) cannot seed the generator: the constructor refuses, so there is no challenge to draw
    let r = Csprng::from_sources(&mut Absent, &mut Fixed { name: "jt", pattern: 1 });
    assert_eq!(r.err(), Some(Refusal::HardwareAbsent));
}
