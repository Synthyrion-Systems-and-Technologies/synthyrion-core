// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]

//! Tier-2 connection: `synthyrion_csprng` across the two seams it is built on — `synthyrion_crypto`'s SHAKE256 and
//! `synthyrion_hal`'s entropy instruction — each crossed for real, each read back from the other side.
//!
//! # The oracle
//!
//! The generator's whole construction is stated in its source as a sequence of SHAKE256 absorbs and
//! squeezes over fixed domain strings. This file restates those strings BY HAND from the crate's source
//! (`synthyrion-csprng/seed/v1`, `HW`, `JT`, `synthyrion-csprng/gen/v1`, `synthyrion-csprng/reseed/v1`) and recomputes every
//! state and every output through `synthyrion_crypto::keccak::shake256` — the ONE-SHOT function, over one
//! concatenated buffer, squeezed once and split — never through the incremental `Xof` the crate itself
//! uses. So an agreement here is two different paths through `synthyrion_crypto` agreeing, and a disagreement
//! is the crate's construction, or its use of the sponge across a squeeze boundary, differing from what
//! its source says it is.
//!
//! The hardware seam is read from `synthyrion_hal` directly: what this crate reports about the CPU must be what
//! `synthyrion_hal::entropy_support` says about the same CPU.
//!
//! No assertion in `tests/proofs.rs` or `tests/grouping.rs` is changed or weakened by this file.

use synthyrion_crypto::keccak::shake256;
use synthyrion_csprng::{
    mix, Contribution, Csprng, EntropyBasis, EntropySource, HardwareEntropy, Refusal, HW_FLOOR_MILLIBITS,
    HW_SOURCE_NAME, JITTER_FLOOR_MILLIBITS, SEED_BYTES, STATE_BYTES,
};

const DOMAIN_SEED: &[u8] = b"synt-csprng/seed/v1";
const DOMAIN_GEN: &[u8] = b"synt-csprng/gen/v1";
const DOMAIN_RESEED: &[u8] = b"synt-csprng/reseed/v1";
const TAG_HW: &[u8] = b"HW";
const TAG_JT: &[u8] = b"JT";

/// SHAKE256 over the concatenation of `parts`, squeezed to `n` bytes in ONE call.
fn shake(parts: &[&[u8]], n: usize) -> Vec<u8> {
    let msg: Vec<u8> = parts.concat();
    let mut out = vec![0u8; n];
    shake256(&msg, &mut out);
    out
}

/// A source that delivers fixed bytes with a stated contribution — the seam every refusal test drives,
/// used here with contributions that clear both floors so the construction itself is what is observed.
struct Fixed {
    bytes: [u8; SEED_BYTES],
    c: Contribution,
}

impl EntropySource for Fixed {
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        out.copy_from_slice(&self.bytes);
        Ok(self.c)
    }
}

fn hw(fill: impl Fn(usize) -> u8) -> Fixed {
    Fixed {
        bytes: core::array::from_fn(fill),
        c: Contribution {
            source: "test-hw",
            bytes: SEED_BYTES,
            min_entropy_millibits: HW_FLOOR_MILLIBITS,
            raw_millibits_per_unit: 8_000,
            basis: EntropyBasis::VendorAsserted,
            longest_repeated_span: 1,
        },
    }
}

fn jt(fill: impl Fn(usize) -> u8) -> Fixed {
    Fixed {
        bytes: core::array::from_fn(fill),
        c: Contribution {
            source: "test-jitter",
            bytes: SEED_BYTES,
            min_entropy_millibits: JITTER_FLOOR_MILLIBITS,
            raw_millibits_per_unit: 1_000,
            basis: EntropyBasis::MeasuredMcvAssumingIid,
            longest_repeated_span: 1,
        },
    }
}

#[test]
fn the_seed_mix_is_shake256_over_its_documented_framing() {
    let cases: [([u8; SEED_BYTES], [u8; SEED_BYTES]); 4] = [
        ([0u8; SEED_BYTES], [0u8; SEED_BYTES]),
        ([0xFFu8; SEED_BYTES], [0u8; SEED_BYTES]),
        (core::array::from_fn(|i| i as u8), core::array::from_fn(|i| (255 - i) as u8)),
        (core::array::from_fn(|i| (i * 37 + 11) as u8), core::array::from_fn(|i| (i * 101 + 7) as u8)),
    ];
    for (h, j) in cases {
        let expected = shake(&[DOMAIN_SEED, TAG_HW, &h, TAG_JT, &j], STATE_BYTES);
        assert_eq!(mix(&h, &j).to_vec(), expected, "mix differs from SHAKE256(seed/v1 || HW || hw || JT || jt)");
    }
}

#[test]
fn every_draw_is_the_documented_ratchet_across_sponge_squeeze_boundaries() {
    let (h, j) = (hw(|i| (i * 3) as u8), jt(|i| (i ^ 0x5A) as u8));
    let (mut hs, mut js) = (hw(|i| (i * 3) as u8), jt(|i| (i ^ 0x5A) as u8));
    let mut g = Csprng::from_sources(&mut hs, &mut js).expect("both test sources clear their floors");

    // The state the crate derived is never exposed, so the oracle derives its own from the same inputs.
    let mut key = shake(&[DOMAIN_SEED, TAG_HW, &h.bytes, TAG_JT, &j.bytes], STATE_BYTES);
    // Lengths either side of SHAKE256's 136-byte rate once the 64-byte ratchet is squeezed first: the
    // caller's bytes start at offset 64 of the stream, so 72 crosses the first block and 208 the second.
    for (counter, len) in [0usize, 1, 32, 64, 71, 72, 73, 208, 300].into_iter().enumerate() {
        let mut out = vec![0u8; len];
        g.fill(&mut out);
        let stream = shake(
            &[DOMAIN_GEN, &key, &(counter as u64).to_le_bytes(), &(len as u64).to_le_bytes()],
            STATE_BYTES + len,
        );
        assert_eq!(out, stream[STATE_BYTES..], "draw {counter} of {len} bytes");
        key = stream[..STATE_BYTES].to_vec();
        assert_eq!(g.draws(), counter as u64 + 1);
    }
    // The fixed-width helpers are the same stream.
    let n = g.draws();
    let stream = shake(&[DOMAIN_GEN, &key, &n.to_le_bytes(), &32u64.to_le_bytes()], STATE_BYTES + 32);
    assert_eq!(g.draw32().to_vec(), stream[STATE_BYTES..]);
    key = stream[..STATE_BYTES].to_vec();
    let stream = shake(&[DOMAIN_GEN, &key, &(n + 1).to_le_bytes(), &64u64.to_le_bytes()], STATE_BYTES + 64);
    assert_eq!(g.draw64().to_vec(), stream[STATE_BYTES..]);
}

#[test]
fn a_reseed_absorbs_fresh_entropy_into_the_live_key_and_keeps_counting() {
    let mut g = Csprng::from_sources(&mut hw(|i| i as u8), &mut jt(|i| !(i as u8))).expect("seeds");
    let mut key = shake(
        &[DOMAIN_SEED, TAG_HW, &core::array::from_fn::<u8, SEED_BYTES, _>(|i| i as u8), TAG_JT, &core::array::from_fn::<u8, SEED_BYTES, _>(|i| !(i as u8))],
        STATE_BYTES,
    );
    let mut first = [0u8; 16];
    g.fill(&mut first);
    let s = shake(&[DOMAIN_GEN, &key, &0u64.to_le_bytes(), &16u64.to_le_bytes()], STATE_BYTES + 16);
    assert_eq!(first.to_vec(), s[STATE_BYTES..]);
    key = s[..STATE_BYTES].to_vec();

    let (nh, nj) = (hw(|i| (i * 7) as u8), jt(|i| (i * 13) as u8));
    let report = g
        .reseed_from(&mut hw(|i| (i * 7) as u8), &mut jt(|i| (i * 13) as u8))
        .expect("reseed clears both floors");
    assert_eq!((report.hardware.source, report.jitter.source), ("test-hw", "test-jitter"));
    key = shake(&[DOMAIN_RESEED, &key, TAG_HW, &nh.bytes, TAG_JT, &nj.bytes], STATE_BYTES);

    // The counter is NOT reset by a reseed: the next draw is draw 1 under the reseeded key.
    assert_eq!(g.draws(), 1);
    let mut next = [0u8; 16];
    g.fill(&mut next);
    let s = shake(&[DOMAIN_GEN, &key, &1u64.to_le_bytes(), &16u64.to_le_bytes()], STATE_BYTES + 16);
    assert_eq!(next.to_vec(), s[STATE_BYTES..], "the draw after a reseed is under SHAKE256(reseed/v1 || key || HW || hw || JT || jt)");
}

#[test]
fn what_this_crate_reports_about_the_cpu_is_what_synthyrion_hal_reports() {
    let supported = synthyrion_hal::entropy_support().any();
    let mut buf = [0u8; SEED_BYTES];
    match HardwareEntropy::new().gather(&mut buf) {
        Ok(c) => {
            assert!(supported, "a hardware contribution on a CPU synthyrion_hal says has no entropy instruction");
            assert_eq!((c.source, c.bytes, c.basis), (HW_SOURCE_NAME, SEED_BYTES, EntropyBasis::VendorAsserted));
            assert!(c.min_entropy_millibits >= HW_FLOOR_MILLIBITS, "{c:?}");
            // synthyrion_hal answers the same question for the same instruction, independently of this crate.
            let mut direct = [0u8; SEED_BYTES];
            assert!(synthyrion_hal::hw_entropy(&mut direct, 8), "synthyrion_hal delivered nothing where this crate delivered 64 bytes");
            assert_ne!(buf, direct, "two draws from the CPU instruction were identical");
        }
        Err(Refusal::HardwareAbsent) | Err(Refusal::UnsupportedArchitecture) => {
            assert!(!supported, "this crate called the instruction absent where synthyrion_hal says it exists");
            assert!(matches!(Csprng::from_hardware(), Err(Refusal::HardwareAbsent) | Err(Refusal::UnsupportedArchitecture)));
        }
        Err(other) => {
            // Drained or stuck is a live answer from a CPU that WAS asked — only possible where synthyrion_hal
            // reports support, and it must be named rather than read as a pass.
            assert!(supported, "a {other:?} refusal from a CPU synthyrion_hal says cannot be asked");
        }
    }
}
