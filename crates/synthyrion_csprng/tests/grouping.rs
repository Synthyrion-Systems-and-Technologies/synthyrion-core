// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING. `synthyrion_csprng` beside the two crates it is most easily confused with:
//! `synthyrion_rng`, which it does NOT replace, and `synthyrion_mldsa`, which is the consumer it exists for.
//!
//! # The claim this file was written to check, and the correction it produced
//!
//! The brief that commissioned this crate said: *"Reusing the same `rnd` across two ML-DSA
//! signatures is a key-recovery route."* **That is not true of ML-DSA**, and
//! [`reusing_the_hedging_value_is_not_the_ecdsa_nonce_bug`] is the demonstration. It is true of
//! ECDSA/Schnorr, where the per-signature nonce `k` multiplies the base point and two signatures
//! sharing one `k` give up the private key by linear algebra. ML-DSA does not work that way: FIPS
//! 204 derives `ρ''` as `H(K ‖ rnd ‖ μ)` where `μ` already commits to the message, so the same `rnd`
//! over two different messages yields two different `ρ''`. Setting `rnd = 0` outright is the
//! **deterministic variant FIPS 204 explicitly permits**, and four sites in this tree use it for
//! stated, good reasons (`synthyrion_dice::attest`, `synthyrion_netstack::frame_synthyrion`, `synthyrion_guard::release::sign`,
//! `kernel::BootManifest::default`). Hedging protects against fault injection and some side channels;
//! it is not what stands between this tree and key recovery.
//!
//! **What IS a key-recovery route is the SEED**, and
//! [`a_deterministic_prng_seed_hands_over_the_signing_key`] carries it out end to end:
//! `synthyrion_mldsa::keygen_internal(ξ)` is a deterministic expansion of 32 bytes, so anyone who can
//! reproduce ξ reproduces the secret key. Feed it from `synthyrion_rng` and the attacker needs a 64-bit
//! PCG32 seed. That is the gap this crate closes, and it is a different gap from the one the brief
//! named.

use synthyrion_csprng::{Csprng, EntropySource, Refusal, SEED_BYTES};

/// A live generator, or a printed reason there is none. Every test below that needs real randomness
/// goes through this, so a machine that refuses reports DID NOT RUN rather than silently passing.
fn live() -> Result<Csprng, Refusal> {
    Csprng::from_hardware()
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// AGAINST `synthyrion_rng` — the two crates are opposites and the test says which is which
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The distinction stated as a running comparison rather than as two doc headers that can drift:
/// `synthyrion_rng` from one seed gives the SAME stream twice, `synthyrion_csprng` from one machine gives a
/// DIFFERENT stream twice. Both behaviours are correct; using either crate for the other's job is
/// the bug.
#[test]
fn reproducible_by_design_versus_cryptographic_is_an_observable_difference() {
    // synthyrion_rng: reproducible. This is its FEATURE.
    let mut a = synthyrion_rng::Pcg32::new(0xC0FFEE, 7);
    let mut b = synthyrion_rng::Pcg32::new(0xC0FFEE, 7);
    let left: [u32; 8] = core::array::from_fn(|_| a.next_u32());
    let right: [u32; 8] = core::array::from_fn(|_| b.next_u32());
    assert_eq!(left, right, "synthyrion_rng MUST repeat — a fuzz corpus that cannot be replayed is useless");

    // synthyrion_csprng: never. This is ITS feature.
    match (live(), live()) {
        (Ok(mut x), Ok(mut y)) => {
            assert_ne!(x.draw64(), y.draw64(), "synthyrion_csprng MUST NOT repeat — two seedings agreed");
        }
        (ex, ey) => println!("DID NOT RUN — no live entropy: {:?} / {:?}", ex.err(), ey.err()),
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// AGAINST `synthyrion_mldsa` — the consumer, driven for real
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// **THE LIVE KEY-RECOVERY DEMONSTRATION.** A signing key seeded from `synthyrion_rng` is recoverable by
/// anyone who guesses a 64-bit PCG32 seed — carried out here, not described.
///
/// The same construction fed from `synthyrion_csprng` is not reproducible by this attack, and the test
/// says exactly how weak a claim that is: it shows the attacker MISSES, over a search the PCG32
/// attack completes. It does not and cannot prove the CSPRNG seed is unguessable.
#[test]
fn a_deterministic_prng_seed_hands_over_the_signing_key() {
    /// Build a 32-byte ML-DSA seed the way a careless caller would: from the deterministic PRNG.
    fn xi_from_pcg(seed: u64) -> [u8; 32] {
        let mut g = synthyrion_rng::Pcg32::new(seed, 1);
        let mut xi = [0u8; 32];
        for chunk in xi.chunks_mut(4) {
            chunk.copy_from_slice(&g.next_u32().to_le_bytes());
        }
        xi
    }

    // The victim generates a key. The seed is "random" in the sense that the victim did not choose
    // it deliberately — but it came out of a PRNG whose whole state is 64 bits.
    const VICTIM_SEED: u64 = 0x0000_0000_0000_1234;
    let (victim_pk, victim_sk) = synthyrion_mldsa::keygen_internal(&xi_from_pcg(VICTIM_SEED));

    // The attacker knows only the PUBLIC key and the algorithm. It searches the PRNG seed space.
    let mut recovered: Option<Vec<u8>> = None;
    let mut searched = 0u64;
    for guess in 0..0x2000u64 {
        searched += 1;
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&xi_from_pcg(guess));
        if pk == victim_pk {
            recovered = Some(sk);
            break;
        }
    }
    assert_eq!(
        recovered.as_deref(),
        Some(victim_sk.as_slice()),
        "the secret key must be RECOVERED from the public key alone in {searched} guesses — \
         this is what a deterministic seed costs, and it is the actual reason this crate exists"
    );
    // And the recovered key really signs: the recovery is complete, not merely a matching prefix.
    let forged = synthyrion_mldsa::sign(recovered.as_ref().unwrap(), b"attacker's message", b"ctx", &[0u8; 32])
        .expect("the recovered key signs");
    assert!(
        synthyrion_mldsa::verify(&victim_pk, b"attacker's message", b"ctx", &forged),
        "a forgery under the victim's public key must verify, or the recovery was incomplete"
    );

    // THE CONTROL. The same search does NOT find a key seeded from this crate.
    match live() {
        Ok(mut g) => {
            let (csprng_pk, _sk) = synthyrion_mldsa::keygen_internal(&g.draw32());
            let mut found = false;
            for guess in 0..0x2000u64 {
                if synthyrion_mldsa::keygen_internal(&xi_from_pcg(guess)).0 == csprng_pk {
                    found = true;
                    break;
                }
            }
            assert!(!found, "the PCG32 seed search must not reach a csprng-seeded key");
        }
        Err(e) => println!("CONTROL DID NOT RUN — no live entropy: {e:?}"),
    }
}

/// **THE BRIEF'S CLAIM, TESTED AND CORRECTED.** Reusing one `rnd` across two ML-DSA signatures is
/// not the ECDSA nonce-reuse bug: `μ` commits to the message before `rnd` is mixed in, so two
/// messages under one `rnd` produce two different, individually valid signatures.
///
/// This is not an argument for reusing it — hedging exists to blunt fault-injection and
/// side-channel attacks, and this crate supplies fresh `rnd` for that reason. It is a correction to
/// the stated justification, because a wrong reason for a right action is a reason that fails the
/// next time it is applied.
#[test]
fn reusing_the_hedging_value_is_not_the_ecdsa_nonce_bug() {
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[0x42u8; 32]);
    let shared_rnd = [0x99u8; 32];
    let s1 = synthyrion_mldsa::sign(&sk, b"message one", b"ctx", &shared_rnd).expect("sign 1");
    let s2 = synthyrion_mldsa::sign(&sk, b"message two", b"ctx", &shared_rnd).expect("sign 2");
    assert_ne!(
        s1, s2,
        "the same rnd over two messages must still give two different signatures — mu commits first"
    );
    assert!(synthyrion_mldsa::verify(&pk, b"message one", b"ctx", &s1), "signature 1 must verify");
    assert!(synthyrion_mldsa::verify(&pk, b"message two", b"ctx", &s2), "signature 2 must verify");
    // Cross-checking is what would fail if the two had collapsed into one value.
    assert!(
        !synthyrion_mldsa::verify(&pk, b"message two", b"ctx", &s1),
        "signature 1 must NOT verify under message two"
    );

    // And the FULLY deterministic variant FIPS 204 permits — rnd = 0 — is a normal, valid signature.
    let d1 = synthyrion_mldsa::sign(&sk, b"message one", b"ctx", &[0u8; 32]).expect("deterministic sign");
    let d2 = synthyrion_mldsa::sign(&sk, b"message one", b"ctx", &[0u8; 32]).expect("deterministic sign");
    assert_eq!(d1, d2, "rnd = 0 is the deterministic variant and must reproduce exactly");
    assert!(synthyrion_mldsa::verify(&pk, b"message one", b"ctx", &d1), "the deterministic signature verifies");
}

/// The hedged path driven from this crate end to end: fresh `rnd` per signature, both valid, and
/// **different from each other over the same message** — which is what hedging buys and what the
/// deterministic variant above does not give.
#[test]
fn hedged_signing_from_this_crate_produces_fresh_signatures_over_one_message() {
    let Ok(mut g) = live() else {
        println!("DID NOT RUN — no live entropy on this machine");
        return;
    };
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&g.draw32());
    let msg = b"one message, signed twice";
    let a = synthyrion_mldsa::sign(&sk, msg, b"synt-csprng-grouping/v1", &g.draw32()).expect("sign a");
    let b = synthyrion_mldsa::sign(&sk, msg, b"synt-csprng-grouping/v1", &g.draw32()).expect("sign b");
    assert_ne!(a, b, "two hedged signatures over ONE message must differ");
    assert!(synthyrion_mldsa::verify(&pk, msg, b"synt-csprng-grouping/v1", &a), "hedged signature a verifies");
    assert!(synthyrion_mldsa::verify(&pk, msg, b"synt-csprng-grouping/v1", &b), "hedged signature b verifies");
}

/// Twenty keypairs from one generator are twenty distinct keypairs. A generator whose draws
/// correlated would show up here as a collision long before any statistical test noticed.
#[test]
fn consecutive_draws_produce_distinct_mldsa_identities() {
    let Ok(mut g) = live() else {
        println!("DID NOT RUN — no live entropy on this machine");
        return;
    };
    let mut keys: Vec<Vec<u8>> = Vec::new();
    for _ in 0..20 {
        keys.push(synthyrion_mldsa::keygen_internal(&g.draw32()).0);
    }
    let mut collisions = 0usize;
    for (i, a) in keys.iter().enumerate() {
        for b in keys.iter().skip(i + 1) {
            if a == b {
                collisions += 1;
            }
        }
    }
    assert_eq!(collisions, 0, "20 consecutive draws produced {collisions} colliding ML-DSA keys");
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE REFUSAL, SEEN FROM THE CONSUMER'S SIDE
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// A consumer that cannot seed gets NOTHING — not a weak key, not a zero seed, not a constant.
/// Stated from the ML-DSA side because that is where the damage would land.
#[test]
fn a_consumer_that_cannot_seed_gets_no_key_at_all() {
    struct Dead;
    impl EntropySource for Dead {
        fn gather(&mut self, _out: &mut [u8; SEED_BYTES]) -> Result<synthyrion_csprng::Contribution, Refusal> {
            Err(Refusal::HardwareAbsent)
        }
    }
    let seeded = Csprng::from_sources(&mut Dead, &mut Dead);
    assert!(seeded.is_err(), "a dead machine must not yield a generator");
    // There is no `unwrap_or_default`, no `Default for Csprng` and no `from_seed`, so the only way
    // past this point is for the caller to write its own fallback in the open. That is the design.
    assert_eq!(seeded.err(), Some(Refusal::HardwareAbsent));
}
