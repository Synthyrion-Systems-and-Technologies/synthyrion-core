// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! VAULT-CAP-1: the four FIPS 204 loops that iterate an indeterminate number of times are CAPPED, at the standard's own minima, and a reached cap is the one error constant and no output.
//!
//! The standard (Appendix C "Loop Bounds", Table 3) says an implementation "shall not use a limit lower than" 814 (ML-DSA.Sign_internal), 481 (RejBoundedPoly), 298 (RejNTTPoly) and 121
//! (SampleInBall), and that when a bound is reached "the algorithm shall destroy all intermediate results ... If a return value or exception is produced, it shall be the same for any
//! execution in which the maximum number of iterations or output bytes is exceeded". The old signer capped at 512, below the minimum: a compliance bug, pinned out below.
//!
//! The production value is `Caps::FIPS` and nothing else. These tests inject LOW caps (the production path has no other way to reach a cap: it is a 2^-256 event) and prove each loop
//! stops at its own cap with `None`. Every `plant_mldsa_no_*_cap` feature removes exactly one cap, and exactly the test for that cap must go RED.

use synthyrion_mldsa::{
    keygen_internal, keygen_with_caps, sign_internal, sign_with_caps, Caps, REJ_BOUNDED_MAX_ITERS, REJ_NTT_MAX_ITERS, SAMPLE_IN_BALL_MAX_ITERS, SIGN_MAX_ITERS,
};

/// FIPS 204 Appendix C Table 3, written out from the standard's text (NOT read back from our constants).
const TABLE3_SIGN: usize = 814;
const TABLE3_REJ_BOUNDED: usize = 481;
const TABLE3_REJ_NTT: usize = 298;
const TABLE3_BALL: usize = 121;

const XI: [u8; 32] = [0x5C; 32];

fn key() -> Vec<u8> {
    let (_pk, sk) = keygen_internal(&XI);
    assert!(!sk.is_empty(), "the production caps must not trip on an ordinary seed");
    sk
}

#[test]
fn every_production_cap_is_at_least_its_fips_204_table_3_minimum_and_caps_fips_is_exactly_those() {
    assert!(SIGN_MAX_ITERS >= TABLE3_SIGN, "Sign_internal cap {SIGN_MAX_ITERS} < FIPS 204 Table 3 minimum {TABLE3_SIGN}");
    assert!(REJ_BOUNDED_MAX_ITERS >= TABLE3_REJ_BOUNDED, "RejBoundedPoly cap below the Table 3 minimum");
    assert!(REJ_NTT_MAX_ITERS >= TABLE3_REJ_NTT, "RejNTTPoly cap below the Table 3 minimum");
    assert!(SAMPLE_IN_BALL_MAX_ITERS >= TABLE3_BALL, "SampleInBall cap below the Table 3 minimum");
    assert_eq!(Caps::FIPS, Caps { sign: SIGN_MAX_ITERS, rej_ntt: REJ_NTT_MAX_ITERS, rej_bounded: REJ_BOUNDED_MAX_ITERS, ball: SAMPLE_IN_BALL_MAX_ITERS });
    // and the chosen values are the minima themselves, not a looser number: a cap nobody can reach is no cap
    assert_eq!((SIGN_MAX_ITERS, REJ_BOUNDED_MAX_ITERS, REJ_NTT_MAX_ITERS, SAMPLE_IN_BALL_MAX_ITERS), (814, 481, 298, 121));
}

#[test]
fn the_production_caps_change_no_output_the_capped_signer_is_the_same_signer() {
    let sk = key();
    let msg: [&[u8]; 1] = [b"vault-cap-1"];
    let rnd = [0u8; 32];
    let a = sign_internal(&sk, &msg, &rnd).expect("sign");
    let b = sign_with_caps(&sk, &msg, &rnd, &Caps::FIPS).expect("sign");
    assert_eq!(a, b, "sign_internal IS sign_with_caps(FIPS)");
    assert_eq!(keygen_internal(&XI), keygen_with_caps(&XI, &Caps::FIPS).expect("keygen"), "keygen_internal IS keygen_with_caps(FIPS)");
}

#[test]
fn the_sign_cap_is_hit_at_exactly_the_attempt_count_and_refuses() {
    let sk = key();
    let rnd = [0u8; 32];
    // Find a message whose signing needs more than one attempt, so a cap of (needed - 1) is a REAL cap hit and not the cap-zero corner.
    let mut found = None;
    for m in 0u32..200 {
        let msg = m.to_le_bytes();
        let framed: [&[u8]; 1] = [&msg];
        let mut needed = None;
        for cap in 1..=64usize {
            let caps = Caps { sign: cap, ..Caps::FIPS };
            if sign_with_caps(&sk, &framed, &rnd, &caps).is_some() {
                needed = Some(cap);
                break;
            }
        }
        if let Some(n) = needed {
            if n >= 2 {
                found = Some((msg, n));
                break;
            }
        }
    }
    let (msg, n) = found.expect("some message in 200 needs at least two attempts (success probability about 0.26 per attempt)");
    let framed: [&[u8]; 1] = [&msg];
    let at = sign_with_caps(&sk, &framed, &rnd, &Caps { sign: n, ..Caps::FIPS }).expect("the cap equal to the attempt count signs");
    assert_eq!(at, sign_internal(&sk, &framed, &rnd).expect("sign"), "the capped run that succeeds is the production signature, byte for byte");
    assert!(sign_with_caps(&sk, &framed, &rnd, &Caps { sign: n - 1, ..Caps::FIPS }).is_none(), "one attempt fewer than needed: the cap is hit and the answer is the error constant, no signature");
    assert!(sign_with_caps(&sk, &framed, &rnd, &Caps { sign: 0, ..Caps::FIPS }).is_none(), "a zero cap signs nothing");
}

#[test]
fn the_rej_ntt_cap_is_hit_and_refuses_in_keygen_and_in_sign() {
    // One polynomial needs 256 accepted three-byte samples, so 255 squeezes can never finish it.
    let low = Caps { rej_ntt: 255, ..Caps::FIPS };
    assert!(keygen_with_caps(&XI, &low).is_none(), "ExpandA past its cap: keygen returns the error constant");
    assert!(keygen_with_caps(&XI, &Caps { rej_ntt: 0, ..Caps::FIPS }).is_none());
    let sk = key();
    assert!(sign_with_caps(&sk, &[b"m"], &[0u8; 32], &low).is_none(), "ExpandA past its cap: sign returns the error constant");
}

#[test]
fn the_rej_bounded_cap_is_hit_and_refuses_in_keygen() {
    // One polynomial needs 256 coefficients and an iteration yields at most two, so 127 iterations can never finish it.
    let low = Caps { rej_bounded: 127, ..Caps::FIPS };
    assert!(keygen_with_caps(&XI, &low).is_none(), "ExpandS past its cap: keygen returns the error constant");
    assert!(keygen_with_caps(&XI, &Caps { rej_bounded: 0, ..Caps::FIPS }).is_none());
}

#[test]
fn the_sample_in_ball_cap_is_hit_and_refuses_in_sign() {
    let sk = key();
    // Every step of SampleInBall needs at least one iteration, so a zero cap can never finish the first.
    assert!(sign_with_caps(&sk, &[b"m"], &[0u8; 32], &Caps { ball: 0, ..Caps::FIPS }).is_none(), "SampleInBall past its cap: sign returns the error constant");
}

#[test]
fn a_capped_keygen_through_the_infallible_form_is_an_empty_pair_that_signs_and_verifies_nothing() {
    // `keygen_internal` cannot reach a cap with the production values, so the closed-failure shape is pinned on the pieces it is built from: an empty secret key signs nothing and an
    // empty public key verifies nothing.
    assert!(sign_internal(&[], &[b"m"], &[0u8; 32]).is_none());
    assert!(!synthyrion_mldsa::verify_internal(&[], &[b"m"], &[0u8; synthyrion_mldsa::SIG_LEN]));
}
