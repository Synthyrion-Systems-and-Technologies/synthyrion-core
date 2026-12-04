// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_kex`, the ML-KEM-1024 key exchange, via `synthyrion_verify`.
//! The whole point is: both sides agree on a secret, and a man-in-the-middle who edits any public
//! message leaves them disagreeing.
//!
//! **This file described a HYBRID X25519 + ML-KEM exchange until 2026-08-18**, when the owner ruled
//! post-quantum only. Several proofs below name sweeps that no longer have a subject — the X25519
//! secret, the two DH public keys — and each says so at its own site rather than being deleted,
//! because a proof file that silently loses cases is the defect this file was written to refuse.
//!
//!   P1 AGREEMENT — a full handshake makes initiator and responder derive the same session secret.
//!   P2 TAMPER BREAKS AGREEMENT — a tampered ciphertext leaves the initiator with a DIFFERENT secret
//!      (the MITM cannot leave both sides agreeing).
//!   P3 SERIALIZATION ROUND-TRIP — Offer/Response encode and decode identically; truncation is rejected.
//!   P4 THE SECRET IS LOAD-BEARING — changing the ML-KEM shared secret changes the session.
//!
//! # The second wave — P5..P9, added 2026-07-31 because P1..P4 were not proofs
//!
//! P1..P4 above check **one input each**. They are unit tests wearing a proof file's name: none of
//! them calls the proof engine, so none produces a `cases` count, and `synthyrion_cover` would rate the
//! whole file as evidence about a single seed tuple. A key exchange that agrees for `[1u8; 32]` and
//! disagrees for some other scalar passes every one of them.
//!
//! Each property below states the domain it EXHAUSTS, and none is a re-derivation of the code:
//!
//!   P5 EVERY SINGLE-BIT EDIT OF THE SHARED SECRET CHANGES THE SESSION — all 256 bit positions of
//!      `mlkem_ss` (was 512 across two secrets). P4 changes byte 0; if the combiner ever dropped a
//!      trailing byte, P4 would still pass and this cannot.
//!   P6 THE TRANSCRIPT IS BOUND — all 256 bit positions of the encapsulation key change the session
//!      (was 512 across the two X25519 public keys). This is the property that stops a
//!      man-in-the-middle substituting a key and leaving both sides on a secret he can also derive.
//!   P7 NO FIELD-BOUNDARY SHIFT COLLIDES — for EVERY split point of one fixed byte string into
//!      (ek, ct), the session differs from every other split. This is the crate doc's own stated
//!      reason for the `u32` length prefixes, stated as something that can fail. Without the
//!      prefixes every one of these splits would hash identical bytes and this sweep would refute.
//!   P8 EVERY WRONG LENGTH IS REJECTED — for every prefix length 0..LEN, `from_bytes` returns `Some`
//!      at exactly LEN and `None` everywhere else, for both Offer and Response. P3 tested LEN-1.
//!   P9 EVERY SINGLE-BIT TAMPER OF THE RESPONSE BREAKS AGREEMENT — all 256 bit positions over the
//!      ciphertext head (was the responder's X25519 key); the initiator either REFUSES or derives a
//!      DIFFERENT secret, and never silently agrees. P2 flipped one bit of one byte.

use synthyrion_kex::{
    combine, initiator_finish, initiator_offer, responder_accept, Offer, Response,
    OFFER_LEN, RESPONSE_LEN,
};
use synthyrion_verify::for_all;

/// Every single-bit edit of a 32-byte array, as (byte, bit) pairs. 256 of them, and that is the whole
/// domain — there is no 257th single-bit edit.
fn all_bit_edits() -> impl Iterator<Item = (usize, u8)> {
    (0usize..32).flat_map(|i| (0u8..8).map(move |b| (i, b)))
}

fn flip(a: &[u8; 32], (i, b): (usize, u8)) -> [u8; 32] {
    let mut out = *a;
    out[i] ^= 1u8 << b;
    out
}

/// P1 AGREEMENT. **Was `proof_hybrid_handshake_agrees`** until 2026-08-21 — a test NAME is read far
/// more often than a test body, and this one went on calling the handshake a hybrid for three days
/// after the X25519 half was removed on 2026-08-18. Renamed rather than left alone: the file header
/// above had already been corrected, so the name was contradicting its own module doc.
#[test]
fn proof_mlkem_handshake_agrees() {
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).expect("responder accepts");
    let sess_i = initiator_finish(&state, &resp).expect("initiator finishes");
    assert_eq!(sess_i, sess_r, "both sides derive the same session secret");
}

#[test]
fn proof_tampered_response_breaks_agreement() {
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();

    // Tamper the ML-KEM ciphertext -> implicit rejection -> the initiator derives a DIFFERENT secret.
    let mut bad_ct = resp.clone();
    bad_ct.mlkem_ct[0] ^= 1;
    let sess_bad = initiator_finish(&state, &bad_ct).unwrap();
    assert_ne!(sess_bad, sess_r, "a tampered ciphertext leaves the sides disagreeing");

    // The responder's X25519 key was tampered HERE. `Response` no longer carries one — the ML-KEM
    // ciphertext is the whole of what is transmitted, and the tamper above already covers it.
}

#[test]
fn proof_offer_and_response_serialization_round_trips() {
    let (_state, offer) = initiator_offer(&[8u8; 32], &[9u8; 32]);
    let ob = offer.to_bytes();
    assert_eq!(Offer::from_bytes(&ob), Some(offer.clone()));
    assert_eq!(Offer::from_bytes(&ob[..ob.len() - 1]), None, "truncated offer rejected");

    let (_s, resp) = responder_accept(&offer, &[11u8; 32]).unwrap();
    let rb = resp.to_bytes();
    assert_eq!(Response::from_bytes(&rb), Some(resp.clone()));
    assert_eq!(Response::from_bytes(&rb[..rb.len() - 1]), None, "truncated response rejected");
}

#[test]
fn proof_the_shared_secret_is_load_bearing() {
    // WAS `proof_both_shared_secrets_are_load_bearing`. There is one secret now: the classical half
    // was removed 2026-08-18 by the post-quantum-only ruling. The name changed with the claim, because
    // a test called "both" that checks one is a test whose name is a lie.
    let ek = [0x11u8, 0x22, 0x33];
    let ct = [0x44u8, 0x55, 0x66];
    let base = combine(&[1u8; 32], &ek, &ct);
    let diff_pq = combine(&[0x99u8; 32], &ek, &ct);
    assert_ne!(base, diff_pq, "the ML-KEM secret is load-bearing");
}

// == The second wave -- properties over exhausted domains, not single points =====================

#[test]
fn proof_p5_every_single_bit_edit_of_either_shared_secret_changes_the_session() {
    // The combiner must depend on EVERY BIT of its input. This swept both halves until 2026-08-18;
    // with one half left the sweep is not weakened — it was always the PQ half that carried the
    // property, and a combiner that silently ignored bits of it would look identical to one that
    // works, because both sides would still agree with each other.
    let ss_pq = [0x5Au8; 32];
    let (ek, ct) = ([0x11u8; 40], [0x22u8; 40]);
    let base = combine(&ss_pq, &ek, &ct);

    let pq = for_all(all_bit_edits(), |&e| {
        combine(&flip(&ss_pq, e), &ek, &ct) != base
    });
    assert!(pq.is_proven_nonvacuous(), "P5 failed on the ML-KEM secret: {pq:?}");
    assert_eq!(pq.cases(), 256, "the domain is all 256 single-bit edits, not a sample");

    // The matching 256-bit-edit sweep over the X25519 SECRET was here. That secret no longer
    // exists; the ML-KEM sweep above is the whole of P5 and still closes its own 256-case domain.
}

#[test]
fn proof_p6_the_public_transcript_is_bound_into_the_session() {
    // Transcript binding is what makes the handshake authenticated rather than merely agreed. If the
    // two public keys did not reach the hash, a man-in-the-middle could run two handshakes and relay
    // between them: both honest parties would agree with HIM, agreement would hold on both legs, and
    // P1 would pass. The property that fails in that world is this one.
    let ss_pq = [0x5Au8; 32];
    let (ek, ct) = ([0x11u8; 40], [0x22u8; 40]);
    // ⚠ P6 SWEPT THE TWO X25519 PUBLIC KEYS — 512 closed cases proving each end's DH share was
    // bound into the session. `combine` no longer takes them: the transcript it binds is the
    // ML-KEM encapsulation key and ciphertext, and those ARE still swept, by P7 below over every
    // field-boundary split. Recorded rather than silently dropped, because 512 cases leaving a
    // proof file without a note is exactly how a denominator shrinks unnoticed.
    let base = combine(&ss_pq, &ek, &ct);

    // RETARGETED: every single-bit edit of the ENCAPSULATION KEY must change the session, which is
    // the same property P6 claimed for the DH shares, over the field that carries it now.
    let ek32: [u8; 32] = {
        let mut a = [0u8; 32];
        a.copy_from_slice(&ek[..32]);
        a
    };
    let i = for_all(all_bit_edits(), |&e| {
        let mut tampered = ek.to_vec();
        tampered[..32].copy_from_slice(&flip(&ek32, e));
        combine(&ss_pq, &tampered, &ct) != base
    });
    assert!(i.is_proven_nonvacuous(), "P6 failed on the encapsulation key: {i:?}");
    assert_eq!(i.cases(), 256, "the domain is all 256 single-bit edits, not a sample");
}

#[test]
fn proof_p7_no_field_boundary_shift_can_collide() {
    // The crate doc says the variable-length fields are length-prefixed "so no two distinct
    // transcripts can hash the same input by shifting a field boundary". That is a claim about a
    // failure that has actually shipped in real protocols, and it is checked here rather than
    // believed: ONE fixed byte string is split at every possible point into (ek, ct), and no two
    // splits may produce the same session.
    //
    // The oracle is independent of the implementation: it never re-computes a hash, it only asks
    // whether the results are pairwise distinct. Delete the two `to_be_bytes()` prefixes in
    // `combine` and every one of these splits hashes identical bytes, so this refutes.
    const N: usize = 48;
    let all = [0x7Eu8; N];
    let sessions: Vec<_> = (0..=N)
        .map(|k| combine(&[1u8; 32], &all[..k], &all[k..]))
        .collect();
    let v = for_all((0..=N).flat_map(|a| (0..=N).map(move |b| (a, b))), |&(a, b)| {
        a == b || sessions[a] != sessions[b]
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed -- two field-boundary splits collided: {v:?}");
    assert_eq!(v.cases() as usize, (N + 1) * (N + 1), "every ordered pair of splits was compared");
}

#[test]
fn proof_p8_every_wrong_length_is_rejected_and_only_the_exact_length_is_accepted() {
    // Both directions matter and they fail differently. Accepting a SHORT buffer is the parser bug
    // that reads uninitialised or attacker-chosen bytes; rejecting the EXACT length is a parser that
    // has stopped working and whose green "rejects bad input" result means nothing.
    let (_state, offer) = initiator_offer(&[8u8; 32], &[9u8; 32]);
    let ob = offer.to_bytes();
    let (_s, resp) = responder_accept(&offer, &[11u8; 32]).unwrap();
    let rb = resp.to_bytes();

    let o = for_all(0..=OFFER_LEN, |&n| Offer::from_bytes(&ob[..n]).is_some() == (n == OFFER_LEN));
    assert!(o.is_proven_nonvacuous(), "P8 failed for Offer: {o:?}");
    assert_eq!(o.cases() as usize, OFFER_LEN + 1, "every prefix length was tried, including 0 and LEN");

    let r = for_all(0..=RESPONSE_LEN, |&n| {
        Response::from_bytes(&rb[..n]).is_some() == (n == RESPONSE_LEN)
    });
    assert!(r.is_proven_nonvacuous(), "P8 failed for Response: {r:?}");
    assert_eq!(r.cases() as usize, RESPONSE_LEN + 1);
}

#[test]
fn proof_p9_every_single_bit_tamper_of_the_responders_key_breaks_agreement() {
    // P2 flipped one bit of one byte and concluded the man-in-the-middle cannot succeed. That
    // conclusion needs the whole key: a scalar-clamping or point-decoding bug that ignores some bit
    // would leave exactly that bit forgeable, and a one-bit test picked a different one.
    //
    // The property admits BOTH honest outcomes -- refuse, or derive something different -- and
    // forbids only the third: silently agreeing with a key the responder never sent.
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();

    // NON-VACUITY, IN THIS TEST RATHER THAN THE NEXT ONE. The property below admits `None`, and
    // `None` is what an `initiator_finish` that had simply stopped working would return for all 256
    // edits — so on its own the sweep is satisfiable by a broken function. `proof_mlkem_handshake_agrees`
    // does pin the untampered path, but it is a DIFFERENT test: run this one alone (which is exactly
    // what a `--exact` filter or a mutation re-measurement does) and nothing held the floor. Pinned
    // here, at the same fixture, so the sweep cannot be read out of context.
    assert_eq!(
        initiator_finish(&state, &resp),
        Some(sess_r),
        "P9 is vacuous unless the UNtampered response still finishes -- it does not"
    );

    // ⚠ PROSE CORRECTED 2026-08-22, lane EU — AND THE ARGUMENT IT MADE HAD INVERTED. The paragraph
    // below read, VERBATIM:
    //
    //   > BOTH ADMITTED OUTCOMES ARE COUNTED, NOT FOLDED INTO ONE `true`. Unlike ML-KEM
    //   > decapsulation -- which FIPS 203 §7.3 makes total, so there a `None` is a
    //   > decryption-failure oracle and this file's sibling sweep in `synthyrion_mlkem` now refuses it --
    //   > a refusal here is GENUINELY correct: `x25519::shared_secret` returns `None` exactly when
    //   > the result is the all-zero point, i.e. a low-order/small-subgroup input, and refusing that
    //   > is the right behaviour. So the assertion is over a SET of two named outcomes rather than a
    //   > single named one.
    //   >
    //   > What the fold cost was the DENOMINATOR. ... if it ever stops being 0/256 the reason is a
    //   > change in `shared_secret`.
    //
    // **That reasoning argued a refusal is admissible HERE precisely because this is X25519 and not
    // ML-KEM — and since 2026-08-18 this sweep edits an ML-KEM CIPHERTEXT.** The exception it
    // claimed is the very case it named as the dangerous one, so the paragraph did not merely go
    // stale, it came to argue the opposite of its own point, and nothing goes red for that.
    //
    // WHAT IS TRUE NOW. The subject is `initiator_finish` over a tampered ML-KEM ciphertext. FIPS
    // 203 §7.3 makes decapsulation TOTAL — implicit rejection returns a pseudorandom key rather than
    // failing — so a `None` on this path is NOT an X25519-style low-order refusal and cannot be
    // waved through as one. The two outcomes are still counted separately rather than folded,
    // because a fold hides the denominator; and the `refused == 0` assertion below still holds, but
    // its meaning has changed: it now says the ML-KEM path never produced a decapsulation failure
    // that reached the caller, which is a property of `initiator_finish`, not of a curve.
    //
    // ✅ **ANSWERED 2026-08-22, lane EY — IT IS NOT AN ORACLE, AND P10 BELOW PINS THAT.** The
    // paragraph this replaces read, VERBATIM:
    //
    //   > ⚠ WHETHER A `None` FROM `initiator_finish` IS A DECRYPTION-FAILURE ORACLE IS A QUESTION
    //   > ABOUT THE CODE, AND IT IS REPORTED HERE RATHER THAN ANSWERED — this lane corrects prose
    //   > and does not change code. `synthyrion_mlkem`'s sibling sweep already refuses the shape; whoever
    //   > owns `synthyrion_kex` should decide whether the same refusal belongs on this seam.
    //
    // It was the right thing to leave open and the answer is: `initiator_finish` is
    // `synthyrion_mlkem::decaps(&state.mlkem_dk, &resp.mlkem_ct)?` followed by an infallible `combine`,
    // and `decaps_internal` returns `None` on EXACTLY TWO conditions, both evaluated before it ever
    // looks at the ciphertext's content — `dk.len() != DK_LEN || ct.len() != CT_LEN`, and a failed
    // `ct_eq(h, sha3_256(ek))` on the RECEIVER'S OWN decapsulation key. The FIPS 203 re-encryption
    // comparison feeds a constant-time SELECT (`mask`), never a `return`. So a `None` says either
    // "that was not CT_LEN bytes" — which the sender already knows, having built it — or "my own
    // dk is corrupt", which is local state an attacker does not choose. It carries NOTHING about
    // the plaintext or the shared secret, which is what a decryption-failure oracle is.
    //
    // `refused.len() == 0` below is therefore not a lucky empirical fact about 256 bit edits: no
    // right-length ciphertext whatsoever can take that arm. P10 states that as the general property
    // and proves it over a hostile domain, and proves the converse — that the `None` arm IS the
    // length check — rather than leaving it as this comment's assertion.
    let mut refused: Vec<(usize, u8)> = Vec::new(); // ML-KEM decapsulation did not yield a session
    let mut diverged = 0usize; // derived something the responder does not hold
    let mut agreed: Vec<(usize, u8)> = Vec::new(); // THE FAILURE: silently agreed with a forged key
    for e in all_bit_edits() {
        // WAS a flip of the responder's X25519 key. `Response` carries only the ML-KEM ciphertext
        // now, so the same closed 256-case sweep is applied to the first 32 bytes of THAT.
        let mut ct = resp.mlkem_ct.clone();
        let mut head = [0u8; 32];
        head.copy_from_slice(&ct[..32]);
        ct[..32].copy_from_slice(&flip(&head, e));
        let tampered = Response { mlkem_ct: ct };
        match initiator_finish(&state, &tampered) {
            None => refused.push(e),
            Some(s) if s == sess_r => agreed.push(e),
            Some(_) => diverged += 1,
        }
    }
    assert!(
        agreed.is_empty(),
        // ⚠ MESSAGE CORRECTED 2026-08-22, lane EU. It read "a tampered X25519 key still produced the
        // responder's session secret" — naming a primitive removed on 2026-08-18, in a crate whose
        // manifest says "Zero classical primitives: no X25519". The sweep edits an ML-KEM ciphertext.
        // A failing assertion is read by whoever is debugging it, so this is the worst place in the
        // file for the wrong primitive to be named.
        "P9: a tampered ML-KEM ciphertext still produced the responder's session secret at bit \
         edit(s) {:?} ({} of 256) -- a man-in-the-middle can substitute a ciphertext and leave both \
         sides agreeing",
        &agreed[..agreed.len().min(16)],
        agreed.len()
    );
    assert_eq!(
        refused.len() + diverged + agreed.len(),
        256,
        "the partition must be exhaustive over all 256 single-bit edits"
    );
    assert_eq!(
        refused.len(),
        0,
        // ⚠ MESSAGE CORRECTED 2026-08-22, lane EU. It read, VERBATIM: "PUBLISHED DENOMINATOR: no
        // single-bit edit of a valid X25519 public key is expected to reach the low-order refusal,
        // so this sweep exercises only the 'derived something different' arm. {} edits took the
        // refusal arm; if that is now non-zero, `x25519::shared_secret`'s all-zero check has changed
        // and the two arms need re-reading, not re-baselining."
        //
        // This was the most damaging sentence in the file, and not because it named a dead
        // primitive: it INSTRUCTED its reader, at the moment the assertion fired, to go and read
        // `x25519::shared_secret`'s all-zero check — a function this crate has not reached since
        // 2026-08-18. Stale prose that merely misinforms is bad; stale prose that hands out a
        // remediation step is acted on.
        "PUBLISHED DENOMINATOR: no single-bit edit of a valid ML-KEM ciphertext is expected to make \
         `initiator_finish` return `None`, so this sweep exercises only the 'derived something \
         different' arm. {} edits took the refusal arm; if that is now non-zero, `initiator_finish`'s \
         handling of ML-KEM decapsulation has changed and the two arms need re-reading, not \
         re-baselining -- FIPS 203 §7.3 makes decapsulation total, so a `None` here is a question \
         about this seam and not a curve's low-order check.",
        refused.len()
    );
    assert_eq!(diverged, 256, "all 256 edits must derive a DIFFERENT session secret");

    // The same property through the proof engine, so the file still carries a `cases` count.
    let v = for_all(all_bit_edits(), |&e| {
        // Same retarget as the sweep above: the X25519 key this flipped is off the wire, so the 256
        // closed cases are applied to the first 32 bytes of the ML-KEM ciphertext instead. The count
        // is preserved deliberately — a proof file that quietly drops from 256 cases to none while
        // still printing a verdict is the shape this whole file exists to refuse.
        let mut ct = resp.mlkem_ct.clone();
        let mut head = [0u8; 32];
        head.copy_from_slice(&ct[..32]);
        ct[..32].copy_from_slice(&flip(&head, e));
        let tampered = Response { mlkem_ct: ct };
        match initiator_finish(&state, &tampered) {
            None => true,           // refused the point outright (counted above, currently 0/256)
            Some(s) => s != sess_r, // derived something the responder does not hold
        }
    });
    assert!(v.is_proven_nonvacuous(), "P9 failed -- a tampered key still agreed: {v:?}");
    assert_eq!(v.cases(), 256, "all 256 single-bit edits of the key, not one of them");
}

// ---------------------------------------------------------------------------------------------
// P10 — THE `None` ARM OF `initiator_finish` IS A LENGTH CHECK, NOT A DECRYPTION-FAILURE ORACLE.
//
// THE QUESTION, AND WHY IT WAS WORTH ASKING. P9's block comment used to argue that a `None` here
// was admissible *"unlike ML-KEM decapsulation — which FIPS 203 §7.3 makes total, so there a
// `None` is a decryption-failure oracle"*, on the ground that the arm being swept was
// `x25519::shared_secret` and a low-order refusal is correct behaviour. X25519 was removed on
// 2026-08-18 and the sweep now edits an ML-KEM ciphertext, so the exception that paragraph claimed
// became the exact case it had named as the dangerous one. Lane EU corrected the prose on
// 2026-08-22 and deliberately left the SECURITY question open, because answering it is a claim
// about the code. This is the answer.
//
// THE ANSWER: NOT AN ORACLE — AND NOT FOR THE REASON THE OLD COMMENT GAVE.
//
//   `initiator_finish(state, resp)` is `synthyrion_mlkem::decaps(&state.mlkem_dk, &resp.mlkem_ct)?`
//   followed by `combine(..)`, which is total. So every `None` this seam can produce is a `None`
//   from `decaps`, and `synthyrion_mlkem::decaps_internal` returns `None` on EXACTLY two conditions:
//
//     1. `dk.len() != DK_LEN || ct.len() != CT_LEN`   — a length test on public metadata;
//     2. `!ct_eq(h, &sha3_256(ek))`                    — the FIPS 203 §7.3 hash check on the
//                                                        RECEIVER'S OWN decapsulation key, which
//                                                        does not read `ct` at all.
//
//   Both are evaluated before any secret-dependent work. The implicit-rejection decision — the
//   re-encryption comparison `ct_eq(ct, &c_prime)` — does NOT return; it drives a mask that
//   constant-time-selects between the real key and `J(z ‖ c)`. `kpke_decrypt` and `kpke_encrypt`
//   contain no `if` and no `return` at all, so the work done on a hostile ciphertext is the same
//   work, in the same order, as on a good one.
//
//   So the information content of a `None` is: "that buffer was not CT_LEN bytes long" — which the
//   party that built it already knows — or "my own dk is corrupt", which is local state an attacker
//   does not select. Neither is a function of the plaintext or of the shared secret, and a
//   decryption-failure oracle is by definition a signal that IS.
//
// AND `synthyrion_kex` LAYERS NOTHING ON TOP. That was the hypothesis worth trying to refute rather than
// to confirm: the seam adds no validity check of its own, no early return, no distinct error path.
// It propagates the two total-function preconditions with `?` and does nothing else.
//
// WHAT THIS PROOF DOES NOT CLAIM. It does not claim a TIMING result. Nothing here times anything,
// because a wall-clock measurement does not establish a boundary — the argument above is
// STRUCTURAL (identical operations in the same order, `ct_eq` accumulating with `|=` over the full
// length, no data-dependent branch), and a structural argument is the kind a test can stand behind.
// The one source-level branch left on the rejection bit is `let mask = if ok { 0 } else { 0xFF }`
// in `synthyrion_mlkem::decaps_internal`; whether the compiler emits that as a `cmov` is not observable
// from Rust, and NOTHING IN THIS SUITE CHECKS IT. Named as a gap rather than waved through.
//
// TWO PARTS THAT CROSS-CHECK EACH OTHER — neither can pass under a degenerate implementation,
// because A forbids `None` and B requires it:
//   A. every RIGHT-LENGTH ciphertext, however hostile, yields `Some(_)` and never the real session;
//   B. every WRONG length yields `None` — and C, that no wrong length can be delivered at all.
// ---------------------------------------------------------------------------------------------

#[test]
fn proof_p10_the_none_arm_is_a_length_check_and_not_a_decryption_failure_oracle() {
    let (state, offer) = initiator_offer(&[2u8; 32], &[3u8; 32]);
    let (sess_r, resp) = responder_accept(&offer, &[5u8; 32]).unwrap();
    let n = resp.mlkem_ct.len();
    assert_eq!(n, RESPONSE_LEN, "the fixture must carry a full ML-KEM-1024 ciphertext");

    // THE ANCHOR, at this fixture rather than in a neighbouring test — for the reason P9 spells
    // out: run this one alone under an `--exact` filter and nothing else holds the floor.
    assert_eq!(
        initiator_finish(&state, &resp),
        Some(sess_r),
        "P10 is vacuous unless the UNtampered response still finishes -- it does not"
    );

    // -- PART A -------------------------------------------------------------------------------
    // IMPLICIT REJECTION SURVIVES THE SEAM. P9 sweeps 256 single-bit edits of the FIRST 32 BYTES.
    // That is a narrow domain to conclude "no decapsulation failure reaches the caller" from, and
    // its own message says as much by publishing the denominator. This domain is deliberately
    // wider AND more hostile: ciphertexts that share no structure with a real one at all.
    let mut hostile: Vec<Vec<u8>> = vec![filled(n, 0x00)]; // the degenerate value a fail-open path would mishandle
    hostile.push(filled(n, 0xFF));
    hostile.push(filled(n, 0x55));
    hostile.push((0..n).map(|i| (i % 251) as u8).collect());
    hostile.push((0..n).map(|i| ((i * 37 + 11) % 256) as u8).collect());
    // The real ciphertext with one byte destroyed, across the WHOLE length at a stride plus both
    // ends — so a check narrowed to any prefix, suffix or middle window is covered somewhere.
    for i in (0..n).step_by(53).chain([0, n / 3, n / 2, n - 2, n - 1]) {
        let mut c = resp.mlkem_ct.clone();
        c[i] ^= 0xFF;
        hostile.push(c);
    }
    // Whole prefixes of the real ciphertext zeroed, in eighths: a structural mangling rather than a
    // bit edit, which is the shape a `c_u` / `c_v` split would react to differently.
    for k in 1..=8usize {
        let mut c = resp.mlkem_ct.clone();
        for b in c[..(n * k) / 8].iter_mut() {
            *b = 0;
        }
        hostile.push(c);
    }
    let cases = hostile.len() as u64;
    assert!(
        cases >= 40,
        "the hostile domain must be substantial and it is {cases} -- a domain that silently \
         narrows is the defect this file exists to refuse"
    );

    // Named-case loop first, so a failure says WHICH ciphertext did it instead of folding it away.
    for (idx, c) in hostile.iter().enumerate() {
        let out = initiator_finish(&state, &Response { mlkem_ct: c.clone() });
        assert!(
            out.is_some(),
            "ORACLE: hostile ciphertext #{idx} (right length, {n} bytes) made `initiator_finish` \
             return `None`. FIPS 203 section 7.3 makes decapsulation TOTAL precisely so that a bad \
             ciphertext yields a pseudorandom key derived from `z` and NEVER a failure signal. A \
             `None` here is a decryption-failure oracle layered on top of a primitive designed not \
             to have one, and `synthyrion_mlkem::decaps_internal` must be re-read before this is \
             re-baselined"
        );
        assert_ne!(
            out,
            Some(sess_r),
            "hostile ciphertext #{idx} derived the RESPONDER'S OWN session secret -- a \
             machine-in-the-middle could substitute a ciphertext and leave both sides agreeing"
        );
    }

    // The same property through the engine, so this file keeps carrying a pinned `cases` count.
    let a = for_all(hostile, |c: &Vec<u8>| {
        match initiator_finish(&state, &Response { mlkem_ct: c.clone() }) {
            None => false,          // FORBIDDEN: a decapsulation failure reached the caller
            Some(s) => s != sess_r, // implicit rejection: a pseudorandom key, never the real one
        }
    });
    assert!(a.is_proven_nonvacuous(), "P10 part A failed: {a:?}");
    assert_eq!(a.cases(), cases, "every hostile ciphertext was tried, not a subset");

    // -- PART B -------------------------------------------------------------------------------
    // WHAT THE `None` ARM ACTUALLY IS. Part A says no right-length ciphertext produces it; this
    // says every WRONG length does. Together they identify the arm exactly: it is the length test
    // and nothing else. Without Part B, Part A is satisfied by an `initiator_finish` that never
    // returns `None` for ANY reason — including one whose length guard had been deleted.
    let lens: Vec<usize> = (0..=64usize).chain([n / 2, n - 1, n + 1, n + 64, 2 * n]).collect();
    for &k in &lens {
        assert_ne!(k, n, "the wrong-length domain must never contain the true length");
        let mut c = resp.mlkem_ct.clone();
        if k <= n {
            c.truncate(k);
        } else {
            c.resize(k, 0xEE);
        }
        assert!(
            initiator_finish(&state, &Response { mlkem_ct: c }).is_none(),
            "a {k}-byte ciphertext (true length {n}) must be refused by the length guard"
        );
    }
    assert_eq!(lens.len(), 70, "the closed length domain is 65 short lengths plus 5 others");

    // -- PART C -------------------------------------------------------------------------------
    // AND THE `None` ARM IS UNREACHABLE OVER THE WIRE. `Response::from_bytes` accepts exactly
    // `RESPONSE_LEN`, so a wrong-length ciphertext cannot be DELIVERED — the only way to reach the
    // arm is an in-process caller building a `Response` by hand. That is why the answer to "is it
    // an oracle" is not merely "the signal carries nothing": an attacker on the wire cannot even
    // produce it. P8 already closes the PREFIX lengths; this closes the OVER-length side, which P8
    // does not reach.
    let over = for_all(1..=64u64, |&extra| {
        let mut b = resp.to_bytes();
        b.extend(std::iter::repeat_n(0xEE, extra as usize));
        Response::from_bytes(&b).is_none()
    });
    assert!(over.is_proven_nonvacuous(), "P10 part C failed: {over:?}");
    assert_eq!(over.cases(), 64, "every over-length buffer from +1 to +64 was tried");
}

/// A `Vec<u8>` of `n` copies of `b`, built without a macro import — the domains above are all
/// constructed explicitly for the same reason.
fn filled(n: usize, b: u8) -> Vec<u8> {
    (0..n).map(|_| b).collect()
}
