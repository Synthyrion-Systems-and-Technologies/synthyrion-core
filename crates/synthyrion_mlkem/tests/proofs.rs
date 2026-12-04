// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_mlkem` (ML-KEM-1024 / FIPS 203) via the `synthyrion_verify` engine.
//!
//! WHAT CHANGED AND WHY (2026-08-05). The previous file carried the TIER-4 banner and proved three
//! ANECDOTES: ONE keypair, ONE message, ONE flipped byte (`bad[0] ^= 0xFF`). It never called the
//! engine, so the census counted this crate as proven on the strength of the banner sentence. This
//! crate is the project's post-quantum KEM and sits directly on the CRYPTO FLOOR (authenticity must
//! be post-quantum; this is the confidentiality half). "It worked once for seed 0x10" is not a
//! statement about a key-encapsulation mechanism.
//!
//! Every proof is engine-driven, pins `Verdict::Proven{cases}` so a vacuous proof (`cases: 0`)
//! cannot pass, and takes its oracle from FIPS 203 rather than from the implementation:
//!
//!   P1  CORRECTNESS OVER MANY INDEPENDENT KEYPAIRS — `decaps(dk, encaps(ek, m)) == ss` for a sweep
//!       of distinct (d, z, m) triples. Correctness is the whole contract; one keypair cannot
//!       distinguish a working KEM from one that happens to agree for a single seed.
//!   P2  IMPLICIT REJECTION AT EVERY CIPHERTEXT POSITION (FIPS 203 §7.3). The old test flipped byte
//!       0. This flips a byte at EVERY position across the 1,568-byte ciphertext, and at every bit
//!       of a chosen byte, and proves the recovered key is never the genuine shared secret. A
//!       corrupted ciphertext that still recovered the secret would break the KEM entirely.
//!   P3  DETERMINISM — the same (d, z) always yields the same keypair, and the same (ek, m) the same
//!       (ss, ct). A KEM with hidden state would silently break the protocol above it.
//!   P4  THE VALIDATORS ARE EXACT, NOT APPROXIMATE. `ek_valid`/`dk_valid` accept genuine keys and
//!       refuse malformed ones — proven by a CLOSED enumeration over every length in a window around
//!       the correct length (a length check that is `>=` rather than `==` lives exactly there), plus
//!       the FIPS 203 §7.3 hash-binding check under single-bit corruption at many positions.
//!   P5  MALFORMED INPUT IS REFUSED, NEVER GUESSED — `encaps` on a bad `ek` and `decaps` on a
//!       wrong-length `ct` both return `None` across a swept length window.
//!   P6  DISTINCT KEYPAIRS PRODUCE DISTINCT MATERIAL, and a ciphertext does not decapsulate under a
//!       FOREIGN key to the genuine secret — the cross-key negative half.
//!
//! REACHABILITY (`synthyrion_reach` discipline, audited BEFORE writing). Every function proven here is
//! public and reached directly. `decaps` NEVER returns an error for a well-formed but corrupt
//! ciphertext — by FIPS 203 design it returns a pseudorandom key (implicit rejection), so "a
//! tampered ciphertext is refused" is UNREACHABLE AS AN ERROR and is asserted here in the only form
//! the design admits: the recovered key DIFFERS from the genuine one. That is recorded as a design
//! fact, not smoothed into a pass. `keygen_internal`/`encaps_internal`/`decaps_internal` are the
//! same code paths as the public wrappers, so they are not separately swept.
//!
//! COST NOTE. ML-KEM-1024 keygen is expensive, so the sweeps are sized to stay inside a normal
//! `cargo test` while remaining genuine multi-case proofs: keypairs are generated ONCE and reused
//! across the per-position sweeps rather than regenerated per case.

use synthyrion_mlkem::{decaps, dk_valid, ek_valid, encaps, keygen, CT_LEN, DK_LEN, EK_LEN, SS_LEN};
use synthyrion_verify::{for_all, for_all_in, Verdict as V};

fn keypair(seed: u8) -> (Vec<u8>, Vec<u8>) {
    keygen(&[seed; 32], &[seed ^ 0xFF; 32])
}

// ------------------------------------------------------------------------------- P1 ----

/// P1 — KEM CORRECTNESS over many independent keypairs and messages.
///
/// The defining contract: both parties derive the SAME shared secret. Proven over a sweep of
/// distinct (d, z, m) triples rather than the single seed the old test used.
#[test]
fn proof_kem_correctness_over_many_independent_keypairs() {
    let seeds: Vec<u8> = (0..12u8).map(|i| i.wrapping_mul(21).wrapping_add(3)).collect();
    let n = seeds.len() as u64;

    let v = for_all(seeds.iter(), |&&seed| {
        let (ek, dk) = keypair(seed);
        if ek.len() != EK_LEN || dk.len() != DK_LEN {
            return false;
        }
        // A different message per seed, so correctness is not proven for one fixed plaintext.
        let m = [seed ^ 0x5A; 32];
        let Some((ss_enc, ct)) = encaps(&ek, &m) else { return false };
        if ct.len() != CT_LEN || ss_enc.len() != SS_LEN {
            return false;
        }
        match decaps(&dk, &ct) {
            Some(ss_dec) => ss_dec == ss_enc,
            None => false,
        }
    });
    assert_eq!(v, V::Proven { cases: n }, "every keypair must let both parties derive the identical secret");
    assert!(n >= 10, "the sweep must be non-trivial; used {n} keypairs");

    // Non-degeneracy: the shared secret must not be a constant. A KEM that always returned zeros
    // would satisfy "both parties agree" perfectly and be worthless.
    let (ek, _) = keypair(1);
    let (ss_a, _) = encaps(&ek, &[0x11; 32]).unwrap();
    let (ss_b, _) = encaps(&ek, &[0x22; 32]).unwrap();
    assert_ne!(ss_a, ss_b, "different messages must yield different shared secrets");
    assert_ne!(ss_a, [0u8; SS_LEN], "the shared secret must not be all zeros");
}

// ------------------------------------------------------------------------------- P2 ----

/// P2 — IMPLICIT REJECTION AT EVERY CIPHERTEXT POSITION.
///
/// FIPS 203 §7.3: a ciphertext that fails the re-encryption check yields a PSEUDORANDOM key derived
/// from the implicit-rejection secret `z`, never the genuine shared secret and never an error. The
/// old test flipped byte 0 only. Here a byte is corrupted at EVERY position of the 1,568-byte
/// ciphertext: if any single position could be mauled while still recovering the genuine secret,
/// an active attacker would have a working attack there and nowhere else — exactly the kind of
/// single-position defect a one-byte test cannot see.
///
/// **And "never an error" is now ASSERTED, not just written down.** The paragraph above has always
/// said implicit rejection yields a key "never an error"; the sweep below used to admit `None` with
/// the comment "a hard refusal is also acceptable". Those two sentences cannot both be right. The
/// FIPS text is right and the assertion was wrong, so the three outcomes are now partitioned and
/// counted, with the count published.
#[test]
fn proof_a_corrupted_ciphertext_never_recovers_the_genuine_secret() {
    let (ek, dk) = keypair(0x30);
    let (ss_genuine, ct) = encaps(&ek, &[0xA5; 32]).unwrap();
    assert_eq!(ct.len(), CT_LEN);

    // THE THREE OUTCOMES ARE PARTITIONED, NOT FOLDED. The arm this replaced was
    // `None => true` — "a hard refusal is also acceptable" — and that sentence contradicts the
    // paragraph above it. FIPS 203 §7.3 does not merely permit implicit rejection, it MANDATES it:
    // `ML-KEM.Decaps` is total on a well-formed `(dk, ct)` length pair and returns `K̄ = J(z‖c)`.
    // A `None` here is a DECRYPTION-FAILURE ORACLE — the attacker learns, from the shape of the
    // answer alone, that re-encryption failed — which is precisely the distinguisher the
    // Fujisaki–Okamoto transform exists to deny. Folding it into `true` made this sweep unable to
    // report the one thing it is named after.
    //
    // MEASURED, not argued: with `decaps_internal` made to `return None` when the re-encryption
    // check fails, all six tests in this file stayed GREEN, at every one of the 1,568 positions.
    // The only thing in the crate that noticed was the inline unit test
    // `tests::tampered_ciphertext_triggers_implicit_rejection`, which corrupts byte 100 and nothing
    // else. A tier-4 sweep over the whole ciphertext was being credited for a property one anecdote
    // in `src/lib.rs` was actually holding up.
    let mut implicit_rejection = 0usize; // Some(k), k != genuine — the ONLY correct outcome
    let mut hard_refusal: Vec<usize> = Vec::new(); // None          — a decryption-failure oracle
    let mut recovered: Vec<usize> = Vec::new(); // Some(genuine)    — a total break
    for pos in 0..CT_LEN {
        let mut bad = ct.clone();
        bad[pos] ^= 0xFF;
        match decaps(&dk, &bad) {
            Some(ss_bad) if ss_bad == ss_genuine => recovered.push(pos),
            Some(_) => implicit_rejection += 1,
            None => hard_refusal.push(pos),
        }
    }
    assert!(
        recovered.is_empty(),
        "TOTAL BREAK: corrupting byte(s) {:?} still recovered the genuine shared secret",
        &recovered[..recovered.len().min(16)]
    );
    assert!(
        hard_refusal.is_empty(),
        "DECRYPTION-FAILURE ORACLE: decaps returned None at byte position(s) {:?} ({} of {}). \
         FIPS 203 §7.3 requires implicit rejection — a pseudorandom key K̄ = J(z‖c) — for every \
         ciphertext of the correct length. Returning None tells an active attacker that \
         re-encryption failed, which is the distinguisher the FO transform exists to deny.",
        &hard_refusal[..hard_refusal.len().min(16)],
        hard_refusal.len(),
        CT_LEN
    );
    // The denominator, published: every position took the one correct arm, and none took the others.
    assert_eq!(
        implicit_rejection, CT_LEN,
        "the partition must be exhaustive: {implicit_rejection} implicitly rejected + \
         {} refused + {} recovered ≠ {CT_LEN}",
        hard_refusal.len(),
        recovered.len()
    );

    // The same property re-stated through the proof engine, so the file still carries a `cases`
    // count for `synthyrion_cover`. The predicate is the TIGHTENED one: `Some` AND different.
    let v = for_all_in(0, (CT_LEN - 1) as u64, |pos| {
        let mut bad = ct.clone();
        bad[pos as usize] ^= 0xFF;
        matches!(decaps(&dk, &bad), Some(ss_bad) if ss_bad != ss_genuine)
    });
    assert_eq!(v, V::Proven { cases: CT_LEN as u64 }, "no single-byte corruption may recover the genuine secret");

    // And every BIT of one byte, since a byte-wide XOR could mask a bit-level defect. Same
    // tightening: `unwrap_or(true)` admitted the oracle here too.
    let bit = for_all_in(0, 7, |b| {
        let mut bad = ct.clone();
        bad[7] ^= 1u8 << b;
        matches!(decaps(&dk, &bad), Some(s) if s != ss_genuine)
    });
    assert_eq!(bit, V::Proven { cases: 8 }, "no single-bit corruption may recover the genuine secret");

    // The clean ciphertext still works — otherwise P2 would pass vacuously on a decaps that always
    // returns garbage.
    assert_eq!(decaps(&dk, &ct), Some(ss_genuine), "the UNcorrupted ciphertext must still round-trip");
}

// ------------------------------------------------------------------------------- P3 ----

/// P3 — DETERMINISM. Same inputs, same outputs, every time.
///
/// A KEM carrying hidden state would produce keys that fail to agree intermittently — the hardest
/// class of protocol bug to diagnose in the field.
#[test]
fn proof_keygen_and_encaps_are_deterministic() {
    let seeds: Vec<u8> = (0..8u8).map(|i| i.wrapping_mul(31).wrapping_add(7)).collect();
    let n = seeds.len() as u64;

    let v = for_all(seeds.iter(), |&&seed| {
        let (ek1, dk1) = keypair(seed);
        let (ek2, dk2) = keypair(seed);
        if ek1 != ek2 || dk1 != dk2 {
            return false;
        }
        let m = [seed; 32];
        let a = encaps(&ek1, &m);
        let b = encaps(&ek1, &m);
        a == b
    });
    assert_eq!(v, V::Proven { cases: n }, "keygen and encaps must be deterministic functions of their inputs");

    // Decaps is deterministic on the rejection path too (the implicit-rejection key is derived from
    // z and the ciphertext, so it must be stable rather than random per call).
    let (ek, dk) = keypair(0x44);
    let (_, ct) = encaps(&ek, &[0x77; 32]).unwrap();
    let mut bad = ct.clone();
    bad[100] ^= 0x01;
    assert_eq!(decaps(&dk, &bad), decaps(&dk, &bad), "implicit rejection must be deterministic, not random per call");
}

// ------------------------------------------------------------------------------- P4 ----

/// P4 — THE VALIDATORS ARE EXACT.
///
/// CLOSED ENUMERATION over a window of lengths around the correct one. A length check written `>=`
/// instead of `==`, or a boundary off by one, lives precisely in this window and is invisible to a
/// test that only tries "correct length" and "10 bytes".
#[test]
fn proof_the_key_validators_accept_only_well_formed_keys() {
    let (ek, dk) = keypair(0x20);
    assert!(ek_valid(&ek), "a genuine encapsulation key is accepted");
    assert!(dk_valid(&dk), "a genuine decapsulation key is accepted");

    // Every truncation length in a window below EK_LEN must be refused — none may be accepted.
    let lo = EK_LEN - 40;
    let ek_len = for_all_in(lo as u64, (EK_LEN - 1) as u64, |len| !ek_valid(&ek[..len as usize]));
    assert_eq!(ek_len, V::Proven { cases: 40 }, "no truncated ek may validate");

    // Over-long keys are refused too (a `>=` length check would accept these).
    let over = for_all_in(1, 40, |extra| {
        let mut long = ek.clone();
        long.extend(std::iter::repeat_n(0u8, extra as usize));
        !ek_valid(&long)
    });
    assert_eq!(over, V::Proven { cases: 40 }, "no over-long ek may validate");

    let dk_len = for_all_in((DK_LEN - 40) as u64, (DK_LEN - 1) as u64, |len| !dk_valid(&dk[..len as usize]));
    assert_eq!(dk_len, V::Proven { cases: 40 }, "no truncated dk may validate");

    // FIPS 203 §7.3 HASH BINDING, half one — corrupt the EMBEDDED ek and the cached H(ek) no longer
    // describes it, so the check must refuse. Swept across positions of the ek region.
    // dk = dk_PKE(1536) ‖ ek(1568) ‖ H(ek)(32) ‖ z(32); the embedded ek starts at DK_LEN-EK_LEN-64.
    const EK_AT: usize = DK_LEN - EK_LEN - 64; // 1536
    let bind = for_all_in(0, 63, |i| {
        let mut bad = dk.clone();
        bad[EK_AT + i as usize] ^= 0xFF;
        !dk_valid(&bad)
    });
    assert_eq!(bind, V::Proven { cases: 64 }, "the dk hash-binding check must refuse every corrupted ek position");

    // HASH BINDING, half two — THE FULL WIDTH OF THE DIGEST IS COMPARED.
    //
    // FINDING THAT PRODUCED THIS SWEEP (2026-08-05). The half above was planted against by
    // truncating the comparison to `ct_eq(&h[..4], &sha3_256(ek)[..4])` — a 4-byte hash check, far
    // below the SHA-512-class crypto floor — and it STAYED GREEN. Cause: corrupting the ek changes
    // the WHOLE digest, so even a 1-byte comparison still differs. That sweep proves the check is
    // not ABSENT; it cannot prove the check is not NARROWED. The only way to see a truncation is to
    // corrupt the CACHED DIGEST ITSELF beyond the truncation point, which is what this does: every
    // byte of H(ek) at offset 4..32 must independently cause a refusal.
    const H_AT: usize = DK_LEN - 64; // 3104: the cached H(ek)
    let width = for_all_in(0, 31, |i| {
        let mut bad = dk.clone();
        bad[H_AT + i as usize] ^= 0xFF;
        !dk_valid(&bad)
    });
    assert_eq!(width, V::Proven { cases: 32 }, "every byte of the cached digest must be compared — a narrowed hash check is a broken one");

    // The empty key, refused — the degenerate input a length check can forget.
    assert!(!ek_valid(&[]), "an empty ek is refused");
    assert!(!dk_valid(&[]), "an empty dk is refused");
}

// ------------------------------------------------------------------------------- P5 ----

/// P5 — MALFORMED INPUT IS REFUSED, NEVER GUESSED (the negative half).
///
/// `encaps` must not attempt to use a malformed key, and `decaps` must not attempt to interpret a
/// wrong-length ciphertext. Both swept over a length window rather than at one hand-picked size.
#[test]
fn proof_malformed_inputs_are_refused_rather_than_guessed() {
    let (ek, dk) = keypair(0x50);
    let (_, ct) = encaps(&ek, &[0x01; 32]).unwrap();

    // Every wrong ek length in a window: encaps must refuse.
    let e = for_all_in((EK_LEN - 30) as u64, (EK_LEN - 1) as u64, |len| {
        encaps(&ek[..len as usize], &[0u8; 32]).is_none()
    });
    assert_eq!(e, V::Proven { cases: 30 }, "encaps must refuse every malformed ek length");

    // Every wrong ct length in a window: decaps must refuse.
    let d = for_all_in((CT_LEN - 30) as u64, (CT_LEN - 1) as u64, |len| {
        decaps(&dk, &ct[..len as usize]).is_none()
    });
    assert_eq!(d, V::Proven { cases: 30 }, "decaps must refuse every malformed ciphertext length");

    // Empty inputs refused.
    assert!(encaps(&[], &[0u8; 32]).is_none(), "encaps refuses an empty ek");
    assert!(decaps(&dk, &[]).is_none(), "decaps refuses an empty ciphertext");
    assert!(decaps(&[], &ct).is_none(), "decaps refuses an empty dk");

    // And the well-formed call still succeeds — so the refusals above are discrimination, not a
    // function that refuses everything.
    assert!(encaps(&ek, &[0u8; 32]).is_some(), "a well-formed ek must still encapsulate");
    assert!(decaps(&dk, &ct).is_some(), "a well-formed ciphertext must still decapsulate");
}

// ------------------------------------------------------------------------------- P6 ----

/// P6 — CROSS-KEY SEPARATION (the negative half that matters for a KEM).
///
/// Distinct seeds must give distinct keys, and a ciphertext produced for one party must not yield
/// that party's secret under a DIFFERENT party's decapsulation key. If it did, any holder of any
/// key could read traffic addressed to another.
#[test]
fn proof_a_foreign_key_never_recovers_another_partys_secret() {
    let pairs: Vec<(u8, u8)> = vec![(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12)];
    let n = pairs.len() as u64;

    // Same tightening as P2, and for the same reason. `dk_b` is a WELL-FORMED decapsulation key and
    // `ct_a` is a well-formed ciphertext, so FIPS 203 §7.3 makes `decaps` total here: the correct
    // answer is a pseudorandom key that differs from `ss_a`, never a refusal. The old `None => true`
    // arm would have accepted a foreign-key decapsulation that ANNOUNCES the mismatch — the same
    // decryption-failure oracle, on the path where an attacker chooses the key rather than the
    // ciphertext.
    let mut oracles: Vec<(u8, u8)> = Vec::new();
    for &(a, b) in &pairs {
        let (_, dk_b) = keypair(b);
        let (ek_a, _) = keypair(a);
        let (_, ct_a) = encaps(&ek_a, &[0x33; 32]).unwrap();
        if decaps(&dk_b, &ct_a).is_none() {
            oracles.push((a, b));
        }
    }
    assert!(
        oracles.is_empty(),
        "DECRYPTION-FAILURE ORACLE: decaps refused outright for seed pair(s) {oracles:?} \
         ({} of {n}). A foreign key must implicitly reject, not announce the mismatch.",
        oracles.len()
    );

    let v = for_all(pairs.iter(), |&&(a, b)| {
        let (ek_a, dk_a) = keypair(a);
        let (ek_b, dk_b) = keypair(b);
        // Distinct seeds give distinct key material.
        if ek_a == ek_b || dk_a == dk_b {
            return false;
        }
        let (ss_a, ct_a) = encaps(&ek_a, &[0x33; 32]).unwrap();
        // The rightful owner recovers it...
        if decaps(&dk_a, &ct_a) != Some(ss_a) {
            return false;
        }
        // ...and the foreign key does NOT (implicit rejection gives a different pseudorandom key).
        matches!(decaps(&dk_b, &ct_a), Some(ss_wrong) if ss_wrong != ss_a)
    });
    assert_eq!(v, V::Proven { cases: n }, "a foreign decapsulation key must never recover another party's secret");
}
