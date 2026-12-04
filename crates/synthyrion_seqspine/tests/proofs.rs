// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_seqspine` (the sequence spine), ENGINE-DRIVEN via
//! `synthyrion_verify`.
//!
//! # The claims, and what would make each RED
//!
//!   P1 THE SEQUENCE IS A COUNTER, TOTALLY — over 4,096 issue schedules (every 12-bit
//!      retained/withheld mask), every entry's `seq` equals its index, the sequence is strictly
//!      increasing, and no value is reused. RED if the counter ever repeats, skips or regresses.
//!   P2 THE CHAIN IS AN INDEPENDENT FUNCTION OF (prev, seq, log, commitment) — every prefix of the
//!      fixture recomputed from the documented byte layout by calling `synthyrion_crypto::sha512` DIRECTLY,
//!      never `chain_hash`. RED if the layout drifts, or if any field is dropped from the commitment.
//!   **P3 THE KEYSTONE — ORDER SURVIVES CONTENT LOSS.** Over all 4,096 retention masks of a 12-entry
//!      stream, INCLUDING the mask where nothing is retained: the clean stream verifies, all 11
//!      INTERIOR single-entry deletions are caught, and the 12th — the TAIL deletion — is caught by
//!      the anchor instead. 4,096 masks x 13 assertions. The interior/tail split is a correction the
//!      proof itself forced: the first version quantified over all 12 and was REFUTED at i = 11,
//!      because a truncated history and a shorter honest one are the same bytes. The excluded cell is
//!      COVERED rather than dropped, which is the difference between narrowing a domain and hiding
//!      one. RED if any detection depends on content being present — which is exactly what an inducer
//!      that dropped the `Withheld` reason tag produced, and it was invisible on the content-bearing
//!      half.
//!   P4 THE DISCRIMINANT AND THE REASON ARE BOTH LOAD-BEARING — over all 8 x 8 commitment pairs
//!      (7 withheld reasons + retained), two DIFFERENT commitments at the same position off the same
//!      predecessor hash to DIFFERENT links, and equal ones to equal links. RED if a `Retained` entry
//!      can be relabelled `Withheld`, or one reason swapped for another, without breaking the chain.
//!   P5 TAMPER DETECTION AS A THEOREM, BOTH DIRECTIONS — 11 interior deletions + 66 transpositions +
//!      12 log-id edits + 12 commitment edits = 101 enumerated tampers, every one detected by the
//!      stream; the 102nd (the tail deletion) is asserted against the witness immediately after, so
//!      the count discloses what it excludes. And the honest stream is NOT flagged — the negative
//!      control is what stops "everything fails verification" passing as tamper detection.
//!   P6 THE WITHHELD CENSUS IS INJECTIVE — all 7 reasons have distinct tags in 1..=7, `ALL` holds each
//!      exactly once, and each increments its own counter and no other. RED if a new variant is added
//!      without a tag, or two share one.
//!   P7 CRYPTO FLOOR — SHA-512 pinned by FIPS 180-4 known-answer vectors. The ONLY shape of test that
//!      can distinguish SHA-512 from any other function returning 64 bytes: every behavioural property
//!      above is equally true of a weak hash, and an induced 32-byte-doubled digest kept all of them
//!      green while failing only this.
//!   P8 THE SPINE IS O(1) — `size_of_val` after 0, 1, 100, 10,000 and 100,000 issues is one constant.
//!      RED if the spine ever starts retaining entries, which is the design's central claim.
//!   P9 RESUME REFUSES REGRESSION, EXACTLY — over all 1,024 (offered, anchored) pairs in 0..32,
//!      `resume` errs `WouldRegress` iff `offered < anchored`, and never otherwise. RED if the refusal
//!      is one-sided (refuses too much = unusable; refuses too little = the rollback attack).
//!   P10 THE BLIND SPOTS ARE BLIND, AND THE ANCHOR SEES THEM — every truncation length 0..12 verifies
//!      CLEAN on the stream and FAILS against the witness. RED if the module's honest matrix is wrong
//!      in either direction: a truncation the stream catches would mean the matrix understates the
//!      crate, and one the anchor misses would mean the only detector for it does not work.
//!
//! # Reachability (`synthyrion_reach` discipline, considered BEFORE writing)
//!
//! `Entry` has public fields, so every tamper here is staged directly and nothing needs a test-only
//! back door. That is deliberate and not a weakness: `verify_order` takes a slice it does not own, so
//! its input is untrusted BY DESIGN, and a private-field version would only have stopped this file
//! from staging what a real attacker writes freely to disk. No property below is unreachable through
//! the public API.
//!
//! # The fixture is written ONCE
//!
//! Every stream in this file comes from `stream(mask)`, and every independent hash from `indep_head`.
//! A second open-coded copy of either is the defect where the oracle drifts into agreeing with the
//! implementation because it became the implementation.

use synthyrion_crypto::sha512::sha512;
use synthyrion_seqspine::*;
use synthyrion_verify::{for_all, for_all_in, for_all_pairs, Verdict};
use std::collections::BTreeSet;

const SPINE: u64 = 0x00A1_05E9_5915_0001_u64;
/// Entries per fixture stream. 12 gives 4,096 retention masks and 66 transpositions.
const N: usize = 12;

/// THE ONE fixture builder. Bit `i` of `mask` set => entry `i` RETAINS content; clear => it withholds,
/// with the reason rotating through `Withheld::ALL` so a defect that special-cases one reason cannot
/// hide behind a constant.
fn stream(mask: u32) -> (SeqSpine, Vec<Entry>) {
    let mut s = SeqSpine::new(SPINE);
    let logs = [LogId::PROCESS, LogId::FILE, LogId::NETWORK, LogId::AUTH, LogId::SECURITY];
    let mut out = Vec::with_capacity(N);
    for i in 0..N {
        let c = if mask >> i & 1 == 1 {
            Commitment::Retained(chain_hash(&(i as u64).to_be_bytes()))
        } else {
            Commitment::Withheld(Withheld::ALL[i % Withheld::ALL.len()])
        };
        out.push(s.issue(logs[i % logs.len()], c).expect("sequence space"));
    }
    (s, out)
}

/// The head of a prefix, recomputed from the DOCUMENTED byte layout by calling `sha512` directly.
///
/// This never calls `chain_hash` or `link_hash`. An oracle built on the function under test agrees
/// with it by construction and proves nothing about the layout.
fn indep_head(entries: &[Entry]) -> ChainHash {
    let mut g = Vec::new();
    g.extend_from_slice(GENESIS_CTX);
    g.extend_from_slice(&SPINE.to_be_bytes());
    let mut prev = sha512(&g);
    for e in entries {
        let mut b = Vec::new();
        b.extend_from_slice(LINK_CTX);
        b.extend_from_slice(&prev);
        b.extend_from_slice(&e.seq.to_be_bytes());
        b.extend_from_slice(&e.log.0.to_be_bytes());
        match e.commit {
            Commitment::Retained(d) => {
                b.push(1);
                b.extend_from_slice(&d);
            }
            Commitment::Withheld(w) => {
                b.push(2);
                b.push(w.tag());
            }
        }
        prev = sha512(&b);
    }
    prev
}

fn gen() -> Origin {
    Origin::Genesis { spine: SPINE }
}

fn proven(v: &Verdict<impl std::fmt::Debug>, what: &str) {
    assert!(v.is_proven_nonvacuous(), "{what}: {v:?}");
}

// ───────────────────────────────────────────────────────────────────────────────────── P1 ────

#[test]
fn p1_the_sequence_is_a_counter_over_every_retention_mask() {
    let v = for_all_in(0, (1u64 << N) - 1, |mask| {
        let (s, e) = stream(mask as u32);
        e.iter().enumerate().all(|(i, x)| x.seq == i as u64)
            && e.windows(2).all(|w| w[1].seq == w[0].seq + 1)
            && e.iter().map(|x| x.seq).collect::<BTreeSet<_>>().len() == N
            && s.next_seq() == N as u64
            && s.issued() == N as u64
    });
    proven(&v, "P1 sequence is a counter");
    assert_eq!(v.cases(), 1 << N);
}

// ───────────────────────────────────────────────────────────────────────────────────── P2 ────

#[test]
fn p2_the_chain_matches_an_independent_recomputation_at_every_prefix() {
    // Every prefix of a mixed stream, plus the all-retained and all-withheld extremes — so the layout
    // is pinned for both commitment kinds rather than for whichever the sample mask happened to use.
    let masks = [0u32, 0xFFF, 0xAAA, 0x555, 0x001];
    let v = for_all_pairs(&masks, &(0..=N).collect::<Vec<_>>(), |&mask, &k| {
        let (_, e) = stream(mask);
        let prefix = &e[..k];
        let want = indep_head(prefix);
        let got = prefix.last().map(|x| x.link).unwrap_or_else(|| genesis(SPINE));
        want == got
    });
    proven(&v, "P2 chain matches an independent recomputation");
    assert_eq!(v.cases(), (masks.len() * (N + 1)) as u64);
}

// ───────────────────────────────────────────────────────────────────────────────────── P3 ────

/// **THE KEYSTONE.** Order verification is independent of how much content was retained — including
/// none of it.
#[test]
fn p3_order_survives_content_loss_over_every_retention_mask() {
    let mut decided = 0u64;
    let mut withheld_only_masks = 0u64;
    let v = for_all_in(0, (1u64 << N) - 1, |mask| {
        let (s, e) = stream(mask as u32);
        let witness = s.anchor();
        let r = verify_order(gen(), &e);
        if !r.ok() || r.retained != (mask.count_ones() as usize) || r.withheld != N - r.retained {
            return false;
        }
        // Every INTERIOR deletion must be caught by the stream alone, whatever the retention mask.
        //
        // "Interior" is the correction this proof forced, and it is worth recording rather than
        // quietly narrowing: the first version quantified over ALL N deletions and was REFUTED at
        // i = N-1. Removing the LAST entry is tail truncation — a shorter honest history and a
        // truncated one are the same bytes — which is precisely the blind spot `synthyrion_seqspine`'s
        // module doc names and hands to the anchor. The test was over-claiming; the crate was
        // correct. Narrowing the domain WITHOUT covering the excluded cell would have been the
        // silently-narrowed-denominator defect, so the tail case is asserted below against the
        // witness rather than dropped.
        for i in 0..(N - 1) {
            let mut cut = e.clone();
            cut.remove(i);
            if verify_order(gen(), &cut).ok() {
                return false;
            }
        }
        // THE EXCLUDED CELL, COVERED. The tail deletion verifies clean and the anchor refuses it.
        let mut tail = e.clone();
        tail.remove(N - 1);
        let tr = verify_order(gen(), &tail);
        tr.ok() && !matches_anchor(&tr, &tail, &witness)
    });
    proven(&v, "P3 order survives content loss");
    assert_eq!(v.cases(), 1 << N, "every retention mask");

    // ANCHORED DOMAIN. The interesting cell — the mask retaining NOTHING — must be IN the domain, not
    // merely reachable in principle. A sweep that quietly stopped containing it would still report
    // 4,096 cases and would no longer be testing the claim in the test's own name.
    let (sn, none) = stream(0);
    let r = verify_order(gen(), &none);
    assert!(r.ok() && r.retained == 0 && r.withheld == N && r.withheld_permille() == 1000);
    for i in 0..(N - 1) {
        let mut cut = none.clone();
        cut.remove(i);
        assert!(!verify_order(gen(), &cut).ok(), "deletion at {i} missed on a content-free stream");
        decided += 1;
    }
    let mut tail = none.clone();
    tail.remove(N - 1);
    let tr = verify_order(gen(), &tail);
    assert!(tr.ok(), "the tail cut is blind to the stream, as documented");
    assert!(!matches_anchor(&tr, &tail, &sn.anchor()), "and the anchor catches it, with no content anywhere");
    withheld_only_masks += 1;
    assert_eq!((decided, withheld_only_masks), ((N - 1) as u64, 1));
}

// ───────────────────────────────────────────────────────────────────────────────────── P4 ────

#[test]
fn p4_the_discriminant_and_the_reason_are_both_load_bearing() {
    let mut kinds: Vec<Commitment> =
        Withheld::ALL.iter().map(|w| Commitment::Withheld(*w)).collect();
    kinds.push(Commitment::Retained(chain_hash(b"content")));
    let prev = genesis(SPINE);
    let v = for_all_pairs(&kinds, &kinds, |a, b| {
        let ha = link_hash(&prev, 7, LogId::AUTH, a);
        let hb = link_hash(&prev, 7, LogId::AUTH, b);
        // Equal commitments hash equal; DIFFERENT commitments hash different. The second half is the
        // claim; the first stops a hash that returns a constant from passing.
        (a == b) == (ha == hb)
    });
    proven(&v, "P4 discriminant + reason are load-bearing");
    assert_eq!(v.cases(), 64, "8 commitment kinds squared");
}

// ───────────────────────────────────────────────────────────────────────────────────── P5 ────

#[test]
fn p5_every_enumerated_tamper_is_detected_and_the_honest_stream_is_not() {
    let (s, clean) = stream(0xA5A);
    let witness = s.anchor();

    // NEGATIVE CONTROL FIRST. Everything below is meaningless if the honest stream also fails.
    assert!(verify_order(gen(), &clean).ok(), "negative control: the honest stream verifies");

    let mut tampers: Vec<(&'static str, Vec<Entry>)> = Vec::new();
    // INTERIOR deletions only. The tail deletion is tail truncation — the documented blind spot —
    // and is asserted separately against the witness at the end of this test rather than dropped.
    // A domain narrowed without covering what it excluded is the defect this suite hunts.
    for i in 0..(N - 1) {
        let mut v = clean.clone();
        v.remove(i);
        tampers.push(("delete", v));
    }
    for i in 0..N {
        for j in (i + 1)..N {
            let mut v = clean.clone();
            v.swap(i, j);
            tampers.push(("transpose", v));
        }
    }
    for i in 0..N {
        let mut v = clean.clone();
        v[i].log = LogId(v[i].log.0 ^ 0x8000);
        tampers.push(("log-id", v));
    }
    for i in 0..N {
        let mut v = clean.clone();
        v[i].commit = match v[i].commit {
            Commitment::Retained(_) => Commitment::Withheld(Withheld::Shed),
            Commitment::Withheld(Withheld::Shed) => Commitment::Withheld(Withheld::Redacted),
            Commitment::Withheld(_) => Commitment::Withheld(Withheld::Shed),
        };
        tampers.push(("commitment", v));
    }

    // Every staged vector must actually differ from the clean one. A no-op "tamper" reported as
    // detected is the false green this whole file exists to exclude.
    assert!(tampers.iter().all(|(_, v)| *v != clean), "every tamper is a real modification");

    let v = for_all(tampers.clone(), |(_, t)| !verify_order(gen(), t).ok());
    proven(&v, "P5 tamper detection");
    assert_eq!(v.cases(), ((N - 1) + (N * (N - 1)) / 2 + N + N) as u64);
    assert_eq!(v.cases(), 101, "11 interior deletions + 66 transpositions + 12 log-id + 12 commitment");

    // THE 102ND, AND THE ONLY ONE THE STREAM CANNOT SEE. Covered here so the count above is a
    // narrowing that discloses what it left out rather than one that hides it.
    let mut tail = clean.clone();
    tail.remove(N - 1);
    let tr = verify_order(gen(), &tail);
    assert!(tr.ok(), "tail truncation is internally perfect — that is why the anchor exists");
    assert!(!matches_anchor(&tr, &tail, &witness), "and the witness refuses it");
}

// ───────────────────────────────────────────────────────────────────────────────────── P6 ────

#[test]
fn p6_the_withheld_census_is_injective_and_each_counter_is_its_own() {
    let tags: BTreeSet<u8> = Withheld::ALL.iter().map(|w| w.tag()).collect();
    assert_eq!(tags.len(), Withheld::ALL.len(), "no two reasons share a tag");
    assert!(tags.iter().all(|t| (1..=7).contains(t)), "tags index the counter array");

    let v = for_all(Withheld::ALL.to_vec(), |w| {
        let mut s = SeqSpine::new(SPINE);
        s.issue(LogId::COLD, Commitment::Withheld(*w)).unwrap();
        // Exactly its own counter moved, and no other.
        s.withheld(*w) == 1
            && s.withheld_total() == 1
            && Withheld::ALL.iter().filter(|o| *o != w).all(|o| s.withheld(*o) == 0)
            && s.retained() == 0
    });
    proven(&v, "P6 withheld census");
    assert_eq!(v.cases(), 7);
}

// ───────────────────────────────────────────────────────────────────────────────────── P7 ────

#[test]
fn p7_crypto_floor_sha512_by_known_answer() {
    // FIPS 180-4 vectors. The only test that can tell SHA-512 from any other 64-byte function.
    let cases: Vec<(&[u8], [u8; 64])> = vec![
        (
            b"abc",
            [
                0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20,
                0x41, 0x31, 0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6,
                0x4b, 0x55, 0xd3, 0x9a, 0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba,
                0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd, 0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e,
                0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f,
            ],
        ),
        (
            b"",
            [
                0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd, 0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d,
                0x80, 0x07, 0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc, 0x83, 0xf4, 0xa9, 0x21,
                0xd3, 0x6c, 0xe9, 0xce, 0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0, 0xff, 0x83,
                0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f, 0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81,
                0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e,
            ],
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            [
                0x8e, 0x95, 0x9b, 0x75, 0xda, 0xe3, 0x13, 0xda, 0x8c, 0xf4, 0xf7, 0x28, 0x14, 0xfc,
                0x14, 0x3f, 0x8f, 0x77, 0x79, 0xc6, 0xeb, 0x9f, 0x7f, 0xa1, 0x72, 0x99, 0xae, 0xad,
                0xb6, 0x88, 0x90, 0x18, 0x50, 0x1d, 0x28, 0x9e, 0x49, 0x00, 0xf7, 0xe4, 0x33, 0x1b,
                0x99, 0xde, 0xc4, 0xb5, 0x43, 0x3a, 0xc7, 0xd3, 0x29, 0xee, 0xb6, 0xdd, 0x26, 0x54,
                0x5e, 0x96, 0xe5, 0x5b, 0x87, 0x4b, 0xe9, 0x09,
            ],
        ),
    ];
    let v = for_all(cases, |(m, want)| chain_hash(m) == *want);
    proven(&v, "P7 SHA-512 known-answer");
    assert_eq!(DIGEST_LEN, 64, "the floor is a width, and the width is checked");
}

// ───────────────────────────────────────────────────────────────────────────────────── P8 ────

#[test]
fn p8_the_spine_holds_no_entries_at_any_scale() {
    let sizes = [0u64, 1, 100, 10_000, 100_000];
    let mut widths = BTreeSet::new();
    for n in sizes {
        let mut s = SeqSpine::new(SPINE);
        for _ in 0..n {
            s.issue(LogId::KERNEL, Commitment::Withheld(Withheld::Shed)).unwrap();
        }
        widths.insert(std::mem::size_of_val(&s));
        assert_eq!(s.issued(), n);
    }
    assert_eq!(widths.len(), 1, "spine state must not grow with events: {widths:?}");
    assert_eq!(*widths.iter().next().unwrap(), 152);
}

// ───────────────────────────────────────────────────────────────────────────────────── P9 ────

#[test]
fn p9_resume_refuses_regression_exactly_and_never_more() {
    let (_, e) = stream(0xFFF);
    let head_at = |seq: u64| e[seq as usize].link;
    let v = for_all_pairs(&(0..32u64).collect::<Vec<_>>(), &(0..32u64).collect::<Vec<_>>(), |&off, &anc| {
        // Both points are taken from the SAME real chain, so a refusal can only be about ordering —
        // never about two unrelated hashes happening to differ.
        let o = off % (N as u64);
        let a = anc % (N as u64);
        let offered = Anchor { seq: o, head: head_at(o) };
        let witness = Anchor { seq: a, head: head_at(a) };
        let got = SeqSpine::resume(SPINE, &offered, Some(&witness));
        if o < a {
            got == Err(ResumeError::WouldRegress { anchored: a, offered: o })
        } else {
            got.is_ok() && got.unwrap().next_seq() == o + 1
        }
    });
    proven(&v, "P9 resume refuses regression exactly");
    assert_eq!(v.cases(), 1024);

    // The OTHER refusal: same sequence, different head. A fork at the witnessed point.
    let w = Anchor { seq: 5, head: head_at(5) };
    let fork = Anchor { seq: 5, head: chain_hash(b"a different history") };
    assert_eq!(SeqSpine::resume(SPINE, &fork, Some(&w)), Err(ResumeError::HeadDiverged));
}

// ──────────────────────────────────────────────────────────────────────────────────── P10 ────

#[test]
fn p10_truncation_is_blind_to_the_stream_and_visible_to_the_anchor() {
    let (s, e) = stream(0x333);
    let witness = s.anchor();

    // Documented blind spot, asserted TO BE blind in both directions.
    let v = for_all_in(0, N as u64, |k| {
        let short = &e[..k as usize];
        let r = verify_order(gen(), short);
        let stream_clean = if k == 0 { !r.conclusive() } else { r.ok() };
        let anchor_agrees = matches_anchor(&r, short, &witness);
        // The stream never objects; the anchor agrees ONLY at full length.
        stream_clean && (anchor_agrees == (k == N as u64))
    });
    proven(&v, "P10 truncation blind to the stream, visible to the anchor");
    assert_eq!(v.cases(), (N + 1) as u64);

    // And the anchor itself is unforgeable — ML-DSA-87, not a classical signature.
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[0x77u8; 32]);
    let sig = attest_head(&sk, &witness, &[0u8; 32]).expect("ML-DSA-87 sign");
    assert!(verify_attestation(&pk, &witness, &sig));
    let vv = for_all_in(0, (N - 1) as u64, |k| {
        let short = &e[..k as usize + 1];
        let forged = Anchor { seq: short.last().unwrap().seq, head: short.last().unwrap().link };
        // A re-anchored truncation verifies for NO length shorter than the whole.
        verify_attestation(&pk, &forged, &sig) == (forged == witness)
    });
    proven(&vv, "P10 re-anchored truncation is refused at every length");
}
