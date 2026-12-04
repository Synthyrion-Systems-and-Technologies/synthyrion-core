// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! TIER 4 — proofs of the LEDGER RECORD FORMAT (`synthyrion_verify::ledger::Ledger::record`).
//!
//! # The gap this file closes
//!
//! `Ledger::record` is a **writer of a wire format**. Its doc comment states the contract in one
//! line — *"Record a proof result: a label and whether it was proven"* — and it encodes that pair
//! into an opaque `Vec<u8>` payload as `label ‖ 0x00 ‖ (proven as 0 or 1)`.
//!
//! Nothing in this crate ever read that payload back.
//!
//! What existed was one clause inside `crypto_edge_proofs.rs` C4, and it is worth stating exactly
//! what it checks, because at a glance it looks like coverage:
//!
//! ```text
//! ha != hb && ha != hc   // record(l,true) hashes differently from record(l,false) and from record(l')
//! ```
//!
//! That is **injectivity of the hash**, not recoverability of the pair. It asks whether two records
//! are distinguishable, never whether either one is *readable*. Two payloads can hash differently
//! while both decode to the same wrong answer — and that is precisely what happens here. Every byte
//! `record` emits below the hash was unchecked, in the same shape as the `harvest::record` finding
//! one pass earlier: **a writer and a reader joined by nothing but prose.** There the reader lived in
//! another crate; here the reader does not exist yet, which is worse, because the format was never
//! forced to be readable at all and a future reader inherits it as a fait accompli.
//!
//! # Why this is not a formatting concern
//!
//! `0x00` is used as the terminator between the label and the flag, and **`label` is an arbitrary
//! `&str`**, which in Rust may contain U+0000. Any reader that recovers the pair must find the
//! terminator; the only terminator it can find is the *first* `0x00`. So for a label containing an
//! embedded NUL, the byte the reader takes as the flag is a byte from the middle of the label:
//!
//! ```text
//!   record("synthyrion_storage::nothing_spins\0\x01", proven = FALSE)
//!     emits  "synthyrion_storage::nothing_spins" 00 01 00 00
//!     reads  label = "synthyrion_storage::nothing_spins",  proven = TRUE
//! ```
//!
//! **A refutation reads back as a proof.** The reverse also holds — `record("x\0\0", true)` reads as
//! refuted — so the corruption runs in both directions and the safe one is not the default.
//!
//! And the hash chain does not help. `verify()` confirms the stored bytes are the bytes that were
//! written, and they are: nothing was tampered with. The chain protects the *transport* of a record
//! whose *meaning* was already lost at the moment of writing. A tamper-evident log of unreadable
//! records is a log that proves an unreadable thing was faithfully preserved.
//!
//! This is the crate that exists so proof results cannot be quietly forged, and `synthyrion_secscan` is a
//! live caller — `ledger.record(&format!("SCAN {rel} score={score}"), score < threshold)` — writing
//! the pass/fail verdict of a security scan into this encoding.
//!
//! # The oracle is a reader, not the writer
//!
//! [`read_record`] below is written from the **doc comment's contract** — recover the label and the
//! flag from the payload — using the only decoding a NUL-terminated record admits. It deliberately
//! does not call back into `ledger`: an oracle built from the writer would prove only that the writer
//! is self-consistent, which is the round-trip blindness this workspace has recorded before (one bit
//! flipped in a SHA-512 round constant failed only the FIPS vector; every round trip stayed green).
//!
//! L1 THE PAIR IS RECOVERABLE — over labels including the empty string, embedded NULs and non-ASCII,
//!    crossed with both flags: what was written is what reads back. **This is the property that was
//!    false**, and the domain deliberately contains the labels that make it false, because a domain
//!    with no embedded NUL is the vacuity-by-domain trap S1 already fell into.
//! L2 THE FLAG SURVIVES INDEPENDENTLY OF THE LABEL — for every label shape, `true` and `false` must
//!    read back distinctly. The quiet half is asserted too: the count of label shapes that carry a
//!    NUL is pinned, so a future edit that drops them from the sample fails rather than passing
//!    vacuously.
//! L3 THE ENCODING IS INJECTIVE ON THE PAIR — distinct `(label, proven)` pairs give distinct
//!    payloads. Stronger than C4's hash-injectivity clause and independent of SHA-512: a collision
//!    here is a collision in the *record*, which no hash function can undo.
//! L4 `record` IS `append` OF THE ENCODING — the payload actually stored is the encoding, and it is
//!    chained exactly as `append` would chain it. Pins `record` to the one write path, so a `record`
//!    that bypassed the chain could not pass.
//! L5 THE CHAIN IS INDIFFERENT TO THE DEFECT — a ledger of records whose meaning is unrecoverable
//!    still verifies end to end. Recorded as a live counterexample rather than a warning, because
//!    "the ledger verifies" is exactly the sentence a reader will otherwise take as reassurance.

use synthyrion_verify::ledger::{Entry, Ledger, HASH_LEN};
use synthyrion_verify::{for_all, for_all_pairs};

// ── the oracle ───────────────────────────────────────────────────────────────────────────────────

/// Recover `(label, proven)` from a `record` payload, written from the **contract** in `record`'s doc
/// comment ("a label and whether it was proven") rather than from the writer's code.
///
/// Deliberately **not** a call to `Ledger::read_record`. Calling the crate's own reader would prove
/// only that the writer and the reader agree with each other, which they would continue to do after
/// any matched change to both — the round-trip blindness this workspace has recorded before (one bit
/// flipped in a SHA-512 round constant failed only the FIPS vector; every round trip stayed green).
/// This is a second, independent decoder of the documented layout: flag at offset 0, label the rest.
///
/// `None` for an empty payload or a flag byte outside `{0, 1}`.
fn read_record(payload: &[u8]) -> Option<(&[u8], bool)> {
    let flag = *payload.first()?;
    if flag > 1 {
        return None;
    }
    Some((&payload[1..], flag == 1))
}

/// The label shapes the proofs quantify over. Three of them carry an embedded NUL — the case that
/// makes the property false — and one is empty, which is the other end of the range.
const LABELS: [&str; 8] = [
    "",
    "ok",
    "synthyrion_storage::nothing_spins",
    "check-0",
    "\u{0}",                              // a label that is nothing but a terminator
    "synthyrion_storage::nothing_spins\u{0}\u{1}", // reads back as PROVEN when written REFUTED
    "x\u{0}\u{0}",                        // reads back as REFUTED when written PROVEN
    "ünïcödé::propriété",                 // multi-byte UTF-8, no NUL — the honest control
];

/// The payload `record` stored for `(label, proven)`, taken from the ledger rather than recomputed.
///
/// Reading the stored bytes rather than re-encoding is deliberate: re-encoding would make the oracle
/// a second copy of the writer, and two copies of a wrong encoder agree perfectly.
fn recorded_payload(label: &str, proven: bool) -> Vec<u8> {
    let mut l = Ledger::new();
    l.record(label, proven);
    l.entries()[0].data.clone()
}

// ── L1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l1_the_recorded_pair_reads_back_as_the_pair_that_was_written() {
    let flags = [false, true];
    let v = for_all_pairs(&LABELS, &flags, |&label, &proven| {
        let payload = recorded_payload(label, proven);
        let Some((read_label, read_proven)) = read_record(&payload) else {
            return false;
        };
        read_label == label.as_bytes() && read_proven == proven
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L1 FAILED — a recorded proof result does not read back as what was recorded. \
         A ledger whose records cannot be decoded records nothing, and the hash chain will \
         certify the undecodable bytes as authentic: {v:?}"
    );

    // The sample must CONTAIN the labels that can break it, or L1 is a check with no subject — the
    // vacuity-by-domain trap S1 fell into (its sample had no bare constants, so it missed the
    // `Iv::rem` defect S3 caught). Asserted, not assumed.
    let with_nul = LABELS.iter().filter(|l| l.contains('\u{0}')).count();
    assert_eq!(
        with_nul, 3,
        "L1 is vacuous — the label sample contains no embedded NUL, which is the only shape that \
         can falsify the property"
    );
    let empty = LABELS.iter().filter(|l| l.is_empty()).count();
    assert_eq!(empty, 1, "L1 is vacuous at the empty-label end");
}

// ── L2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l2_the_proven_flag_survives_independently_of_the_label() {
    // For each label, the two flags must remain distinguishable AFTER decoding. The C4 clause this
    // strengthens compared hashes; a hash difference is compatible with both records decoding to the
    // same flag, which is the failure that actually occurs.
    let v = for_all(LABELS.iter(), |&label| {
        let t = recorded_payload(label, true);
        let f = recorded_payload(label, false);
        let (Some((lt, pt)), Some((lf, pf))) = (read_record(&t), read_record(&f)) else {
            return false;
        };
        // Same label either way, and the flag reads back as written in both directions.
        lt == lf && lt == label.as_bytes() && pt && !pf
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L2 FAILED — `proven` and `refuted` are not distinguishable after decoding. \
         The direction that matters is a REFUTED result reading back as PROVEN: {v:?}"
    );
}

// ── L3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l3_the_encoding_is_injective_on_the_pair() {
    // Distinct pairs must give distinct payloads. This is injectivity of the RECORD, not of the
    // hash: a collision here cannot be repaired by any hash function downstream, because the two
    // records are already the same bytes before hashing.
    let flags = [false, true];
    let mut pairs: Vec<(&str, bool)> = Vec::new();
    for &l in LABELS.iter() {
        for &p in flags.iter() {
            pairs.push((l, p));
        }
    }
    let v = for_all_pairs(&pairs, &pairs, |&(la, pa), &(lb, pb)| {
        let same_pair = la == lb && pa == pb;
        let same_bytes = recorded_payload(la, pa) == recorded_payload(lb, pb);
        // Equal payloads exactly when the pairs are equal.
        same_bytes == same_pair
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L3 FAILED — two DIFFERENT proof results encode to the same record: {v:?}"
    );

    // Non-vacuity in the direction that matters: the sweep must contain genuinely distinct pairs,
    // not only the diagonal.
    assert!(pairs.len() >= 16, "L3 is vacuous — too few pairs to collide");
}

// ── L4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l4_record_is_append_of_the_encoding_and_chains_identically() {
    // `record` must be `append` applied to the encoded pair — same payload, same chaining. If
    // `record` ever grew its own write path, the chain invariants proved for `append` would stop
    // covering it, and nothing else in the tree would notice.
    let flags = [false, true];
    let v = for_all_pairs(&LABELS, &flags, |&label, &proven| {
        // Two ledgers with identical prior history, so the chaining inputs are identical.
        let mut a = Ledger::new();
        let mut b = Ledger::new();
        a.append(b"prior");
        b.append(b"prior");

        let via_record = a.record(label, proven);
        let payload = a.entries()[1].data.clone();
        let via_append = b.append(&payload);

        via_record == via_append
            && a.entries()[1].data == b.entries()[1].data
            && a.entries()[1].seq == 1
            && a.entries()[1].prev == a.entries()[0].hash
            && a.verify() == Ok(())
            && a.head() == via_record
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L4 FAILED — `record` is not `append` of the encoding, so the chain properties proved for \
         `append` do not cover the records this crate actually writes: {v:?}"
    );
}

// ── L5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l5_the_chain_verifies_over_records_whose_meaning_is_intact() {
    // A ledger built entirely from `record` verifies end to end, and every entry in it decodes back
    // to what was written. The second half is the load-bearing one: `verify() == Ok(())` alone is
    // the reassurance a reader will otherwise stop at, and it is true of a chain of records that
    // decode to the WRONG answer — the bytes were never tampered with, they were wrong on arrival.
    let flags = [false, true];
    let mut written: Vec<(&str, bool)> = Vec::new();
    let mut led = Ledger::new();
    for &label in LABELS.iter() {
        for &proven in flags.iter() {
            led.record(label, proven);
            written.push((label, proven));
        }
    }

    assert_eq!(led.verify(), Ok(()), "the chain itself must be intact");
    assert_eq!(led.len(), written.len());

    let v = for_all(0..written.len(), |&i| {
        let e: &Entry = &led.entries()[i];
        let (label, proven) = written[i];
        match read_record(&e.data) {
            Some((l, p)) => l == label.as_bytes() && p == proven && e.seq == i as u64,
            None => false,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L5 FAILED — the chain verifies but its records do not mean what was recorded. \
         Tamper-evidence protects the TRANSPORT of a record whose MEANING was lost at the moment \
         of writing: {v:?}"
    );

    // The head is a real 64-byte digest and not the empty-ledger anchor — so L5 is not quietly
    // running over a ledger nothing was written to.
    assert_ne!(led.head(), [0u8; HASH_LEN], "L5 is vacuous — nothing was recorded");
}

// ── L6 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_l6_the_shipped_reader_agrees_with_an_independent_reader_and_refuses_non_records() {
    // The crate now ships `Ledger::read_record`. L1–L5 quantify over the INDEPENDENT decoder above,
    // so they would stay green if the shipped reader drifted from the format they pin. L6 is the
    // clause that ties the shipped reader to it — without it, adding a reader would have widened the
    // very gap this file exists to close.
    let flags = [false, true];
    let v = for_all_pairs(&LABELS, &flags, |&label, &proven| {
        let payload = recorded_payload(label, proven);
        let mine = read_record(&payload);
        let theirs = Ledger::read_record(&payload);
        match (mine, theirs) {
            (Some((ml, mp)), Some((tl, tp))) => {
                ml == tl.as_bytes() && mp == tp && tl == label && tp == proven
            }
            _ => false,
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "L6 FAILED — the shipped reader and an independent reader of the same documented format \
         disagree: {v:?}"
    );

    // A payload from `append` is arbitrary bytes, not a proof record. The reader must refuse it
    // rather than guess — a guessed flag is a fabricated verdict, which is the failure mode this
    // whole file is about. The quiet half of the reader, asserted so it cannot rot.
    assert_eq!(Ledger::read_record(&[]), None, "an empty payload is not a record");
    let v = for_all(2u8..=255, |&b| Ledger::read_record(&[b, b'x']).is_none());
    assert!(
        v.is_proven_nonvacuous(),
        "L6 FAILED — a flag byte outside {{0,1}} was accepted as a verdict: {v:?}"
    );
    // And the two bytes that ARE records still decode, so the refusal above is not blanket.
    assert_eq!(Ledger::read_record(&[0]), Some(("", false)));
    assert_eq!(Ledger::read_record(&[1]), Some(("", true)));
}
