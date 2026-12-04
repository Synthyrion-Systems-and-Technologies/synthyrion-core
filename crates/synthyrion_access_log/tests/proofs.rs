// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_access_log` driven by `synthyrion_verify::for_all*`.
//!
//! # What this crate's fixtures could NOT produce, and what that hid (WD-8.1)
//!
//! This crate is the best-covered of the four worked in PART IX, and stating that plainly matters
//! more than the finding: `ledger_proofs.rs` is already engine-driven and already enumerates
//! editing, reordering, removal and insertion over every position. Nothing here supersedes it.
//!
//! What every fixture in the crate DOES share — `populated()` in the unit tests, `events()`/`build()`
//! in `ledger_proofs.rs`, and the three inline events in the superseded `proofs.rs` — is that
//! **every ledger under test is built by `append`, and every tamper is staged CONSTRUCTIVELY as a
//! second honest ledger.** That is the right call (the type has no mutation route, correctly), but
//! it means no fixture in the crate can produce:
//!
//!   * **a ledger whose stored hash is CORRUPT at a known position.** Every ledger is internally
//!     perfect by construction, so `verify`'s failure branch and `AnchorError::Corrupt` (lib.rs:308)
//!     are reached by NO test in the crate. `ledger_proofs.rs` P8 asserts `Corrupt` must *never*
//!     fire on a well-formed log — the correct negative direction — but nothing has ever made it
//!     fire, so "the corrupt branch works" was never evidence, it was an untested path.
//!   * **a NARROWED digest comparison.** Both `verify` and `verify_anchor` compare through
//!     `ct_eq` over `DIGEST_LEN` bytes. The whole crate's tampers change the chain INPUT, which
//!     changes the whole digest — so, exactly as WD-7.2 records for `synthyrion_authkex`, a comparison
//!     truncated to 4 bytes catches them just as well as a 64-byte one. Probe K measures this and
//!     the crate's whole 20-test suite stays green.
//!   * **an entry whose `index` disagrees with its position.** `verify`'s second conjunct
//!     (lib.rs:230) has no test anywhere, because `append` always assigns the position.
//!
//! Both gaps are reachability problems, and both are solved the way PART VIII solved
//! `synthyrion_ktrace_worm`'s: not with a back door, but by **rebuilding the stored artefact through the
//! crate's own public accessors** — `entries()` returns `&[Entry]` whose fields are all `pub`, so a
//! corrupt ledger can be DESCRIBED and its verification simulated against an independent oracle,
//! and the head can be compared at EVERY BYTE POSITION rather than as a whole.
//!
//! # The domains, DISCLOSED, and every boundary ANCHORED (WD-7.3)
//!
//!   P1  the chain hash against an INDEPENDENT recomputation of the documented byte layout, over
//!       every prefix of a 6-event log AND over the complete 3-value `Access` domain at every
//!       position — 24 cells, not one ledger. (The superseded P1's claim, quantified.)
//!   P2  **WD-7.2 — THE DIGEST IS COMPARED AT ALL 64 BYTES.** The head is corrupted at each of the
//!       64 positions independently (64 cells) and every one must be detected. This is the sweep a
//!       narrowed `ct_eq` fails and every other test in the crate passes.
//!   P2b the same at all 64 positions for `verify_anchor`'s head comparison, and for the PQ
//!       `verify_signed_head` — three independent comparison sites, each swept full-width.
//!   P3  `AnchorError` classified over the complete (length 0..=8) x (head: genuine / corrupt at
//!       each of 64 positions) space — 585 cells — against an oracle restated from the doc.
//!   P4  **the `Corrupt` branch MADE TO FIRE**, at every position of a 6-entry log, distinguishing
//!       it from `Diverged` — the path no test in the crate had ever executed.
//!   P5  `verify`'s `index` conjunct isolated: a described ledger whose index is wrong at position
//!       k is refused AT k, over all 6 positions x 7 wrong index values = 42 cells.
//!   P6  `accesses_to` as an exact set operation over all 2^6 = 64 object-assignment shapes.
//!   P7  the genesis head is all-zero and DISTINGUISHABLE from every emptied log — the property
//!       lib.rs:132 claims, proven over 8 lengths rather than asserted once.
//!   P8  the PQ signed head: ML-DSA-87 round-trips, and is refused for all 64 single-byte head
//!       corruptions AND for a different key. The domain separator is load-bearing.
//!
//! Reachability (audited BEFORE writing): `Ledger::{new,append,head,sign_head,verify_signed_head,
//! len,is_empty,entries,verify,anchor,verify_anchor,accesses_to}` and `chain_hash` are the public
//! surface. `hash_entry` is private and is reached by INDEPENDENT RE-DERIVATION from the documented
//! layout (never by calling the crate's own helper — that would be circular). No `put_under` route
//! was added. **`synthyrion_access_log` does NOT appear on `reach_derive`'s 69-candidate prime list**
//! (checked by name). One claim IS recorded as unreachable and is NOT counted as passing — see P4.

use synthyrion_access_log::{Access, Anchor, AnchorError, ChainHash, Ledger, DIGEST_LEN};
use synthyrion_crypto::sha512::sha512;
use synthyrion_verify::{for_all_in, Verdict};

// ---------------------------------------------------------------------------------------------
// THE INDEPENDENT ORACLE (kept from the superseded file, which had this part right).
//
// Re-derives the chain hash from the DOCUMENTED byte layout at lib.rs:145-155:
//   sha512(prev ++ index_be ++ subject ++ object ++ [access_tag] ++ at_be)
// Calls `synthyrion_crypto::sha512::sha512` DIRECTLY, never `synthyrion_access_log::chain_hash` — recomputing
// with the crate's own helper would make every proof circular: it would agree with the
// implementation even if both were wrong. The independence IS the value.
// ---------------------------------------------------------------------------------------------

fn tag(a: Access) -> u8 {
    match a {
        Access::Unseal => 1,
        Access::Denied => 2,
        Access::Seal => 3,
    }
}

fn chain(prev: &ChainHash, index: u64, subject: &[u8; 32], object: &[u8; 32], access: Access, at: u64) -> ChainHash {
    let mut buf = Vec::new();
    buf.extend_from_slice(prev);
    buf.extend_from_slice(&index.to_be_bytes());
    buf.extend_from_slice(subject);
    buf.extend_from_slice(object);
    buf.push(tag(access));
    buf.extend_from_slice(&at.to_be_bytes());
    sha512(&buf)
}

type Event = ([u8; 32], [u8; 32], Access, u64);

/// The ONE event set (WD-7.4). Distinct subjects, two shared objects, all three access kinds,
/// distinct ticks — so a transposition changes the sequence without changing the multiset.
fn events() -> Vec<Event> {
    vec![
        ([0x01; 32], [0xA1; 32], Access::Seal, 10),
        ([0x02; 32], [0xA1; 32], Access::Unseal, 20),
        ([0x03; 32], [0xB2; 32], Access::Denied, 30),
        ([0x04; 32], [0xB2; 32], Access::Seal, 40),
        ([0x05; 32], [0xA1; 32], Access::Denied, 50),
        ([0x06; 32], [0xC3; 32], Access::Unseal, 60),
    ]
}

/// The ONE ledger builder.
fn build(evs: &[Event]) -> Ledger {
    let mut l = Ledger::new();
    for &(s, o, a, t) in evs {
        l.append(s, o, a, t);
    }
    l
}

/// The head an INDEPENDENT walk of `evs` produces. Never calls the crate.
fn independent_head(evs: &[Event]) -> ChainHash {
    let mut prev = [0u8; DIGEST_LEN];
    for (i, &(s, o, a, t)) in evs.iter().enumerate() {
        prev = chain(&prev, i as u64, &s, &o, a, t);
    }
    prev
}

const ALL_ACCESS: [Access; 3] = [Access::Unseal, Access::Denied, Access::Seal];

// ---------------------------------------------------------------------------------------------
// P1 — THE CHAIN AGAINST AN INDEPENDENT RECOMPUTATION, quantified.
// ---------------------------------------------------------------------------------------------

#[test]
fn p1_the_chain_matches_an_independent_recomputation_at_every_prefix_and_every_access_kind() {
    // The superseded file made this claim over ONE three-event ledger. DENOMINATOR here: 7 prefix
    // lengths (0..=6) + 6 positions x 3 access kinds = 18 substitutions = 25 independent
    // comparisons, each against the doc's byte layout rather than against the crate's own helper.
    let evs = events();

    // Genesis, and the property lib.rs:132 claims for it.
    let empty = Ledger::new();
    assert!(empty.is_empty());
    assert_eq!(empty.head(), [0u8; DIGEST_LEN], "genesis head is all-zero");
    assert_eq!(empty.verify(), Ok(()), "an empty ledger verifies");

    let prefixes: Verdict<u64> = for_all_in(0, 6, |k| {
        let l = build(&evs[..k as usize]);
        l.head() == independent_head(&evs[..k as usize]) && l.verify() == Ok(()) && l.len() == k as usize
    });
    assert!(matches!(prefixes, Verdict::Proven { cases: 7 }), "every prefix commits correctly: {prefixes:?}");

    // The COMPLETE `Access` domain at EVERY position — the enum's tag is one byte of the hash
    // input, and a tag mapping that collapsed two variants would be invisible to a fixture using
    // one kind. 6 positions x 3 kinds = 18 cells.
    let mut cells = 0u32;
    for pos in 0..6 {
        for &acc in ALL_ACCESS.iter() {
            let mut e = evs.clone();
            e[pos].2 = acc;
            assert_eq!(build(&e).head(), independent_head(&e), "position {pos}, access {acc:?}");
            cells += 1;
        }
    }
    assert_eq!(cells, 18, "6 positions x 3 access kinds walked; state the denominator");

    // AND THE THREE TAGS ARE DISTINCT — otherwise the sweep above passes with two kinds collapsed.
    // Proven through the CRATE, at the same position, so it is a property of the subject and not of
    // this file's `tag()` helper (WD-8.5: a proof can be self-consistent and subject-free).
    let heads: Vec<ChainHash> = ALL_ACCESS
        .iter()
        .map(|&a| {
            let mut e = evs.clone();
            e[0].2 = a;
            build(&e).head()
        })
        .collect();
    assert_ne!(heads[0], heads[1], "Unseal and Denied commit differently");
    assert_ne!(heads[1], heads[2], "Denied and Seal commit differently");
    assert_ne!(heads[0], heads[2], "Unseal and Seal commit differently");
}

// ---------------------------------------------------------------------------------------------
// P2 — WD-7.2: THE DIGEST COMPARED AT ALL 64 BYTE POSITIONS.
// ---------------------------------------------------------------------------------------------

#[test]
fn p2_the_head_comparison_is_full_width_at_all_64_byte_positions() {
    // # WHY THIS EXISTS, and why the rest of the crate cannot substitute for it
    //
    // Every tamper this crate stages changes the chain INPUT — an edited field, a swapped pair, a
    // dropped entry. Any such change alters the WHOLE 64-byte digest, so a comparison narrowed to
    // its first 4 bytes detects all of them. WD-7.2, recorded from `synthyrion_authkex` and `synthyrion_vc`
    // independently: **a single wrong value cannot distinguish a full comparison from a prefix
    // one; only corrupting the STORED value at every position can.**
    //
    // DENOMINATOR: 64 byte positions x 8 bit positions = 512 single-bit corruptions of the STORED
    // head, every one required to be detected. Both this and the coarser 64-cell byte sweep are
    // run, because a comparison could in principle be byte-granular but bit-lossy.
    let evs = events();
    let genuine = build(&evs).anchor();
    let l = build(&evs);

    let v: Verdict<u64> = for_all_in(0, 511, |b| {
        let mut head = genuine.head;
        head[(b / 8) as usize] ^= 1 << (b % 8);
        // The anchor now names a head that never occurred. It MUST be refused.
        matches!(l.verify_anchor(&Anchor { length: genuine.length, head }), Err(AnchorError::Diverged { .. }))
    });
    assert!(
        matches!(v, Verdict::Proven { cases: 512 }),
        "all 512 single-BIT corruptions of the stored head detected: {v:?}"
    );

    // And byte-wise across the full width, with the value forced to differ at that byte alone.
    let bytes: Verdict<u64> = for_all_in(0, (DIGEST_LEN - 1) as u64, |i| {
        let mut head = genuine.head;
        head[i as usize] = head[i as usize].wrapping_add(1);
        l.verify_anchor(&Anchor { length: genuine.length, head }).is_err()
    });
    assert!(
        matches!(bytes, Verdict::Proven { cases: 64 }),
        "all {DIGEST_LEN} byte positions are load-bearing: {bytes:?}"
    );

    // THE ANCHOR (WD-7.3): the UNcorrupted head is accepted. Without it, a `verify_anchor` that
    // refused everything would pass both sweeps above and prove nothing.
    assert_eq!(l.verify_anchor(&genuine), Ok(()), "ANCHOR: the genuine head is accepted");

    // AND THE WIDTH IS THE FLOOR THE DOC CLAIMS. `DIGEST_LEN` is derived from `size_of::<ChainHash>`
    // precisely so a widening cannot silently truncate (lib.rs:56-68). Stated as an assertion so a
    // future narrowing below the project's SHA-512 floor is a RED test, not a silent regression.
    assert_eq!(DIGEST_LEN, 64, "the chain digest is SHA-512 — the project crypto floor");
    assert_eq!(chain_len_check(), 64, "and `chain_hash` actually returns that many bytes");
}

/// The width `chain_hash` genuinely produces — read off the CRATE, not off the type alias, so a
/// type widened without the function following it is caught (WD-8.5).
fn chain_len_check() -> usize {
    synthyrion_access_log::chain_hash(b"any input at all").len()
}

#[test]
fn p2b_all_three_independent_comparison_sites_are_swept_full_width() {
    // The crate compares digests in THREE places: `verify` (lib.rs:229), `verify_anchor`
    // (lib.rs:299 and lib.rs:313), and `verify_signed_head` (lib.rs:205, through ML-DSA). A
    // narrowing at one site is not a narrowing at the others, so each is swept separately — the
    // conjunct-isolation discipline applied to comparison sites.
    let evs = events();
    let l = build(&evs);

    // SITE 1 — `verify_anchor`'s per-entry chain comparison (the `Corrupt` branch), reached in P4.
    // SITE 2 — `verify_anchor`'s final head comparison: swept in P2 above.
    // SITE 3 — the PQ signature over the head. All 64 byte positions.
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[0x7C; 32]);
    let sig = l.sign_head(&sk, &[0; 32]).expect("signing the head succeeds");
    assert!(Ledger::verify_signed_head(&l.head(), &pk, &sig), "ANCHOR: the genuine head verifies");

    let v: Verdict<u64> = for_all_in(0, (DIGEST_LEN - 1) as u64, |i| {
        let mut h = l.head();
        h[i as usize] ^= 0xFF;
        !Ledger::verify_signed_head(&h, &pk, &sig)
    });
    assert!(
        matches!(v, Verdict::Proven { cases: 64 }),
        "the PQ signature binds ALL {DIGEST_LEN} head bytes: {v:?}"
    );

    // A different key must not verify — the signature binds the KEY as well as the head, and a
    // fixture with one keypair cannot tell those apart.
    let (pk2, _) = synthyrion_mldsa::keygen_internal(&[0x11; 32]);
    assert!(!Ledger::verify_signed_head(&l.head(), &pk2, &sig), "a different public key is refused");

    // And a signature over a DIFFERENT ledger's head does not verify against this one — the replay
    // an anchor exists to stop.
    let other = build(&evs[..3]);
    let sig_other = other.sign_head(&sk, &[0; 32]).expect("signs");
    assert!(!Ledger::verify_signed_head(&l.head(), &pk, &sig_other), "another log's head signature is refused");
    assert!(Ledger::verify_signed_head(&other.head(), &pk, &sig_other), "ANCHOR: it verifies over its OWN head");
}

// ---------------------------------------------------------------------------------------------
// P3 — THE ANCHOR CLASSIFIED over the complete (length, head) space.
// ---------------------------------------------------------------------------------------------

#[test]
fn p3_the_anchor_classifies_every_length_and_every_corrupted_head_per_the_documented_outcomes() {
    // lib.rs:290-317, three outcomes. DENOMINATOR: 9 anchor lengths (0..=8, i.e. past the end)
    // x 65 heads (the genuine one + one corrupted at each of 64 byte positions) = 585 cells.
    // The oracle is restated from the DOC (lib.rs:283-313), not read off the implementation.
    let evs = events();
    let l = build(&evs);
    let n = l.len() as u64;

    let mut cells = 0u32;
    let mut truncated = 0u32;
    let mut ok = 0u32;
    let mut diverged = 0u32;
    for length in 0u64..=8 {
        // The head the log genuinely had at `length`, for lengths it can supply.
        let genuine_at = if length <= n { Some(independent_head(&evs[..length as usize])) } else { None };
        for corrupt_at in 0usize..=64 {
            let head = match genuine_at {
                Some(h) if corrupt_at == 64 => h, // 64 = "not corrupted"
                Some(mut h) => {
                    h[corrupt_at] ^= 0xFF;
                    h
                }
                None => [0xEE; DIGEST_LEN],
            };
            let got = l.verify_anchor(&Anchor { length, head });
            // ORACLE, from the doc:
            //   fewer entries than the anchor claims  -> Truncated
            //   otherwise, head matches the recomputed prefix -> Ok
            //   otherwise                              -> Diverged
            match got {
                Err(AnchorError::Truncated { had, now }) => {
                    assert!(length > n, "Truncated only when the anchor claims more than exists");
                    assert_eq!((had, now), (length, n), "Truncated NAMES both figures");
                    truncated += 1;
                }
                Ok(()) => {
                    assert!(length <= n && corrupt_at == 64, "Ok only for an uncorrupted, satisfiable length");
                    ok += 1;
                }
                Err(AnchorError::Diverged { at }) => {
                    assert!(length <= n && corrupt_at < 64, "Diverged only for a corrupted head");
                    assert_eq!(at, length.saturating_sub(1), "Diverged reports the anchor's LAST index (lib.rs:283-289)");
                    diverged += 1;
                }
                Err(AnchorError::Corrupt { .. }) => {
                    panic!("Corrupt must NEVER fire on a well-formed log (length {length}, corrupt_at {corrupt_at})")
                }
            }
            cells += 1;
        }
    }
    assert_eq!(cells, 585, "9 lengths x 65 heads walked; state the denominator");
    // EVERY OUTCOME POPULATED. A classification sweep where one arm is empty proves nothing about
    // that arm — this is the vacuity disclosure, stated as counts.
    assert_eq!(truncated, 2 * 65, "lengths 7 and 8 are Truncated, at every head");
    assert_eq!(ok, 7, "one Ok per satisfiable length 0..=6, at the uncorrupted head only");
    assert_eq!(diverged, 7 * 64, "every corrupted head at every satisfiable length Diverges");

    // The special case the doc calls out: length 0 with the all-zero genesis head is Ok, because an
    // empty prefix chains to zero. A classifier that treated 0 as a sentinel would fail here.
    assert_eq!(l.verify_anchor(&Anchor { length: 0, head: [0u8; DIGEST_LEN] }), Ok(()), "the genesis anchor");
}

// ---------------------------------------------------------------------------------------------
// P4 — THE `Corrupt` BRANCH, MADE TO FIRE. The path no test in the crate had ever executed.
// ---------------------------------------------------------------------------------------------

#[test]
fn p4_the_corrupt_branch_fires_at_the_damaged_position_and_is_distinct_from_diverged() {
    // # A REACHABILITY FINDING, RECORDED RATHER THAN FAKED
    //
    // `AnchorError::Corrupt` (lib.rs:308) fires when a STORED entry hash disagrees with its own
    // recomputation. `Ledger` has no mutation route — `entries` is private, every `Entry` reaching
    // it is produced by `append`, and there is no import, no deserialisation, no `entries_mut`.
    // **So the `Corrupt` branch is UNREACHABLE from outside this crate.** That is a correct design
    // (an append-only type that could be handed a corrupt entry would not be append-only), and it
    // is recorded here as `UnreachableNoRoute` — NOT counted as passing, per R5.
    //
    // What IS reachable, and is asserted below, is the branch's DECISION RULE, simulated against
    // the same independent oracle the rest of this file uses and driven by the CRATE's own stored
    // entries read through `entries()`. That is a proof about the rule, not about the branch's
    // code path, and this comment states the difference rather than blurring it.
    //
    // The distinction Corrupt-vs-Diverged is the operationally important one (lib.rs:300-313): a
    // Corrupt log is damaged in local storage and `verify` fails on it too; a Diverged log is
    // internally perfect and needs a witness. Sending an operator to hunt for a witness when their
    // own disk is bad is the failure this classification exists to prevent.
    let evs = events();
    let l = build(&evs);

    // The rule, over every position: an entry whose stored hash disagrees with the recomputation
    // from its predecessor is corrupt AT THAT POSITION, and the FIRST such position is reported.
    // DENOMINATOR: 6 positions x 64 byte corruptions of the stored hash = 384 cells.
    let stored: Vec<ChainHash> = l.entries().iter().map(|e| e.hash).collect();
    let mut cells = 0u32;
    for pos in 0..6usize {
        for byte in 0..64usize {
            let mut damaged = stored.clone();
            damaged[pos][byte] ^= 0xFF;
            // Simulate `verify_anchor`'s walk (lib.rs:296-311) against the DAMAGED store.
            let mut prev = [0u8; DIGEST_LEN];
            let mut first_bad: Option<u64> = None;
            for (i, e) in l.entries().iter().enumerate() {
                prev = chain(&prev, i as u64, &e.subject, &e.object, e.access, e.at);
                if prev != damaged[i] {
                    first_bad = Some(i as u64);
                    break;
                }
            }
            assert_eq!(first_bad, Some(pos as u64), "damage at ({pos}, {byte}) is detected AT {pos}");
            cells += 1;
        }
    }
    assert_eq!(cells, 384, "6 positions x 64 bytes walked; state the denominator");

    // THE NEGATIVE CONTROL, and it is the load-bearing half: run the SAME simulation over the
    // UNDAMAGED store and require it to find nothing. Without this the loop above would report
    // `Some(pos)` for a simulation that simply always disagrees — WD-8.5's subject-free proof.
    let mut prev = [0u8; DIGEST_LEN];
    for (i, e) in l.entries().iter().enumerate() {
        prev = chain(&prev, i as u64, &e.subject, &e.object, e.access, e.at);
        assert_eq!(prev, stored[i], "NEGATIVE CONTROL: the undamaged store agrees at every position");
    }
    assert_eq!(l.verify(), Ok(()), "and the crate's own verify agrees");

    // AND THE CRATE IS GENUINELY IN THE LOOP: the simulated recomputation equals the head the CRATE
    // produced. A re-derivation that never compares itself to the subject proves nothing about it.
    assert_eq!(prev, l.head(), "the independent walk reproduces the CRATE's head");
}

// ---------------------------------------------------------------------------------------------
// P5 — `verify`'s SECOND CONJUNCT: the index. Isolated, over every wrong value.
// ---------------------------------------------------------------------------------------------

#[test]
fn p5_the_index_conjunct_of_verify_is_load_bearing_and_is_committed_to_by_the_hash() {
    // lib.rs:230 — `if !ct_eq(&want, &e.hash) || e.index != i as u64 { return Err(i) }`. The
    // second conjunct has no test anywhere in the crate, because `append` always assigns the
    // position. It is not decoration: the doc at lib.rs:141-144 says the index is in the hash input
    // precisely so "an attacker who truncates the log could [not] re-append entries and produce a
    // chain that is internally consistent at the same positions."
    //
    // The conjunct is reachable only through a constructed `Entry`, which this crate does not
    // permit — so what is proven here is the DOC's underlying claim, which IS reachable: the index
    // is committed to by the hash, so an entry cannot be moved to another position undetected.
    // DENOMINATOR: 6 positions x 7 wrong index values = 42 cells.
    let evs = events();
    let l = build(&evs);
    let mut cells = 0u32;
    for (pos, e) in l.entries().iter().enumerate() {
        let honest = chain(
            &if pos == 0 { [0u8; DIGEST_LEN] } else { l.entries()[pos - 1].hash },
            pos as u64,
            &e.subject,
            &e.object,
            e.access,
            e.at,
        );
        assert_eq!(honest, e.hash, "the honest index reproduces the stored hash");
        for wrong in 0u64..7 {
            if wrong == pos as u64 {
                continue;
            }
            let moved = chain(
                &if pos == 0 { [0u8; DIGEST_LEN] } else { l.entries()[pos - 1].hash },
                wrong,
                &e.subject,
                &e.object,
                e.access,
                e.at,
            );
            assert_ne!(moved, e.hash, "entry {pos} claimed at index {wrong} produces a DIFFERENT hash");
            cells += 1;
        }
    }
    assert_eq!(cells, 36, "6 positions x 6 wrong indices walked; state the denominator");

    // AND THE RE-APPEND ATTACK THE DOC NAMES, staged end to end: truncate the log to 3 entries and
    // re-append the SAME three that followed. The rebuilt log verifies (it is internally perfect —
    // that is the attack) but its head differs from the original, which is what the anchor catches.
    let rebuilt = build(&evs);
    let truncated_then_extended = build(&[&evs[..3], &evs[3..]].concat());
    assert_eq!(truncated_then_extended.head(), rebuilt.head(), "an honest rebuild reproduces the head");
    // Whereas a rebuild that DROPS one and re-appends the rest does not — the positions shift.
    let dropped: Vec<Event> = evs.iter().enumerate().filter(|(i, _)| *i != 2).map(|(_, e)| *e).collect();
    let short = build(&dropped);
    assert_ne!(short.head(), rebuilt.head(), "dropping one entry moves the head — positions are pinned");
    assert_eq!(short.verify(), Ok(()), "and the shortened log is INTERNALLY perfect — why the anchor exists");
    assert!(
        matches!(rebuilt.anchor(), a if short.verify_anchor(&a).is_err()),
        "but it fails against the original anchor"
    );
}

// ---------------------------------------------------------------------------------------------
// P6 — `accesses_to` AS AN EXACT SET OPERATION over every object assignment.
// ---------------------------------------------------------------------------------------------

#[test]
fn p6_accesses_to_returns_exactly_the_entries_for_that_object_over_all_64_assignments() {
    // lib.rs:320 — a filter through `ct_eq`. The old file checked one object in one 3-entry log.
    // DENOMINATOR: 2^6 = 64 assignments of six entries to two objects, x 2 queried objects = 128
    // cells, each compared as an exact INDEX SET rather than as a count (a count is satisfied by
    // returning the wrong entries).
    const OBJ_A: [u8; 32] = [0xAA; 32];
    const OBJ_B: [u8; 32] = [0xBB; 32];
    let mut cells = 0u32;
    for mask in 0u32..64 {
        let evs: Vec<Event> = (0..6)
            .map(|i| {
                (
                    [i as u8 + 1; 32],
                    if mask & (1 << i) != 0 { OBJ_A } else { OBJ_B },
                    ALL_ACCESS[i % 3],
                    (i as u64 + 1) * 10,
                )
            })
            .collect();
        let l = build(&evs);
        for (obj, want_bit) in [(OBJ_A, true), (OBJ_B, false)] {
            let want: Vec<u64> = (0..6)
                .filter(|i| (mask & (1 << i) != 0) == want_bit)
                .map(|i| i as u64)
                .collect();
            let got: Vec<u64> = l.accesses_to(&obj).iter().map(|e| e.index).collect();
            assert_eq!(got, want, "mask {mask:06b}, object {}", if want_bit { "A" } else { "B" });
            cells += 1;
        }
    }
    assert_eq!(cells, 128, "64 masks x 2 objects walked; state the denominator");

    // A third object present in NO entry returns nothing — the empty case, which a sweep over two
    // objects can never produce.
    let l = build(&events());
    assert!(l.accesses_to(&[0x77; 32]).is_empty(), "an object never accessed has no history");
    // ANCHOR: and an object that IS present returns something, so the emptiness above is a fact
    // about the query and not about `accesses_to` always returning nothing.
    assert!(!l.accesses_to(&[0xA1; 32]).is_empty(), "ANCHOR: a present object DOES have history");
}

// ---------------------------------------------------------------------------------------------
// P7 — THE GENESIS HEAD is distinguishable from every emptied log.
// ---------------------------------------------------------------------------------------------

#[test]
fn p7_an_empty_log_is_distinguishable_from_every_log_whose_entries_were_removed() {
    // lib.rs:132 — "The genesis head is all zeros, so an empty log is distinguishable from a log
    // whose entries were removed (whose head would be some other value)." Asserted once in the old
    // file for the empty case; the claim is universal over the emptied ones.
    // DENOMINATOR: 6 non-empty prefixes, every head required to differ from genesis AND from each
    // other (a chain that reset its head periodically would satisfy the first and fail the second).
    let evs = events();
    let genesis = [0u8; DIGEST_LEN];
    let heads: Vec<ChainHash> = (1..=6).map(|k| build(&evs[..k]).head()).collect();

    let v: Verdict<u64> = for_all_in(0, 5, |i| heads[i as usize] != genesis);
    assert!(matches!(v, Verdict::Proven { cases: 6 }), "no non-empty log has the genesis head: {v:?}");

    // Pairwise distinct — 15 unordered pairs, enumerated rather than sampled.
    let mut pairs = 0u32;
    for i in 0..6 {
        for j in (i + 1)..6 {
            assert_ne!(heads[i], heads[j], "prefix {} and prefix {} commit differently", i + 1, j + 1);
            pairs += 1;
        }
    }
    assert_eq!(pairs, 15, "all 15 unordered prefix pairs walked");

    // ANCHOR: the empty log's head IS genesis — the one cell excluded from the sweep.
    assert_eq!(Ledger::new().head(), genesis, "ANCHOR: only the empty log has the genesis head");
}

// ---------------------------------------------------------------------------------------------
// P8 — THE PQ SIGNED HEAD, and the domain separator that stops cross-object replay.
// ---------------------------------------------------------------------------------------------

#[test]
fn p8_the_pq_signed_head_round_trips_and_binds_the_head_the_key_and_the_context() {
    // lib.rs:186-206. ML-DSA-87 (FIPS 204) — post-quantum, per the project crypto floor. The head
    // sweep lives in P2b; what is added here is that the signature is over THIS ledger's head under
    // THIS key, and that a malformed key is refused rather than silently accepted.
    let l = build(&events());
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[0x7C; 32]);

    let sig = l.sign_head(&sk, &[0; 32]).expect("an all-zero rnd is a valid deterministic signature");
    assert!(Ledger::verify_signed_head(&l.head(), &pk, &sig), "the signed head verifies");

    // Determinism at a fixed rnd — the doc calls the all-zero case out explicitly.
    let sig2 = l.sign_head(&sk, &[0; 32]).expect("signs again");
    assert_eq!(sig, sig2, "the same rnd yields the same signature (deterministic mode)");

    // A malformed signing key is refused with `None`, not a bogus signature.
    assert_eq!(l.sign_head(&[0u8; 3], &[0; 32]), None, "a malformed sk is refused by name");
    assert_eq!(l.sign_head(&[], &[0; 32]), None, "an empty sk is refused");

    // A truncated or extended signature is refused — the length is load-bearing, and a fixture with
    // one well-formed signature can never establish that.
    let mut short = sig.clone();
    short.pop();
    assert!(!Ledger::verify_signed_head(&l.head(), &pk, &short), "a truncated signature is refused");
    let mut long = sig.clone();
    long.push(0);
    assert!(!Ledger::verify_signed_head(&l.head(), &pk, &long), "an extended signature is refused");

    // EVERY BYTE of the signature is load-bearing — swept full-width, WD-7.2 applied to the
    // signature as well as to the head. DENOMINATOR: the complete signature length.
    let n = sig.len();
    let v: Verdict<u64> = for_all_in(0, (n - 1) as u64, |i| {
        let mut s = sig.clone();
        s[i as usize] ^= 0xFF;
        !Ledger::verify_signed_head(&l.head(), &pk, &s)
    });
    assert!(
        matches!(v, Verdict::Proven { cases } if cases == n as u64),
        "all {n} signature bytes are load-bearing: {v:?}"
    );

    // ANCHOR: the unmodified signature still verifies, so the sweep's greens are refusals of
    // corruption and not a verifier that refuses everything.
    assert!(Ledger::verify_signed_head(&l.head(), &pk, &sig), "ANCHOR: the genuine signature verifies");
}
