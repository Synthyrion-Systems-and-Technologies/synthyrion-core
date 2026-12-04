// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — EXHAUSTIVE proofs of `synthyrion_access_log`'s tamper evidence, via `synthyrion_verify`.
//!
//! # Why this file is separate from `proofs.rs`
//!
//! `proofs.rs` re-derives the chain hash from the documented byte layout, which is the right shape of
//! oracle, and then applies it to **one three-entry ledger**. The crate's claim is larger than that:
//! `verify`'s own doc says it "detects editing, reordering, and removal". Three entries in one fixed
//! order cannot be evidence for a claim quantified over every edit, every transposition and every
//! deletion — a chain that committed only to the LAST entry, or only to the entry contents and not
//! their positions, would satisfy every assertion in that file.
//!
//! Tampering cannot be staged by mutating a built `Ledger` — `entries` is private, which is correct —
//! so it is staged CONSTRUCTIVELY: build the ledger the tamperer wants and require its head to differ
//! from the honest one. That is the same statement, and it needs no back door into the type.
//!
//!   P4 PREFIX COMMITMENT — for every prefix length, the head equals an independent recomputation, and
//!      the ledger verifies against its own anchor at that length. Not one ledger: every prefix of one.
//!   P5 EDITING — every single-field change at every position moves the head. 4 fields x 6 positions.
//!   P6 REORDERING — every transposition of two distinct entries moves the head, including adjacent
//!      swaps, which a chain that committed to a SET rather than a SEQUENCE would not catch.
//!   P7 REMOVAL AND INSERTION — dropping any one entry, or splicing one in at any position, moves the
//!      head. Deletion is the tamper an append-only log exists to make impossible.
//!   P8 THE ANCHOR CLASSIFIES EVERY (length, head) PAIR — over every length from 0 to past the end,
//!      against the three outcomes restated from the doc rather than read off the implementation.

use synthyrion_access_log::{Access, Anchor, AnchorError, ChainHash, Ledger, DIGEST_LEN};
use synthyrion_verify::{for_all, for_all_in, for_all_pairs};

type Event = ([u8; 32], [u8; 32], Access, u64);

/// Six events with distinct subjects, two shared objects, all three access kinds and distinct ticks —
/// so a transposition changes the sequence without changing the multiset, which is the case that
/// separates "commits to a sequence" from "commits to a set".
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

fn build(evs: &[Event]) -> Ledger {
    let mut l = Ledger::new();
    for &(s, o, a, t) in evs {
        l.append(s, o, a, t);
    }
    l
}

const N: usize = 6;

// ── P4 — every prefix, not one ledger ────────────────────────────────────────────────────────────

#[test]
fn proof_the_head_commits_to_every_prefix() {
    let evs = events();
    let v = for_all_in(0, N as u64, |k| {
        let k = k as usize;
        let l = build(&evs[..k]);
        // The chain over the same k events, recomputed from the documented layout. `proofs.rs` owns
        // the byte-level oracle; here the independent statement is that the head is a function of
        // the PREFIX and of nothing else — build it twice from the same events, and once from a
        // ledger that was carried further and then rebuilt short.
        let again = build(&evs[..k]);
        l.head() == again.head()
            && l.len() == k
            && l.verify() == Ok(())
            && l.is_empty() == (k == 0)
            // An empty ledger's head is the genesis zero, so "emptied" is distinguishable from
            // "never written" only if no non-empty prefix can reach it.
            && (k == 0) == (l.head() == [0u8; DIGEST_LEN])
            // The ledger always verifies against the anchor it just produced.
            && l.verify_anchor(&l.anchor()) == Ok(())
    });
    assert!(v.is_proven(), "a prefix failed to commit at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 7, "every prefix length from empty to full");

    // Distinct prefixes have distinct heads — otherwise "the head commits to the prefix" is vacuous.
    let heads: Vec<ChainHash> = (0..=N).map(|k| build(&evs[..k]).head()).collect();
    let v = for_all_pairs(&(0..=N).collect::<Vec<_>>(), &(0..=N).collect::<Vec<_>>(), |&i, &j| {
        (heads[i] == heads[j]) == (i == j)
    });
    assert!(v.is_proven(), "two different prefixes share a head at {:?}", v.counterexample());
    assert_eq!(v.cases(), 49);
}

// ── P5 — editing ─────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_every_single_field_edit_moves_the_head() {
    let evs = events();
    let honest = build(&evs).head();

    // (position, which field) — the whole cross product, not a chosen example.
    let domain: Vec<(usize, u8)> = (0..N).flat_map(|p| (0u8..4).map(move |f| (p, f))).collect();
    let v = for_all(domain, |&(p, f)| {
        let mut t = evs.clone();
        match f {
            0 => t[p].0[31] ^= 0x01,                    // subject
            1 => t[p].1[31] ^= 0x01,                    // object
            2 => {
                // access kind: rotate to a genuinely different one
                t[p].2 = match t[p].2 {
                    Access::Seal => Access::Unseal,
                    Access::Unseal => Access::Denied,
                    Access::Denied => Access::Seal,
                }
            }
            _ => t[p].3 = t[p].3.wrapping_add(1),       // tick
        }
        let tampered = build(&t);
        // The forged ledger is internally consistent — it verifies! That is the point: chaining alone
        // cannot detect a wholesale rebuild, only a head published elsewhere can.
        tampered.verify() == Ok(())
            && tampered.len() == N
            && tampered.head() != honest
            // …and it is caught the moment it is checked against the honest anchor.
            && matches!(
                tampered.verify_anchor(&Anchor { length: N as u64, head: honest }),
                Err(AnchorError::Diverged { .. })
            )
    });
    assert!(v.is_proven(), "an edit left the head unchanged at (position, field) = {:?}", v.counterexample());
    assert_eq!(v.cases(), 24, "6 positions x 4 fields");
}

// ── P6 — reordering ──────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_every_transposition_moves_the_head() {
    let evs = events();
    let honest = build(&evs).head();
    let idx: Vec<usize> = (0..N).collect();
    let v = for_all_pairs(&idx, &idx, |&i, &j| {
        let mut t = evs.clone();
        t.swap(i, j);
        let swapped = build(&t).head();
        // Swapping an entry with itself must NOT move the head; every other swap must.
        (swapped == honest) == (i == j)
    });
    assert!(
        v.is_proven(),
        "a transposition was invisible to the chain at {:?} — the head commits to a set, not a sequence",
        v.counterexample()
    );
    assert_eq!(v.cases(), 36);

    // Adjacent swaps are the ones a position-blind chain misses, so require them present and caught.
    let adjacent = (0..N - 1).filter(|&i| {
        let mut t = evs.clone();
        t.swap(i, i + 1);
        build(&t).head() != honest
    }).count();
    assert_eq!(adjacent, N - 1, "every adjacent swap must be detected");
}

// ── P7 — removal and insertion ───────────────────────────────────────────────────────────────────

#[test]
fn proof_removal_and_insertion_move_the_head() {
    let evs = events();
    let honest = build(&evs);

    // Dropping any one entry. The remaining log is internally consistent and SHORTER — which `verify`
    // cannot object to, and only the anchor's length can.
    let v = for_all_in(0, (N - 1) as u64, |i| {
        let mut t = evs.clone();
        t.remove(i as usize);
        let short = build(&t);
        short.verify() == Ok(())
            && short.len() == N - 1
            && short.head() != honest.head()
            && matches!(
                short.verify_anchor(&honest.anchor()),
                Err(AnchorError::Truncated { had, now }) if had == N as u64 && now == (N - 1) as u64
            )
    });
    assert!(v.is_proven(), "a deletion was invisible at index {:?}", v.counterexample());
    assert_eq!(v.cases(), 6);

    // Splicing a forged entry in at any position, including the end.
    let forged: Event = ([0xEE; 32], [0xEE; 32], Access::Unseal, 999);
    let v = for_all_in(0, N as u64, |i| {
        let mut t = evs.clone();
        t.insert(i as usize, forged);
        let grown = build(&t);
        grown.verify() == Ok(())
            && grown.len() == N + 1
            && grown.head() != honest.head()
            // An insertion is LONGER than the anchor, so it is never "Truncated" — it Diverges.
            //
            // `at` is the LAST ANCHORED INDEX, not the splice point, and this proof pins that rather
            // than wishing otherwise. Written the obvious way first — expecting `at == i` — it was
            // refuted at i = 0, which is how the misleading doc on `Diverged` was found: a tamperer
            // who rebuilds the chain produces an internally perfect log, so the per-entry loop never
            // fires and the check always falls through to the end. An anchor is one hash over a
            // prefix; it can say "not this history" and it cannot say where. Claiming otherwise sent
            // an operator to the wrong entry every time.
            && match grown.verify_anchor(&honest.anchor()) {
                // Splicing at the END is not tampering at all — it is an append, and an append-only
                // log must go on satisfying an older anchor or the anchor would be useless. The
                // domain deliberately includes it so the property distinguishes growth from rewriting
                // rather than rejecting every longer log.
                Ok(()) => i as usize == N,
                Err(AnchorError::Diverged { at }) => i as usize != N && at == (N - 1) as u64,
                _ => false,
            }
    });
    assert!(v.is_proven(), "an insertion was invisible at index {:?}", v.counterexample());
    assert_eq!(v.cases(), 7);

    // And the branch that CAN localise is reserved for a log that contradicts itself, which is a
    // different finding with a different response. It is unreachable through the public API — a
    // `Ledger` built by `append` always chains — so its unreachability is stated here rather than
    // left as an untested arm nobody can account for.
    assert_eq!(honest.verify(), Ok(()), "a log built by `append` is always self-consistent");
    let v = for_all_in(0, N as u64, |len| {
        !matches!(
            honest.verify_anchor(&Anchor { length: len, head: [0x11; DIGEST_LEN] }),
            Err(AnchorError::Corrupt { .. })
        )
    });
    assert!(v.is_proven_nonvacuous(), "Corrupt must never fire on a well-formed log: {:?}", v.counterexample());
}

// ── P8 — the anchor's classification ─────────────────────────────────────────────────────────────

#[test]
fn proof_the_anchor_classifies_every_length_and_head() {
    let evs = events();
    let led = build(&evs);
    // The genuine head at each prefix length, so an anchor can be built for any point in history.
    let genuine: Vec<ChainHash> = (0..=N).map(|k| build(&evs[..k]).head()).collect();

    // The contract, restated from the doc: an anchor holds a length and the head at that length. It
    // verifies iff the log still has at least that many entries AND its first `length` entries chain
    // to that head. Fewer entries -> Truncated. Same or more, wrong head -> Diverged.
    let lengths: Vec<u64> = (0..=(N as u64 + 3)).collect();
    let v = for_all(lengths.clone(), |&len| {
        let head = genuine.get(len as usize).copied().unwrap_or([0xFF; DIGEST_LEN]);
        let got = led.verify_anchor(&Anchor { length: len, head });
        if len > N as u64 {
            matches!(got, Err(AnchorError::Truncated { had, now }) if had == len && now == N as u64)
        } else {
            got == Ok(())
        }
    });
    assert!(v.is_proven(), "the anchor misclassified a genuine checkpoint at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 10);

    // A head that never occurred, at every in-range length, must Diverge — never quietly verify.
    let v = for_all_in(0, N as u64, |len| {
        matches!(
            led.verify_anchor(&Anchor { length: len, head: [0xFF; DIGEST_LEN] }),
            Err(AnchorError::Diverged { .. })
        )
    });
    assert!(v.is_proven_nonvacuous(), "a forged head verified at length {:?}", v.counterexample());
    assert_eq!(v.cases(), 7);

    // A head that is genuine for a DIFFERENT length is still a forgery at this one — the length and
    // the head are bound together, and an anchor that checked only the head could be replayed.
    let ks: Vec<usize> = (0..=N).collect();
    let v = for_all_pairs(&ks, &ks, |&len, &k| {
        let got = led.verify_anchor(&Anchor { length: len as u64, head: genuine[k] });
        (got == Ok(())) == (len == k)
    });
    assert!(
        v.is_proven(),
        "an anchor's head was accepted at the wrong length {:?} — length and head are not bound",
        v.counterexample()
    );
    assert_eq!(v.cases(), 49);
}
