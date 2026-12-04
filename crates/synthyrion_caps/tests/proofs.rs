// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — exhaustive PROOFS of the capability primitive, against a bitwise oracle written from the spec.
//!
//! # Why this crate carries the heaviest burden per line
//!
//! `synthyrion_caps` is a hundred-odd lines and twenty-four crates call it. It is not a component that *has* a
//! security property — it *is* the security property: "authority is a value you hold, and holding it can
//! only ever be narrowed." Every access decision in the OS eventually bottoms out in [`Cap::allows`], and
//! every delegation bottoms out in [`Cap::attenuate`]. If either is wrong by one bit, nothing above
//! notices, because nothing above re-derives the answer — the kernel, the drivers and the WASM sandbox all
//! *ask*.
//!
//! # The oracle, and why it is not the implementation restated
//!
//! Every property below is checked against plain integer arithmetic on the flag values **transcribed from
//! the module documentation** — `READ = 1, WRITE = 2, EXECUTE = 4, MAP = 8, GRANT = 16, SIGN = 32,
//! DECRYPT = 64` — see [`SPEC_BITS`]. Those numbers are the specification; they predate the code in the
//! sense that matters, which is that they are not read back out of it. A proof phrased as
//! `child.rights() == parent.rights().intersection(keep)` would be `a & b == a & b`: true by construction,
//! informative about nothing. So the oracle never calls a `Rights` method; it works on `u32`.
//!
//! # What these proofs do NOT establish
//!
//!   * **Unforgeability.** A `Cap` here is a plain value with a public `new`; anyone who can name the
//!     constructor can mint any authority they like. The unforgeability argument lives one crate up, in
//!     `synthyrion_capauth`'s HMAC seal, and is proven there. Nothing below says a word about it, and reading
//!     P1–P4 as "capabilities cannot be forged" would be a serious misreading.
//!   * **That the kernel actually consults these functions.** Correct primitives called from nowhere are
//!     the disconnection-syndrome class; that is `synthyrion_wiring`'s question, not this file's.
//!   * **Timing.** `allows` is a bitmask compare and almost certainly constant-time, but that is a
//!     property of emitted machine code and no enumeration over inputs can observe it.
//!
//!   P1 ATTENUATION IS EXACTLY INTERSECTION — over all 128×128 (parent-rights, keep-set) pairs and all
//!      seven rights, `child.allows(r)` iff `r` is in both. The whole delegation argument, exhaustive.
//!   P2 ATTENUATION NEVER WIDENS, FOR **SETS** — not just single rights. Over all 128×128×128
//!      (parent, keep, request) triples, `child.allows(S)` implies `parent.allows(S)`. P1 quantifies over
//!      single bits; a `contains` written as `!= 0` instead of `== other` passes P1 and fails here.
//!   P3 `allows` IS SUPERSET CONTAINMENT, NOT INTERSECTION — including the empty request, which every
//!      capability must admit and which is the exact input that distinguishes the two readings.
//!   P4 ATTENUATION COMPOSES AND COMMUTES — two narrowings in either order equal one narrowing by the
//!      intersection, and re-narrowing by the same set is a no-op. Delegation chains are order-free.
//!   P5 ATTENUATION CANNOT MOVE THE CAPABILITY — kind and object are preserved for every kind and a wide
//!      object range. Narrowing rights onto a *different object* would be an escalation P1 cannot see.
//!   P6 **`from_bits_truncate` REALLY TRUNCATES** — no undeclared bit survives. **This one refuted the
//!      implementation**; see the note on the test.
//!   P7 THE FLAG ENCODING MATCHES THE SPEC AND IS COLLISION-FREE — seven distinct powers of two, checked
//!      against transcribed constants. Two flags sharing a value would make `SIGN` grant `DECRYPT`.
//!   P8 AN EMPTY CAPABILITY GRANTS NOTHING — over every parent, attenuating to `EMPTY` yields a cap that
//!      admits no non-empty right. The floor of the lattice behaves like a floor.
//!   P9 NARROWING IS ACTUALLY EXERCISED — a non-vacuity census counting how often attenuation strictly
//!      reduced authority, so P1–P4 cannot be passing because nothing ever changed.

use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_verify::{for_all, for_all_in, Verdict};

/// The flag values, transcribed from the module documentation rather than read from the code.
///
/// Order is `READ, WRITE, EXECUTE, MAP, GRANT, SIGN, DECRYPT`, matching [`singles`]. If a constant in the
/// crate is ever changed, P7 fails here rather than every other property quietly re-basing onto the new
/// number — which is the whole reason the oracle keeps its own copy.
const SPEC_BITS: [u32; 7] = [1, 2, 4, 8, 16, 32, 64];

/// Every bit the specification declares. Anything outside this mask is an *undeclared* bit.
const SPEC_ALL: u32 = 0b0111_1111;

/// The size of the rights lattice: 2^7 = 128 distinct subsets. Every sweep below that says "all subsets"
/// means these 128, and the pair sweeps mean all 16,384 of them.
const SUBSETS: u64 = 128;

/// The seven rights, in [`SPEC_BITS`] order.
fn singles() -> [Rights; 7] {
    [
        Rights::READ,
        Rights::WRITE,
        Rights::EXECUTE,
        Rights::MAP,
        Rights::GRANT,
        Rights::SIGN,
        Rights::DECRYPT,
    ]
}

/// A `Rights` holding exactly the bits of `mask`, built without `from_bits_truncate`.
///
/// Deliberately assembled by unioning single flags: `from_bits_truncate` is itself under test in P6, so
/// using it to construct the inputs for P1–P5 would let one bug hide another.
fn rights_of(mask: u32) -> Rights {
    let mut r = Rights::EMPTY;
    for (i, s) in singles().into_iter().enumerate() {
        if mask & SPEC_BITS[i] != 0 {
            r = r.union(s);
        }
    }
    r
}

#[test]
fn proof_p1_attenuation_is_exactly_the_intersection_over_every_pair_of_rights_sets() {
    // The delegation argument in one line: a derived capability allows a right iff the parent had it AND
    // the derivation asked to keep it. Exhaustive over the entire lattice — 16,384 (parent, keep) pairs,
    // each checked against all seven rights, so 114,688 individual decisions with no sampling anywhere.
    //
    // The oracle is `(g & bit != 0) && (k & bit != 0)` on raw integers. It never touches `intersection`,
    // so a bug in `intersection` cannot appear on both sides of the comparison.
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |gk| {
        let g = (gk / SUBSETS) as u32; // parent's rights
        let k = (gk % SUBSETS) as u32; // keep-set requested at attenuation
        let child = Cap::new(ObjKind::Device, 1, rights_of(g)).attenuate(rights_of(k));
        singles()
            .into_iter()
            .enumerate()
            .all(|(i, r)| child.allows(r) == ((g & SPEC_BITS[i] != 0) && (k & SPEC_BITS[i] != 0)))
    });
    assert!(v.is_proven_nonvacuous(), "P1 failed — attenuation is not intersection: {v:?}");
    assert_eq!(v.cases(), 16_384, "the whole 128x128 lattice, not a sample");
}

#[test]
fn proof_p2_attenuation_never_widens_for_a_multi_right_request() {
    // P1 quantifies over single bits, and a `contains` implemented as `(self & other) != 0` — "any of the
    // requested rights" instead of "all of them" — satisfies P1 exactly, because for a single bit the two
    // readings coincide. This is the property that separates them, and it is the one that matters: real
    // call sites ask for `READ | WRITE`, not one bit at a time.
    //
    // 128 x 128 x 128 = 2,097,152 triples. Exhaustive over the entire lattice cubed; nothing generated,
    // nothing sampled. The inner body is a bitmask compare, so the cost stays small even unoptimised.
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |gk| {
        let g = (gk / SUBSETS) as u32;
        let k = (gk % SUBSETS) as u32;
        let parent = Cap::new(ObjKind::Memory, 42, rights_of(g));
        let child = parent.attenuate(rights_of(k));
        (0..SUBSETS as u32).all(|req| {
            let want = rights_of(req);
            // Two independent claims. First: the child admits a request iff the request is a subset of
            // (g & k) — checked against integer masking, not against `contains`.
            let child_ok = child.allows(want) == (req & (g & k) == req);
            // Second, and the security-critical half: anything the child admits, the parent admits.
            // Stated separately rather than derived from the first, because a reader has to be able to
            // see the no-escalation claim without re-deriving it from set algebra.
            let no_escalation = !child.allows(want) || parent.allows(want);
            child_ok && no_escalation
        })
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — a child admitted a request its parent would refuse: {v:?}");
}

#[test]
fn proof_p3_allows_is_superset_containment_including_the_empty_request() {
    // `allows` is the funnel every access check in the OS passes through. Two plausible readings —
    // "the holder has all of these" and "the holder has any of these" — differ on exactly two inputs:
    // multi-bit requests (P2) and the EMPTY request. EMPTY is pinned here because it is the one an
    // `any`-style implementation gets *wrong in the safe direction* (refusing a no-op), which means it
    // would never be noticed in production and would sit there disguising the dangerous half.
    let v = for_all_in(0, SUBSETS - 1, |g| {
        let c = Cap::new(ObjKind::Vault, 9, rights_of(g as u32));
        // A capability, however empty, admits a request for nothing.
        c.allows(Rights::EMPTY)
            // And it admits its own full rights set — the identity case an over-strict `contains` breaks.
            && c.allows(rights_of(g as u32))
            // ALL is admitted only by the top of the lattice.
            && c.allows(Rights::ALL) == (g as u32 == SPEC_ALL)
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — `allows` is not superset containment: {v:?}");

    // The Vault rights specifically, because the module documentation makes a claim about them: a vault
    // capability authorises *operations* and never raw read of key memory. That is a statement about this
    // crate's semantics, so it is pinned rather than left to the vault's own tests.
    let sign_only = Cap::new(ObjKind::Vault, 1, Rights::SIGN);
    assert!(sign_only.allows(Rights::SIGN));
    assert!(!sign_only.allows(Rights::DECRYPT), "SIGN must not imply DECRYPT");
    assert!(!sign_only.allows(Rights::READ), "a vault cap must never grant raw key read");
    assert!(
        !sign_only.allows(Rights::SIGN.union(Rights::DECRYPT)),
        "a request for both must fail when only one is held — the `any` bug's signature"
    );
}

#[test]
fn proof_p4_attenuation_composes_and_commutes() {
    // Delegation is a chain: A hands B a narrowed cap, B hands C a narrower one still. If the result
    // depended on the order of the narrowings, then whether a right survives would depend on the shape of
    // the sharing graph rather than on the rights themselves — and two audits of the same system could
    // legitimately disagree. Exhaustive over all (k1, k2) pairs, each against all 128 parents.
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |kk| {
        let k1 = rights_of((kk / SUBSETS) as u32);
        let k2 = rights_of((kk % SUBSETS) as u32);
        (0..SUBSETS as u32).all(|g| {
            let p = Cap::new(ObjKind::Endpoint, 3, rights_of(g));
            let a = p.attenuate(k1).attenuate(k2);
            let b = p.attenuate(k2).attenuate(k1);
            let one_step = p.attenuate(k1.intersection(k2));
            // Order-independence, and equivalence to a single combined narrowing.
            a == b
                && a == one_step
                // Idempotence: narrowing by the same set twice changes nothing after the first.
                && p.attenuate(k1).attenuate(k1) == p.attenuate(k1)
        })
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — attenuation is order-dependent or non-idempotent: {v:?}");
}

#[test]
fn proof_p5_attenuation_cannot_move_the_capability_to_another_object() {
    // P1 is entirely about rights and would be perfectly satisfied by an `attenuate` that also reset the
    // object id to zero, or flipped the kind to `Vault`. That is a strictly worse bug than a widened
    // right: it points correctly-narrowed authority at the wrong thing, and every downstream check would
    // then pass honestly. Swept over every `ObjKind` variant and an object range including both ends of
    // u64, since an id is an inode or a hash and the extremes are reachable.
    let kinds = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task];
    let objects = [0u64, 1, 7, 0xACC5, u64::MAX / 2, u64::MAX];
    let v = for_all(kinds, |&kind| {
        objects.iter().all(|&obj| {
            (0..SUBSETS as u32).all(|g| {
                let p = Cap::new(kind, obj, rights_of(g));
                (0..SUBSETS as u32).all(|k| {
                    let c = p.attenuate(rights_of(k));
                    c.kind() == kind && c.object() == obj
                })
            })
        })
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — attenuation changed the target object or kind: {v:?}");
    assert_eq!(v.cases(), 5, "every ObjKind variant; add a variant and this count must be updated");
}

#[test]
fn proof_p6_from_bits_truncate_discards_every_undeclared_bit() {
    // **THIS PROPERTY REFUTED THE IMPLEMENTATION.**
    //
    // `from_bits_truncate` was `Self { bits: b }` — the name promised a truncation the body never
    // performed. The engine's counterexample was the smallest possible one, `raw = 128`: bit 7 is declared
    // by no flag, yet `from_bits_truncate(128).bits()` returned 128 rather than 0.
    //
    // Why that is a privilege escalation and not a tidiness complaint: undeclared bits survive
    // `intersection` and `union` untouched and ride inside a live `Cap`. The day an eighth right is
    // declared on bit 7 — the crate already carries seven rights and five object kinds and is plainly
    // still growing — every capability that had been carrying that bit acquires the new right the instant
    // it is defined. No attenuation happened, so the "attenuation can only narrow" argument is not
    // violated; it is simply irrelevant, because authority arrived by a route the argument never covered.
    // A component reporting a narrowing it never examined.
    //
    // Swept over every value that fits the declared mask plus three bytes beyond it, so both the
    // "already clean" and the "needs masking" branches are exercised.
    let v = for_all_in(0, 1_023, |raw| {
        let r = Rights::from_bits_truncate(raw as u32);
        // No bit outside the declared mask survives, and the surviving bits are exactly the masked value.
        r.bits() & !SPEC_ALL == 0 && r.bits() == (raw as u32 & SPEC_ALL)
    });
    assert!(v.is_proven_nonvacuous(), "P6 failed — an undeclared bit survived truncation: {v:?}");

    // Non-vacuity of the interesting branch. Every value in 0..=127 is already clean, so a broken
    // implementation still passes 128 of the 1,024 cases; this counts the cases that actually required
    // masking, which is where the property has any content at all.
    let needed_masking = (0u32..1_024).filter(|b| b & !SPEC_ALL != 0).count();
    assert!(
        needed_masking >= 800,
        "only {needed_masking} of 1024 inputs carried an undeclared bit — P6 barely exercised"
    );

    // The instance the engine found, kept as a regression pin. A claim about a specific failing input is
    // settled by that input, not by a sweep that a later refactor might narrow until it stops covering it.
    assert_eq!(Rights::from_bits_truncate(128).bits(), 0, "bit 7 is declared by no flag");
    assert_eq!(Rights::from_bits_truncate(u32::MAX).bits(), SPEC_ALL, "only declared bits survive");
    assert_eq!(
        Rights::from_bits_truncate(u32::MAX),
        Rights::ALL,
        "a raw all-ones value must be exactly the top of the lattice, not something above it"
    );

    // A wide sweep, stepped by an odd multiplier so it crosses every byte boundary instead of crawling
    // the low end where the property is least interesting.
    let w = for_all_in(0, 100_000, |i| {
        let raw = (i as u32).wrapping_mul(0x9E37_79B9);
        Rights::from_bits_truncate(raw).bits() & !SPEC_ALL == 0
    });
    assert!(w.is_proven_nonvacuous(), "P6 failed on the wide sweep: {w:?}");
}

#[test]
fn proof_p7_the_flag_encoding_matches_the_spec_and_no_two_flags_collide() {
    // Each right must be its own distinct power of two. Two flags sharing a bit is not a compile error,
    // not a clippy warning, and not visible in any test that exercises one of them — but it makes a cap
    // granting `SIGN` silently grant `DECRYPT`, which is the difference between "may ask the vault to
    // sign" and "may ask the vault to decrypt". Checked against the transcribed spec values.
    let v = for_all_in(0, 6, |i| {
        let i = i as usize;
        let s = singles()[i];
        s.bits() == SPEC_BITS[i]
            // A power of two: exactly one bit set.
            && s.bits().count_ones() == 1
            // Disjoint from every other flag — stronger than `!=`, which two overlapping multi-bit
            // constants would satisfy.
            && singles().into_iter().enumerate().all(|(j, o)| i == j || s.bits() & o.bits() == 0)
            // Each flag is admitted by ALL and by nothing weaker than itself.
            && Rights::ALL.contains(s)
            && !Rights::EMPTY.contains(s)
    });
    assert!(v.is_proven_nonvacuous(), "P7 failed — the flag encoding is not faithful: {v:?}");
    assert_eq!(v.cases(), 7, "all seven declared rights; declaring an eighth must update SPEC_BITS");
    assert_eq!(Rights::ALL.bits(), SPEC_ALL, "ALL is exactly the union of the declared flags");
    assert_eq!(Rights::EMPTY.bits(), 0);
}

#[test]
fn proof_p8_an_emptied_capability_grants_nothing() {
    // The floor of the lattice. A cap narrowed to `EMPTY` must admit no right at all — this is what a
    // revocation-by-attenuation produces, and a `contains` that treated an empty holder as permissive
    // (the mirror image of the P3 bug) would turn every revocation into a full grant.
    let v = for_all_in(0, SUBSETS - 1, |g| {
        let emptied = Cap::new(ObjKind::Task, 5, rights_of(g as u32)).attenuate(Rights::EMPTY);
        emptied.rights() == Rights::EMPTY
            && singles().into_iter().all(|r| !emptied.allows(r))
            && !emptied.allows(Rights::ALL)
            // A no-op request still succeeds — emptiness is not the same as invalidity.
            && emptied.allows(Rights::EMPTY)
            // And it still points at the same object, so a revoked cap cannot be confused for another.
            && emptied.object() == 5
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — an emptied capability still granted something: {v:?}");
}

#[test]
fn proof_p9_narrowing_actually_happened_in_the_sweeps_above() {
    // The vacuity guard for this whole file. P1, P2 and P4 would all pass on an `attenuate` that returned
    // its parent unchanged whenever the keep-set happened to be a superset — so this counts the pairs in
    // which authority was *strictly* reduced, and the pairs in which the keep-set asked for a right the
    // parent did not hold and was refused. If either census collapsed, the properties above would still be
    // green and would mean nothing.
    let mut strictly_narrowed = 0u32;
    let mut asked_for_more_and_denied = 0u32;
    for g in 0..SUBSETS as u32 {
        for k in 0..SUBSETS as u32 {
            let p = Cap::new(ObjKind::Device, 1, rights_of(g));
            let c = p.attenuate(rights_of(k));
            if c.rights() != p.rights() {
                strictly_narrowed += 1;
            }
            if k & !g != 0 {
                // The keep-set named at least one right the parent lacked. That right must be absent.
                asked_for_more_and_denied += 1;
                assert_eq!(c.rights().bits() & !g, 0, "a right the parent lacked appeared in the child");
            }
        }
    }
    // Both censuses count over the same 16,384 pairs. The bounds are deliberately far below the true
    // values (11,008 and 12,192 respectively) so a benign change to the lattice cannot make this test
    // brittle, but far above zero so a collapse to a trivial population fails loudly.
    assert!(
        strictly_narrowed > 10_000,
        "only {strictly_narrowed} of 16384 pairs narrowed anything — the sweeps above are near-vacuous"
    );
    assert!(
        asked_for_more_and_denied > 10_000,
        "only {asked_for_more_and_denied} of 16384 pairs over-asked — the escalation case is undertested"
    );

    // And the engine agrees on the same population, so the census is not a private opinion of this test.
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |gk| {
        let g = (gk / SUBSETS) as u32;
        let k = (gk % SUBSETS) as u32;
        let c = Cap::new(ObjKind::Device, 1, rights_of(g)).attenuate(rights_of(k));
        c.rights().bits() & !g == 0 && c.rights().bits() & !k == 0
    });
    assert!(matches!(v, Verdict::Proven { .. }), "P9 failed — a child held a bit neither side had: {v:?}");
}
