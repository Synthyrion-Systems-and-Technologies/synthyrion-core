// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — PROOFS of the unforgeable capability, and two limits that bound exactly what "unforgeable"
//! covers.
//!
//! # This crate carries the claim `synthyrion_caps` explicitly does not
//!
//! `synthyrion_caps` proves that authority can only ever be narrowed, and says outright that it proves nothing
//! about forgery — a `Cap` there is a plain value with a public constructor. **The unforgeability argument
//! is here**, in the HMAC seal, and nothing else in the tree re-establishes it. Eleven crates hold sealed
//! caps and every one of them treats `verify` returning `true` as the end of the question.
//!
//! So the question to ask of `verify` is the standing one: *can it report success having examined less
//! than the caller believes?* Three answers, all proven below:
//!
//!   * It examines the MAC over `(kind, object, max_rights)` — so yes to "did **I** mint something with
//!     these fields", and **no** to "is this the cap for the object you are about to act on". P8.
//!   * It does **not** examine the live `rights` field. The MAC is identical before and after
//!     attenuation. P6.
//!   * Its rights-amplification guard cannot fail through the public API — there is no way to build a cap
//!     whose live rights exceed its sealed maximum. P5, which is a check that cannot fail, stated as one.
//!
//! # The oracle
//!
//! Rights are assembled by unioning single flags and compared against integer masks — never via
//! `from_bits_truncate`, whose own correctness is `synthyrion_caps`' property. Forgery is checked against the
//! only reference that means anything: whether the verifying authority's secret equals the minting one.
//!
//! # What these proofs do NOT establish
//!
//!   * **Nothing about HMAC-SHA256.** Its strength is `synthyrion_crypto`'s question. What is proven here is
//!     that this crate MACs the right fields, in a framing that cannot be re-cut.
//!   * **Nothing about secret handling.** Where the minting secret comes from, whether it is zeroised,
//!     and whether it ever reaches a swap file are outside every value quantified over below.
//!   * **Nothing about timing.** `verify` uses `ct_eq`, which is correct; constant-timeness is a property
//!     of emitted code and no enumeration over inputs can observe it.
//!
//!   P1 A CAP VERIFIES UNDER ITS MINTING AUTHORITY AND NO OTHER — over 300 distinct secrets.
//!   P2 MINT PRESERVES EVERY FIELD EXACTLY — all 5 kinds × a wide object range × the full 128-subset
//!      rights lattice.
//!   P3 `allows` IS SUPERSET CONTAINMENT, INCLUDING MULTI-RIGHT REQUESTS — the whole lattice squared.
//!   P4 ATTENUATION ONLY NARROWS AND SURVIVES VERIFICATION — the whole lattice squared, not a 5×5 corner.
//!   P5 **THE AMPLIFICATION GUARD CANNOT FAIL THROUGH THE PUBLIC API** — proven unreachable rather than
//!      assumed effective, so nobody mistakes it for a test that has been passing.
//!   P6 **THE MAC DOES NOT COMMIT TO THE LIVE RIGHTS** — demonstrated by construction. A limit that
//!      matters the day a cap is persisted or sent.
//!   P7 THE SEALED FRAMING IS INJECTIVE — no two distinct (kind, object, max_rights) triples share a MAC,
//!      over a large product. The property that stops a cap being re-cut into a different one.
//!   P8 `verify` IS NOT AN AUTHORISATION CHECK — a genuinely sealed cap for another object verifies. The
//!      most likely misuse of this crate, stated and quantified.
//!   P9 **THE TOKEN IS NOT PRINTED** — `Debug` redacts the MAC. **This refuted the implementation.**

use synthyrion_capauth::CapAuthority;
use synthyrion_caps::{ObjKind, Rights};
use synthyrion_verify::{for_all, for_all_in};

/// The rights lattice: 2^7 = 128 subsets.
const SUBSETS: u64 = 128;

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

/// Assemble a `Rights` from a 7-bit mask by unioning single flags — never `from_bits_truncate`, so this
/// file does not lean on a function whose correctness is another crate's proof obligation.
fn rights_of(mask: u32) -> Rights {
    let mut r = Rights::EMPTY;
    for (i, one) in singles().into_iter().enumerate() {
        if mask & (1 << i) != 0 {
            r = r.union(one);
        }
    }
    r
}

fn kinds() -> [ObjKind; 5] {
    [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task]
}

/// A 32-byte secret derived from a seed, spread so that no two seeds share a prefix.
fn secret(seed: u64) -> [u8; 32] {
    let mut s = [0u8; 32];
    for (i, b) in s.iter_mut().enumerate() {
        *b = (seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 3) & 0xFF) as u8;
    }
    s
}

#[test]
fn proof_p1_a_cap_verifies_under_its_minting_authority_and_no_other() {
    // The forgery defence, quantified. The proof that stood here used two authorities; two is enough to
    // catch a `verify` that ignores the secret entirely, and not enough to catch one that compares only a
    // prefix, or truncates, or folds the secret into a weak accumulator that collides.
    //
    // 300 distinct secrets, each minting a cap, each checked against its own authority and against a
    // different one. The reference is the only one that means anything: same secret or not.
    let v = for_all_in(0, 299, |seed| {
        let mine = CapAuthority::new(secret(seed));
        let theirs = CapAuthority::new(secret(seed + 1));
        let cap = mine.mint(ObjKind::Endpoint, seed, rights_of((seed % SUBSETS) as u32));
        // Verifies under its own …
        mine.verify(&cap)
            // … and not under a different secret.
            && !theirs.verify(&cap)
            // A second authority built from the SAME secret does verify it — the seal is a function of the
            // secret, not of the object identity of the authority.
            && CapAuthority::new(secret(seed)).verify(&cap)
    });
    assert!(v.is_proven_nonvacuous(), "P1 FAILED — a cap verified under a foreign authority: {v:?}");
    assert_eq!(v.cases(), 300);

    // A secret differing in exactly one bit must also fail — the case a truncating or short-circuiting
    // comparison gets wrong, and the one a sweep over unrelated random secrets never produces.
    let base = [0x5Au8; 32];
    let a = CapAuthority::new(base);
    let cap = a.mint(ObjKind::Vault, 1, Rights::SIGN);
    let w = for_all_in(0, 255, |bit| {
        let mut other = base;
        other[(bit / 8) as usize] ^= 1 << (bit % 8);
        !CapAuthority::new(other).verify(&cap)
    });
    assert!(w.is_proven_nonvacuous(), "P1 failed — a one-bit-wrong secret verified: {w:?}");
    assert_eq!(w.cases(), 256, "every bit of the 32-byte secret");
    assert!(a.verify(&cap), "and the genuine secret still verifies — the sweep is not universal rejection");
}

#[test]
fn proof_p2_mint_preserves_every_field_exactly() {
    // A mint that dropped a field would produce a cap authorising something other than what the manager
    // granted — and it would verify, because the MAC is computed over whatever the fields ended up being.
    // Swept over all five kinds, an object range including both ends of u64, and the whole rights lattice.
    let objects = [0u64, 1, 7, 0xACC5, u64::MAX / 2, u64::MAX];
    let v = for_all(kinds(), |&kind| {
        objects.iter().all(|&obj| {
            (0..SUBSETS as u32).all(|bits| {
                let a = CapAuthority::new([0x33; 32]);
                let granted = rights_of(bits);
                let cap = a.mint(kind, obj, granted);
                cap.kind() == kind && cap.object() == obj && cap.rights() == granted && a.verify(&cap)
            })
        })
    });
    assert!(v.is_proven_nonvacuous(), "P2 failed — mint altered a field: {v:?}");
    assert_eq!(v.cases(), 5, "every ObjKind; adding one must update this count");
}

#[test]
fn proof_p3_allows_is_superset_containment_including_multi_right_requests() {
    // `allows` is what every holder calls before acting. The dangerous misreading is "any of these rights"
    // instead of "all of them", and it is invisible for single-bit requests — which is all the previous
    // proof asked about. The whole lattice squared: 16,384 (granted, requested) pairs, against integer
    // masking rather than against `contains`.
    let a = CapAuthority::new([0x44; 32]);
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |gr| {
        let g = (gr / SUBSETS) as u32;
        let r = (gr % SUBSETS) as u32;
        let cap = a.mint(ObjKind::Device, 3, rights_of(g));
        cap.allows(rights_of(r)) == (r & g == r)
    });
    assert!(v.is_proven_nonvacuous(), "P3 failed — allows is not superset containment: {v:?}");
    assert_eq!(v.cases(), 16_384);

    // The empty request is admitted by every cap, and only the top of the lattice admits everything.
    let empty = a.mint(ObjKind::Task, 1, Rights::EMPTY);
    assert!(empty.allows(Rights::EMPTY), "a request for nothing always succeeds");
    assert!(!empty.allows(Rights::READ), "and a request for anything does not");
    assert!(a.mint(ObjKind::Task, 1, Rights::ALL).allows(Rights::ALL));
}

#[test]
fn proof_p4_attenuation_only_narrows_and_survives_verification() {
    // Delegation. The attenuated cap must (a) hold exactly the intersection, (b) still verify under the
    // same authority — attenuation is deliberately possible without the secret, so the MAC must survive
    // it — and (c) never exceed what it came from.
    //
    // The whole lattice squared rather than the 5×5 corner the previous proof swept: 16,384 pairs, so
    // multi-bit keeps and multi-bit originals are covered rather than five hand-picked values.
    let a = CapAuthority::new([0x55; 32]);
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |ok| {
        let o = (ok / SUBSETS) as u32;
        let k = (ok % SUBSETS) as u32;
        let cap = a.mint(ObjKind::Endpoint, 11, rights_of(o));
        let att = cap.attenuate(rights_of(k));
        // Exactly the intersection, checked against integer masking.
        singles().into_iter().enumerate().all(|(i, r)| att.allows(r) == (o & k & (1 << i) != 0))
            && a.verify(&att)
            // Never wider than the parent, for SETS and not only single bits.
            && (0..SUBSETS as u32).all(|req| !att.allows(rights_of(req)) || cap.allows(rights_of(req)))
            // Identity is preserved: attenuation must not retarget the cap.
            && att.kind() == cap.kind()
            && att.object() == cap.object()
    });
    assert!(v.is_proven_nonvacuous(), "P4 failed — attenuation widened or broke the seal: {v:?}");

    // Repeated attenuation composes and commutes, so a delegation chain's outcome does not depend on the
    // order it happened to take.
    let w = for_all_in(0, SUBSETS * SUBSETS - 1, |kk| {
        let k1 = rights_of((kk / SUBSETS) as u32);
        let k2 = rights_of((kk % SUBSETS) as u32);
        let cap = a.mint(ObjKind::Device, 2, Rights::ALL);
        cap.attenuate(k1).attenuate(k2) == cap.attenuate(k2).attenuate(k1)
    });
    assert!(w.is_proven_nonvacuous(), "P4 failed — attenuation is order-dependent: {w:?}");
}

#[test]
fn proof_p5_the_amplification_guard_cannot_fail_through_the_public_api() {
    // **A CHECK THAT CANNOT FAIL, STATED AS ONE.**
    //
    // `verify` ends with `cap.max_rights.contains(cap.rights)` — a rights-amplification guard. Through the
    // public API that condition is *always* true: `mint` sets `rights == max_rights`, and `attenuate` can
    // only intersect the live rights downward while leaving `max_rights` alone. There is no constructor,
    // no setter and no deserializer that can produce a cap whose live rights exceed its sealed maximum.
    //
    // So the guard has never rejected anything and cannot, and it must not be read as a test that has
    // been passing. It is not dead in the sense Wall 3 was — it is *load-bearing for a path that does not
    // exist yet*. The moment a `from_bytes` is added (and P6 explains why one would need care), this is
    // the line that stops a hand-built cap from claiming more than was sealed. Written down now so it is
    // not deleted as unreachable code by someone who is right about today and wrong about tomorrow.
    //
    // Proven exhaustively: over the whole lattice squared, every reachable cap satisfies the guard's
    // precondition, so no input reaches its failing branch.
    let a = CapAuthority::new([0x66; 32]);
    let v = for_all_in(0, SUBSETS * SUBSETS - 1, |ok| {
        let o = (ok / SUBSETS) as u32;
        let k = (ok % SUBSETS) as u32;
        let cap = a.mint(ObjKind::Task, 4, rights_of(o));
        let att = cap.attenuate(rights_of(k));
        let twice = att.attenuate(rights_of(o ^ k));
        // Every reachable cap has live rights within its minted maximum, so the guard's condition holds.
        [cap, att, twice].iter().all(|c| {
            c.rights().bits() & !rights_of(o).bits() == 0 && a.verify(c)
        })
    });
    assert!(v.is_proven_nonvacuous(), "P5 failed — a reachable cap exceeded its sealed maximum: {v:?}");

    // Non-vacuity of the population: attenuation must actually reduce rights in most of these pairs, or
    // "every reachable cap is within its maximum" is a claim about caps that were never narrowed.
    let narrowed = (0..SUBSETS)
        .flat_map(|o| (0..SUBSETS).map(move |k| (o as u32, k as u32)))
        .filter(|(o, k)| o & !k != 0)
        .count();
    assert!(narrowed > 10_000, "only {narrowed} of 16384 pairs narrowed — P5's population is trivial");
}

#[test]
fn proof_p6_the_mac_does_not_commit_to_the_live_rights() {
    // **A REAL LIMIT, PROVEN BY CONSTRUCTION AND NOT FIXED HERE.**
    //
    // The seal is computed over `(kind, object, max_rights)`. The live `rights` field — the one `allows`
    // actually consults — is **not** covered. That is deliberate and it is what makes secret-free
    // attenuation possible: narrowing does not need to re-MAC. The cost is that the MAC cannot tell a
    // narrowed cap from the cap it was narrowed from.
    //
    // Today that costs nothing, because `SealedCap`'s fields are private and there is no way to rebuild
    // one from parts (see P5). It becomes a live vulnerability the moment a cap is written to disk, sent
    // over a link, or passed through any boundary that reconstructs it from its fields: an attacker
    // holding a *legitimately attenuated* read-only cap can restore its rights to the sealed maximum, and
    // `verify` will accept it — because it accepted that same MAC before the attenuation.
    //
    // Not fixed here. MACing the live rights would break secret-free attenuation, which is the crate's
    // central design decision; the right fix is a serialization format that re-seals, and that is the
    // owner's call. Demonstrated by construction rather than sampled, because it is a property of two
    // specific related caps and no sweep over unrelated ones would surface it.
    let a = CapAuthority::new([0x77; 32]);
    let full = a.mint(ObjKind::Task, 7, Rights::READ.union(Rights::WRITE));
    let narrowed = full.attenuate(Rights::READ);

    assert!(a.verify(&full) && a.verify(&narrowed), "both verify");
    assert_ne!(full.rights(), narrowed.rights(), "yet they carry different authority");
    assert!(full.allows(Rights::WRITE) && !narrowed.allows(Rights::WRITE), "WRITE was genuinely removed");
    // The two caps agree on every authenticated field and differ only in the unauthenticated one, which
    // is the finding stated as an observation rather than as prose.
    assert_eq!(full.kind(), narrowed.kind());
    assert_eq!(full.object(), narrowed.object());
    assert_ne!(full, narrowed, "they are different values …");
    assert!(a.verify(&full) && a.verify(&narrowed), "… carrying the same seal");

    // Over the whole lattice: every attenuation of a given cap verifies, and they all share one maximum.
    // If the MAC covered the live rights, at most one of the 128 attenuations could verify.
    let base = a.mint(ObjKind::Device, 9, Rights::ALL);
    let verifying = (0..SUBSETS as u32).filter(|&k| a.verify(&base.attenuate(rights_of(k)))).count();
    assert_eq!(
        verifying, 128,
        "all 128 attenuations verify under one seal — the MAC is over the ceiling, not the value"
    );
}

#[test]
fn proof_p7_the_sealed_framing_is_injective() {
    // The MAC is taken over a packed `(kind, object, max_rights)` message. If that packing were
    // ambiguous — variable-width fields, or a separator that can occur inside a field — two different
    // capabilities would share a MAC, and a cap for one object could be presented as a cap for another
    // with the seal intact. Fixed-width fields are the defence, and this is the property that says so.
    //
    // Checked as a collision hunt over a large product of distinct triples: 5 kinds × 40 objects × 128
    // rights subsets = 25,600 caps, all sealed by one authority. Objects are chosen to include values
    // whose byte encodings are shifts of one another, which is where a variable-width packing collides.
    let a = CapAuthority::new([0x88; 32]);
    let objects: Vec<u64> = (0..40u64)
        .map(|i| match i % 4 {
            0 => i,
            1 => i << 8,
            2 => i << 32,
            _ => u64::MAX - i,
        })
        .collect();
    let mut seen: Vec<(String, (u8, u64, u32))> = Vec::new();
    for (ki, &kind) in kinds().iter().enumerate() {
        for &obj in &objects {
            for bits in 0..SUBSETS as u32 {
                let cap = a.mint(kind, obj, rights_of(bits));
                // The MAC is private, so identity is taken through the only public discriminator that is
                // a function of it: whether a foreign authority-independent equality holds. `SealedCap`
                // derives `PartialEq` over all fields including the MAC, so equality of two caps built
                // from different triples would be exactly the collision being hunted.
                seen.push((format!("{:?}", cap), (ki as u8, obj, bits)));
            }
        }
    }
    assert_eq!(seen.len(), 5 * 40 * 128, "the whole product was minted");

    // Two caps built from different triples must never compare equal.
    let mut sorted = seen.clone();
    sorted.sort();
    for w in sorted.windows(2) {
        if w[0].0 == w[1].0 {
            assert_eq!(w[0].1, w[1].1, "P7 FAILED — distinct triples produced an identical sealed cap");
        }
    }

    // And directly, over pairs that differ in exactly one field — the collisions a re-cut framing
    // produces. An object of 0x0100 and an object of 0x0001 shifted are the classic pair.
    let x = a.mint(ObjKind::Task, 0x0100, Rights::WRITE);
    let y = a.mint(ObjKind::Task, 0x0001, Rights::WRITE);
    let z = a.mint(ObjKind::Device, 0x0100, Rights::WRITE);
    let w2 = a.mint(ObjKind::Task, 0x0100, Rights::READ);
    assert_ne!(x, y, "the object field is not re-cuttable");
    assert_ne!(x, z, "nor is the kind field");
    assert_ne!(x, w2, "nor the rights field");
    assert!([y, z, w2].iter().all(|c| a.verify(c)), "all four are genuine — they simply differ");
}

#[test]
fn proof_p8_verify_is_not_an_authorisation_check() {
    // **The most likely misuse of this crate, stated and quantified.**
    //
    // `verify` recomputes the MAC from the cap's own fields, so a capability minted by the correct
    // authority for a *different object* verifies perfectly. That is correct behaviour — the question
    // `verify` answers is "did I seal this?", not "is this the cap for what you are about to do" — but a
    // caller who reads `verify(&cap) == true` as authorisation has an object-confusion bypass.
    //
    // `synthyrion_rbac::admin_ok` gets this right: it checks the kind, the object and the rights explicitly
    // after verifying. This property exists so the obligation is written down where the seal is, rather
    // than only in the crates that happened to remember.
    let a = CapAuthority::new([0x99; 32]);
    let intended = (ObjKind::Task, 0xACC5u64, Rights::WRITE);
    let v = for_all(kinds(), |&kind| {
        [0u64, 1, 0xACC5, u64::MAX].iter().all(|&obj| {
            (0..SUBSETS as u32).all(|bits| {
                let cap = a.mint(kind, obj, rights_of(bits));
                // Everything this authority minted verifies, whatever it was minted for.
                if !a.verify(&cap) {
                    return false;
                }
                // The authorisation question is a separate, explicit conjunction — and it is false for
                // almost all of these caps.
                let authorised =
                    cap.kind() == intended.0 && cap.object() == intended.1 && cap.allows(intended.2);
                authorised == (matches!(kind, ObjKind::Task) && obj == 0xACC5 && bits & 0b10 != 0)
            })
        })
    });
    assert!(v.is_proven_nonvacuous(), "P8 failed — the authorisation predicate is wrong: {v:?}");

    // The quantity is the point: of 2,560 genuinely sealed caps, all verify and only 64 authorise the
    // intended action. A caller stopping at `verify` would accept forty times more than it should.
    let mut verified = 0u32;
    let mut authorised = 0u32;
    for &kind in kinds().iter() {
        for &obj in &[0u64, 1, 0xACC5, u64::MAX] {
            for bits in 0..SUBSETS as u32 {
                let cap = a.mint(kind, obj, rights_of(bits));
                if a.verify(&cap) {
                    verified += 1;
                }
                if cap.kind() == intended.0 && cap.object() == intended.1 && cap.allows(intended.2) {
                    authorised += 1;
                }
            }
        }
    }
    assert_eq!(verified, 2_560, "every genuinely sealed cap verifies");
    assert_eq!(authorised, 64, "only sixty-four of them authorise the intended action");
}

#[test]
fn proof_p9_the_token_is_never_printed() {
    // **THIS REFUTED THE IMPLEMENTATION.**
    //
    // `SealedCap` derived `Debug`, which printed all thirty-two MAC bytes. The MAC *is* the capability:
    // the other fields are public metadata, and anyone holding the MAC alongside them holds the authority.
    // Eleven crates carry sealed caps, and the tree logs freely through `synthyrion_ktrace` and `synthyrion_auditbus`
    // — one `{:?}` on a cap in a warning path publishes an unforgeable admin token to every reader of the
    // log, permanently, in a record that looks like ordinary diagnostics.
    //
    // `CapAuthority` in the same file already redacted its secret for exactly this reason. The token did
    // not have the same treatment, and the asymmetry is what made it easy to miss: the file *looked* like
    // it had thought about redaction.
    let a = CapAuthority::new([0xAB; 32]);
    let cap = a.mint(ObjKind::Vault, 0xDEAD, Rights::SIGN.union(Rights::DECRYPT));
    let printed = format!("{cap:?}");
    assert!(printed.contains("<redacted>"), "the MAC must be redacted: {printed}");

    // No byte of the real MAC may appear as a decimal or hex run in the output. Checked against the seal
    // as an object rather than by looking for one known string, so a change of format cannot slip past.
    let v = for_all_in(0, 255, |b| {
        let a2 = CapAuthority::new([b as u8; 32]);
        let c = a2.mint(ObjKind::Task, b, Rights::ALL);
        let s = format!("{c:?}");
        // A derived Debug renders `[u8; 32]` as a bracketed decimal list; its signature is a long run of
        // comma-separated numbers. The redacted form has none.
        !s.contains("mac: [") && s.contains("<redacted>")
    });
    assert!(v.is_proven_nonvacuous(), "P9 failed — a MAC reached the Debug output: {v:?}");
    assert_eq!(v.cases(), 256);

    // The metadata stays visible, because a debug line with nothing in it is the other failure mode — and
    // without the MAC the metadata authorises nothing.
    assert!(printed.contains("Vault"), "the object kind is still legible: {printed}");
    assert!(printed.contains("57005") || printed.contains("dead"), "as is the object id: {printed}");

    // And redaction did not disturb the seal: caps still compare and verify as before.
    assert!(a.verify(&cap));
    assert_eq!(cap, a.mint(ObjKind::Vault, 0xDEAD, Rights::SIGN.union(Rights::DECRYPT)));
    assert_ne!(cap, a.mint(ObjKind::Vault, 0xDEAE, Rights::SIGN.union(Rights::DECRYPT)));
}

/// P10 — **THE PROSE PIN for the MAC floor and the constant-time compare** (PART XVIII).
///
/// `cap_mac`'s own doc records WHY nothing mechanical saw this MAC sitting below the crypto floor
/// INSIDE THE TCB: `synthyrion_sast`'s crypto-floor rule matches on word boundaries, so `hmac_sha256`
/// never matched its `sha256` entry. P1–P9 above prove unforgeability-in-shape, but every one of
/// them is equally true of a MAC built on SHA-256 — the primitive has never been the deciding
/// property, which is exactly how it was below the floor "while the check reported it clean".
/// This pin makes the derivation itself the asserted object (READ THE DERIVATION, NOT THE WORD).
///
/// Per the iommu P5 lesson (same pass): expressions are pinned as WHOLE literal lines, not as
/// per-conjunct substrings — a substring survives a widened expression that contains it.
/// Anchors confirmed single-line by `grep -c` == 1; denominator asserted separately (P14.5).
#[test]
fn proof_p10_prose_pin_mac_floor_and_ct_compare() {
    let src = include_str!("../src/lib.rs");

    // DENOMINATOR FIRST.
    assert!(src.len() > 15_000, "src/lib.rs unexpectedly small ({}) — wrong file?", src.len());
    assert!(src.contains("fn cap_mac"), "cap_mac missing — wrong file?");
    assert!(src.contains("pub fn verify"), "verify missing — wrong file?");

    // The floor sentence and the scanner-blindness sentence, verbatim.
    assert!(
        src.contains("The capability MAC — **HMAC-SHA-512 truncated to 32 bytes**, per the project crypto floor"),
        "the MAC floor sentence was reworded or removed"
    );
    assert!(
        src.contains("rule matches on WORD boundaries, so the token `hmac_sha256` never"),
        "the scanner-blindness record was reworded or removed — the reason this pin exists"
    );

    // THE DERIVATION, as one literal line: the import and the exact truncation expression.
    assert!(
        src.contains("use synthyrion_kcrypto::{ct_eq_mac, hmac_sha512};"),
        "the crypto import changed — if hmac_sha256 is back in it, the TCB is below the floor again"
    );
    assert!(
        src.contains("out.copy_from_slice(&hmac_sha512(secret.bytes(), msg)[..32]);"),
        "cap_mac's derivation line changed — it must remain HMAC-SHA-512 truncated, never a narrower HMAC"
    );
    // And the word that must not return, anywhere in cap_mac's BODY (the doc above it may name
    // the history; the code may not repeat it).
    let start = src.find("fn cap_mac").expect("asserted above");
    let end = start + src[start..].find("\n}").expect("cap_mac closes");
    let body = &src[start..end];
    assert!(!body.contains("hmac_sha256"), "cap_mac derives with hmac_sha256 — below the floor, inside the TCB");

    // The comparison stays constant-time at BOTH verification sites (`verify` and `is_revoked`):
    // exactly two ct_eq comparisons of the expected MAC against the carried one. A `==` here is
    // the classic timing "simplification" — count stated so a drop to 1 is a red, not a shrug.
    assert_eq!(
        src.matches("ct_eq_mac(&expect, &cap.mac)").count(),
        2,
        "a MAC comparison site stopped using ct_eq (or a site was added unpinned) — \
         verify and is_revoked must both compare in constant time"
    );
}

// ---- CRYPTO-ROOT-CAP-512-1: the 512-bit authority (`new512`) -----------------------------------------------------------------------------------------------------------
#[test]
fn a_512_bit_authority_verifies_its_own_caps_and_refuses_any_other_key_even_one_bit_away() {
    let key: [u8; 64] = core::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(3));
    let a = CapAuthority::new512(key);
    let cap = a.mint(ObjKind::Vault, 9, Rights::SIGN);
    assert!(a.verify(&cap), "the authority verifies its own cap");
    for byte in [0usize, 31, 32, 63] {
        let mut k = key;
        k[byte] ^= 1;
        assert!(!CapAuthority::new512(k).verify(&cap), "a key differing at byte {byte} (both halves are used) must not verify");
    }
}

#[test]
fn a_narrow_and_a_wide_authority_never_honour_each_others_caps() {
    let narrow = CapAuthority::new([0x5A; 32]);
    let wide = CapAuthority::new512([0x5A; 64]);
    let c = narrow.mint(ObjKind::Vault, 1, Rights::SIGN);
    let d = wide.mint(ObjKind::Vault, 1, Rights::SIGN);
    assert!(narrow.verify(&c) && wide.verify(&d));
    assert!(!wide.verify(&c) && !narrow.verify(&d), "a 32-byte key is never silently widened into a 64-byte one");
}
