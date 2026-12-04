// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `synthyrion_capauth` + `synthyrion_caps` + `synthyrion_crypto` — the unforgeability property that closes
//! the audit's Cap-forgery finding. The seal is an HMAC (crypto) over (kind, object, max-rights) with the
//! authority's secret; a cap minted by one authority must NOT verify under another, and a bit-flipped cap
//! must not verify at all. Composes the capability model with the keyed-hash primitive that secures it.

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;
use synthyrion_crypto::sha512::sha512_32;

#[test]
fn a_cap_is_unforgeable_across_authorities() {
    let real = CapAuthority::new(sha512_32(b"kernel-cap-secret"));
    let attacker = CapAuthority::new(sha512_32(b"attacker-guess"));

    let cap = real.mint(ObjKind::Vault, 7, Rights::SIGN);
    assert!(real.verify(&cap), "the issuing authority verifies its own cap");
    assert!(!attacker.verify(&cap), "a different authority cannot verify it (no shared secret)");

    // An attacker minting under their own secret cannot pass the real authority's check.
    let forged = attacker.mint(ObjKind::Vault, 7, Rights::SIGN);
    assert!(!real.verify(&forged), "a cap forged under the wrong secret is rejected");
}

// ─── T3 NEGATIVE HALF — a REFUSED check must not move the authority's own state ──────────────────────
//
// `synthyrion_capauth`'s T2 negative half is already strong: a 16,384-cell rights lattice, a 16,384-cell
// attenuation grid, all 256 single-bit foreign secrets refused BY NAME, and revocation proved to bite
// exactly one epoch slot. Everything there reads the RETURN VALUE of `verify`.
//
// What no test anywhere reads is the state the authority carries ACROSS those calls. Counted over
// all 16 tests under `tests/`: `verify_monitored`, `note_use`, `monitor_state`, `monitor_violations`,
// `generation()` and `object_epoch()` appear in **0 of 16**. They are exercised only by the crate's
// own inline unit tests, and never once after a REFUSAL.
//
// That matters here more than anywhere else in this crate, because the crate's own doc makes the
// claim explicitly: *"emitting [CHECK] for a failed check would move the monitor to `authorised` on
// the strength of a cap that was refused, which would let a subsequent USE look legal. A refused
// check emits nothing."* That is a composed claim — capauth's monitor plus synthyrion_rv's automaton — and
// nothing in the tree tests it. A `verify_monitored` that returns `false` while advancing the
// monitor is a refusal that is correct in its answer and catastrophic in its effect: the very next
// `note_use` records NO violation, and the use-before-check property is silently gone.
//
// WD-13.6 REDUNDANCY, identified in advance and NOT probed: the MAC/generation/epoch conjuncts in
// `verify` are already killed by connection.rs's 256-bit foreign-secret sweep and its slot-scoped
// revocation complement. Probing them proves nothing about this file.

use synthyrion_capauth::OBJECT_EPOCH_SLOTS;

/// The authority's whole observable cross-call state, in a fixed test-controlled order.
fn authority_state(a: &CapAuthority) -> (u32, u64, Vec<u32>, Vec<u8>) {
    let epochs: Vec<u32> = (0..OBJECT_EPOCH_SLOTS as u64).map(|o| a.object_epoch(o)).collect();
    let monitors: Vec<u8> = (0..OBJECT_EPOCH_SLOTS as u64).map(|o| a.monitor_state(o)).collect();
    (a.generation(), a.monitor_violations(), epochs, monitors)
}

#[test]
fn a_refused_check_never_advances_the_monitor_or_the_epoch_table() {
    let mut real = CapAuthority::new(sha512_32(b"kernel-cap-secret"));
    let attacker = CapAuthority::new(sha512_32(b"attacker-guess"));
    const OBJ: u64 = 7;

    // Baseline: nothing has been checked, so every slot is `unchecked` and no violation is recorded.
    // Asserted explicitly — a monitor already sitting at `authorised` would make the whole test vacuous.
    let before = authority_state(&real);
    assert_eq!(before.0, 0, "generation starts at 0");
    assert_eq!(before.1, 0, "no violations yet");
    assert_eq!(before.3.len(), OBJECT_EPOCH_SLOTS, "the denominator is stated, not assumed");
    assert!(before.3.iter().all(|&s| s == 0), "every monitor slot must start `unchecked`");

    // THE BATTERY — every refusal route reachable through the public API, each asserted to refuse
    // AND asserted to refuse THROUGH THE MONITORED ENTRY POINT, which is the one that can mutate.
    let foreign = attacker.mint(ObjKind::Vault, OBJ, Rights::SIGN);
    let foreign_other_obj = attacker.mint(ObjKind::Memory, OBJ + 1, Rights::READ);
    let genuine_then_revoked = real.mint(ObjKind::Vault, OBJ, Rights::SIGN);
    real.revoke_object(OBJ);
    let epochs_after_revoke = authority_state(&real);

    let mut accepted: Vec<&str> = Vec::new();
    for (what, cap) in [
        ("foreign-secret cap for the target object", &foreign),
        ("foreign-secret cap for a different object", &foreign_other_obj),
        ("authentic but REVOKED cap", &genuine_then_revoked),
    ] {
        if real.verify_monitored(cap) {
            accepted.push(what);
        }
    }
    assert!(accepted.is_empty(), "verify_monitored ACCEPTED: {accepted:?}");

    // THE WHOLE-GROUP ORACLE — the authority's own state, compared against the post-revocation
    // baseline slot by slot. `revoke_object` is a LEGITIMATE mutation, so it is the reference point;
    // anything the three REFUSALS moved on top of it is the finding.
    let after = authority_state(&real);
    let mut moved: Vec<(u64, u8, u8)> = Vec::new();
    for slot in 0..OBJECT_EPOCH_SLOTS {
        if after.3[slot] != epochs_after_revoke.3[slot] {
            moved.push((slot as u64, epochs_after_revoke.3[slot], after.3[slot]));
        }
    }
    assert!(moved.is_empty(), "a REFUSED check moved a monitor slot — (slot, was, now): {moved:?}");
    let mut epoch_moved: Vec<(u64, u32, u32)> = Vec::new();
    for slot in 0..OBJECT_EPOCH_SLOTS {
        if after.2[slot] != epochs_after_revoke.2[slot] {
            epoch_moved.push((slot as u64, epochs_after_revoke.2[slot], after.2[slot]));
        }
    }
    assert!(epoch_moved.is_empty(), "a REFUSED check moved an epoch — (slot, was, now): {epoch_moved:?}");
    assert_eq!(after.0, epochs_after_revoke.0, "a refused check bumped the global generation");
    assert_eq!(after.1, epochs_after_revoke.1, "a refused check recorded a violation of its own");

    // AND THE CONSEQUENCE — the reason the state matters. Because the refusals emitted nothing, the
    // monitor is still `unchecked`, so a USE that follows them IS caught as use-without-check. This
    // is the assertion a monitor advanced by a refusal would silently turn green.
    assert_eq!(real.monitor_state(OBJ), 0, "the refusals left the slot `unchecked`");
    assert!(
        real.note_use(&genuine_then_revoked).is_err(),
        "a USE after only REFUSED checks must be a violation — otherwise a refused check authorised it"
    );
    assert_eq!(real.monitor_violations(), 1, "and the violation is counted exactly once");

    // ALIVENESS — an authority that refused everything and monitored nothing passes all of the above.
    // A GENUINE cap minted after the revocation must verify, must advance the monitor to `authorised`,
    // and the use that follows it must NOT be a violation.
    let fresh = real.mint(ObjKind::Vault, OBJ, Rights::SIGN);
    assert!(real.verify_monitored(&fresh), "a freshly minted cap must still verify");
    assert_eq!(real.monitor_state(OBJ), 1, "a SUCCESSFUL check must advance the monitor to `authorised`");
    assert!(real.note_use(&fresh).is_ok(), "a checked use must not be a violation");
    assert_eq!(real.monitor_violations(), 1, "and no new violation was recorded");
}
