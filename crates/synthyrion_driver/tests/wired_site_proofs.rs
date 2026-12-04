// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The wired call site actually feeds the `driver_lifecycle` monitor.**
//!
//! `synthyrion_rv`'s own `tests/embed_proofs.rs` and `synthyrion_rvctl selfcheck` prove the *table* is correct
//! and can refuse. Neither says anything about whether any running code ever steps it. That is the
//! whole distinction this file exists to close: before this commit, `SPEC_DRIVER_LIFECYCLE` had
//! **zero producers** — a correct automaton that nothing called, recorded as RT-25. A monitor that is
//! wired but never steps is strictly worse than no monitor, because it looks live on a dashboard.
//!
//! These proofs drive the **real `DriverRegistry` API** — `register` / `grant` / `revoke_all` — and
//! then check the monitor moved. Nothing is stubbed and nothing is reproduced verbatim from the
//! source: unlike the `kbd_handler` case, where the emit site is a bare `extern "C"` interrupt entry
//! that no test can call, this producer is ordinary safe Rust with an owner, so the proofs exercise
//! the shipped functions themselves. If the emits are deleted from `src/lib.rs`, these fail.
//!
//! Every proof below was confirmed able to FAIL — the induced-failure runs and their exact output are
//! recorded in `SYNTHYRION_VALIDATOR_COMPLETION_PLAN.md`.

use synthyrion_driver::{DriverId, DriverRegistry, GrantError, Resource};

// ── D1 — the wiring is live: real API calls move the monitor ─────────────────────────────────────

/// THE load-bearing proof. If `register`/`grant`/`revoke_all` stop emitting, this fails.
#[test]
fn proof_d1_the_wired_registry_feeds_the_monitor() {
    let mut reg = DriverRegistry::new();

    // ── D1.1 `register` emits PROBE — the driver is `live`, not `unprobed` ───────────────────────
    // If `register` emitted nothing, the monitor would still read `unprobed` here. That is the exact
    // "wired but inert" state, and this assertion is what detects it.
    let a = reg.register("rtl8168");
    assert_eq!(
        reg.lifecycle_state(a),
        Some("live"),
        "REGISTER DID NOT EMIT PROBE — the monitor is inert, not live"
    );
    assert_eq!(reg.lifecycle_violations(a), Some(0), "a fresh registration must be clean");

    // ── D1.2 `grant` emits OP and stays `live` ───────────────────────────────────────────────────
    let win = Resource::Mmio { base: 0xF000_0000, len: 0x1_0000 };
    assert_eq!(reg.grant(a, win), Ok(()));
    assert_eq!(reg.grant(a, Resource::Irq(11)), Ok(()));
    assert_eq!(reg.lifecycle_state(a), Some("live"), "ops must self-loop in `live`");
    assert_eq!(
        reg.lifecycle_violations(a),
        Some(0),
        "ordinary grants to a registered driver must NOT report a violation"
    );

    // ── D1.3 `revoke_all` emits REMOVE — the terminal state is actually reached ──────────────────
    // Without this the "never driven after removal" half of the spec would be unreachable, and a
    // state a monitor can never enter is a rule it can never enforce.
    reg.revoke_all(a);
    assert_eq!(
        reg.lifecycle_state(a),
        Some("removed"),
        "REVOKE_ALL DID NOT EMIT REMOVE — the terminal state is unreachable and half the spec is dead"
    );
    assert_eq!(reg.lifecycle_violations(a), Some(0), "an orderly teardown is not a violation");
}

// ── D2 — the induced violation, at the WIRED site, through the real API ──────────────────────────

/// **Use-after-teardown is CAUGHT** — the fault `SPEC_DRIVER_LIFECYCLE` names and that this crate
/// could not previously detect.
///
/// `revoke_all` clears the grant list; a later `grant` then simply succeeds and silently resurrects a
/// driver that was torn down. The registry's own return value cannot express this — it is `Ok(())`,
/// because the resource genuinely is free. The monitor is the only thing in the system that says the
/// ordering was wrong.
#[test]
fn proof_d2_granting_to_a_removed_driver_is_caught_at_the_wired_site() {
    let mut reg = DriverRegistry::new();
    let a = reg.register("nic");
    let win = Resource::Mmio { base: 0xE000_0000, len: 0x1000 };
    assert_eq!(reg.grant(a, win), Ok(()));
    reg.revoke_all(a);
    assert_eq!(reg.lifecycle_violations(a), Some(0), "clean up to here");

    // The use-after-teardown. Note the registry still returns Ok — the grant SUCCEEDS. That is
    // precisely why a runtime monitor is needed: the ordering fault is invisible in the return type.
    let outcome = reg.grant(a, win);
    assert_eq!(outcome, Ok(()), "the grant itself still succeeds — the API cannot see the fault");

    assert_eq!(
        reg.lifecycle_violations(a),
        Some(1),
        "THE WIRED MONITOR DID NOT CATCH USE-AFTER-TEARDOWN — it is live in name only"
    );
    assert_eq!(reg.total_lifecycle_violations(), 1, "the registry-wide verdict must agree");
    // It stays in `removed`: the violating event is refused, not applied, so the automaton does not
    // wander into a state the trace never justified.
    assert_eq!(reg.lifecycle_state(a), Some("removed"));
}

// ── D3 — the per-driver decision, which is what stops a violation FLOOD ──────────────────────────

/// **One monitor per driver, not one per registry.**
///
/// `removed` is a terminal state. A single registry-wide monitor would be wedged permanently by the
/// first `revoke_all` on any driver, and every subsequent legal `grant` to every OTHER driver would
/// be reported as a violation — a monitor that floods, which gets switched off within a week and is a
/// slower path to the same silence as one that never fires. This proves the isolation holds.
#[test]
fn proof_d3_one_drivers_teardown_does_not_poison_another() {
    let mut reg = DriverRegistry::new();
    let a = reg.register("a");
    let b = reg.register("b");

    reg.revoke_all(a); // a is torn down
    assert_eq!(reg.lifecycle_state(a), Some("removed"));

    // b is untouched by a's teardown and must still accept ordinary grants silently.
    assert_eq!(reg.lifecycle_state(b), Some("live"), "b must not inherit a's terminal state");
    for i in 0..8u8 {
        assert_eq!(reg.grant(b, Resource::Irq(i)), Ok(()));
    }
    assert_eq!(
        reg.lifecycle_violations(b),
        Some(0),
        "a SHARED monitor would have reported 8 false violations here"
    );
    assert_eq!(reg.total_lifecycle_violations(), 0, "no violation occurred anywhere");
}

// ── D4 — the refusal paths emit NOTHING, so a refused request cannot manufacture a violation ─────

/// A `grant` that is REFUSED must not step the monitor.
///
/// This is the false-positive direction, and it is the one that decides whether the wiring is safe to
/// ship. `grant` has two early returns — `UnknownDriver` and `Conflict` — and both are refusals: the
/// resource was not handed over. Emitting `OP` from either would describe an operation that never
/// happened, and worse, a `Conflict` raised against a torn-down driver would manufacture a violation
/// out of a correctly refused request.
#[test]
fn proof_d4_refused_grants_emit_nothing() {
    let mut reg = DriverRegistry::new();
    let a = reg.register("a");
    let b = reg.register("b");
    let win = Resource::Mmio { base: 0x1000, len: 0x1000 };
    assert_eq!(reg.grant(a, win), Ok(()));

    // A CONFLICT against a live driver: refused, and silent.
    assert_eq!(reg.grant(b, win), Err(GrantError::Conflict));
    assert_eq!(reg.lifecycle_violations(b), Some(0), "a refused grant is not a driver operation");
    assert_eq!(reg.lifecycle_state(b), Some("live"));

    // A CONFLICT against a REMOVED driver — the case that would have been a false violation had the
    // emit sat above the refusal instead of below it.
    reg.revoke_all(b);
    assert_eq!(reg.grant(b, win), Err(GrantError::Conflict));
    assert_eq!(
        reg.lifecycle_violations(b),
        Some(0),
        "a REFUSED grant to a removed driver must not be reported — the resource never moved"
    );

    // An UNKNOWN driver has no monitor at all; nothing is stepped and nothing is invented.
    let ghost = DriverId(9999);
    assert_eq!(reg.grant(ghost, Resource::Irq(3)), Err(GrantError::UnknownDriver));
    assert_eq!(reg.lifecycle_violations(ghost), None, "an unregistered driver has no lifecycle");
    assert_eq!(reg.total_lifecycle_violations(), 0, "no violation occurred anywhere");
}

// ── D5 — the spec permits the registry's NORMAL traffic ──────────────────────────────────────────

/// Fails for a different reason than D1: D1 fails when the call site stops emitting, this fails when
/// the spec stops permitting what the call site emits. Wiring a producer to a table that forbids its
/// ordinary traffic makes every legal operation a violation.
#[test]
fn proof_d5_ordinary_driver_traffic_is_clean_at_scale() {
    let mut reg = DriverRegistry::new();
    let mut ids: Vec<DriverId> = Vec::new();
    for n in 0..16u32 {
        let id = reg.register("drv");
        // A long run of ops per driver — OP self-loops in `live`, so none of these may be flagged.
        for k in 0..16u64 {
            let base = 0x1_0000_0000u64 + u64::from(n) * 0x10_0000 + k * 0x1000;
            assert_eq!(reg.grant(id, Resource::Mmio { base, len: 0x1000 }), Ok(()));
        }
        ids.push(id);
    }
    assert_eq!(reg.driver_count(), 16);
    assert_eq!(
        reg.total_lifecycle_violations(),
        0,
        "the shipped spec rejects the registry's normal traffic — every driver would cry wolf"
    );
    for id in &ids {
        assert_eq!(reg.lifecycle_state(*id), Some("live"));
    }
    // And an orderly teardown of all of them stays clean.
    for id in &ids {
        reg.revoke_all(*id);
    }
    assert_eq!(reg.total_lifecycle_violations(), 0, "orderly teardown must be clean");
}
