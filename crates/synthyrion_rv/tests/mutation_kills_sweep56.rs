// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **The §16.11 sweep survivor in this crate, killed** — `src/embed.rs:148`,
//! `if self.num_states == 0 || self.num_events == 0 { return false }`.
//!
//! # READ THE SITE, NOT THE LABEL — the label named 1 of 3, and the other 2 were already dead
//!
//! The sweep flagged this line `disjunction-strengthened`. The census found **three** operators on
//! it: two `==` and one `||`. Re-measured before this file was written:
//!
//! | operator | verdict on the tree as it stood |
//! |---|---|
//! | `self.num_states == 0` -> `!=` | **already KILLED** — `src/embed.rs:593`, `embed_proofs.rs:110`, `:287` |
//! | `self.num_events == 0` -> `!=` | **already KILLED** — same three |
//! | `\|\|` -> `&&` | **SURVIVED** — the flagged one, and the only real gap |
//!
//! So the label was accurate for the operator that mattered, and the two census extras needed no
//! new work. Recorded because "3 operators, 1 survivor" is a different fact from "1 operator".
//!
//! # Why the surviving one is the dangerous one — and it is NOT symmetric
//!
//! Strengthened to `&&`, the guard only rejects a spec in which BOTH dimensions are zero. The two
//! half-degenerate shapes then take different paths, and only one of them escapes:
//!
//! * **`num_states == 0`, `num_events > 0`** still returns `false`, three checks later, because
//!   `initial (0) >= num_states (0)`. The mutation is INVISIBLE here.
//! * **`num_states > 0`, `num_events == 0`** escapes every remaining check —
//!   `transitions.len() (0) == num_states * num_events (0)`, `initial (0) < num_states (1)`, and an
//!   empty transition table trivially has every target in range — and `is_well_formed` returns
//!   **`true`**.
//!
//! That is the shape worth a test. A monitor with an EMPTY EVENT ALPHABET consumes no event: its
//! [`EmbeddedSpec::next`] returns `None` for every input, because `event >= self.num_events` is
//! true for every `event`. Declared well-formed, it ships as a runtime monitor that observes
//! nothing while reporting that it is sound — the doc comment three lines above says a malformed
//! spec is *"worse than no monitor because it manufactures confidence"*, and this is exactly that.
//!
//! # The counted fixture gap
//!
//! Across the crate's 30 tests, **0 construct a spec with a zero dimension in only ONE of the two
//! axes.** `every_shipped_spec_is_well_formed` walks the shipped table (all well-formed by
//! construction); the refusal cases in `embed_proofs.rs` corrupt the transition TABLE (wrong length,
//! out-of-range target, bad initial) — never the DECLARED DIMENSIONS. The `||` had no fixture that
//! could tell it from an `&&`.

use synthyrion_rv::embed::EmbeddedSpec;

/// **The kill.** A spec with states but no events is malformed, and must say so.
///
/// Under `||` -> `&&` this returns `true`: every later check passes vacuously on an empty table.
#[test]
fn a_spec_with_an_empty_event_alphabet_is_not_well_formed() {
    let no_events = EmbeddedSpec::new("no-events", &["idle"], &[], 0, &[]);
    assert_eq!(no_events.num_states(), 1);
    assert_eq!(no_events.num_events(), 0);
    assert!(
        !no_events.is_well_formed(),
        "a monitor with no events in its alphabet accepts no event at all — it cannot be well-formed"
    );
}

/// **Why it is not well-formed, stated as behaviour rather than as a verdict.** The same spec is
/// shown to be the thing the verdict is protecting against: it answers `None` to every
/// `(state, event)` pair it could ever be asked about. Without this, `is_well_formed() == false`
/// would be a bare assertion about a boolean rather than about a monitor.
#[test]
fn the_empty_alphabet_spec_really_does_observe_nothing() {
    let no_events = EmbeddedSpec::new("no-events", &["idle"], &[], 0, &[]);
    for event in 0..8usize {
        assert!(
            no_events.next(0, event).is_none(),
            "event {event} was accepted by a spec with an empty alphabet"
        );
    }
}

/// **The other half-degenerate shape, recorded with its real discriminating power stated.**
///
/// A spec with events but no states is also malformed, but this case does NOT discriminate the
/// mutation: with `num_states == 0`, `initial (0) >= num_states (0)` refuses it three checks later
/// whichever operator stands at line 148. Kept because the property is worth pinning, and labelled
/// so no reader mistakes it for part of the kill.
#[test]
fn a_spec_with_no_states_is_not_well_formed_though_this_case_does_not_discriminate() {
    let no_states = EmbeddedSpec::new("no-states", &[], &["tick"], 0, &[]);
    assert_eq!(no_states.num_states(), 0);
    assert!(!no_states.is_well_formed());
}

/// **Aliveness.** A well-formed spec must still pass — otherwise a `is_well_formed` that returned
/// `false` unconditionally would satisfy every assertion above, which is the "measurement that
/// cannot fail" in its simplest form.
#[test]
fn a_genuinely_well_formed_spec_still_passes() {
    static T: [Option<u8>; 4] = [Some(1), None, Some(0), Some(1)];
    let ok = EmbeddedSpec::new("two-by-two", &["a", "b"], &["x", "y"], 0, &T);
    assert!(ok.is_well_formed(), "a correctly dimensioned spec must remain well-formed");
    assert_eq!(ok.next(0, 0), Some(1));
    assert_eq!(ok.next(0, 1), None, "a forbidden transition is None, and that is not malformedness");
}
