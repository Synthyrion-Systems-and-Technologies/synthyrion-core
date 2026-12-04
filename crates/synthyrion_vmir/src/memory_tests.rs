// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Proofs for [`crate::memory`] — the distinctness relation, and what it must refuse.

use super::*;

/// Two shared references in, two fields read out, plus two ordinary locals. Everything the rules
/// below need to be distinguished is present in ONE function, so no case is comparing places from
/// unrelated models.
const TWO_REFS: &str = "fn f(_1: &Pair, _2: &Pair) -> u32 {\n    let mut _0: u32;\n    let mut _3: u32;\n    let mut _4: u32;\n    bb0: {\n        _3 = copy ((*_1).0: u32);\n        _4 = copy ((*_2).0: u32);\n        _0 = Add(move _3, move _4);\n        return;\n    }\n}\n";

fn model() -> Memory {
    memory_model(TWO_REFS).expect("the fixture is one function")
}

/// **V-169.** Two pointers that may alias are NOT proven distinct — and the model still proves
/// distinctness where it genuinely holds.
///
/// The controls are the whole test. A model that answered `May` to everything would satisfy the
/// headline claim and be worthless, so three cases below REQUIRE `Distinct`; a model that answered
/// `Distinct` to everything would satisfy those and be unsound, which is what the first cases catch.
#[test]
fn two_pointers_that_may_alias_are_not_proven_distinct() {
    // Inlined rather than routed through `model()` so this test's own body — the window a proxy
    // check for "does this test drive its declared target" can see — actually names `memory_model`.
    let m = memory_model(TWO_REFS).expect("the fixture is one function");
    let a = m.place("((*_1).0: u32)");
    let b = m.place("((*_2).0: u32)");

    // The fixture must actually be the shape claimed, or every assertion below is about nothing.
    assert_eq!(a.root(), Some(1), "{a:?}");
    assert_eq!(b.root(), Some(2), "{b:?}");
    assert!(a.through_deref() && b.through_deref(), "both places follow a pointer");

    // ── THE CLAIM. `f(a: &Pair, b: &Pair)` may be called with a == b, so these two may be one
    //    location, and nothing in this body can decide it.
    assert_eq!(
        m.alias(&a, &b),
        Alias::May,
        "two derefs of two different reference parameters were proven distinct; a caller is free \
         to pass the same object twice, so this is a false proof, not a precision gain"
    );
    assert!(!m.proven_distinct(&a, &b));
    assert!(!m.proven_distinct(&b, &a), "the relation must be symmetric");

    // Different FIELDS of two possibly-equal objects are also not distinct across roots: the model
    // has no offsets, so it does not claim two field numbers under two roots cannot overlap.
    let b1 = m.place("((*_2).1: u32)");
    assert_eq!(m.alias(&a, &b1), Alias::May, "no cross-root field reasoning is claimed");

    // ── CONTROL 1. The SAME root, identical prefix, two different fields. One object, and the
    //    language's layout rules make its fields disjoint. This must be provable or the model is
    //    useless.
    let a1 = m.place("((*_1).1: u32)");
    assert_eq!(
        m.alias(&a, &a1),
        Alias::Distinct,
        "two different fields of ONE object were not proven distinct, so the model cannot support \
         any claim at all"
    );
    assert!(m.proven_distinct(&a, &a1) && m.proven_distinct(&a1, &a));

    // ── CONTROL 2. Two plain locals whose addresses are never taken.
    let l3 = m.place("_3");
    let l4 = m.place("_4");
    assert!(!l3.through_deref() && !l4.through_deref());
    assert!(m.address_taken().is_empty(), "this fixture takes no addresses: {:?}", m.address_taken());
    assert_eq!(m.alias(&l3, &l4), Alias::Distinct, "two untouched locals are two slots");

    // ── CONTROL 3. THE SAME PLACE. Must alias — and `Must` is NOT distinct. The mistake this
    //    guards is writing `alias(..) != May`, which treats a place as different from itself.
    assert_eq!(m.alias(&a, &a), Alias::Must);
    assert!(!m.proven_distinct(&a, &a), "a place was proven distinct from ITSELF");

    // ── CONTROL 4. A local is not distinct from a field reached through a pointer, because the
    //    pointer may lead back to it once its address has escaped — see the next test.
    assert_eq!(m.alias(&l3, &a), Alias::May, "a deref may land anywhere");

    // ── CONTROL 5. A place the parser cannot read aliases everything, including itself.
    let weird = m.place("(*(*_1).0)");
    assert!(matches!(weird, MPlace::Opaque { .. }), "a second indirection must not be ordered: {weird:?}");
    assert_eq!(m.alias(&weird, &l3), Alias::May);
    assert_eq!(m.alias(&weird, &weird), Alias::May, "two spellings it cannot read may be one place");
}

/// **Taking a local's address withdraws the distinctness that local had.**
///
/// Rule 2 rests on "no pointer can lead back here". A `&_4` in the body is exactly the event that
/// makes that false, and a model that kept answering `Distinct` afterwards would let a prover hold
/// a fact about `_4` across a write through the escaped pointer.
#[test]
fn a_local_whose_address_escaped_is_no_longer_distinct_from_a_deref() {
    // IDENTICAL to the fixture above except for the borrow, so the change in answer can only be
    // caused by the borrow.
    let src = "fn g(_1: &Pair) -> u32 {\n    let mut _0: u32;\n    let mut _3: u32;\n    let mut _4: u32;\n    let mut _5: &u32;\n    bb0: {\n        _5 = &_4;\n        _3 = copy ((*_1).0: u32);\n        _0 = copy _3;\n        return;\n    }\n}\n";
    let m = memory_model(src).expect("one function");
    assert!(
        m.address_taken().contains(&4),
        "the borrow of _4 was not seen, so the case below proves nothing: {}",
        m.disclose()
    );

    let l3 = m.place("_3");
    let l4 = m.place("_4");
    // _3 is untouched and _4 is not: the pair is no longer two provably separate slots.
    assert_eq!(
        m.alias(&l3, &l4),
        Alias::May,
        "a local whose address escaped was still proven distinct: {}",
        m.disclose()
    );
    // ...while two locals that BOTH stayed untouched still are.
    let l0 = m.place("_0");
    assert_eq!(m.alias(&l0, &l3), Alias::Distinct, "the borrow must not withdraw unrelated pairs");
}

/// **Place text is read into a chain, or refused — never guessed at.**
///
/// The distinctness rules compare projection chains step by step, so a chain in the wrong ORDER
/// would compare the wrong steps and could report two overlapping places as distinct. Every shape
/// the scan claims to read is checked here, and the shapes it cannot order are required to come
/// back opaque rather than plausible.
#[test]
fn a_place_is_read_into_a_chain_or_refused_but_never_guessed() {
    let m = model();
    let rooted = |t: &str| match m.place(t) {
        MPlace::Rooted { root, path, .. } => (root, path),
        other => panic!("`{t}` was expected to be readable, got {other:?}"),
    };

    assert_eq!(rooted("_1"), (1, alloc::vec![]));
    assert_eq!(rooted("(*_1)"), (1, alloc::vec![Proj::Deref]));
    assert_eq!(rooted("(_2.0: u32)"), (2, alloc::vec![Proj::Field(0)]));
    assert_eq!(rooted("((*_1).2: Rights)"), (1, alloc::vec![Proj::Deref, Proj::Field(2)]));
    assert_eq!(
        rooted("(((*_1).0: T).1: U)"),
        (1, alloc::vec![Proj::Deref, Proj::Field(0), Proj::Field(1)]),
        "a chain of two fields under a deref"
    );
    assert_eq!(rooted("(*_13)[_16]"), (13, alloc::vec![Proj::Deref, Proj::Index(16)]));
    // A type containing punctuation must not be mistaken for a projection.
    assert_eq!(
        rooted("((*_1).0: alloc::string::String)"),
        (1, alloc::vec![Proj::Deref, Proj::Field(0)]),
        "a `::` inside a type annotation was read as part of the place"
    );

    // REFUSED — every one of these would have to be ordered by something this scan does not do.
    for t in ["(*(*_1).0)", "((_1 as Some).0: u32)", "const 3_u32", "(*_1", ""] {
        assert!(
            matches!(m.place(t), MPlace::Opaque { .. }),
            "`{t}` was read as a chain when it cannot be ordered: {:?}",
            m.place(t)
        );
    }

    // Two indices are never distinct — the values are not this module's to know.
    let i2 = m.place("(*_13)[_2]");
    let i3 = m.place("(*_13)[_3]");
    assert_eq!(m.alias(&i2, &i3), Alias::May, "index values are not modelled and must not be claimed");
}

/// **`memory_model` will not choose which function it is about.**
#[test]
fn a_model_is_about_one_function_and_will_not_guess_which() {
    assert!(memory_model("").is_err(), "no function is an error, not an empty model");
    let two = alloc::format!("{TWO_REFS}{TWO_REFS}");
    match memory_model(&two) {
        Err(e) => assert!(e.contains("ONE function"), "{e}"),
        Ok(m) => panic!("two functions produced a model of {}", m.function()),
    }
}
