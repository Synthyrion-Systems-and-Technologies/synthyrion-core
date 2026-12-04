// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — **RETRO-DETECTION ON THE REAL DEFECT 4**, plus the proofs that this gate can fail.
//!
//! Everything here is measured against the actual historical event of 2026-08-05 in `synthyrion_userdata`,
//! not a synthetic analogue. The two manifests below are transcriptions of that crate's real public
//! API at two real commits:
//!
//! * [`userdata_manifest_pre_fix`] — `BlobStore` as it stood when the defect was planted. `new`,
//!   `put`, `get`, `contains`, `distinct_blobs`, `puts`. **There was no `put_under`.**
//! * [`userdata_manifest_shipped`] — the same crate today, with `put_under` present.
//!
//! The claim proven: the pre-check reports the collision property as UNREACHABLE WITH NO ROUTE
//! against the first, and passes against the second — **without running the tier suite, without
//! applying a mutation, and without compiling `synthyrion_userdata` at all**.

use synthyrion_reach::*;
use synthyrion_verify::for_all;

// -------------------------------------------------------------------------------------------
// ENGINE PROOF (tier lane 7, 2026-09-13) — `classify` over EVERY small manifest shape
// -------------------------------------------------------------------------------------------
//
// P1-P13 each build one or two hand-written manifests. The crate's doc makes claims about ALL
// manifests: a derived-from-sibling parameter blocks, one derived from outside `over` does not; an
// Opaque parameter or an undeclared route makes the verdict Undecided AHEAD of any failure; a
// production route that can vary the pair outranks a test-only one wherever it sits in `via`; a
// test-only route is the remedy only when no production route works; and each route contributes the
// FIRST obstruction in `over` order. E1 enumerates every route shape over a two-parameter property
// and every `via` list of length <= 2 (5,403 manifests) and checks the verdict against that reading.

/// How one quantified parameter appears on a route.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    Free,
    /// Derived from the OTHER quantified parameter — the Defect-4 shape.
    FromSibling,
    /// Derived from `z`, which is not quantified over.
    FromOutside,
    Fixed,
    Opaque,
    Absent,
}

const SHAPES: [Shape; 6] =
    [Shape::Free, Shape::FromSibling, Shape::FromOutside, Shape::Fixed, Shape::Opaque, Shape::Absent];

/// A `via` entry: a declared route with a shape for `a`, a shape for `b` and a test-only flag, or a
/// name no route in the manifest carries.
#[derive(Clone, Copy, Debug)]
enum Slot {
    Declared(Shape, Shape, bool),
    Ghost,
}

fn param(name: &str, other: &str, s: Shape) -> Option<Param> {
    match s {
        Shape::Free => Some(Param::free(name)),
        Shape::FromSibling => Some(Param::derived(name, "f", &[other])),
        Shape::FromOutside => Some(Param::derived(name, "f", &["z"])),
        Shape::Fixed => Some(Param::fixed(name)),
        Shape::Opaque => Some(Param::opaque(name)),
        Shape::Absent => None,
    }
}

/// What a route does to the pair, from the doc: the first of `a`, `b` that cannot be varied names the
/// outcome. Absent/Fixed/FromSibling block (tagged), Opaque is undecided, Free/FromOutside pass.
fn route_outcome(a: Shape, b: Shape) -> Result<(), String> {
    for (want, other, s) in [("a", "b", a), ("b", "a", b)] {
        match s {
            Shape::Free | Shape::FromOutside => {}
            Shape::FromSibling => return Err(format!("sib:{want}<-{other}")),
            Shape::Fixed => return Err(format!("fixed:{want}")),
            Shape::Opaque => return Err(format!("opaque:{want}")),
            Shape::Absent => return Err(format!("nosuch:{want}")),
        }
    }
    Ok(())
}

fn tag(o: &Obstruction) -> String {
    match o {
        Obstruction::DerivedFromSibling { param, source, by, .. } if by == "f" => format!("sib:{param}<-{source}"),
        Obstruction::DerivedFromSibling { .. } => "sib:WRONG-BY".to_string(),
        Obstruction::Fixed { param, .. } => format!("fixed:{param}"),
        Obstruction::Opaque { param, .. } => format!("opaque:{param}"),
        Obstruction::NoSuchParam { route, .. } if route == "ghost" => "ghost".to_string(),
        Obstruction::NoSuchParam { param, .. } => format!("nosuch:{param}"),
    }
}

#[test]
fn proof_engine_classify_is_the_documented_reading_over_every_two_parameter_manifest() {
    let mut kinds = vec![Slot::Ghost];
    for a in SHAPES {
        for b in SHAPES {
            for t in [false, true] {
                kinds.push(Slot::Declared(a, b, t));
            }
        }
    }
    assert_eq!(kinds.len(), 73);
    let mut vias: Vec<Vec<Slot>> = vec![vec![]];
    for &x in &kinds {
        vias.push(vec![x]);
        for &y in &kinds {
            vias.push(vec![x, y]);
        }
    }
    assert_eq!(vias.len(), 1 + 73 + 73 * 73);

    let mut seen = [0usize; 4]; // Reachable, WithRoute, NoRoute, Undecided — non-vacuity per arm
    let v = for_all(vias, |via| {
        let mut m = Manifest::new("e1");
        let mut names = Vec::new();
        for (i, slot) in via.iter().enumerate() {
            match *slot {
                Slot::Ghost => names.push("ghost".to_string()),
                Slot::Declared(a, b, test_only) => {
                    let name = format!("r{i}");
                    let mut ps: Vec<Param> = [param("a", "b", a), param("b", "a", b)].into_iter().flatten().collect();
                    ps.push(Param::free("z"));
                    m = m.route(if test_only { Route::test_route(&name, ps) } else { Route::public(&name, ps) });
                    names.push(name);
                }
            }
        }
        let via_refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let p = Property::new("p", "pair property", &["a", "b"], &via_refs);

        // The documented reading, walked in `via` order.
        let (mut blocked, mut undecided, mut test_route) = (Vec::new(), Vec::new(), None::<String>);
        let mut expected_reachable = None;
        for (slot, name) in via.iter().zip(&names) {
            match *slot {
                Slot::Ghost => undecided.push("ghost".to_string()),
                Slot::Declared(a, b, test_only) => match route_outcome(a, b) {
                    Ok(()) if !test_only => {
                        expected_reachable = Some(name.clone());
                        break;
                    }
                    Ok(()) => {
                        test_route.get_or_insert(name.clone());
                    }
                    Err(t) if t.starts_with("opaque") => undecided.push(t),
                    Err(t) => blocked.push(t),
                },
            }
        }
        let got = m.classify(&p);
        let ok = match (&got, expected_reachable) {
            (Reach::Reachable { via }, Some(want)) => *via == want,
            (_, Some(_)) | (Reach::Reachable { .. }, None) => false,
            (Reach::Undecided { why }, None) => !undecided.is_empty() && why.iter().map(tag).collect::<Vec<_>>() == undecided,
            (Reach::UnreachableWithRoute { blocked: b, route }, None) => {
                undecided.is_empty() && test_route.as_deref() == Some(route.as_str()) && b.iter().map(tag).collect::<Vec<_>>() == blocked
            }
            (Reach::UnreachableNoRoute { blocked: b }, None) => {
                undecided.is_empty() && test_route.is_none() && b.iter().map(tag).collect::<Vec<_>>() == blocked
            }
        };
        ok && got.is_failure() == matches!(got, Reach::UnreachableNoRoute { .. })
    });
    assert!(v.is_proven_nonvacuous(), "classify departs from its documented reading at via = {:?}", v.counterexample());
    assert_eq!(v.cases(), 1 + 73 + 73 * 73);

    // Every verdict arm is reached by the domain, so no arm can be dead and still pass.
    for (a, b, t) in [(Shape::Free, Shape::Free, false), (Shape::Free, Shape::Free, true), (Shape::Fixed, Shape::Free, false), (Shape::Opaque, Shape::Free, false)] {
        let mut m = Manifest::new("arm");
        let ps: Vec<Param> = [param("a", "b", a), param("b", "a", b)].into_iter().flatten().collect();
        m = m.route(if t { Route::test_route("r", ps) } else { Route::public("r", ps) });
        let i = match m.classify(&Property::new("p", "s", &["a", "b"], &["r"])) {
            Reach::Reachable { .. } => 0,
            Reach::UnreachableWithRoute { .. } => 1,
            Reach::UnreachableNoRoute { .. } => 2,
            Reach::Undecided { .. } => 3,
        };
        seen[i] += 1;
    }
    assert_eq!(seen, [1, 1, 1, 1], "each of the four verdicts is produced by one control manifest");
}

// -------------------------------------------------------------------------------------------
// THE TWO REAL MANIFESTS
// -------------------------------------------------------------------------------------------

/// `BlobStore`'s public surface BEFORE the fix, as it stood when Defect 4 was planted and survived.
///
/// The load-bearing line is `Param::derived("name", "blob_name", &["content"])` on `put`, which is
/// the literal transcription of `let name = blob_name(content);` in the real body.
fn userdata_manifest_pre_fix() -> Manifest {
    Manifest::new("synthyrion_userdata (PRE-FIX, 2026-08-05)")
        .route(Route::public(
            "BlobStore::put",
            vec![
                Param::free("content"),
                // `put` computes the name from the content. This ONE declaration is the whole
                // Defect-4 signal, and it is visible in the signature and one line of the body.
                Param::derived("name", "blob_name", &["content"]),
            ],
        ))
        .route(Route::public("BlobStore::get", vec![Param::free("name")]))
        .route(Route::public("BlobStore::contains", vec![Param::free("name")]))
        .property(Property::new(
            "first-wins-on-collision",
            "On a name collision the FIRST content survives; the second is refused rather than \
             silently substituted. A SECURITY property: last-wins is silent data substitution.",
            // The property is a claim about a name arriving with content that did not produce it,
            // so it quantifies over BOTH.
            &["name", "content"],
            &["BlobStore::put"],
        ))
        .property(Property::new(
            "identical-bytes-dedup",
            "Storing identical bytes twice allocates one blob and returns the same name.",
            &["content"],
            &["BlobStore::put"],
        ))
        .property(Property::new(
            "retrieval-round-trips",
            "A stored blob is retrievable by the name `put` returned.",
            &["content"],
            &["BlobStore::put", "BlobStore::get"],
        ))
}

/// The SHIPPED surface, with `put_under(name, content)` — the test-only route that separates the
/// name from the content, making the collision policy observable.
fn userdata_manifest_shipped() -> Manifest {
    userdata_manifest_pre_fix_routes_only()
        .route(Route::test_route(
            "BlobStore::put_under",
            // The fix, precisely: both parameters are FREE. A caller may file any bytes under any
            // name, so a disagreeing pair is presentable and the policy becomes observable.
            vec![Param::free("name"), Param::free("content")],
        ))
        .property(Property::new(
            "first-wins-on-collision",
            "On a name collision the FIRST content survives; the second is refused rather than \
             silently substituted.",
            &["name", "content"],
            // Both routes offered. `put` still cannot reach it; `put_under` can.
            &["BlobStore::put", "BlobStore::put_under"],
        ))
        .property(Property::new(
            "identical-bytes-dedup",
            "Storing identical bytes twice allocates one blob and returns the same name.",
            &["content"],
            &["BlobStore::put"],
        ))
        .property(Property::new(
            "retrieval-round-trips",
            "A stored blob is retrievable by the name `put` returned.",
            &["content"],
            &["BlobStore::put", "BlobStore::get"],
        ))
}

/// The pre-fix ROUTES with no properties, so the shipped manifest can restate its own property set
/// without duplicating the route declarations.
fn userdata_manifest_pre_fix_routes_only() -> Manifest {
    Manifest::new("synthyrion_userdata (SHIPPED, put_under + n5b)")
        .route(Route::public(
            "BlobStore::put",
            vec![Param::free("content"), Param::derived("name", "blob_name", &["content"])],
        ))
        .route(Route::public("BlobStore::get", vec![Param::free("name")]))
        .route(Route::public("BlobStore::contains", vec![Param::free("name")]))
}

// -------------------------------------------------------------------------------------------
// P1 — RETRO-DETECTION, THE "BEFORE" HALF
// -------------------------------------------------------------------------------------------

/// **P1. THE PRE-CHECK CATCHES DEFECT 4 AT THE PRE-FIX STATE.**
///
/// This is the headline result. Against the API as it stood on 2026-08-05, the collision property is
/// reported UNREACHABLE WITH NO ROUTE — the state that let a last-wins mutation pass seven tiers.
/// It is reported statically: no mutation applied, no tier suite run.
#[test]
fn p1_retro_detection_the_pre_fix_state_is_flagged() {
    let m = userdata_manifest_pre_fix();
    let a = m.audit();

    let v = a
        .verdicts
        .iter()
        .find(|(id, _)| id == "first-wins-on-collision")
        .map(|(_, r)| r)
        .expect("the collision property must be classified");

    match v {
        Reach::UnreachableNoRoute { blocked } => {
            // Not merely "unreachable" — the reason must be the DEFECT-4 SHAPE specifically, named
            // with the deriving function. A verdict that is right for the wrong reason is not a
            // detection.
            assert!(
                blocked.iter().any(|o| matches!(
                    o,
                    Obstruction::DerivedFromSibling { route, param, source, by }
                        if route == "BlobStore::put"
                            && param == "name"
                            && source == "content"
                            && by == "blob_name"
                )),
                "the obstruction must name `put` deriving `name` from `content` via `blob_name`, \
                 got {blocked:?}"
            );
        }
        other => panic!(
            "PRE-CHECK FAILED TO RETRO-DETECT DEFECT 4 — expected UnreachableNoRoute, got {other:?}"
        ),
    }

    assert!(!a.passed(), "the pre-fix manifest must FAIL the gate");
    assert_eq!(a.unreachable_no_route(), 1, "exactly one property fails");

    // DENOMINATOR, stated and asserted.
    assert_eq!(a.declared, 3, "denominator: three properties declared");
    assert!(a.denominator_holds(), "the four buckets must account for all 3: {}", a.report());
}

// -------------------------------------------------------------------------------------------
// P2 — RETRO-DETECTION, THE "AFTER" HALF
// -------------------------------------------------------------------------------------------

/// **P2. WITH THE SHIPPED `put_under` FIX, THE SAME PROPERTY PASSES.**
///
/// The before/after on a real historical defect. The property is still unreachable through `put` —
/// that never changed and never could — but a test-only route now reaches it, which is the correct
/// resolution rather than a suppression.
#[test]
fn p2_retro_detection_the_shipped_fix_passes() {
    let m = userdata_manifest_shipped();
    let a = m.audit();

    let v = a
        .verdicts
        .iter()
        .find(|(id, _)| id == "first-wins-on-collision")
        .map(|(_, r)| r)
        .expect("classified");

    match v {
        Reach::UnreachableWithRoute { route, blocked } => {
            assert_eq!(route, "BlobStore::put_under", "the named route must be the real fix");
            // The obstruction on `put` is STILL REPORTED. The fix did not make `put` able to reach
            // the property; it added a route that can. Losing that detail would misrepresent what
            // was fixed.
            assert!(
                blocked.iter().any(|o| matches!(
                    o, Obstruction::DerivedFromSibling { route, .. } if route == "BlobStore::put"
                )),
                "the `put` obstruction must still be reported: {blocked:?}"
            );
        }
        other => panic!("expected UnreachableWithRoute via put_under, got {other:?}"),
    }

    assert!(a.passed(), "the shipped manifest must PASS the gate:\n{}", a.report());
    assert_eq!(a.unreachable_no_route(), 0);
    assert_eq!(a.unreachable_with_route(), 1);
    assert_eq!(a.declared, 3);
    assert!(a.denominator_holds());
}

// -------------------------------------------------------------------------------------------
// P3 — THE GATE CAN FAIL, AND DOES NOT FIRE WHEN IT SHOULD NOT
// -------------------------------------------------------------------------------------------

/// **P3. NO FALSE ALARM.** A genuinely reachable property is NOT flagged.
///
/// Without this, a gate that flagged everything would pass P1 and be useless. `identical-bytes-dedup`
/// quantifies only over `content`, which `put` accepts freely — so it is reachable, and reported so
/// in the very same audit that fails the collision property.
#[test]
fn p3_a_reachable_property_is_not_flagged() {
    let a = userdata_manifest_pre_fix().audit();
    for id in ["identical-bytes-dedup", "retrieval-round-trips"] {
        let v = a.verdicts.iter().find(|(i, _)| i == id).map(|(_, r)| r).expect("classified");
        assert!(
            matches!(v, Reach::Reachable { .. }),
            "`{id}` is reachable through `put` and must not be flagged, got {v:?}"
        );
    }
    // The discriminating claim: the SAME audit both fails one property and passes two. A gate that
    // fires on everything cannot do that.
    assert_eq!(a.reachable(), 2);
    assert_eq!(a.unreachable_no_route(), 1);
}

/// **P4. THE DERIVATION MUST BE OVER A QUANTIFIED SIBLING.** A derived parameter whose source is
/// NOT among the property's quantified variables is not the Defect-4 shape, and flagging it would
/// be a false positive that trains people to ignore the gate.
#[test]
fn p4_derivation_from_outside_the_quantified_set_is_not_an_obstruction() {
    let m = Manifest::new("synthetic")
        .route(Route::public(
            "f",
            vec![
                Param::free("a"),
                Param::free("b"),
                // `c` is derived, but from `z` — nothing the property quantifies over.
                Param::derived("c", "h", &["z"]),
                Param::free("z"),
            ],
        ))
        .property(Property::new("p", "a and b vary freely", &["a", "b"], &["f"]));
    let a = m.audit();
    assert!(a.passed(), "{}", a.report());
    assert_eq!(a.reachable(), 1);
}

/// **P5. `Undecided` IS A REAL, REPORTED OUTCOME — never silently bucketed as reachable.**
///
/// A pre-check that classifies whatever it cannot analyse as "fine" is exactly the defect class this
/// crate exists to eliminate. An `Opaque` parameter must produce `Undecided`, must be counted
/// separately, and must NOT be counted as reachable.
#[test]
fn p5_an_unclassifiable_parameter_is_undecided_not_reachable() {
    let m = Manifest::new("synthetic")
        .route(Route::public("f", vec![Param::free("a"), Param::opaque("b")]))
        .property(Property::new("p", "quantifies over an opaque parameter", &["a", "b"], &["f"]));
    let a = m.audit();

    assert_eq!(a.undecided(), 1, "must be UNDECIDED");
    assert_eq!(a.reachable(), 0, "MUST NOT be counted reachable — that would be the cannot-fail bug");
    assert_eq!(a.unreachable_no_route(), 0, "nor claimed definitely unreachable");
    assert!(a.denominator_holds());
    assert!(a.report().contains("UNDECIDED"), "it must be VISIBLE in the report");
}

/// **P6. A ROUTE NAMED BUT NEVER DECLARED IS UNDECIDED, NOT A PASS.**
///
/// Otherwise a typo in `via` — or a route deleted later — would satisfy the gate silently.
#[test]
fn p6_a_route_that_does_not_exist_does_not_satisfy_the_gate() {
    let m = Manifest::new("synthetic")
        .route(Route::public(
            "put",
            vec![Param::free("content"), Param::derived("name", "h", &["content"])],
        ))
        .property(Property::new("p", "collision", &["name", "content"], &["put", "put_undre"]));
    let a = m.audit();
    assert_eq!(a.undecided(), 1, "an undeclared route must not pass: {}", a.report());
    assert_eq!(a.reachable(), 0);
}

/// **P7. THE DENOMINATOR CANNOT BE SILENTLY NARROWED.**
///
/// Every declared property produces exactly one verdict, and the four buckets sum to the declared
/// count. Swept over a range of manifest sizes so the identity is a property, not one example.
#[test]
fn p7_the_denominator_identity_holds_over_a_sweep() {
    let mut checked = 0usize;
    for n in 0..24usize {
        let mut m = Manifest::new("sweep").route(Route::public(
            "put",
            vec![Param::free("content"), Param::derived("name", "h", &["content"])],
        ));
        for i in 0..n {
            // Alternate reachable / unreachable / undecided so all buckets are exercised.
            m = match i % 3 {
                0 => m.property(Property::new("r", "reachable", &["content"], &["put"])),
                1 => m.property(Property::new("u", "unreachable", &["name", "content"], &["put"])),
                _ => m.property(Property::new("d", "undecided", &["name", "content"], &["nope"])),
            };
        }
        let a = m.audit();
        assert_eq!(a.declared, n);
        assert_eq!(a.verdicts.len(), n, "one verdict per declared property");
        assert!(a.denominator_holds(), "identity broke at n={n}");
        checked += 1;
    }
    assert_eq!(checked, 24, "the DENOMINATOR of this sweep is disclosed: 24 manifest sizes");
}

// -------------------------------------------------------------------------------------------
// P8 — THE MUTATION REGISTRY, INCLUDING ITS BOUNDARY
// -------------------------------------------------------------------------------------------

/// **P8. A SURVIVING MUTATION FAILS, AND IS NAMED BY `file:line`.**
///
/// This is Defect 4 expressed in the second mechanism: the exact `entry` -> `insert` change, at its
/// real location, recorded with the outcome it actually had before `put_under` existed.
#[test]
fn p8_a_surviving_mutation_is_a_failure_named_by_file_and_line() {
    let m = userdata_manifest_pre_fix();
    let reg = MutationRegistry::new("synthyrion_userdata (PRE-FIX)").with_mutation(Mutation::new(
        "first-wins-on-collision",
        "crates/synt_userdata/src/lib.rs",
        257,
        "self.blobs.entry(name).or_insert_with(|| content.to_vec());",
        "self.blobs.insert(name, content.to_vec());",
        // What ACTUALLY happened on 2026-08-05: all seven tiers stayed green.
        MutationOutcome::Survived,
    ));
    let a = reg.audit_against(&m);

    assert!(!a.passed(), "a surviving mutation must fail the gate");
    assert_eq!(a.survived.len(), 1);
    assert_eq!(a.survived[0].0, "first-wins-on-collision");
    assert_eq!(
        a.survived[0].1, "crates/synt_userdata/src/lib.rs:257",
        "the failure must name a location a person can open"
    );
    assert!(a.denominator_holds());
    assert!(a.report().contains("SURVIVED"));
}

/// **P9. A KILLED MUTATION PASSES** — so P8 is not satisfied by a gate that fails everything.
///
/// The post-fix reality: with `put_under` and `n5b` present, the same mutation IS caught.
#[test]
fn p9_a_killed_mutation_passes() {
    let m = userdata_manifest_shipped();
    let reg = MutationRegistry::new("synthyrion_userdata (SHIPPED)").with_mutation(Mutation::new(
        "first-wins-on-collision",
        "crates/synt_userdata/src/lib.rs",
        257,
        "self.blobs.entry(name).or_insert_with(|| content.to_vec());",
        "self.blobs.insert(name, content.to_vec());",
        // Verified by the shipped `tier7_noneffects::n5b`, which goes RED when this is replanted.
        MutationOutcome::Killed,
    ));
    let a = reg.audit_against(&m);
    assert_eq!(a.killed, 1);
    assert!(a.survived.is_empty());
    assert!(a.passed(), "{}", a.report());
}

/// **P10. `DidNotRun` IS NEVER A PASS.** The `synthyrion_buildgate` discipline: the absence of a result is
/// not a result. A mutation that failed to compile must not be counted as caught.
#[test]
fn p10_a_mutation_that_did_not_run_is_not_a_pass() {
    let m = userdata_manifest_shipped();
    let reg = MutationRegistry::new("x").with_mutation(Mutation::new(
        "first-wins-on-collision",
        "crates/synt_userdata/src/lib.rs",
        257,
        "entry",
        "insert",
        MutationOutcome::DidNotRun,
    ));
    let a = reg.audit_against(&m);
    assert!(!a.passed(), "DidNotRun must not pass");
    assert_eq!(a.did_not_run, 1);
    assert_eq!(a.killed, 0, "and it must NOT be silently counted as killed");
    assert!(a.denominator_holds());
}

/// **P11. THE BOUNDARY IS STATED, NOT INFERRED.**
///
/// Every mutation gate has a mutation set; anything outside it is undetected by construction. A
/// report of "all mutations caught" over a narrow set is the same defect in a new coat. So declared
/// properties with NO mutation attacking them are enumerated by name.
#[test]
fn p11_properties_with_no_mutation_are_named_as_the_boundary() {
    let m = userdata_manifest_shipped(); // 3 declared properties
    let reg = MutationRegistry::new("x").with_mutation(Mutation::new(
        "first-wins-on-collision",
        "f.rs",
        1,
        "a",
        "b",
        MutationOutcome::Killed,
    ));
    let a = reg.audit_against(&m);

    assert!(a.passed(), "one killed mutation, nothing survived");
    // ...but the report must NOT read as full coverage.
    assert_eq!(a.declared_properties, 3, "DENOMINATOR");
    assert_eq!(a.mutations, 1);
    assert_eq!(
        a.uncovered_properties.len(),
        2,
        "two of three properties have no mutation — that is the boundary"
    );
    assert!(a.uncovered_properties.contains(&"identical-bytes-dedup".into()));
    assert!(a.uncovered_properties.contains(&"retrieval-round-trips".into()));
    assert!(
        a.report().contains("BOUNDARY — declared properties with NO mutation: 2 of 3"),
        "the boundary must appear in the report:\n{}",
        a.report()
    );
}

/// **P12. A MUTATION NAMING AN UNDECLARED PROPERTY FAILS.** Otherwise a registry could inflate its
/// apparent coverage with mutations that attack nothing real.
#[test]
fn p12_a_dangling_mutation_fails() {
    let m = userdata_manifest_shipped();
    let reg = MutationRegistry::new("x").with_mutation(Mutation::new(
        "no-such-property",
        "f.rs",
        1,
        "a",
        "b",
        MutationOutcome::Killed,
    ));
    let a = reg.audit_against(&m);
    assert!(!a.passed());
    assert_eq!(a.dangling_mutations.len(), 1);
}

/// **P13. THE TWO MECHANISMS ARE COMPLEMENTARY — the pre-check is NECESSARY BUT NOT SUFFICIENT.**
///
/// This is the ordering argument from the crate docs, proven rather than asserted. A property can be
/// fully REACHABLE (so the pre-check passes it) and still have a mutation that SURVIVES — because
/// reachable-in-principle does not mean any test actually exercises it. If the pre-check alone were
/// sufficient, this combination would be impossible.
#[test]
fn p13_the_pre_check_is_necessary_but_not_sufficient() {
    let m = Manifest::new("synthetic")
        .route(Route::public("f", vec![Param::free("a"), Param::free("b")]))
        .property(Property::new("p", "a fully reachable property", &["a", "b"], &["f"]));

    let pre = m.audit();
    assert!(pre.passed(), "the pre-check passes: both parameters are free");
    assert_eq!(pre.reachable(), 1);

    // And yet the mutation survives — no test exercised it.
    let reg = MutationRegistry::new("synthetic").with_mutation(Mutation::new(
        "p",
        "src/lib.rs",
        99,
        "x",
        "y",
        MutationOutcome::Survived,
    ));
    let post = reg.audit_against(&m);
    assert!(!post.passed(), "mutation must still catch what the pre-check cannot");
    assert_eq!(post.survived.len(), 1);
}
