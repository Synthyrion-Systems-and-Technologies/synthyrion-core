// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! # `synthyrion_reach` — IS THIS PROPERTY REACHABLE THROUGH THE INTERFACE UNDER TEST?
//!
//! ## The event this crate exists because of
//!
//! On 2026-08-05, in `synthyrion_userdata`, an agent changed `BlobStore::put` from `entry()` (first wins)
//! to `insert()` (last wins). That is silent data substitution on a hash collision: the attacker's
//! bytes replace the victim's file rather than failing to store. **All seven tiers stayed green.**
//! 50 tests, 0 failures. `tier_audit.py` independently reported `COMPLETE`.
//!
//! The tiers were not weak. The mechanism was this:
//!
//! ```text
//! put(&mut self, content: &[u8]) -> BlobName {
//!     let name = blob_name(content);   // <-- name is DERIVED FROM content
//!     ...
//! }
//! ```
//!
//! `name` is not a free input. It is a *function of* `content`. So through `put`, the pair
//! `(name, content)` cannot be varied independently: the same name only ever arrives with the same
//! bytes. First-wins and last-wins are therefore **observationally identical** through that API —
//! no input distinguishes them.
//!
//! ## THE GENERAL RULE (refined)
//!
//! The brief stated it as:
//!
//! > *A property defended by an invariant elsewhere in the system cannot be tested through an
//! > interface that enforces that invariant.*
//!
//! That is true but wider than what is mechanically checkable, and it under-specifies the signal.
//! The refined form this crate actually implements:
//!
//! > **A property that quantifies over a combination of inputs which the interface under test
//! > CONSTRUCTS RATHER THAN ACCEPTS is unreachable through that interface. Testing it there tests
//! > the constructor, not the property.**
//!
//! The refinement matters in three ways:
//!
//! 1. **It names the observable signal.** "Defended by an invariant elsewhere" is a semantic claim
//!    about the whole system. "The interface derives this parameter from that one" is visible in a
//!    signature and one line of the body. The second is checkable; the first is not.
//! 2. **It says what the test actually measures.** Testing collision policy through `put` does not
//!    weakly test collision policy — it tests SHA-512's collision resistance. The test is not
//!    inadequate, it is *about something else*.
//! 3. **It states the remedy in the same breath.** If the interface constructs the combination, the
//!    property needs a route that ACCEPTS it. That is exactly what `put_under(name, content)` is.
//!
//! ## TWO MECHANISMS, IN THIS ORDER
//!
//! The owner asked: *"is there a reason we may want to run an initial test to see if we need to
//! apply put_under prior to the tests running?"* — Yes, and it is the better primary gate.
//!
//! ### 1. THE REACHABILITY PRE-CHECK — static, cheap, runs first ([`audit`])
//!
//! The Defect-4 signal is **structural, not behavioural**. It is present in the signature and the
//! derivation before anything executes. So the pre-check asks, per declared property:
//!
//! > *Does any input to the public API distinguish the correct behaviour from the incorrect one?*
//!
//! If no, the property is [`Reach::Unreachable`] and MUST name a test-only route that reaches it.
//! **A declared property that is unreachable and names no route is a FAILURE** — reported by name,
//! before the suite runs, without executing a single test.
//!
//! This is a **necessary** condition. If no input can distinguish correct from incorrect, the
//! property is untestable, full stop. No mutation run is needed to establish that.
//!
//! ### 2. THE MUTATION REGISTRY — dynamic, expensive, runs second ([`MutationRegistry`])
//!
//! The pre-check is **not sufficient**. A property can be reachable in principle and still have no
//! test actually exercising it. Only running a mutation and watching for red establishes that.
//!
//! **The ordering is the cost argument:** the pre-check is a manifest walk (microseconds, no build).
//! A mutation run is a full `cargo test` per mutant (minutes each). Filtering statically first means
//! mutation never has to rediscover what a signature could have told us for free.
//!
//! ## WHAT THIS CRATE DOES NOT CLAIM
//!
//! **It does not make Defect 4 impossible.** Nothing here can. Deciding reachability in general is
//! undecidable, and this is a **sound-enough detector for one specific, recognisable shape** — a
//! parameter derived from another parameter, so the pair cannot be varied independently. Shapes
//! outside that are [`Reach::Undecided`], which is a REPORTED OUTCOME and never silently treated as
//! fine. See [`Audit`] for the denominator discipline.
//!
//! The achievable goal, stated honestly: **a property that cannot be distinguished through its own
//! interface is DETECTED and made LOUD at check time, rather than discovered by luck months later.**
//!
//! ## Denominator discipline
//!
//! Every figure this crate produces carries its denominator. [`Audit`] reports
//! `reachable + unreachable_with_route + unreachable_without_route + undecided == declared`, and
//! that identity is asserted in [`Audit::denominator_holds`]. A count of "properties checked" that
//! does not add up to the number declared is a silently narrowed denominator — this project's
//! single most common defect, 7 recorded instances. The identity makes narrowing a panic, not a
//! quieter number.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

/// Deriving route declarations FROM SOURCE, so a hand-written manifest cannot mis-declare a
/// `Derived` parameter as `Free` and pass silently — closes §9 item 2 of `SYNTHYRION_MUTATION_GATE.md`.
/// See the module docs for the precise boundary of what the targeted scanner can and cannot see.
pub mod derive;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

// ---------------------------------------------------------------------------------------------
// THE DERIVATION MODEL
// ---------------------------------------------------------------------------------------------

/// How a public-API parameter gets its value.
///
/// This is the whole basis of the static analysis, so it is deliberately a CLOSED enumeration with
/// no catch-all "other" arm. A shape nobody modelled must be [`Origin::Opaque`] and therefore land
/// in [`Reach::Undecided`] — visible — rather than being silently absorbed by a default that reads
/// as "fine".
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    /// The caller supplies it directly and may choose any value in the type. `content` in
    /// `put(content)`. Two `Free` parameters can be varied independently.
    Free,
    /// The interface COMPUTES it from the named parameters. `name` in `put`, derived from
    /// `content` via `blob_name`. **This is the Defect-4 shape.** A parameter that is `Derived`
    /// cannot be varied independently of its sources — so no caller can present a disagreeing pair.
    Derived {
        /// The parameters this one is computed from. Non-empty by construction — see
        /// [`Param::derived`], which refuses an empty source list.
        from: Vec<String>,
        /// The function that computes it, for the report. `"blob_name"`.
        by: String,
    },
    /// A value the interface holds and the caller cannot influence at all (a constant, internal
    /// state, a clock). Cannot be varied by any caller.
    Fixed,
    /// **Modelled as unknown, on purpose.** The declarer could not classify it. Any property
    /// quantifying over an `Opaque` parameter is [`Reach::Undecided`] — reported, never assumed
    /// reachable.
    Opaque,
}

/// One parameter of one public-API route.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Param {
    pub name: String,
    pub origin: Origin,
}

impl Param {
    /// A caller-chosen parameter.
    pub fn free(name: &str) -> Param {
        Param { name: String::from(name), origin: Origin::Free }
    }

    /// A parameter the interface computes from others.
    ///
    /// # Panics
    ///
    /// If `from` is empty. A "derived from nothing" parameter is a contradiction, and permitting it
    /// would let a declaration claim the Defect-4 shape while naming no source — a declaration that
    /// cannot be wrong. Refused at construction.
    pub fn derived(name: &str, by: &str, from: &[&str]) -> Param {
        assert!(
            !from.is_empty(),
            "Param::derived({name}) declares no source parameters — a derived value with no source \
             is not a derivation. Use Param::fixed or Param::opaque."
        );
        Param {
            name: String::from(name),
            origin: Origin::Derived {
                from: from.iter().map(|s| String::from(*s)).collect(),
                by: String::from(by),
            },
        }
    }

    /// A parameter no caller can influence.
    pub fn fixed(name: &str) -> Param {
        Param { name: String::from(name), origin: Origin::Fixed }
    }

    /// A parameter whose origin the declarer could not classify. Forces `Undecided`.
    pub fn opaque(name: &str) -> Param {
        Param { name: String::from(name), origin: Origin::Opaque }
    }
}

/// A public-API route: a function a caller can reach, and where its parameters come from.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Route {
    pub name: String,
    pub params: Vec<Param>,
    /// `true` if this route exists only for tests (like `put_under`). A test-only route is a valid
    /// answer to "how is this unreachable property reached", and a production route is not required
    /// to be one.
    pub test_only: bool,
}

impl Route {
    pub fn public(name: &str, params: Vec<Param>) -> Route {
        Route { name: String::from(name), params, test_only: false }
    }

    /// A route that exists to make an otherwise-unreachable property observable. `put_under`.
    pub fn test_route(name: &str, params: Vec<Param>) -> Route {
        Route { name: String::from(name), params, test_only: true }
    }

    fn param(&self, name: &str) -> Option<&Param> {
        self.params.iter().find(|p| p.name == name)
    }

    /// Can a caller of this route vary every one of `over` independently of the others?
    ///
    /// Returns `Err(reason)` naming the first obstruction found, so the report can say WHY rather
    /// than only that something was wrong.
    ///
    /// `Opaque` is reported distinctly from `Derived`/`Fixed` because the caller must be able to
    /// tell "this route provably cannot vary them" from "nobody classified this route".
    fn can_vary_independently(&self, over: &[String]) -> Result<(), Obstruction> {
        for want in over {
            let Some(p) = self.param(want) else {
                return Err(Obstruction::NoSuchParam { route: self.name.clone(), param: want.clone() });
            };
            match &p.origin {
                Origin::Free => {}
                Origin::Fixed => {
                    return Err(Obstruction::Fixed { route: self.name.clone(), param: want.clone() })
                }
                Origin::Opaque => {
                    return Err(Obstruction::Opaque { route: self.name.clone(), param: want.clone() })
                }
                Origin::Derived { from, by } => {
                    // THE DEFECT-4 TEST, and the single most important branch in this crate.
                    //
                    // A derived parameter is only an obstruction to varying `over` INDEPENDENTLY if
                    // one of the other quantified parameters is among its sources. If `name` is
                    // derived from `content`, then a property over {name, content} cannot be
                    // reached: fixing content fixes name.
                    //
                    // If it is derived from something OUTSIDE `over`, the pair may still be varied
                    // freely with respect to each other, and this is not the Defect-4 shape.
                    for src in from {
                        if over.iter().any(|o| o == src) {
                            return Err(Obstruction::DerivedFromSibling {
                                route: self.name.clone(),
                                param: want.clone(),
                                source: src.clone(),
                                by: by.clone(),
                            });
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Why a route cannot present the required combination of inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Obstruction {
    /// **THE DEFECT-4 SHAPE.** `param` is computed from `source`, and both are quantified over, so
    /// no caller can make them disagree.
    DerivedFromSibling { route: String, param: String, source: String, by: String },
    /// The caller cannot influence this parameter at all.
    Fixed { route: String, param: String },
    /// Unclassified — forces `Undecided`, never a pass.
    Opaque { route: String, param: String },
    /// The route does not take this parameter, so it cannot quantify over it.
    NoSuchParam { route: String, param: String },
}

impl fmt::Display for Obstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Obstruction::DerivedFromSibling { route, param, source, by } => write!(
                f,
                "`{route}` DERIVES `{param}` from `{source}` via `{by}` — the pair cannot disagree, \
                 so no input distinguishes correct from incorrect behaviour here"
            ),
            Obstruction::Fixed { route, param } => {
                write!(f, "`{route}` fixes `{param}`; no caller can vary it")
            }
            Obstruction::Opaque { route, param } => {
                write!(f, "`{route}` declares `{param}` as Opaque — origin unclassified")
            }
            Obstruction::NoSuchParam { route, param } => {
                write!(f, "`{route}` has no parameter `{param}`")
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// PROPERTIES
// ---------------------------------------------------------------------------------------------

/// A property someone claims the test suite establishes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Property {
    /// Stable identifier used in reports and in the mutation registry. `"first-wins-on-collision"`.
    pub id: String,
    /// What the property says, for a human reading the failure.
    pub statement: String,
    /// The parameters the property quantifies over. Collision policy quantifies over
    /// `["name", "content"]`: it is a claim about what happens when a name arrives with content
    /// that did not produce it.
    pub over: Vec<String>,
    /// Routes offered as reaching this property. A property is reachable if ANY of these can vary
    /// `over` independently.
    pub via: Vec<String>,
}

impl Property {
    pub fn new(id: &str, statement: &str, over: &[&str], via: &[&str]) -> Property {
        Property {
            id: String::from(id),
            statement: String::from(statement),
            over: over.iter().map(|s| String::from(*s)).collect(),
            via: via.iter().map(|s| String::from(*s)).collect(),
        }
    }
}

/// The verdict for one property. **Four outcomes, and `Undecided` is a real one.**
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reach {
    /// Some route can present inputs that distinguish correct from incorrect. Testable as-is.
    Reachable { via: String },
    /// No production route can distinguish the behaviours, but a TEST-ONLY route can. This is the
    /// `put_under` state — the correct, shipped resolution.
    UnreachableWithRoute { blocked: Vec<Obstruction>, route: String },
    /// **THE FAILURE.** No route reaches it at all. Defect 4's pre-fix state. Whatever the suite is
    /// testing, it is not this property.
    UnreachableNoRoute { blocked: Vec<Obstruction> },
    /// Could not be decided — an `Opaque` parameter, or a route that was never declared. **Reported,
    /// never bucketed as reachable.** Reachability is undecidable in general; this is where that
    /// shows up honestly instead of being hidden.
    Undecided { why: Vec<Obstruction> },
}

impl Reach {
    /// Does this verdict fail the gate? Only `UnreachableNoRoute`.
    ///
    /// `Undecided` deliberately does NOT fail: it means the analysis could not speak, and failing
    /// on it would make the gate un-adoptable and push declarers toward mislabelling `Opaque` as
    /// `Free` to get green — which would convert a visible unknown into an invisible false pass.
    /// It is counted and reported instead. That is a real limit, stated in [`Audit`].
    pub fn is_failure(&self) -> bool {
        matches!(self, Reach::UnreachableNoRoute { .. })
    }
}

/// One crate's declaration: its public routes and the properties claimed over them.
#[derive(Clone, Debug, Default)]
pub struct Manifest {
    pub crate_name: String,
    pub routes: Vec<Route>,
    pub properties: Vec<Property>,
}

impl Manifest {
    pub fn new(crate_name: &str) -> Manifest {
        Manifest { crate_name: String::from(crate_name), routes: Vec::new(), properties: Vec::new() }
    }

    pub fn route(mut self, r: Route) -> Manifest {
        self.routes.push(r);
        self
    }

    pub fn property(mut self, p: Property) -> Manifest {
        self.properties.push(p);
        self
    }

    fn find(&self, name: &str) -> Option<&Route> {
        self.routes.iter().find(|r| r.name == name)
    }

    /// Classify ONE property. The core of the pre-check.
    pub fn classify(&self, p: &Property) -> Reach {
        let mut blocked = Vec::new();
        let mut undecided = Vec::new();
        let mut test_route: Option<(String, Vec<Obstruction>)> = None;

        for route_name in &p.via {
            let Some(route) = self.find(route_name) else {
                // A named route that was never declared is an UNKNOWN, not a pass and not a
                // failure. Treating it as a pass would let a typo satisfy the gate.
                undecided.push(Obstruction::NoSuchParam {
                    route: route_name.clone(),
                    param: String::from("<route not declared in manifest>"),
                });
                continue;
            };

            match route.can_vary_independently(&p.over) {
                Ok(()) => {
                    if route.test_only {
                        // A test-only route that CAN vary them is the remedy — but only record it;
                        // a production route that also works outranks it and is found by continuing.
                        test_route.get_or_insert((route.name.clone(), Vec::new()));
                    } else {
                        return Reach::Reachable { via: route.name.clone() };
                    }
                }
                Err(Obstruction::Opaque { route: r, param }) => {
                    undecided.push(Obstruction::Opaque { route: r, param });
                }
                Err(o) => blocked.push(o),
            }
        }

        // An `Opaque` anywhere means the analysis could not decide. Reported ahead of any failure
        // verdict, because claiming "definitely unreachable" on the strength of a parameter nobody
        // classified would be a confident-and-wrong claim.
        if !undecided.is_empty() {
            return Reach::Undecided { why: undecided };
        }
        if let Some((route, _)) = test_route {
            return Reach::UnreachableWithRoute { blocked, route };
        }
        Reach::UnreachableNoRoute { blocked }
    }

    /// Run the pre-check over every declared property.
    pub fn audit(&self) -> Audit {
        let verdicts: Vec<(String, Reach)> =
            self.properties.iter().map(|p| (p.id.clone(), self.classify(p))).collect();
        Audit { crate_name: self.crate_name.clone(), declared: self.properties.len(), verdicts }
    }
}

/// Convenience: run the pre-check over a manifest.
pub fn audit(m: &Manifest) -> Audit {
    m.audit()
}

// ---------------------------------------------------------------------------------------------
// THE AUDIT — every figure carries its denominator
// ---------------------------------------------------------------------------------------------

/// The result of the pre-check over one crate.
///
/// # The denominator is the point
///
/// `reachable + unreachable_with_route + unreachable_no_route + undecided == declared`.
/// [`Self::denominator_holds`] asserts it, and [`Self::report`] prints it. A count that does not
/// add up is a silently narrowed denominator, which is this project's most frequent defect class.
///
/// # What `declared` does NOT include — a real hole, named
///
/// `declared` is the number of properties SOMEONE WROTE DOWN. A property nobody declared is
/// invisible to this gate entirely. This mechanism raises the floor from "untestable properties are
/// found by luck" to "untestable DECLARED properties are found at check time". It does not and
/// cannot enumerate the properties a crate ought to have claimed.
#[derive(Clone, Debug)]
pub struct Audit {
    pub crate_name: String,
    /// **THE DENOMINATOR.** Properties declared in the manifest.
    pub declared: usize,
    pub verdicts: Vec<(String, Reach)>,
}

impl Audit {
    pub fn count(&self, f: impl Fn(&Reach) -> bool) -> usize {
        self.verdicts.iter().filter(|(_, r)| f(r)).count()
    }

    pub fn reachable(&self) -> usize {
        self.count(|r| matches!(r, Reach::Reachable { .. }))
    }
    pub fn unreachable_with_route(&self) -> usize {
        self.count(|r| matches!(r, Reach::UnreachableWithRoute { .. }))
    }
    /// The gate's failures.
    pub fn unreachable_no_route(&self) -> usize {
        self.count(|r| matches!(r, Reach::UnreachableNoRoute { .. }))
    }
    pub fn undecided(&self) -> usize {
        self.count(|r| matches!(r, Reach::Undecided { .. }))
    }

    /// The four buckets must account for every declared property, with none double-counted.
    pub fn denominator_holds(&self) -> bool {
        self.verdicts.len() == self.declared
            && self.reachable()
                + self.unreachable_with_route()
                + self.unreachable_no_route()
                + self.undecided()
                == self.declared
    }

    /// Properties that FAIL the gate, with the reason, for a `file:line`-style report.
    pub fn failures(&self) -> Vec<(&str, &Reach)> {
        self.verdicts
            .iter()
            .filter(|(_, r)| r.is_failure())
            .map(|(id, r)| (id.as_str(), r))
            .collect()
    }

    pub fn passed(&self) -> bool {
        self.failures().is_empty()
    }

    /// A high-contrast report. Every line states its denominator.
    pub fn report(&self) -> String {
        use core::fmt::Write as _;
        let mut s = String::new();
        let _ = writeln!(s, "REACHABILITY PRE-CHECK — {}", self.crate_name);
        let _ = writeln!(s, "  declared properties (DENOMINATOR): {}", self.declared);
        let _ = writeln!(s, "  reachable via production route:    {}", self.reachable());
        let _ = writeln!(s, "  unreachable, test route named:     {}", self.unreachable_with_route());
        let _ = writeln!(s, "  UNREACHABLE, NO ROUTE (FAILURE):   {}", self.unreachable_no_route());
        let _ = writeln!(s, "  UNDECIDED (reported, not assumed): {}", self.undecided());
        let _ = writeln!(
            s,
            "  denominator identity holds:        {}",
            if self.denominator_holds() { "YES" } else { "NO — NARROWED" }
        );
        for (id, r) in &self.verdicts {
            match r {
                Reach::Reachable { via } => {
                    let _ = writeln!(s, "  [reachable] {id} via `{via}`");
                }
                Reach::UnreachableWithRoute { route, blocked } => {
                    let _ = writeln!(s, "  [ok/test-route] {id} -> `{route}`");
                    for b in blocked {
                        let _ = writeln!(s, "        blocked: {b}");
                    }
                }
                Reach::UnreachableNoRoute { blocked } => {
                    let _ = writeln!(s, "  [FAIL] {id} — UNREACHABLE, NO TEST-ONLY ROUTE NAMED");
                    for b in blocked {
                        let _ = writeln!(s, "        {b}");
                    }
                }
                Reach::Undecided { why } => {
                    let _ = writeln!(s, "  [UNDECIDED] {id}");
                    for w in why {
                        let _ = writeln!(s, "        {w}");
                    }
                }
            }
        }
        s
    }
}

// ---------------------------------------------------------------------------------------------
// MECHANISM 2 — THE MUTATION REGISTRY
// ---------------------------------------------------------------------------------------------

/// What happened when a mutation was applied and the suite re-run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutationOutcome {
    /// The suite went RED. The mutation was detected — this is the good outcome.
    Killed,
    /// **The suite stayed GREEN. This is Defect 4.** The mutation survived; the suite does not test
    /// what it claims to.
    Survived,
    /// The mutation did not compile or the run did not complete. **Explicitly NOT a pass** — the
    /// `synthyrion_buildgate` discipline: `Support::Unavailable` yields `Assurance::DidNotRun`, never an
    /// assurance.
    DidNotRun,
}

/// One declared mutation: a change to source that a named property's tests MUST detect.
#[derive(Clone, Debug)]
pub struct Mutation {
    /// The property this mutation attacks. Must match a [`Property::id`].
    pub property: String,
    /// Where the mutation is applied, for the `file:line` report.
    pub file: String,
    pub line: u32,
    /// The original text.
    pub from: String,
    /// The mutated text.
    pub to: String,
    /// What the last recorded run produced.
    pub outcome: MutationOutcome,
}

impl Mutation {
    pub fn new(
        property: &str,
        file: &str,
        line: u32,
        from: &str,
        to: &str,
        outcome: MutationOutcome,
    ) -> Mutation {
        Mutation {
            property: String::from(property),
            file: String::from(file),
            line,
            from: String::from(from),
            to: String::from(to),
            outcome,
        }
    }

    /// `file:line` — so a failure names a location a person can open.
    pub fn at(&self) -> String {
        use core::fmt::Write as _;
        let mut s = String::new();
        let _ = write!(s, "{}:{}", self.file, self.line);
        s
    }
}

/// The set of mutations declared for a crate, plus what the manifest said about each property.
///
/// # The mutation set IS the boundary
///
/// Mutation testing detects exactly the mutations in the set and nothing else. A gate reporting
/// "all mutations caught" is reporting about ITS OWN LIST, not about the space of possible defects.
/// [`MutationAudit::uncovered_properties`] therefore names every declared property with NO mutation
/// — the boundary, stated rather than left to be inferred from a clean report.
#[derive(Clone, Debug, Default)]
pub struct MutationRegistry {
    pub crate_name: String,
    pub mutations: Vec<Mutation>,
}

impl MutationRegistry {
    pub fn new(crate_name: &str) -> MutationRegistry {
        MutationRegistry { crate_name: String::from(crate_name), mutations: Vec::new() }
    }

    /// Named `with_mutation`, not `add`: `add` reads as `std::ops::Add::add` on a type that has no
    /// arithmetic meaning, which is exactly the confusion this rename removes.
    pub fn with_mutation(mut self, m: Mutation) -> MutationRegistry {
        self.mutations.push(m);
        self
    }

    /// Cross the mutation results against the manifest's declared properties.
    pub fn audit_against(&self, m: &Manifest) -> MutationAudit {
        let declared: Vec<String> = m.properties.iter().map(|p| p.id.clone()).collect();
        let attacked: BTreeSet<String> =
            self.mutations.iter().map(|x| x.property.clone()).collect();
        let uncovered: Vec<String> =
            declared.iter().filter(|d| !attacked.contains(*d)).cloned().collect();
        // A mutation naming a property that does not exist is a dangling declaration: it looks like
        // coverage in a count and covers nothing.
        let declared_set: BTreeSet<&String> = declared.iter().collect();
        let dangling: Vec<String> = self
            .mutations
            .iter()
            .filter(|x| !declared_set.contains(&x.property))
            .map(|x| x.property.clone())
            .collect();

        let mut by_outcome: BTreeMap<&'static str, usize> = BTreeMap::new();
        for x in &self.mutations {
            let k = match x.outcome {
                MutationOutcome::Killed => "killed",
                MutationOutcome::Survived => "survived",
                MutationOutcome::DidNotRun => "did_not_run",
            };
            *by_outcome.entry(k).or_insert(0) += 1;
        }

        MutationAudit {
            crate_name: self.crate_name.clone(),
            declared_properties: declared.len(),
            mutations: self.mutations.len(),
            killed: *by_outcome.get("killed").unwrap_or(&0),
            survived: self
                .mutations
                .iter()
                .filter(|x| x.outcome == MutationOutcome::Survived)
                .map(|x| (x.property.clone(), x.at()))
                .collect(),
            did_not_run: *by_outcome.get("did_not_run").unwrap_or(&0),
            uncovered_properties: uncovered,
            dangling_mutations: dangling,
        }
    }
}

/// The mutation-run result, with the boundary stated.
#[derive(Clone, Debug)]
pub struct MutationAudit {
    pub crate_name: String,
    /// **DENOMINATOR for coverage.** How many properties exist to be attacked.
    pub declared_properties: usize,
    /// **DENOMINATOR for the kill rate.** How many mutations were declared.
    pub mutations: usize,
    pub killed: usize,
    /// **THE FAILURES**, each with `property` and `file:line`.
    pub survived: Vec<(String, String)>,
    /// Never counted as a pass.
    pub did_not_run: usize,
    /// **THE BOUNDARY.** Declared properties with no mutation attacking them — undetected by
    /// construction.
    pub uncovered_properties: Vec<String>,
    /// Mutations naming a property that is not declared: coverage that covers nothing.
    pub dangling_mutations: Vec<String>,
}

impl MutationAudit {
    /// A survivor, a non-run, or a dangling mutation all fail. `DidNotRun` failing is the
    /// `synthyrion_buildgate` rule: absence of a result is never a result.
    pub fn passed(&self) -> bool {
        self.survived.is_empty() && self.did_not_run == 0 && self.dangling_mutations.is_empty()
    }

    pub fn denominator_holds(&self) -> bool {
        self.killed + self.survived.len() + self.did_not_run == self.mutations
    }

    pub fn report(&self) -> String {
        use core::fmt::Write as _;
        let mut s = String::new();
        let _ = writeln!(s, "MUTATION RUN — {}", self.crate_name);
        let _ = writeln!(s, "  declared properties (DENOMINATOR): {}", self.declared_properties);
        let _ = writeln!(s, "  mutations declared (DENOMINATOR):  {}", self.mutations);
        let _ = writeln!(s, "  killed (suite went RED):           {}", self.killed);
        let _ = writeln!(s, "  SURVIVED (suite stayed GREEN):     {}", self.survived.len());
        let _ = writeln!(s, "  DID NOT RUN (never a pass):        {}", self.did_not_run);
        let _ = writeln!(
            s,
            "  denominator identity holds:        {}",
            if self.denominator_holds() { "YES" } else { "NO — NARROWED" }
        );
        for (p, at) in &self.survived {
            let _ = writeln!(s, "  [FAIL] mutation SURVIVED for `{p}` at {at}");
        }
        for p in &self.dangling_mutations {
            let _ = writeln!(s, "  [FAIL] mutation names undeclared property `{p}`");
        }
        let _ = writeln!(
            s,
            "  BOUNDARY — declared properties with NO mutation: {} of {}",
            self.uncovered_properties.len(),
            self.declared_properties
        );
        for p in &self.uncovered_properties {
            let _ = writeln!(s, "        uncovered: {p}");
        }
        s
    }
}
