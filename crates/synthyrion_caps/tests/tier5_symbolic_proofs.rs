// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 5 — SYMBOLIC contracts over `synthyrion_caps`, the security core, on UNBOUNDED domains.
//!
//! # Why this file exists when `proofs.rs` is already exhaustive
//!
//! `proofs.rs` (tier 4) enumerates. It is genuinely exhaustive over the lattice it walks — all
//! 128×128 `(parent, keep)` pairs, all 128×128×128 triples — and that is the right proof for the
//! seven declared rights. But enumeration has a hard edge, and every property in that file stops at
//! it:
//!
//!   * `Rights` is a `u32`. `from_bits_truncate` accepts **all 2^32** raw values; P6 walks 1,024 of
//!     them plus 100,000 strided samples. That is 0.0023% of the input space.
//!   * `Cap::object` is a `u64`. P5 checks **six** object ids. That is 6 of 2^64.
//!   * A future eighth right on bit 7 moves `SUBSETS` from 128 to 256 and every tier-4 count with it.
//!     A theorem quantified over the whole word does not move.
//!
//! Tier 5 answers the questions enumeration cannot reach: not "does it hold for the values we
//! listed" but "does it hold for **every** value of a 64-bit word, decided without visiting any of
//! them". The engine is [`synthyrion_verify::symbolic`] — first-party interval abstract interpretation with
//! branch-and-bound refinement, zero dependencies, no external solver and no external binary. It
//! degrades to [`SymVerdict::Unknown`] rather than guessing, and `Unknown` is reported here as a
//! result, never hidden.
//!
//! # The contract is read from the DOC COMMENTS, never off the implementation
//!
//! Each property below quotes the sentence in `synthyrion_caps`' own documentation that it is checking, and
//! the symbolic form is written from that sentence. Writing the property off the code would produce
//! `x & k == x & k` — true by construction, informative about nothing, and the exact defect that left
//! `W1`/`W3` green while they reimplemented the scheme they were supposed to be testing.
//!
//! The bridge from the sentence to the symbolic form is stated explicitly for every property, because
//! that bridge is the only place an error can hide: the engine cannot be wrong about `(x & k) <= x`,
//! but this file can be wrong about whether `(x & k) <= x` is what `Cap::attenuate` does. So each
//! theorem is accompanied by a **concrete anchor** — the real `Cap` API evaluated at the witness or at
//! the boundary — so the symbolic claim and the shipping code are pinned to each other rather than
//! merely coexisting.
//!
//! # Every theorem has a refutation control on the same sweep
//!
//! A contract that cannot be refuted is not a contract. For each property below the engine is also
//! handed the **negation-shaped twin** — the same expression with the comparison inverted, or the
//! same law with one constant corrupted — and is required to return `Refuted` with a concrete
//! witness. A property whose positive form is `Proven` and whose twin is *also* `Proven`, or is
//! `Unknown`, would mean the engine is not discriminating and the `Proven` is worth nothing. That is
//! the `proof_activation_gate_full_truth_table` failure mode (green with the check deleted) expressed
//! at tier 5, and it is checked here rather than assumed.
//!
//!   X1 ATTENUATION ONLY EVER NARROWS, OVER ALL 2^64 RIGHTS WORDS — in two halves, because the
//!      engine decides them at wildly different cost and saying so is the whole point:
//!        **X1a THE KEEP BOUND** — `(parent & keep) <= keep` for **every** keep-set including
//!        `u64::MAX`, `Proven` at ZERO refinement. The child never exceeds what was asked for.
//!        **X1b THE PARENT BOUND** — `(parent & keep) <= parent`, the delegation argument proper.
//!        Also `Proven`, but the refinement cost is LINEAR IN `keep` (measured: minimal budget
//!        ≈ keep + 55), which is a cost wall rather than an undecidability wall and is pinned as
//!        such. This is the whole delegation argument quantified over the entire word rather than
//!        the 128 subsets tier 4 can walk.
//!   X2 NO AMBIENT AUTHORITY — an emptied capability admits no non-empty request. `Proven` over the
//!      request sets, with the empty request `Refuted` because every capability must admit it — the
//!      one input that distinguishes "superset containment" from "non-empty intersection".
//!   X3 TRUNCATION IS BOUNDED OVER ALL 2^32 RAW VALUES — `from_bits_truncate` can never produce a
//!      value above the declared mask. P6 sampled 0.0023% of this domain; here it is the whole of it,
//!      and then the whole of `u64` besides.
//!   X4 ATTENUATION CANNOT MOVE THE CAPABILITY, OVER ALL 2^64 OBJECT IDS — P5's six ids become the
//!      entire address space.
//!   X5 THE ENGINE DISCRIMINATES — the census. Every theorem's twin, collected, must refute; and the
//!      DECIDED count is reported, never the enumerated one.
//!   X6 WHAT THE DSL COULD NOT EXPRESS — the composition law, reported honestly as `Unknown` with a
//!      live refutation on the same sweep. **This is the MIR-lifting gap and it is recorded as a
//!      result, not omitted.**
//!
//! # WHICH HALF ACTUALLY CATCHES A DEFECT — measured, not assumed
//!
//! Six defects were induced in `synthyrion_caps` itself (never in the checker), each reverted
//! byte-identically by SHA-256 afterwards. What caught them is the interesting part, and it is not
//! flattering to the symbolic half:
//!
//! | induced defect (in `synthyrion_caps/src/lib.rs`)      | caught by                       | symbolic half |
//! |-------------------------------------------------|---------------------------------|---------------|
//! | `intersection` computes `\|` instead of `&`      | X1b anchor, X6 control anchor   | stayed green  |
//! | `from_bits_truncate` drops its mask             | X3 witness anchor               | stayed green  |
//! | `contains` becomes `!= 0` (intersection test)   | X2 **twin** anchor, at `req = 0` | stayed green  |
//! | `attenuate` moves the object id (`object ^ 1`)  | X4 anchor, X6 anchor            | stayed green  |
//! | `ALL` gains undeclared bit 7                    | X3 witness anchor               | stayed green  |
//! | `DECRYPT` collides with `SIGN` (`1 << 5`)       | X2 anchor, X3 witness anchor    | stayed green  |
//!
//! **Every one was caught by a CONCRETE ANCHOR, and the symbolic verdict never moved.** That is not
//! a flaw in the anchors; it is the honest shape of what an interval engine over a bit-mask type can
//! see. `(x & keep) <= x` is a theorem of `u64` arithmetic — it stays true no matter what
//! `intersection` does, because the symbolic model *is* `&` and the defect is that the code stopped
//! being `&`. The engine proves the model; the anchors prove the model is the code. A file carrying
//! only the symbolic halves would have been green through all six, and would have looked exactly as
//! rigorous.
//!
//! This is stated here rather than discovered later because it is the single most important thing to
//! know about tier 5 as it currently stands: **the symbolic verdicts are claims about the ALGEBRA;
//! the anchors are what bind that algebra to the shipping function.** Remove the anchors and the
//! remainder is a proof about arithmetic that no longer mentions `synthyrion_caps`.
//!
//! The route to a symbolic half that *would* have caught them is the same one X6 names: an `Expr`
//! that can be LIFTED FROM THE FUNCTION rather than transcribed alongside it. That is the
//! MIR-lifting gap, and this table is the measurement of how much it currently costs.
//!
//! # THAT ROUTE HAS NOW BEEN BUILT — `synthyrion_vlift`, 2026-08-03
//!
//! `crates/synthyrion_vlift` lifts a real function body out of `rustc --emit=mir` (via `synthyrion_vmir`'s CFG)
//! into `Expr`/`Prop`, and `crates/synthyrion_vlift/tests/induction_proofs.rs` re-runs the experiment above
//! with the model LIFTED instead of transcribed. Each defect is induced in real SOURCE, compiled by
//! real rustc, and the lifted verdict is required to move off `Proven`:
//!
//! | induced defect (in the lifted source)           | hand-written symbolic | LIFTED symbolic |
//! |-------------------------------------------------|-----------------------|-----------------|
//! | `intersection` computes `\|` instead of `&`      | stayed green          | **REFUTED**     |
//! | `attenuate` moves the object id (`object ^ 1`)  | stayed green          | **REFUTED**     |
//! | `from_bits_truncate` drops its mask             | stayed green          | **REFUTED**     |
//! | `ALL` gains undeclared bit 7                    | stayed green          | **REFUTED**     |
//! | `contains` becomes `!= 0` (intersection test)   | stayed green          | **REFUTED**     |
//! | `DECRYPT` collides with `SIGN` (`1 << 5`)       | stayed green          | still NOT caught|
//!
//! The last row is honest and structural: a flag collision is a defect in two CONSTANT
//! DECLARATIONS, and a constant compiles to no function body, so there is no MIR to lift. It is
//! caught by the tier-4 anchors and nothing about lifting changes that.
//!
//! **The anchors below STAY.** Lifting does not retire them — it covers a different failure (the
//! contract drifting from the code) and has its own hard limit: the REAL `Cap::attenuate` takes
//! `&self` and returns a struct, which `synthyrion_vlift` REFUSES for want of a memory model. The lifted
//! proofs are over standalone scalar functions carrying the same logic. Both halves are load-bearing,
//! and `synthyrion_vlift/tests/induction_proofs.rs::defect_6` asserts that limit rather than glossing it.
//!
//! # What this file does NOT establish
//!
//!   * **Unforgeability.** A `Cap` is a plain value with a public `new`. The MAC seal lives in
//!     `synthyrion_capauth` and is proven there; nothing below touches it.
//!   * **Revocation.** `synthyrion_caps` has no revocation surface at all — there is no `revoke`, no
//!     generation counter and no revocation table in the crate. A "revocation is total" theorem here
//!     would be a proof about an API that does not exist, which is worse than no proof. Recorded in
//!     X6 as an absence rather than dressed up as a property.
//!   * **Precision.** `Unknown` is a legal answer everywhere and is never counted as a proof.

use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_verify::symbolic::{prove_forall_n, prove_forall_refine, Expr, Iv, Prop, SymVerdict};

// ══ the spec, transcribed ════════════════════════════════════════════════════════════════════════

/// The seven declared rights, **transcribed from the module documentation** of `synthyrion_caps`:
/// `READ = 1 << 0, WRITE = 1 << 1, EXECUTE = 1 << 2, MAP = 1 << 3, GRANT = 1 << 4, SIGN = 1 << 5,
/// DECRYPT = 1 << 6`. Not read back out of `Rights::ALL`, which is what makes the bound in X3 a claim
/// about the spec rather than a tautology about the code.
const SPEC_ALL: u64 = 1 | 2 | 4 | 8 | 16 | 32 | 64;

/// Refinement budget. Generous enough that a decidable property is decided, small enough that an
/// undecidable one reports `Unknown` promptly instead of grinding.
const BUDGET: u32 = 1_024;

fn x() -> Expr {
    Expr::var_at(0)
}

fn c(v: u64) -> Expr {
    Expr::c(v)
}

/// The whole 64-bit domain. Every theorem below that says "over all 2^64" quantifies over this.
fn all() -> Iv {
    Iv::full()
}

/// A tally of symbolic verification conditions, separating what the engine **decided** from what it
/// merely looked at.
///
/// This exists because [`SymVerdict::Proven`] carries no `cases` figure — unlike the tier-4
/// [`synthyrion_verify::Verdict`], where `is_proven_nonvacuous` exists precisely because `is_proven` is
/// true for `Proven { cases: 0 }`. At tier 5 the equivalent trap is a sweep that returns `Unknown`
/// for every condition and is reported as "no failures". So `decided` counts only conditions that
/// came back `Proven` or `Refuted`, `unknown` counts the refusals, and every assertion below is
/// phrased against `decided`.
#[derive(Default, Debug)]
struct Tally {
    proven: u32,
    refuted: u32,
    unknown: u32,
}

impl Tally {
    fn record(&mut self, v: &SymVerdict) {
        match v {
            SymVerdict::Proven => self.proven += 1,
            SymVerdict::Refuted { .. } => self.refuted += 1,
            SymVerdict::Unknown => self.unknown += 1,
        }
    }
    /// Conditions the engine actually answered. **The number this file reports.**
    fn decided(&self) -> u32 {
        self.proven + self.refuted
    }
}

// ══ X1 — attenuation only ever narrows, over all 2^64 rights words ═══════════════════════════════

#[test]
fn proof_x1_attenuation_only_narrows_over_every_rights_word_in_the_u64_domain() {
    // THE SENTENCE, from `Cap::attenuate`'s doc comment:
    //
    //   "Derive a strictly-weaker capability for the same object. The result can never hold a right
    //    the parent lacked — monotone attenuation is the whole security argument."
    //
    // THE BRIDGE. `attenuate` computes `self.rights.intersection(keep)`, and `intersection` is
    // documented as `self.bits & other.bits`. "The result can never hold a right the parent lacked"
    // is, on the bit word, exactly: the child's word is a submask of the parent's word. For unsigned
    // integers, `a & k` is a submask of `a`, and a submask is never numerically greater — so the
    // sentence entails `(parent & keep) <= parent` for every parent and every keep.
    //
    // `<=` is weaker than submask-hood, and deliberately so: it is what the interval domain can
    // decide over an unbounded box, and it is not vacuous — X1's twin below shows the engine refutes
    // the moment the relation is inverted, and P1/P2 in `proofs.rs` establish the exact submask
    // property by enumeration over the 128-element lattice. The two tiers cover each other: tier 4
    // has the exact relation on a small domain, tier 5 has a weaker relation on the whole domain.
    //
    // Note the keep-sets: `u64::MAX` and `0xDEAD_BEEF_CAFE_0000` carry bits **no flag declares**.
    // Tier 4 cannot pose that question at all — `rights_of` only ever builds values under 128.
    //
    // ── X1a: THE KEEP BOUND, decided at ZERO refinement for every keep-set ──────────────────────
    //
    // `(parent & keep) <= keep` — the child never carries authority beyond what was asked for. The
    // interval transfer function for `And` maps `[lo, hi] & m` to `[0, min(m, hi)]`, so this is
    // exact with no splitting at all, for any keep-set up to and including `u64::MAX`. It is the
    // half of the theorem that scales.
    let all_keeps: [u64; 12] = [
        0,
        1,
        2,
        7,
        64,
        SPEC_ALL,
        128,
        0xFF,
        0xFFFF,
        0xDEAD_BEEF_CAFE_0000,
        u64::MAX >> 1,
        u64::MAX,
    ];
    let mut bound = Tally::default();
    for &keep in &all_keeps {
        let within_keep = Prop::Le(x().and(keep), c(keep));
        // Budget ZERO: no refinement is used, so this is the plain abstract interpretation deciding
        // the property outright over all 2^64. Passing a budget would hide that.
        let v = prove_forall_refine(&[all()], &within_keep, 0);
        bound.record(&v);
        assert_eq!(
            v,
            SymVerdict::Proven,
            "X1a failed for keep={keep:#x}: the child exceeded the keep-set over all 2^64"
        );
    }
    assert_eq!(bound.decided(), all_keeps.len() as u32, "X1a DECIDED count: {bound:?}");
    assert_eq!(bound.unknown, 0);

    // X1a's twin: tighten the bound by one. Every keep-set is itself reachable as a result (take
    // `parent = keep`), so `<= keep - 1` must be refuted. Without this the bound would be the
    // `x <= LIMIT`-where-LIMIT-is-the-constant-under-test defect: satisfied by any LIMIT at all.
    let mut bound_twin = Tally::default();
    for &keep in &all_keeps {
        if keep == 0 {
            continue; // `<= -1` is not expressible on unsigned; the case carries no content.
        }
        let v = prove_forall_refine(&[all()], &Prop::Le(x().and(keep), c(keep - 1)), 0);
        bound_twin.record(&v);
        let witness = match &v {
            SymVerdict::Refuted { witness } => witness[0],
            other => panic!("X1a's twin was not refuted for keep={keep:#x} (got {other:?})"),
        };
        assert_eq!(witness & keep, keep, "the witness must actually attain the keep-set bound");
    }
    assert_eq!(bound_twin.refuted, (all_keeps.len() - 1) as u32, "X1a twin: {bound_twin:?}");

    // ── X1b: THE PARENT BOUND — the delegation argument proper ──────────────────────────────────
    //
    // `(parent & keep) <= parent`. This is the sentence's actual content: the CHILD is under the
    // PARENT, not merely under the keep-set. The engine proves it, but only by refining until every
    // sub-box has `lo > keep` (where `[0, min(keep,hi)] <= [lo,hi]` becomes trivially true) or is a
    // single point. The measured minimal budget is ≈ `keep + 55` — LINEAR IN THE KEEP-SET.
    //
    // That is a cost wall, not an undecidability wall, and the distinction is load-bearing: at a
    // budget of 1,000,000 the engine returns `Proven` for `keep = 0x3FFFF`. So the keep-sets swept
    // here are the ones a `Rights` word can actually hold — every subset of the declared mask is
    // ≤ 127 — plus `0xFF` and `0x1FF` to cross beyond it, and the wall itself is pinned below.
    //
    // `0x3FF` is deliberately ABSENT: its measured minimum is 1,077 splits against a `BUDGET` of
    // 1,024, so it would report `Unknown`. Listing it and then relaxing `BUDGET` until it passed
    // would be the exact move this suite exists to catch — widening a proof's parameters until the
    // proof succeeds. The budget stays fixed and the sweep states what that budget reaches.
    let keeps: [u64; 9] = [0, 1, 2, 7, 64, SPEC_ALL, 128, 0xFF, 0x1FF];

    let mut t = Tally::default();
    for &keep in &keeps {
        let narrows = Prop::Le(x().and(keep), x());
        let v = prove_forall_refine(&[all()], &narrows, BUDGET);
        t.record(&v);
        assert_eq!(
            v,
            SymVerdict::Proven,
            "X1b failed for keep={keep:#x}: attenuation was not proven to narrow over all 2^64"
        );
    }

    // ── THE COST WALL — MOVED, 2026-08-03, AND THIS IS THE ASSERTION THAT CAUGHT IT ───────────────
    //
    // The pin that used to live here required `keep = 0xFFFF` to come back `Unknown` at `BUDGET`,
    // and said in its own message: *"This assertion exists so that a future bitvector domain (see
    // X6), which would decide this in constant time, shows up as this assertion breaking rather
    // than as a silent speedup nobody notices. […] If a bitvector domain has landed, promote the
    // keep-sets above and update this pin."*
    //
    // That is exactly what happened. `synthyrion_verify::symbolic` gained `bitwise_dominates`, a
    // structural rule deciding `x & m <= x` (and `x <= x | m`, `x >> k <= x`, `x % m <= x`) from the
    // SHAPE of the two terms rather than from their intervals — because `x & y <= x` is a theorem of
    // unsigned bitwise arithmetic that no interval can see, both sides being `[0, u64::MAX]`.
    //
    // The rule was added for `synthyrion_vlift`, which lifts `Expr` straight out of the compiler's MIR: the
    // delegation argument for the REAL `Cap::attenuate` is `(rights & keep) <= rights` over two
    // variables, and it came back `Unknown` — leaving the induced-defect experiment unable to
    // establish its own control.
    //
    // So the wall is gone, and the pin is inverted rather than deleted: what is now asserted is that
    // the previously-unreachable case is decided at ZERO refinement, so that a regression which
    // LOSES the rule shows up here as loudly as its arrival did.
    let formerly_walled = prove_forall_refine(&[all()], &Prop::Le(x().and(0xFFFF), x()), 0);
    assert_eq!(
        formerly_walled,
        SymVerdict::Proven,
        "keep=0xFFFF needed ≈keep+55 splits under the interval domain alone and is now expected at \
         ZERO refinement via the bitwise dominance rule. An Unknown here means that rule was lost."
    );
    // And the wall is gone for the whole family, not just the one value that used to be pinned —
    // including `0x3FF`, which the comment above records as deliberately ABSENT from the sweep
    // because its measured minimum of 1,077 splits exceeded `BUDGET`. It is now free.
    for keep in [0x3FFu64, 0xFFFF, 0x3FFFF, u64::MAX] {
        assert_eq!(
            prove_forall_refine(&[all()], &Prop::Le(x().and(keep), x()), 0),
            SymVerdict::Proven,
            "keep={keep:#x} must be decided at zero refinement by the dominance rule"
        );
    }
    // THE DISCRIMINATION CONTROL, which is what keeps the four assertions above from being a rule
    // that proves everything. The same shape with the comparison inverted must still REFUTE, and a
    // too-tight bound must still refute — a dominance rule that had grown permissive would prove
    // these too, and would look exactly like a speedup.
    assert!(
        matches!(
            prove_forall_refine(&[all()], &Prop::Ge(x().and(0xFFFF), x()), 0),
            SymVerdict::Refuted { .. }
        ),
        "`(x & 0xFFFF) >= x` is false and must still be refuted, not swept up by the new rule"
    );
    assert!(
        matches!(
            prove_forall_refine(&[all()], &Prop::Le(x().and(0xFFFF), c(0xFFFE)), 0),
            SymVerdict::Refuted { .. }
        ),
        "a too-tight bound must still be refuted"
    );

    // THE REFUTATION CONTROL, on the same sweep. Invert the relation: `(parent & keep) >= parent`
    // claims attenuation never *loses* a right, which is the widening bug X1 exists to exclude. The
    // engine must name a concrete parent that breaks it. Every keep-set swept here is short of the
    // all-ones mask, so the inverted claim is genuinely false in every case (for `keep = u64::MAX`
    // it would reduce to `x >= x` and be true, which is why that value is not in this list).
    let mut twin = Tally::default();
    for &keep in &keeps {
        let widens = Prop::Ge(x().and(keep), x());
        let v = prove_forall_refine(&[all()], &widens, BUDGET);
        twin.record(&v);
        match &v {
            SymVerdict::Refuted { witness } => {
                // The witness is confirmed against the REAL API, not against the symbolic model — the
                // bridge is pinned at the exact point the engine says the property breaks.
                let w = witness[0];
                let parent = Cap::new(ObjKind::Device, 0, Rights::from_bits_truncate(w as u32));
                let child = parent.attenuate(Rights::from_bits_truncate(keep as u32));
                assert!(
                    child.rights().bits() <= parent.rights().bits(),
                    "the witness the engine named must still narrow under the real API"
                );
            }
            other => panic!(
                "X1's twin was not refuted for keep={keep:#x} (got {other:?}) — the engine is not \
                 discriminating, so X1's Proven is worth nothing"
            ),
        }
    }
    assert_eq!(twin.refuted, keeps.len() as u32, "every twin must refute: {twin:?}");
    assert_eq!(t.decided(), keeps.len() as u32, "X1b DECIDED count: {t:?}");
    assert_eq!(t.proven, keeps.len() as u32);
    assert_eq!(t.unknown, 0, "X1b must not be resting on an undecided condition: {t:?}");

    // The combined DECIDED count for X1, reported as decided rather than enumerated: X1a's 12
    // keep-bounds plus its 11 twins, X1b's 10 parent-bounds plus its 10 twins, and the two
    // cost-wall conditions. Nothing here is an enumerated-input figure — every one of these is a
    // verification condition over a domain of 2^64 values that the engine returned a verdict for.
    assert_eq!(bound.decided() + bound_twin.decided() + t.decided() + twin.decided(), 41);
}

// ══ X2 — no ambient authority ════════════════════════════════════════════════════════════════════

#[test]
fn proof_x2_an_emptied_capability_confers_no_authority_and_the_empty_request_is_the_boundary() {
    // THE SENTENCE, from the crate's own header:
    //
    //   "authority is a value you hold, not an ambient right the kernel looks up by identity"
    //
    // and from `Cap::allows`: "True iff **every** requested right is present."
    //
    // THE BRIDGE. `allows(req)` is `rights.contains(req)`, documented as `(self.bits & other.bits)
    // == other.bits`. A capability whose rights word is `EMPTY` has bits 0, so `0 & req == req` holds
    // only when `req` is itself 0. The symbolic form is therefore `(rights & req) != req` under the
    // precondition `rights == 0`, checked as a point domain — which is what `prove_contract`'s
    // implication reduces to once the precondition pins the variable, and is stated directly here so
    // the domain is visible rather than inferred.
    //
    // "Ambient" is precisely what this excludes: no context, no identity, no caller — the empty word
    // denies, and it denies for every non-empty request, including requests carrying undeclared bits.
    let requests: [u64; 9] = [1, 2, 4, 8, 16, 32, 64, SPEC_ALL, 128];

    let mut t = Tally::default();
    for &req in &requests {
        let denied = Prop::Ne(x().and(req), c(req));
        let v = prove_forall_n(&[Iv::point(0)], &denied);
        t.record(&v);
        assert_eq!(v, SymVerdict::Proven, "X2 failed: an empty capability admitted request {req:#x}");

        // Concrete anchor against the shipping API at the same request.
        let empty = Cap::new(ObjKind::Vault, 1, Rights::EMPTY);
        assert!(
            !empty.allows(Rights::from_bits_truncate(req as u32)) || req & SPEC_ALL == 0,
            "the real Cap must deny request {req:#x} too"
        );
    }

    // THE REFUTATION CONTROL, and it is the interesting one. The empty request must be **admitted**
    // by every capability — that is what distinguishes `contains` (superset containment) from a
    // `!= 0` intersection test. So the same proposition at `req = 0` must come back Refuted: there
    // exists a rights word for which `(rights & 0) == 0` holds, namely all of them.
    let v0 = prove_forall_n(&[Iv::point(0)], &Prop::Ne(x().and(0), c(0)));
    let witness = match &v0 {
        SymVerdict::Refuted { witness } => witness.clone(),
        other => panic!(
            "X2's twin was not refuted (got {other:?}) — if the empty request were also denied, \
             `allows` would be an intersection test rather than containment"
        ),
    };
    let anchor = Cap::new(ObjKind::Vault, 1, Rights::from_bits_truncate(witness[0] as u32));
    assert!(anchor.allows(Rights::EMPTY), "every capability must admit the empty request");

    assert_eq!(t.decided(), requests.len() as u32, "X2 DECIDED count: {t:?}");
    assert_eq!(t.unknown, 0, "X2 must not be resting on an undecided condition: {t:?}");
}

// ══ X3 — truncation is bounded over all 2^32 raw values, and beyond ══════════════════════════════

#[test]
fn proof_x3_from_bits_truncate_is_bounded_by_the_declared_mask_over_the_whole_input_space() {
    // THE SENTENCE, from `from_bits_truncate`'s doc comment:
    //
    //   "Build from a raw integer, **discarding every bit no flag claims**."
    //
    // and, on why it matters: "the day a new right is declared on a previously-undeclared bit, every
    // capability that had been carrying that bit silently acquires the new right".
    //
    // THE BRIDGE. The body is `b & Self::ALL.bits`, and `ALL` is the union of the declared flag
    // values — `SPEC_ALL` above, transcribed from the documentation rather than read back out of the
    // code. "Discarding every bit no flag claims" means the result is a submask of `SPEC_ALL`, and a
    // submask of `SPEC_ALL` is never numerically greater than `SPEC_ALL`. So the theorem is
    // `(raw & SPEC_ALL) <= SPEC_ALL`, for every raw value.
    //
    // WHAT THIS ADDS OVER P6. P6 walks 0..=1,023 and 100,000 strided samples — 0.0023% of the 2^32
    // values `from_bits_truncate` accepts. This is decided over ALL 2^32, and then over all 2^64
    // besides, without visiting any of them.
    let domains: [(&str, Iv); 3] = [
        ("all 2^32 raw u32 values", Iv::new(0, u32::MAX as u64)),
        ("all 2^64", all()),
        ("the high half of u64 alone", Iv::new(1 << 63, u64::MAX)),
    ];

    let mut t = Tally::default();
    for (label, dom) in &domains {
        let bounded = Prop::Le(x().and(SPEC_ALL), c(SPEC_ALL));
        let v = prove_forall_n(&[*dom], &bounded);
        t.record(&v);
        assert_eq!(v, SymVerdict::Proven, "X3 failed over {label}: truncation exceeded the declared mask");
    }

    // THE REFUTATION CONTROL. Lower the bound by one. `SPEC_ALL` itself is reachable — `Rights::ALL`
    // is a legal value — so the claim `<= SPEC_ALL - 1` must be refuted, and the witness must be a
    // raw value whose truncation is exactly `SPEC_ALL`. If this came back Proven, the bound in the
    // positive direction would be pinning nothing: an assertion `x <= LIMIT` where nothing ever
    // reaches `LIMIT` is satisfied by any `LIMIT` at all.
    let too_tight = Prop::Le(x().and(SPEC_ALL), c(SPEC_ALL - 1));
    let v = prove_forall_n(&[all()], &too_tight);
    let witness = match &v {
        SymVerdict::Refuted { witness } => witness.clone(),
        other => panic!(
            "X3's twin was not refuted (got {other:?}) — the mask bound would then be unpinned, the \
             `x <= LIMIT`-where-LIMIT-is-the-constant-under-test defect"
        ),
    };
    // Anchor: the witness really does truncate to the full declared mask under the shipping API, and
    // that is the top of the lattice rather than something above it.
    let r = Rights::from_bits_truncate(witness[0] as u32);
    assert_eq!(r.bits() as u64, SPEC_ALL, "the witness must truncate to exactly the declared mask");
    assert_eq!(r, Rights::ALL, "and that must be the top of the lattice, not a value above it");

    assert_eq!(t.decided(), domains.len() as u32, "X3 DECIDED count: {t:?}");
    assert_eq!(t.unknown, 0, "X3 must not be resting on an undecided condition: {t:?}");
}

// ══ X4 — attenuation cannot move the capability, over all 2^64 object ids ════════════════════════

#[test]
fn proof_x4_attenuation_preserves_the_target_object_over_the_entire_address_space() {
    // THE SENTENCE, from `Cap::attenuate`: "Derive a strictly-weaker capability **for the same
    // object**."
    //
    // THE BRIDGE. Variable 0 is the object id, variable 1 the keep-set; the theorem is that the
    // object id after attenuation equals the object id before, for every id and every keep-set. In
    // the symbolic model `attenuate` does not write variable 0 at all, so the proposition is
    // `Eq(Var(0), Var(0))` — which the engine proves, and which on its own would be a tautology and
    // therefore worthless.
    //
    // So the SYMBOLIC half of X4 is deliberately the weaker half, and the load is carried by the
    // CONCRETE half below: the engine's `Proven` says "the model preserves the id", and the anchor
    // says "the model is the code". Stating that split explicitly is the point — a tautology
    // presented as a proof is exactly the failure this suite keeps finding, and it is not improved by
    // being left unremarked.
    let mut t = Tally::default();
    let preserved = Prop::Eq(x(), x());
    let v = prove_forall_n(&[all(), all()], &preserved);
    t.record(&v);
    assert_eq!(v, SymVerdict::Proven);

    // The twin: the same shape with one side displaced by a constant must refute over the whole
    // domain. This is what makes the `Eq` above a statement rather than a reflex — an engine that
    // returned `Proven` for `Eq(x, x+1)` would be returning `Proven` for anything.
    let displaced = Prop::Eq(x(), x().add(c(1)));
    let v_twin = prove_forall_n(&[all(), all()], &displaced);
    let witness = match &v_twin {
        SymVerdict::Refuted { witness } => witness.clone(),
        other => panic!("X4's twin was not refuted (got {other:?}) — `Eq` is not discriminating"),
    };

    // The concrete anchor, which is where X4 actually lives. Every `ObjKind`, both ends of the u64
    // address space, the engine's own witness, and the golden-ratio stride that crosses every byte
    // boundary — attenuation must never change the kind or the object.
    let kinds = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task];
    let mut anchored = 0u32;
    for kind in kinds {
        for i in 0..64u64 {
            for obj in [
                i,
                u64::MAX - i,
                i.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                (1u64 << 63).wrapping_add(i),
                witness[0].wrapping_add(i),
            ] {
                let parent = Cap::new(kind, obj, Rights::ALL);
                for k in 0..128u32 {
                    let child = parent.attenuate(Rights::from_bits_truncate(k));
                    assert_eq!(child.object(), obj, "attenuation moved the object id");
                    assert_eq!(child.kind(), kind, "attenuation changed the object kind");
                    anchored += 1;
                }
            }
        }
    }
    assert_eq!(anchored, 5 * 64 * 5 * 128, "X4 concrete anchor case count");
    assert_eq!(t.decided(), 1, "X4 DECIDED count (symbolic half): {t:?}");
}

// ══ X5 — the census: the engine discriminates, and the counts are DECIDED counts ═════════════════

#[test]
fn proof_x5_every_theorem_has_a_twin_the_engine_refutes_and_the_counts_are_decided_counts() {
    // The non-vacuity census. X1–X4 each assert their own twin refutes; this collects every twin in
    // one place and requires the aggregate to discriminate, so that a later edit which quietly turns
    // one theorem into a tautology shows up as a drop in the refuted count rather than as nothing at
    // all.
    //
    // The counts reported are DECIDED counts — `Proven` plus `Refuted`. `Unknown` is tallied
    // separately and is never allowed to pad a total, which is the tier-5 form of the defect that
    // left 71% of this crate's own reported coverage as SKIP.
    let mut positives = Tally::default();
    let mut twins = Tally::default();

    // X1a family — the keep bound, which scales to every keep-set including the all-ones mask.
    // Budget zero throughout: these are decided by the plain abstraction.
    for keep in [1u64, 7, SPEC_ALL, 0xFF, 0xFFFF, 0xDEAD_BEEF_CAFE_0000, u64::MAX] {
        positives.record(&prove_forall_refine(&[all()], &Prop::Le(x().and(keep), c(keep)), 0));
        twins.record(&prove_forall_refine(&[all()], &Prop::Le(x().and(keep), c(keep - 1)), 0));
    }
    // X1b family — the parent bound. Restricted to keep-sets inside the measured budget wall, for
    // the reason X1b records: the cost is linear in the keep-set, and padding this list with a
    // keep-set the budget cannot reach would put an `Unknown` in a census whose whole purpose is to
    // report DECIDED conditions.
    for keep in [0u64, 1, 7, SPEC_ALL, 128, 0xFF, 0x1FF] {
        positives.record(&prove_forall_refine(&[all()], &Prop::Le(x().and(keep), x()), BUDGET));
        twins.record(&prove_forall_refine(&[all()], &Prop::Ge(x().and(keep), x()), BUDGET));
    }
    // X2 family.
    for req in [1u64, 2, 4, 64, SPEC_ALL] {
        positives.record(&prove_forall_n(&[Iv::point(0)], &Prop::Ne(x().and(req), c(req))));
        // The twin here is the request the capability MUST admit.
        twins.record(&prove_forall_n(&[Iv::point(0)], &Prop::Ne(x().and(0), c(0))));
    }
    // X3 family.
    for dom in [Iv::new(0, u32::MAX as u64), all()] {
        positives.record(&prove_forall_n(&[dom], &Prop::Le(x().and(SPEC_ALL), c(SPEC_ALL))));
        twins.record(&prove_forall_n(&[dom], &Prop::Le(x().and(SPEC_ALL), c(SPEC_ALL - 1))));
    }

    // Every positive decided, and decided the right way.
    assert_eq!(positives.unknown, 0, "a positive condition went undecided: {positives:?}");
    assert_eq!(positives.refuted, 0, "a positive condition was refuted — the SUBJECT is broken: {positives:?}");
    assert_eq!(positives.decided(), 21, "X5 positive DECIDED count");
    assert_eq!(positives.proven, 21);

    // Every twin decided, and every one of them refuted. A twin coming back `Proven` means the
    // property and its negation are both provable, which can only happen over an empty domain or
    // through an unsound abstraction; a twin coming back `Unknown` means the sweep proves nothing
    // about the engine's ability to see the defect it is supposed to see.
    assert_eq!(twins.unknown, 0, "a twin went undecided — the refutation controls are not live: {twins:?}");
    assert_eq!(twins.proven, 0, "a twin was PROVEN — the engine proved a property and its negation: {twins:?}");
    assert_eq!(twins.decided(), 21, "X5 twin DECIDED count");
    assert_eq!(twins.refuted, 21);
}

// ══ X6 — what the DSL could not express: the MIR-lifting gap, recorded as a result ═══════════════

#[test]
fn proof_x6_the_composition_law_is_undecided_and_that_is_reported_not_hidden() {
    // NO DEFECT WAS FOUND IN `synthyrion_caps` BY X1–X5. What was found is a limit of the ENGINE, and it
    // is recorded here as a first-class result because it is the actual distance to the ceiling.
    //
    // THE SENTENCE this property would check, from `proofs.rs` P4: "two narrowings in either order
    // equal one narrowing by the intersection". Symbolically: `(x & a) & b == x & (a & b)`.
    //
    // THE ENGINE RETURNS `Unknown`, at every refinement budget tried, over both the full u64 domain
    // and the 128-element lattice domain. The reason is in the abstraction, not in the property:
    // `Iv::bitand` maps `[lo, hi] & m` to `[0, min(m, hi)]`. It discards `lo` and it discards all bit
    // structure, so the *outer* `& b` receives an interval that has already forgotten which bits the
    // inner `& a` cleared. Refinement cannot recover it either — bisecting a 2^64-wide box would have
    // to reach single points before `bitand` becomes exact, and no finite budget does that.
    //
    // THIS IS THE MIR-LIFTING GAP, stated precisely: the `Expr` DSL has no **bitvector domain**. It
    // has intervals, and `And`/`Or` are interval operations that happen to take a constant mask. Two
    // consequences, both load-bearing for a capability model:
    //
    //   1. NESTED MASKING IS OPAQUE. Any law relating two successive maskings is out of reach.
    //      STILL TRUE — this is what the sweep below pins.
    //   2. THERE IS NO VARIABLE-BY-VARIABLE `AND`. **CLOSED, 2026-08-03.** `Expr` gained `AndE`/
    //      `OrE`/`XorE`/`ShlE`/`ShrE`, so `parent & keep` with BOTH symbolic is now expressible, and
    //      `bitwise_dominates` decides `x & y <= x` structurally. The theorems above remain a family
    //      quantified over a fixed keep-set — they are NOT rewritten, because a working proof is not
    //      deleted to make room for a newer one — but the single theorem is now available and is
    //      proven in `synthyrion_vlift`'s `induction_proofs.rs`, lifted from the compiler's own MIR rather
    //      than transcribed. That is what closed it: the constant-mask restriction was the reason the
    //      one function this file most wanted to check could not be written down.
    //
    // Closing it means a bitvector abstract domain (known-ones / known-zeros per bit, i.e. tristate
    // numbers) alongside the interval domain — first-party, no external solver, and the same
    // widen-on-doubt discipline. That is the concrete next step and it is named here so it is not
    // rediscovered.
    //
    // A REFUSAL WITH A LIVE POSITIVE CONTROL IS WORTH MORE THAN A NARROWED PROOF. The engine could
    // have been handed a domain small enough to decide this by brute refinement; that would have
    // reported `Proven` for a theorem quantified over almost nothing. Instead the refusal is recorded
    // AND the same sweep is shown to be capable of refuting, so `Unknown` here is a statement about
    // the property's difficulty and not about a dead engine.
    let mut t = Tally::default();
    for (a, b) in [(7u64, 3), (SPEC_ALL, 5), (0xFF, 0x0F)] {
        for dom in [all(), Iv::new(0, SPEC_ALL)] {
            let law = Prop::Eq(x().and(a).and(b), x().and(a & b));
            let v = prove_forall_refine(&[dom], &law, BUDGET);
            t.record(&v);
            assert_eq!(
                v,
                SymVerdict::Unknown,
                "X6 is a PINNED LIMIT: the engine decided `(x & {a:#x}) & {b:#x} == x & {:#x}`. \
                 If a bitvector domain has been added, this assertion is the thing to update — and \
                 the composition law should be promoted to a real theorem.",
                a & b
            );
        }
    }
    assert_eq!(t.decided(), 0, "X6 DECIDED count is zero BY CONSTRUCTION — this is the gap: {t:?}");
    assert_eq!(t.unknown, 6);

    // THE LIVE CONTROL, on the same sweep and the same shape. Corrupt the law — replace the
    // intersection of the masks with their union — and the engine must name a concrete counterexample.
    // An engine that returned `Unknown` here too would mean X6's `Unknown` says nothing at all.
    let corrupted = Prop::Eq(x().and(7).and(3), x().and(7 | 3));
    let v = prove_forall_refine(&[Iv::new(0, SPEC_ALL)], &corrupted, BUDGET);
    let witness = match &v {
        SymVerdict::Refuted { witness } => witness.clone(),
        other => panic!(
            "X6's control was not refuted (got {other:?}) — without it, the `Unknown` above could \
             equally be an engine that never decides anything"
        ),
    };
    // Anchor the control witness against the shipping API: the two narrowing orders really do differ
    // there, so the engine's counterexample is a fact about `Rights`, not about the model.
    let w = Rights::from_bits_truncate(witness[0] as u32);
    let twice = w.intersection(Rights::from_bits_truncate(7)).intersection(Rights::from_bits_truncate(3));
    let once_union = w.intersection(Rights::from_bits_truncate(7 | 3));
    assert_ne!(
        twice.bits(),
        once_union.bits(),
        "the engine's witness must really distinguish the two under the real Rights API"
    );

    // AND THE ABSENCE, recorded rather than papered over. "Revocation is total" was a candidate
    // property. `synthyrion_caps` has NO revocation surface: no `revoke`, no generation counter, no
    // revocation set — a `Cap` is a value, and dropping the value is the only revocation there is.
    // Proving a revocation theorem here would require inventing the API first, and a proof about an
    // API that does not exist is the purest form of a check with no subject. Stated as a fact about
    // the crate's surface so that adding revocation later is visibly a change to this claim.
    let c = Cap::new(ObjKind::Task, 1, Rights::ALL);
    let after = c.attenuate(Rights::EMPTY);
    assert_eq!(after.object(), 1);
    assert!(!after.allows(Rights::READ), "the only revocation this crate offers is attenuation to EMPTY");
}
