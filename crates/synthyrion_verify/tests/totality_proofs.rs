// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs that the engine is **TOTAL** over every value a caller can actually construct.
//!
//! # The class of defect this file exists for
//!
//! Every other proof file here asks "is the answer right". This one asks the question underneath it:
//! **is there an answer at all**, for the whole set of inputs the type system admits — not the subset
//! the constructors produce.
//!
//! That distinction is not academic in this crate. Two of the four soundness defects the previous
//! pass found were exactly this shape:
//!
//! * `Affine` coefficients overflowed `i128` — **panicking under `debug-assertions` and wrapping
//!   to a false `Proven` in release**, on an expression a caller is entitled to build;
//! * `mss::verify` and `MerkleKey::capacity` shifted by an unclamped `height` — the same two wrong
//!   behaviours from the same expression, selected by the optimisation level.
//!
//! In both, the input reached the engine through a **public field or a public constructor** that no
//! sample had ever driven outside its intended range, and in both the engine's answer depended on the
//! build profile. A proof engine that answers by optimisation level is not one.
//!
//! # The two doors this file walks through, and what was behind them
//!
//! ### 1. `Iv { lo, hi }` — an interval whose fields are public, and `lo > hi`
//!
//! [`Iv::new`] documents itself as swapping a reversed pair, and `proof_a9` in
//! `tier5_abstraction_proofs.rs` pins that behaviour. But `lo` and `hi` are **public fields**, so
//! `Iv { lo: 5, hi: 3 }` is ordinary Rust that never goes near `new` — the single likeliest way to
//! write it being a struct literal built from two computed bounds that came out the wrong way round.
//! Nothing rejected it, and every arithmetic path below assumed `lo <= hi`:
//!
//! * `refine` chose its split variable by the width `d.hi - d.lo`, which **underflow-panics under
//!   `debug-assertions`** and wraps to a near-`u64::MAX` width in a release build — after which
//!   `d.lo + (d.hi - d.lo) / 2` overflows in turn;
//! * `Iv::shl` guards on `self.hi` and then shifts `self.lo`, so a reversed interval passes the guard
//!   on the small end and **overflow-panics on the large one** — reachable from `interval_of`, which
//!   is the function the whole A-series soundness lemma is stated over;
//! * `prove_forall_n` answered **`Refuted { witness: [d.lo] }`** for a box containing no assignments
//!   at all — a counterexample outside the domain it claims to be a counterexample in, which is the
//!   `Refuted` direction of unsoundness and had never been checked in general.
//!
//! The engine now refuses an empty box at every public entry point. Refusing rather than normalising
//! is deliberate and is argued at [`prove_forall_n`]: `Proven` over an empty domain is *technically*
//! correct and is the most dangerous verdict this engine can emit — a silent vacuous proof, with no
//! `cases` figure to expose it the way [`synthyrion_verify::Verdict::is_vacuous`] exposes the tier-4
//! equivalent — and swapping the bounds is a guess about intent that would then be reported as a
//! proof.
//!
//! ### 2. `MerkleKey::height` — a public field every other method derives its behaviour from
//!
//! The previous pass closed `capacity` and `verify` against an arbitrary `height` and recorded that
//! **`sign` was not audited for it**. It does not survive:
//!
//! * raise `height` on a key `keygen` built, and `capacity()` — which is `1 << height` and nothing
//!   else — grows past the number of leaves that exist, so `sign` walks off the end of level 0 and
//!   **panics with an index out of bounds, inside the signer, from a field assignment**;
//! * lower it, and the authentication path is built by `levels.iter().take(height)`, so the path is
//!   short, `verify` folds fewer levels than the tree has, and the key emits **signatures that cannot
//!   verify, one per call, with no error anywhere**.
//!
//! Both directions are now refused by [`MerkleKey::is_consistent`], and T4 sweeps the whole product
//! of built and forged heights rather than the one direction that panics.
//!
//! # The oracle
//!
//! Independent of the implementation in both directions. `contains_all` restates the domain
//! membership rule from [`Iv`]'s own documentation ("an inclusive interval `[lo, hi]`"); `holds`
//! restates `Prop`'s semantics from the DSL's documentation and shares no code with `Tri`, `Affine`
//! or the refinement loop. Nothing here reads the subject to decide what the subject should do.
//!
//! # Why "it did not panic" is a real assertion here
//!
//! `cargo test` builds with `debug-assertions` on, so an arithmetic overflow, an underflow or an
//! out-of-bounds index **aborts the test**. The sweeps below are therefore two checks at once: the
//! run completing is the totality claim, and the asserted verdict is the profile-independent one.
//! That second half matters — under `--release` the old code did not panic, it returned a wrong
//! answer, and a property that only checked for the crash would have been green on the worse failure.
//!
//!   T1 EVERY ENTRY POINT IS TOTAL OVER EVERY CONSTRUCTIBLE `Iv` — the six public `prove_*`/
//!      `interval_of` functions, over the whole product of interesting bounds INCLUDING reversed
//!      ones, and over the expression shapes that reach the panicking paths.
//!   T2 NO WITNESS IS EVER OUTSIDE THE DOMAIN IT WITNESSES — the general statement of the `Refuted`
//!      direction of soundness, which nothing had ever asserted in general.
//!   T3 AN EMPTY DOMAIN IS NEVER `Proven` — the dual, and the one a "just normalise it" fix would
//!      have quietly failed.
//!   T4 `MerkleKey` SURVIVES A DESYNCHRONISED `height` — over the whole product of built and forged
//!      heights, in both directions, with every emitted signature checked against the published root.
//!   T5 `try_keygen` IS TOTAL AND AGREES WITH `keygen` — the total path that did not exist.

use synthyrion_verify::mss::{self, MerkleKey, MerkleSig, MAX_HEIGHT};
use synthyrion_verify::symbolic::{
    interval_of, prove_contract, prove_forall, prove_forall_n, prove_forall_refine, prove_inductive,
    prove_no_overflow, Expr, Iv, Prop, SymVerdict,
};
use synthyrion_verify::{for_all_in, for_all_in_deciding, for_all_pairs};

// ── the oracle, from the documentation ───────────────────────────────────────────────────────────

/// Domain membership, restated from `Iv`'s own words: "an inclusive interval `[lo, hi]`".
fn in_domain(doms: &[Iv], xs: &[u64]) -> bool {
    xs.len() == doms.len() && doms.iter().zip(xs).all(|(d, &x)| d.lo <= x && x <= d.hi)
}

/// Whether the box denotes any assignment at all. An interval with `lo > hi` denotes none, so a box
/// containing one is empty however wide its other components are.
fn box_is_empty(doms: &[Iv]) -> bool {
    doms.iter().any(|d| d.lo > d.hi)
}

/// `Expr` semantics, restated from the DSL's documentation: "evaluated in the `u64` bitvector domain
/// (wrapping arithmetic, like real Rust `u64`)". Shares no code with `Iv`, `Affine` or `Tri`.
fn eval(e: &Expr, xs: &[u64]) -> u64 {
    match e {
        Expr::Var(i) => xs.get(*i as usize).copied().unwrap_or(0),
        Expr::Const(v) => *v,
        Expr::Add(a, b) => eval(a, xs).wrapping_add(eval(b, xs)),
        Expr::Sub(a, b) => eval(a, xs).wrapping_sub(eval(b, xs)),
        Expr::Mul(a, b) => eval(a, xs).wrapping_mul(eval(b, xs)),
        Expr::Shl(a, k) => eval(a, xs).wrapping_shl(*k),
        Expr::Shr(a, k) => eval(a, xs).wrapping_shr(*k),
        Expr::And(a, m) => eval(a, xs) & *m,
        Expr::Or(a, m) => eval(a, xs) | *m,
        Expr::Rem(a, m) => {
            if *m == 0 {
                0
            } else {
                eval(a, xs) % *m
            }
        }
        // ── the variable-by-variable bitwise/shift nodes ─────────────────────────────────────
        // Restated from `Expr`'s documentation: the same u64 bitvector semantics as the constant
        // forms above, with the shift amount MASKED (`wrapping_shl`/`wrapping_shr`).
        Expr::AndE(a, b) => eval(a, xs) & eval(b, xs),
        Expr::OrE(a, b) => eval(a, xs) | eval(b, xs),
        Expr::XorE(a, b) => eval(a, xs) ^ eval(b, xs),
        Expr::ShlE(a, b) => eval(a, xs).wrapping_shl(eval(b, xs) as u32),
        Expr::ShrE(a, b) => eval(a, xs).wrapping_shr(eval(b, xs) as u32),
    }
}

fn holds(p: &Prop, xs: &[u64]) -> bool {
    match p {
        Prop::Le(a, b) => eval(a, xs) <= eval(b, xs),
        Prop::Lt(a, b) => eval(a, xs) < eval(b, xs),
        Prop::Ge(a, b) => eval(a, xs) >= eval(b, xs),
        Prop::Gt(a, b) => eval(a, xs) > eval(b, xs),
        Prop::Eq(a, b) => eval(a, xs) == eval(b, xs),
        Prop::Ne(a, b) => eval(a, xs) != eval(b, xs),
        Prop::And(p, q) => holds(p, xs) && holds(q, xs),
        Prop::Or(p, q) => holds(p, xs) || holds(q, xs),
        Prop::Not(p) => !holds(p, xs),
        Prop::Implies(p, q) => !holds(p, xs) || holds(q, xs),
    }
}

// ── the sample ───────────────────────────────────────────────────────────────────────────────────

/// The bounds a caller's arithmetic actually lands on: zero, one, small, the signed and unsigned
/// boundaries, and `u64::MAX`. Every ordered PAIR of these is used as `(lo, hi)`, so **half the
/// sample is reversed** — which is the point, and which `Iv::new` can never produce.
const BOUNDS: [u64; 8] = [
    0,
    1,
    2,
    63,
    1 << 32,
    (1u64 << 63) - 1,
    1u64 << 63,
    u64::MAX,
];

/// One expression per shape that reaches a distinct arithmetic path, including the three that
/// panicked: `Shl` by 63 (the guard-on-`hi`, shift-on-`lo` path), `Mul` by `u64::MAX` twice (the
/// `Affine` coefficient path), and `Shr` by 64 (the masking path).
fn exprs() -> Vec<Expr> {
    let x = Expr::var;
    vec![
        x(),
        x().shl(63),
        x().shl(64),
        x().shr(64),
        x().add(Expr::c(1)),
        x().sub(Expr::c(1)),
        x().mul(Expr::c(u64::MAX)).mul(Expr::c(u64::MAX)),
        x().rem(0),
        x().rem(7),
        x().and(0xFF).or(1 << 40),
        x().shl(63).add(Expr::var_at(1).shl(63)),
        x().mul(Expr::var_at(1)),
    ]
}

fn props() -> Vec<Prop> {
    let x = Expr::var();
    let y = Expr::var_at(1);
    vec![
        Prop::Le(x.clone(), Expr::c(u64::MAX)),
        Prop::Eq(x.clone().shr(64), Expr::c(0)),
        Prop::Le(x.clone().mul(Expr::c(u64::MAX)).mul(Expr::c(u64::MAX)), Expr::c(0)),
        Prop::Lt(x.clone().shl(63), Expr::c(1)),
        Prop::Ge(x.clone().add(y.clone()), x.clone()),
        Prop::Ne(x.clone().rem(0), Expr::c(1)),
        Prop::And(Box::new(Prop::Le(x.clone(), y.clone())), Box::new(Prop::Lt(y.clone(), Expr::c(9)))),
        Prop::Implies(Box::new(Prop::Le(x.clone(), Expr::c(3))), Box::new(Prop::Lt(x, Expr::c(4)))),
    ]
}

// ── T1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_t1_every_public_entry_point_is_total_over_every_constructible_interval() {
    // The whole product of `(lo, hi)` bounds — 64 boxes, of which 28 are REVERSED and therefore
    // unreachable through `Iv::new` — crossed with every expression and every proposition shape, on
    // every public entry point that takes a domain.
    //
    // Two things are asserted at once, because the old code failed differently in the two profiles:
    //
    //   * the run reaching the end is the totality claim (this file builds with `debug-assertions`,
    //     so the underflow in `refine`, the overflow in `Iv::shl` and the index in `sign` all abort);
    //   * the verdict on an empty box must be `Unknown` — which is the RELEASE-mode claim, where the
    //     old code did not crash but answered.
    let bounds: Vec<u64> = BOUNDS.to_vec();
    let es = exprs();
    let ps = props();

    let v = for_all_pairs(&bounds, &bounds, |&lo, &hi| {
        let d = Iv { lo, hi };
        let empty = d.is_empty();
        // `is_empty` must agree with the documented meaning of the pair, not with itself.
        if empty != (lo > hi) {
            return false;
        }
        for e in &es {
            // Single- and two-variable boxes, so the second-variable paths are reached too.
            for doms in [vec![d], vec![d, Iv::new(0, 5)]] {
                let iv = interval_of(&doms, e);
                if empty {
                    // Nothing is in the value set, so the only interval that is also EMPTY as a set
                    // is the honest answer.
                    if !iv.is_empty() {
                        return false;
                    }
                } else {
                    // The A1 lemma, spot-checked here so a totality guard that also broke the
                    // soundness lemma could not pass: the low corner's value is inside.
                    let xs: Vec<u64> = doms.iter().map(|dd| dd.lo).collect();
                    if !iv.contains(eval(e, &xs)) {
                        return false;
                    }
                }
                if prove_no_overflow(&doms, e) != SymVerdict::Unknown && empty {
                    return false;
                }
            }
        }
        for p in &ps {
            for doms in [vec![d], vec![d, Iv::new(0, 5)]] {
                let verdicts = [
                    prove_forall_n(&doms, p),
                    prove_forall_refine(&doms, p, 8),
                    prove_contract(&doms, &Prop::Le(Expr::var(), Expr::c(u64::MAX)), p),
                ];
                if empty && verdicts.iter().any(|v| *v != SymVerdict::Unknown) {
                    return false;
                }
            }
            // The one-variable convenience wrapper takes an `Iv` by value and reaches the same paths.
            if empty && prove_forall(d, p) != SymVerdict::Unknown {
                return false;
            }
        }
        // The inductive entry point, whose empty case is the subtle one: an empty `state_doms`
        // reaches `assume_narrow`, which answers `None` for an unsatisfiable narrowing, and
        // `prove_inductive` maps that to `Proven` — right for a narrowing that emptied a real box,
        // wrong for a box that arrived empty.
        let ind = prove_inductive(
            &[d],
            &Prop::Lt(Expr::var(), Expr::c(100)),
            &[Expr::var().add(Expr::c(1))],
            &Prop::Le(Expr::var(), Expr::c(100)),
            &[d],
            8,
        );
        if empty && ind != SymVerdict::Unknown {
            return false;
        }
        true
    });
    assert!(
        v.is_proven_nonvacuous(),
        "T1 FAILED — an entry point answered over a domain it cannot reason about: {v:?}"
    );

    // The sample must actually CONTAIN the reversed case, or T1 is a check with no subject — the
    // vacuity-by-domain rule this suite has been bitten by three times. Asserted, not assumed.
    let reversed = BOUNDS
        .iter()
        .flat_map(|&lo| BOUNDS.iter().map(move |&hi| (lo, hi)))
        .filter(|&(lo, hi)| lo > hi)
        .count();
    assert_eq!(reversed, 28, "T1 is vacuous — the sweep contains no reversed interval");

    // And the specific shapes that used to abort, named so a future reader knows what to keep.
    assert_eq!(interval_of(&[Iv { lo: 10, hi: 2 }], &Expr::var().shl(63)), Iv::empty());
    assert_eq!(
        prove_forall_refine(&[Iv { lo: 5, hi: 3 }], &Prop::Lt(Expr::var(), Expr::c(4)), 4),
        SymVerdict::Unknown
    );
}

// ── T2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_t2_no_witness_is_ever_outside_the_domain_it_is_a_witness_for() {
    // `SymVerdict::Refuted` documents its witness as "a concrete value for variable `i` that
    // falsifies it (confirmed by concrete evaluation)". Confirmation was checked; MEMBERSHIP was not,
    // in general — and membership is the half that failed, because `prove_forall_n` built its witness
    // from `d.lo` without asking whether `d.lo` was in `d`.
    //
    // Both halves are asserted here, over the same product T1 sweeps, and over the refinement entry
    // point as well — refinement builds witnesses from SPLIT boxes, so a split that produced a bound
    // outside the original box would surface here and nowhere else.
    let bounds: Vec<u64> = BOUNDS.to_vec();
    let ps = props();
    let es = exprs();

    let v = for_all_pairs(&bounds, &bounds, |&lo, &hi| {
        let doms = vec![Iv { lo, hi }, Iv::new(3, 9)];
        for p in &ps {
            for verdict in [
                prove_forall_n(&doms, p),
                prove_forall_refine(&doms, p, 12),
                prove_contract(&doms, &Prop::Ge(Expr::var(), Expr::c(0)), p),
            ] {
                if let SymVerdict::Refuted { witness } = verdict {
                    // In the domain...
                    if !in_domain(&doms, &witness) {
                        return false;
                    }
                    // ...and genuinely falsifying, re-evaluated by the oracle rather than by the
                    // engine that produced it.
                    if holds(p, &witness) {
                        return false;
                    }
                }
            }
        }
        for e in &es {
            if let SymVerdict::Refuted { witness } = prove_no_overflow(&doms, e) {
                if !in_domain(&doms, &witness) {
                    return false;
                }
            }
        }
        true
    });
    assert!(v.is_proven_nonvacuous(), "T2 FAILED — a witness was outside its own domain: {v:?}");

    // Non-vacuity: refutations must actually OCCUR in the sweep, or T2 is a property about an empty
    // set of verdicts. Counted over the non-empty boxes, where a refutation is possible at all.
    let mut refutations = 0usize;
    for &lo in &BOUNDS {
        for &hi in &BOUNDS {
            if lo > hi {
                continue;
            }
            let doms = [Iv { lo, hi }, Iv::new(3, 9)];
            for p in &ps {
                if matches!(prove_forall_n(&doms, p), SymVerdict::Refuted { .. }) {
                    refutations += 1;
                }
            }
        }
    }
    assert!(
        refutations > 0,
        "T2 is vacuous — no proposition in the sample was refuted anywhere, so the membership rule \
         was never applied to a real witness"
    );
}

// ── T3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_t3_an_empty_domain_is_never_proven() {
    // The dual of T2, and the one that decides between the three fixes available. Over an empty box
    // every property is vacuously true, so `Proven` is *defensible* — and it is the worst answer
    // this engine can give, because `SymVerdict` carries no case count and nothing downstream can
    // tell that verdict apart from a proof over a real domain. A "just normalise the bounds" fix
    // passes T1 and T2 and fails here, which is why this property is separate from them.
    //
    // Swept over every position of the empty component in a three-variable box, so a guard that only
    // looked at `doms[0]` is refuted.
    let v = for_all_in(0, 2, |pos| {
        let mut doms = [Iv::new(0, 10), Iv::new(0, 10), Iv::new(0, 10)];
        doms[pos as usize] = Iv { lo: 7, hi: 4 };
        if !box_is_empty(&doms) {
            return false;
        }
        // A property that is TRUE over the non-empty part, so `Proven` is what the engine would
        // otherwise be entitled to say — the case a guard could be tempted to let through.
        let trivially_true = Prop::Le(Expr::var(), Expr::c(u64::MAX));
        prove_forall_n(&doms, &trivially_true) == SymVerdict::Unknown
            && prove_forall_refine(&doms, &trivially_true, 16) == SymVerdict::Unknown
            && prove_no_overflow(&doms, &Expr::var().and(0xF)) == SymVerdict::Unknown
            && prove_contract(&doms, &trivially_true, &trivially_true) == SymVerdict::Unknown
    });
    assert!(v.is_proven_nonvacuous(), "T3 FAILED — an empty domain produced a verdict: {v:?}");

    // The same property over the SAME bounds the right way round must still be provable, or the
    // guard has simply switched the engine off — which would pass every check above and prove
    // nothing ever again.
    let live = [Iv::new(4, 7), Iv::new(0, 10), Iv::new(0, 10)];
    assert_eq!(
        prove_forall_n(&live, &Prop::Le(Expr::var(), Expr::c(u64::MAX))),
        SymVerdict::Proven,
        "T3: the guard must reject empty boxes, not every box"
    );
    assert_eq!(
        prove_forall_refine(&live, &Prop::Lt(Expr::var(), Expr::c(8)), 16),
        SymVerdict::Proven
    );
}

// ── T4 ───────────────────────────────────────────────────────────────────────────────────────────

/// A key built at `built`, then forged to declare `forged`. This is one line of ordinary Rust,
/// which is the whole point: `height` is public.
fn forged_key(built: u32, forged: u32) -> MerkleKey {
    let mut k = MerkleKey::keygen(&[7u8; 64], built);
    k.height = forged;
    k
}

#[test]
fn proof_t4_a_desynchronised_height_is_refused_rather_than_signed_across() {
    // The previous pass closed `capacity` and `verify` against an arbitrary `height` and recorded
    // that `sign` was not audited for it. Swept here over the whole product of built and declared
    // heights — both directions, not only the one that crashes.
    //
    //   forged > built: `capacity()` outgrows the leaves, `sign` indexes past the end of level 0 and
    //                   PANICS. Caught by this test running at all.
    //   forged < built: the authentication path is short, so `verify` folds fewer levels than the
    //                   tree has and the signature CANNOT verify. Silent, one bad signature per call,
    //                   and invisible to any check that only looks for a crash.
    let built: Vec<u32> = (0..=3).collect();
    let declared: Vec<u32> = (0..=6).chain([MAX_HEIGHT, MAX_HEIGHT + 1, 32, 64]).collect();
    let msg = [0xABu8; 64];

    let v = for_all_pairs(&built, &declared, |&b, &f| {
        let mut k = forged_key(b, f);
        let consistent = k.is_consistent();
        // The oracle: consistency is "the declared height still names the leaves that exist", which
        // is exactly `b == f` for a key `keygen` built at `b`, plus the representability bound.
        if consistent != (b == f && f <= MAX_HEIGHT) {
            return false;
        }
        // `capacity` and `used` are total for every declared height — re-confirming the previous
        // pass's fix on the same sweep, so a regression in it cannot hide behind this one.
        let cap = k.capacity();
        if f <= MAX_HEIGHT && cap != 1u32 << f {
            return false;
        }
        if f > MAX_HEIGHT && cap != u32::MAX {
            return false;
        }
        if k.used() != 0 {
            return false;
        }
        let root = k.root;
        match k.sign(&msg) {
            // A signature may only be produced by a consistent key — and when it is, it must verify
            // against the published root at the declared height. Producing an unverifiable signature
            // is the quiet half of this defect and is refused here as firmly as the panic.
            Some(sig) => consistent && mss::verify(&root, f, &msg, &sig) && k.used() == 1,
            // ...and refusing must be confined to the inconsistent case, or `sign` has simply been
            // switched off.
            None => !consistent && k.used() == 0,
        }
    });
    assert!(v.is_proven_nonvacuous(), "T4 FAILED — a desynchronised height was signed across: {v:?}");

    // Non-vacuity in both directions: the sweep must contain keys that DO sign and keys that do not,
    // or the property is satisfied by a `sign` that always refuses (or always accepts).
    let (mut signed, mut refused) = (0usize, 0usize);
    for &b in &built {
        for &f in &declared {
            let mut k = forged_key(b, f);
            if k.sign(&msg).is_some() {
                signed += 1;
            } else {
                refused += 1;
            }
        }
    }
    assert!(signed > 0 && refused > 0, "T4 is vacuous — {signed} signed, {refused} refused");

    // A consistent key still signs its whole capacity, so the guard costs nothing an honest caller
    // was using. Every one of the four leaves, each verifying against the root.
    let mut good = MerkleKey::keygen(&[9u8; 64], 2);
    let root = good.root;
    for i in 0..4u32 {
        let m = [i as u8; 64];
        let sig = good.sign(&m).expect("a consistent key must sign its whole capacity");
        assert_eq!(sig.index, i);
        assert!(mss::verify(&root, 2, &m, &sig), "leaf {i} must verify");
    }
    assert!(good.sign(&msg).is_none(), "and must refuse the fifth");

    // The forged signature an attacker would try to build by hand: a signature whose declared height
    // is inside `MAX_HEIGHT` but whose path length is not the height. `verify` must refuse without
    // shifting — this is the C1 shape, re-confirmed on this sweep.
    let mut k = MerkleKey::keygen(&[3u8; 64], 1);
    let r = k.root;
    let s = k.sign(&msg).unwrap();
    let stretched = MerkleSig {
        index: s.index,
        wots: s.wots.clone(),
        path: s.path.clone(),
    };
    assert!(mss::verify(&r, 1, &msg, &stretched));
    assert!(!mss::verify(&r, 2, &msg, &stretched), "a path shorter than the height must be refused");
    assert!(!mss::verify(&r, MAX_HEIGHT + 1, &msg, &stretched), "and an unrepresentable height too");
}

// ── T5 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_t5_try_keygen_is_total_and_agrees_with_keygen_wherever_keygen_answers() {
    // `keygen` above `MAX_HEIGHT` panics, and the previous pass recorded that as having "no honest
    // total answer to give" — true of a function returning `MerkleKey`, and not a reason for there to
    // be NO total path. A caller computing a height from a config file, a peer or a capacity estimate
    // had no way to ask the question without risking the process.
    //
    // Two claims, and the second is the one that keeps the first honest: `try_keygen` answers for
    // every height, AND its answer is the same key `keygen` builds wherever `keygen` builds one. A
    // `try_keygen` that returned `None` everywhere would satisfy totality and be useless.
    let v = for_all_in_deciding(0, 200, |h| {
        let h = h as u32;
        // Above the bound the answer must be `None` — and must be reached without building anything,
        // which is what makes sweeping to 200 affordable at all.
        if h > MAX_HEIGHT {
            return Some(MerkleKey::try_keygen(&[1u8; 64], h).is_none());
        }
        // Inside the bound, `try_keygen` must answer `Some`. Only the small heights are actually
        // built — `2^h` WOTS keygens is the cost, and `h = 31` is not a test, it is a decade. The
        // unbuilt heights are DECLARED rather than passed: they are the affordability limit of this
        // proof, not evidence, and returned as `true` they were indistinguishable from a height whose
        // two constructions were compared. `5..=MAX_HEIGHT` is 27 of the 201 inputs — an eighth of
        // this proof's former case count was the cost ceiling, reported as agreement.
        if h > 4 {
            return None;
        }
        let t = MerkleKey::try_keygen(&[1u8; 64], h);
        let k = MerkleKey::keygen(&[1u8; 64], h);
        Some(match t {
            Some(t) => t.root == k.root && t.height == k.height && t.capacity() == k.capacity(),
            None => false,
        })
    });
    assert!(v.is_proven_nonvacuous(), "T5 FAILED: {v:?}");
    // Both halves of the claim must have been exercised: the `None` half above the bound, and the
    // agreement half below it. A `MAX_HEIGHT` that drifted to 200 or beyond would leave this proof
    // checking totality on an empty set while still reporting 201 cases.
    assert_eq!(
        (v.decided(), v.skipped(), v.enumerated()),
        (201 - (MAX_HEIGHT as u64 - 4), MAX_HEIGHT as u64 - 4, 201),
        "T5: the decided set must be `0..=4` (agreement) plus `MAX_HEIGHT+1..=200` (totality)"
    );
    assert!(
        (0..=200u64).any(|h| h as u32 > MAX_HEIGHT),
        "T5: the sweep must reach past MAX_HEIGHT or the totality half is never exercised"
    );

    // The boundary, spelled out, because an off-by-one here is the whole difference between a total
    // function and a panicking one. `MAX_HEIGHT` itself is not BUILT — 2^31 WOTS keygens is not a
    // test — so the assertion below is about the bound `try_keygen` applies, one step past it.
    assert!(MerkleKey::try_keygen(&[1u8; 64], MAX_HEIGHT + 1).is_none());
    assert!(MerkleKey::try_keygen(&[1u8; 64], 32).is_none());
    assert!(MerkleKey::try_keygen(&[1u8; 64], u32::MAX).is_none());

    // And the panicking form still panics rather than silently clamping — the documented contract,
    // asserted so a future "helpful" clamp cannot land without failing a check.
    let panicked = std::panic::catch_unwind(|| MerkleKey::keygen(&[1u8; 64], MAX_HEIGHT + 1));
    assert!(
        panicked.is_err(),
        "keygen above MAX_HEIGHT must panic rather than return a key of a height nobody asked for"
    );
}
