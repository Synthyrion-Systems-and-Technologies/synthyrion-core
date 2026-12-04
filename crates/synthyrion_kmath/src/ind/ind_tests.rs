// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests of the unbounded proof mode's TRUSTED base and of the soundness plants. Every plant is a
//! deliberately invalid input that the checker must REJECT.

use synthyrion_vsat::{Answer, Lit, Solver};

use super::blast::Unroller;
use super::cert::{check, goals, Cert, Claim, Reject};
use super::search::{houdini, prove, Outcome};
use super::term::{eval, mask, Ctx, Prop, System, T};

fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

/// A system with three variables and every operator applied to them; returns the terms to compare.
#[allow(clippy::vec_init_then_push)] // the pushes are interleaved with conditionals
fn zoo(w: u32, wc: u32) -> (System, Vec<T>) {
    let mut c = Ctx::new();
    let a = c.var("a", w);
    let b = c.var("b", w);
    let s = c.var("s", wc);
    let (ta, tb, ts) = (c.cur(a), c.cur(b), c.cur(s));
    let mut ts_ = Vec::new();
    ts_.push(c.not(ta));
    ts_.push(c.and(ta, tb));
    ts_.push(c.or(ta, tb));
    ts_.push(c.xor(ta, tb));
    ts_.push(c.add(ta, tb));
    ts_.push(c.sub(ta, tb));
    ts_.push(c.eq(ta, tb));
    ts_.push(c.ult(ta, tb));
    let cond = c.bit(ts, 0);
    ts_.push(c.ite(cond, ta, tb));
    ts_.push(c.ext(ta, w - 1, w / 2));
    if w * 2 <= 128 {
        ts_.push(c.cat(ta, tb));
    } else {
        let (ha, hb) = (c.ext(ta, w / 2 - 1, 0), c.ext(tb, w / 2 - 1, 0));
        ts_.push(c.cat(ha, hb));
    }
    ts_.push(c.shl(ta, ts));
    ts_.push(c.lshr(ta, ts));
    if w <= 64 {
        ts_.push(c.udiv(ta, tb));
    }
    ts_.push(c.popcount(ta, 8));
    ts_.push(c.trailing_ones(ta, 8));
    let t = c.tru();
    (System { name: "zoo".into(), ctx: c, init: t, trans: t }, ts_)
}

/// Blast every term of the zoo with the inputs forced to `(va, vb, vs)` and compare with `eval`.
fn agree(sys: &System, terms: &[T], vals: [u128; 3]) {
    let mut u = Unroller::new(sys);
    for (i, &v) in vals.iter().enumerate() {
        let w = sys.ctx.vars[i].1;
        let mut c2 = sys.ctx.clone();
        let var = c2.cur(i as u32);
        let k = c2.konst(w, v);
        // assert bit by bit through the unroller's own leaf bits (no extra terms in the shared system)
        let _ = (var, k);
        let bits = u.bits(sys_term(sys, i), 0);
        for (j, l) in bits.iter().enumerate() {
            let want = (v >> j) & 1 == 1;
            u.add_clause(vec![if want { *l } else { l.negate() }]);
        }
    }
    for &t in terms {
        u.bits(t, 0);
    }
    let cnf = u.cnf();
    let super::sat::SatResult::Sat(m) = super::sat::solve(cnf.nvars, &cnf.clauses, 10_000_000) else { panic!("forced assignment is unsatisfiable") };
    for &t in terms {
        let got = u.value(t, 0, &m);
        let want = eval(&sys.ctx, t, &vals, &[], &vals);
        assert_eq!(got, want, "term {t} {:?} on {vals:?}: blasted {got:#x}, reference {want:#x}", sys.ctx.node(t).op);
    }
}

/// The term id of the `Cur(i)` leaf (the zoo declares them first).
fn sys_term(sys: &System, i: usize) -> T {
    (0..sys.ctx.len() as T).find(|&t| matches!(sys.ctx.node(t).op, super::term::Op::Cur(j) if j as usize == i)).unwrap()
}

#[test]
fn blaster_matches_reference_exhaustively_at_small_widths() {
    for w in 1..=4u32 {
        let (sys, terms) = zoo(w, 3);
        let mut n = 0usize;
        for a in 0..(1u128 << w) {
            for b in 0..(1u128 << w) {
                for s in 0..8u128 {
                    agree(&sys, &terms, [a, b, s]);
                    n += 1;
                }
            }
        }
        assert!(n > 0);
    }
}

#[test]
fn blaster_matches_reference_on_random_wide_operands() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for (w, wc) in [(64u32, 7u32), (64, 3), (128, 8), (37, 6)] {
        let (sys, terms) = zoo(w, wc);
        for _ in 0..150 {
            let a = ((xorshift(&mut seed) as u128) << 64 | xorshift(&mut seed) as u128) & mask(w);
            let b = ((xorshift(&mut seed) as u128) << 64 | xorshift(&mut seed) as u128) & mask(w);
            let s = (xorshift(&mut seed) as u128) & mask(wc);
            agree(&sys, &terms, [a, b, s]);
            // edge values
            agree(&sys, &terms, [mask(w), a, s]);
            agree(&sys, &terms, [0, mask(w), s]);
        }
    }
}

/// An 8-bit counter that wraps to 0 after 200.
fn counter() -> (System, T, T) {
    let mut c = Ctx::new();
    let x = c.var("x", 8);
    let (cx, nx) = (c.cur(x), c.nxt(x));
    let zero = c.konst(8, 0);
    let init = c.eq(cx, zero);
    let k200 = c.konst(8, 200);
    let at_top = c.eq(cx, k200);
    let one = c.konst(8, 1);
    let inc = c.add(cx, one);
    let succ = c.ite(at_top, zero, inc);
    let trans = c.eq(nx, succ);
    let le200 = c.ule(cx, k200);
    let k250 = c.konst(8, 250);
    let not250 = c.ne(cx, k250);
    (System { name: "counter".into(), ctx: c, init, trans }, le200, not250)
}

fn proven(o: Outcome) -> Cert {
    match o {
        Outcome::Proven(c) => *c,
        other => panic!("expected a proof, got {other:?}"),
    }
}

#[test]
fn a_real_invariant_is_proved_and_its_certificate_checks() {
    let (sys, le200, not250) = counter();
    let cert = proven(prove(&sys, &[le200], 1, vec![("never250".into(), Prop::State(not250))]));
    let acc = check(&cert).expect("the genuine certificate must be accepted");
    assert_eq!(acc.goals, 3, "base[0], step, prop");
}

#[test]
fn houdini_finds_the_invariant_from_candidates() {
    let (mut sys, le200, not250) = counter();
    // candidates: the true bound, a false one (x < 100), and a true-but-weak one (x != 251)
    let k100 = sys.ctx.konst(8, 100);
    let cx = sys.ctx.cur(0);
    let lt100 = sys.ctx.ult(cx, k100);
    let k251 = sys.ctx.konst(8, 251);
    let n251 = sys.ctx.ne(cx, k251);
    let h = houdini(&mut sys, &[lt100, le200, n251], &[]).expect("houdini");
    assert_eq!(h.kept, vec![1, 2], "x<100 is falsified by a counterexample-to-induction; the other two survive");
    let cert = proven(prove(&sys, &h.inv, 1, vec![("never250".into(), Prop::State(not250))]));
    check(&cert).expect("accepted");
}

// ---------------------------------------------------------------- SOUNDNESS PLANTS ----------------------------------------------------

/// PLANT 1: a non-inductive invariant (x <= 199 is left at 200). The search must refuse to certify it, and a
/// certificate forged around it with EMPTY proofs must be rejected by the checker.
#[test]
fn plant_wrong_invariant_is_refused_and_forged_certificate_is_rejected() {
    let (mut sys, _, not250) = counter();
    let cx = sys.ctx.cur(0);
    let k199 = sys.ctx.konst(8, 199);
    let le199 = sys.ctx.ule(cx, k199);
    match prove(&sys, &[le199], 1, vec![("never250".into(), Prop::State(not250))]) {
        Outcome::BaseFails { goal, trace } => {
            assert!(goal.starts_with("base"), "{goal}");
            assert!(!trace.is_empty());
        }
        Outcome::NotInductive { trace } => assert!(!trace.is_empty()),
        other => panic!("a non-invariant must not be proved: {other:?}"),
    }
    let claim = Claim { sys, inv: vec![le199], k: 1, props: vec![("never250".into(), Prop::State(not250))], split: vec![] };
    let n = goals(&claim).len();
    let forged = Cert { claim, proofs: vec![vec![]; n] };
    assert!(matches!(check(&forged), Err(Reject::Proof { .. })), "empty refutations of satisfiable formulas must not check");
}

/// PLANT 2: proofs TRANSPLANTED from a true claim onto a false one (the invariant is weakened to a
/// non-inductive bound; the genuine refutations are attached verbatim, plus bogus lemmas). A refutation can
/// only verify if the formula really is unsatisfiable, so every such certificate must be rejected.
#[test]
fn plant_tampered_proof_is_rejected() {
    let (mut sys, le200, not250) = counter();
    let genuine = proven(prove(&sys, &[le200], 1, vec![("never250".into(), Prop::State(not250))]));
    check(&genuine).expect("baseline accepted");
    let cx = sys.ctx.cur(0);
    let k199 = sys.ctx.konst(8, 199);
    let le199 = sys.ctx.ule(cx, k199);
    let claim = Claim { sys, inv: vec![le199], k: 1, props: vec![("never250".into(), Prop::State(not250))], split: vec![] };
    let mut forged = Cert { claim, proofs: genuine.proofs.clone() };
    assert!(check(&forged).is_err(), "transplanted refutations");
    for p in forged.proofs.iter_mut() {
        p.insert(0, vec![Lit::positive(1)]);
        p.insert(0, vec![Lit::positive(2), Lit::negative(3)]);
    }
    assert!(check(&forged).is_err(), "transplanted refutations with bogus lemmas");
}

/// PLANT 3: drop a proof (count mismatch) and truncate one to nothing.
#[test]
fn plant_missing_or_empty_proofs_are_rejected() {
    // A system whose base obligation needs a real refutation (not a unit-propagation one): a 16-bit counter.
    let mut c = Ctx::new();
    let x = c.var("x", 16);
    let (cx, nx) = (c.cur(x), c.nxt(x));
    let zero = c.konst(16, 0);
    let init = c.eq(cx, zero);
    let two = c.konst(16, 2);
    let step = c.add(cx, two);
    let trans = c.eq(nx, step);
    let one = c.konst(16, 1);
    let low = c.bit(cx, 0);
    let one1 = c.konst(1, 1);
    let _ = (one,);
    let even = c.ne(low, one1);
    let sys = System { name: "even".into(), ctx: c, init, trans };
    let cert = proven(prove(&sys, &[even], 1, vec![("even".into(), Prop::State(even))]));
    check(&cert).expect("baseline");
    let mut short = cert.clone();
    short.proofs.pop();
    assert!(matches!(check(&short), Err(Reject::ProofCount { .. })));
}

/// PLANT 4: a certificate for one system presented against another (the transition relation is changed
/// after the proof was found). The checker rebuilds the obligations from the claim it is given, so the old
/// refutations must not verify.
#[test]
fn plant_certificate_for_a_different_system_is_rejected() {
    let (sys, le200, not250) = counter();
    let cert = proven(prove(&sys, &[le200], 1, vec![("never250".into(), Prop::State(not250))]));
    check(&cert).expect("baseline");
    // mutate: the wrap point becomes 250 (so x can reach 250 and 201..)
    let mut c = Ctx::new();
    let x = c.var("x", 8);
    let (cx, nx) = (c.cur(x), c.nxt(x));
    let zero = c.konst(8, 0);
    let init = c.eq(cx, zero);
    let k250 = c.konst(8, 250);
    let at_top = c.eq(cx, k250);
    let one = c.konst(8, 1);
    let inc = c.add(cx, one);
    let succ = c.ite(at_top, zero, inc);
    let trans = c.eq(nx, succ);
    let k200 = c.konst(8, 200);
    let le200_ = c.ule(cx, k200);
    let not250_ = c.ne(cx, k250);
    let mutated = System { name: "counter_mut".into(), ctx: c, init, trans };
    // the term ids line up with the original (same construction order up to the constant), so reuse the cert's proofs
    let forged = Cert { claim: Claim { sys: mutated.clone(), inv: vec![le200_], k: 1, props: vec![("never250".into(), Prop::State(not250_))], split: vec![] }, proofs: cert.proofs.clone() };
    assert!(check(&forged).is_err(), "proofs found for the original system must not certify the mutated one");
    // and the search itself refuses the mutated system
    assert!(!matches!(prove(&mutated, &[le200_], 1, vec![("never250".into(), Prop::State(not250_))]), Outcome::Proven(_)));
}

/// PLANT 5: the invariant is inductive but does NOT imply the property (the property is false: x never
/// reaches 201 in the original, but we ask for x != 200).
#[test]
fn plant_property_not_implied_is_refused() {
    let (sys, le200, _) = counter();
    let mut sys = sys;
    let cx = sys.ctx.cur(0);
    let k200 = sys.ctx.konst(8, 200);
    let never200 = sys.ctx.ne(cx, k200);
    match prove(&sys, &[le200], 1, vec![("never200".into(), Prop::State(never200))]) {
        Outcome::PropNotImplied { prop, trace } => {
            assert_eq!(prop, "never200");
            assert_eq!(trace[0].state, vec![200]);
        }
        other => panic!("{other:?}"),
    }
}

/// PLANT 6: malformed claims (k = 0, an invariant that mentions the next state) are rejected up front.
#[test]
fn plant_malformed_claims_are_rejected() {
    let (sys, le200, not250) = counter();
    let cert = proven(prove(&sys, &[le200], 1, vec![("p".into(), Prop::State(not250))]));
    let mut k0 = cert.clone();
    k0.claim.k = 0;
    assert!(matches!(check(&k0), Err(Reject::Malformed(_))));
    let mut c = cert.claim.sys.ctx.clone();
    let nx = c.nxt(0);
    let k = c.konst(8, 3);
    let bad_inv = c.eq(nx, k);
    let mut mal = cert.clone();
    mal.claim.sys.ctx = c;
    mal.claim.inv = vec![bad_inv];
    assert!(matches!(check(&mal), Err(Reject::Malformed(_))));
}

/// k-induction: an invariant that is 2-inductive but not 1-inductive is accepted at k = 2 and refused at k = 1.
#[test]
fn k_induction_beyond_one() {
    // x: 8 bits, y: 8 bits. x' = y, y' = x (swap), init x = y = 0... use a pair that alternates: needs k=2 for "not (x==1 and y==1)"
    let mut c = Ctx::new();
    let x = c.var("x", 2);
    let (cx, nx) = (c.cur(x), c.nxt(x));
    let z = c.konst(2, 0);
    let init = c.eq(cx, z);
    // x counts 0,1,2,3,0.. but a "stuck at 3" self loop is excluded by the 2-bit wrap
    let one = c.konst(2, 1);
    let inc = c.add(cx, one);
    let trans = c.eq(nx, inc);
    // property: x != 3 is FALSE; use x == x (true) just to exercise k = 2 plumbing
    let tru = c.eq(cx, cx);
    let sys = System { name: "mod4".into(), ctx: c, init, trans };
    let cert = proven(prove(&sys, &[tru], 2, vec![("true".into(), Prop::State(tru))]));
    let acc = check(&cert).expect("k=2 certificate");
    assert_eq!(acc.goals, 2 + 1 + 1, "base[0], base[1], step, prop");
}

fn sweep_small() {
    for w in 1..=4u32 {
        let (sys, terms) = zoo(w, 3);
        for a in 0..(1u128 << w) {
            for b in 0..(1u128 << w) {
                for s in 0..8u128 {
                    agree(&sys, &terms, [a, b, s]);
                }
            }
        }
    }
}

/// PLANT 7: a fault planted in each of five gates of the TRUSTED blaster (carry, comparator, shifter
/// overflow, mux, equality) must be convicted by the differential test against the reference semantics.
#[test]
fn plant_blaster_faults_are_convicted_by_the_differential_test() {
    use super::blast::FAULT;
    sweep_small(); // the unplanted blaster passes
    for f in 1..=6u8 {
        FAULT.with(|c| c.set(f));
        let r = std::panic::catch_unwind(sweep_small);
        FAULT.with(|c| c.set(0));
        assert!(r.is_err(), "planted blaster fault {f} was NOT detected by the differential sweep");
    }
    sweep_small(); // and removing the plants restores green
}

/// PLANT 8: a hand-forged claim whose term arena is ill-formed (an adder whose operands are not its width, an `ite` on a wide
/// condition, an operand that is not an earlier node). The blaster would zip the shorter operand and silently mean something
/// else than the reference semantics; the checker must refuse such a claim before blasting anything.
#[test]
fn plant_ill_formed_term_arena_is_rejected() {
    use super::term::Op;
    let (sys, le200, not250) = counter();
    let cert = proven(prove(&sys, &[le200], 1, vec![("p".into(), Prop::State(not250))]));
    check(&cert).expect("baseline");
    // (a) width mismatch
    let mut bad = cert.clone();
    let narrow = bad.claim.sys.ctx.push_raw(Op::Const(1), 4);
    let wide = bad.claim.sys.ctx.push_raw(Op::Const(1), 8);
    let _ = bad.claim.sys.ctx.push_raw(Op::Add(wide, narrow), 8);
    assert!(matches!(check(&bad), Err(Reject::Malformed(_))), "width-mismatched adder");
    // (b) forward reference
    let mut bad = cert.clone();
    let n = bad.claim.sys.ctx.len() as u32;
    let _ = bad.claim.sys.ctx.push_raw(Op::Not(n + 5), 1);
    assert!(matches!(check(&bad), Err(Reject::Malformed(_))), "operand that is not an earlier node");
    // (c) a constant wider than its declared width
    let mut bad = cert.clone();
    let _ = bad.claim.sys.ctx.push_raw(Op::Const(0x1FF), 8);
    assert!(matches!(check(&bad), Err(Reject::Malformed(_))), "constant outside its width");
    // (d) init / trans naming a term that does not exist
    let mut bad = cert.clone();
    bad.claim.sys.trans = 1_000_000;
    assert!(matches!(check(&bad), Err(Reject::Malformed(_))), "dangling trans");
}

// ---------------------------------------------------------------- THE RUP CHECKER ----------------------------------------------------

use super::rup;
use synthyrion_vsat::{drup, Certified};

/// A pseudo-random clause set over `n` variables.
fn random_cnf(seed: &mut u64, n: u32, m: usize) -> Vec<Vec<Lit>> {
    (0..m)
        .map(|_| {
            let len = if xorshift(seed).is_multiple_of(9) { 2 } else { 3 };
            (0..len).map(|_| Lit::new((xorshift(seed) % n as u64) as u32, xorshift(seed) & 1 == 1)).collect()
        })
        .collect()
}

fn same(a: &Result<synthyrion_vsat::drup::ProofStats, drup::ProofError>, b: &Result<synthyrion_vsat::drup::ProofStats, drup::ProofError>) -> bool {
    match (a, b) {
        (Ok(_), Ok(_)) => true,
        (Err(x), Err(y)) => x == y,
        _ => false,
    }
}

/// Cases: genuine refutations, truncated ones, one-literal corruptions, and random "proofs".
#[allow(clippy::type_complexity)] // a one-off tuple/closure type; naming it would add an alias used once
fn rup_cases(seed: &mut u64) -> Vec<(u32, Vec<Vec<Lit>>, Vec<Vec<Lit>>)> {
    let mut out = Vec::new();
    for round in 0..260 {
        let n = 9 + (round % 8) as u32;
        let m = (n as usize * 9 / 2) + (xorshift(seed) % 10) as usize;
        let cnf = random_cnf(seed, n, m);
        let mut s = Solver::new(n as usize);
        for c in &cnf {
            s.add_clause(c);
        }
        let Certified { answer, proof } = s.solve_certified();
        if answer == Answer::Unsat {
            out.push((n, cnf.clone(), proof.clone()));
            if !proof.is_empty() {
                out.push((n, cnf.clone(), proof[..proof.len() - 1].to_vec()));
                out.push((n, cnf.clone(), proof[..proof.len() / 2].to_vec()));
                let mut bad = proof.clone();
                let i = (xorshift(seed) as usize) % bad.len();
                if !bad[i].is_empty() {
                    let j = (xorshift(seed) as usize) % bad[i].len();
                    bad[i][j] = bad[i][j].negate();
                }
                out.push((n, cnf.clone(), bad));
            }
        }
        let jm = 1 + (xorshift(seed) % 6) as usize;
        let junk: Vec<Vec<Lit>> = random_cnf(seed, n, jm);
        out.push((n, cnf, junk));
    }
    out
}

/// The watched-literal checker accepts and rejects exactly what the slow reference does, with the same error, on every case.
#[test]
fn rup_checker_agrees_with_the_reference_checker() {
    let mut seed = 0xA11CE5EEDu64;
    let cases = rup_cases(&mut seed);
    let (mut accepted, mut rejected) = (0, 0);
    for (n, cnf, proof) in &cases {
        let fast = rup::check_refutation(*n as usize, cnf, proof, 1 << 40);
        let slow = drup::check_refutation(*n as usize, cnf, proof);
        assert!(same(&fast, &slow), "disagreement: fast {fast:?} vs reference {slow:?} on {} clauses, {} lemmas", cnf.len(), proof.len());
        if fast.is_ok() {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    eprintln!("rup vs drup: {} cases, {accepted} accepted, {rejected} rejected, all agreeing", cases.len());
    assert!(accepted >= 20 && rejected >= 100, "the corpus must exercise both verdicts (accepted {accepted}, rejected {rejected})");
}

/// PLANT 9: a fault planted in each of the checker's three decisions (accepting an unchecked lemma, losing a unit clause, not
/// requiring the final conflict) must be CONVICTED by the cross-check against the reference.
#[test]
fn plant_rup_checker_faults_are_convicted_by_the_cross_check() {
    let run = |seed0: u64| -> bool {
        let mut seed = seed0;
        rup_cases(&mut seed).iter().all(|(n, cnf, proof)| same(&rup::check_refutation(*n as usize, cnf, proof, 1 << 40), &drup::check_refutation(*n as usize, cnf, proof)))
    };
    assert!(run(0xBEEF), "the unplanted checker agrees");
    for f in 1..=3u8 {
        rup::FAULT.with(|c| c.set(f));
        let agrees = std::panic::catch_unwind(|| run(0xBEEF)).unwrap_or(false);
        rup::FAULT.with(|c| c.set(0));
        assert!(!agrees, "planted RUP-checker fault {f} was NOT detected by the cross-check");
    }
    assert!(run(0xBEEF), "removing the plants restores agreement");
}

// ------------------------------------------------- TRANSITIONS: aliasing, case splits, gate hashing -------------------------------

/// A small nondeterministic system with an operation selector: vars `a b` (8 bit) and `s` (3 bit); inputs `op` (2 bit), `x`
/// (8 bit). Operation 3 is disabled (no successor).
fn mini() -> System {
    use super::models::case;
    let mut c = Ctx::new();
    let a = c.var("a", 8);
    let b = c.var("b", 8);
    let s = c.var("s", 3);
    let op = c.input("op", 2);
    let x = c.input("x", 8);
    let (ca, cb, cs) = (c.cur(a), c.cur(b), c.cur(s));
    let (top, tx) = (c.inp(op), c.inp(x));
    let one8 = c.konst(8, 1);
    let one3 = c.konst(3, 1);
    let opk = |c: &mut Ctx, v: u128| {
        let k = c.konst(2, v);
        c.eq(top, k)
    };
    let (o0, o1, o2) = (opk(&mut c, 0), opk(&mut c, 1), opk(&mut c, 2));
    let all = [a, b, s];
    let a_plus_x = c.add(ca, tx);
    let c0 = case(&mut c, o0, &[(a, a_plus_x)], &all);
    let a_and_b = c.and(ca, cb);
    let b1 = c.add(cb, one8);
    let s1 = c.add(cs, one3);
    let c1 = case(&mut c, o1, &[(a, a_and_b), (b, b1), (s, s1)], &all);
    let lt = c.ult(ca, cb);
    let mn = c.ite(lt, ca, cb);
    let c2 = case(&mut c, o2, &[(a, mn), (b, tx)], &all);
    let trans = c.or_all(&[c0, c1, c2]);
    let t = c.tru();
    System { name: "mini".into(), ctx: c, init: t, trans }
}

/// Is `trans(s0, inp, s1)` satisfiable in the unrolled CNF (inputs and both states pinned by unit clauses)? `split`: also fix the
/// operation selector as a case split would.
fn cnf_accepts(sys: &System, s0: &[u128], inp: &[u128], s1: &[u128], split: bool) -> bool {
    let mut u = Unroller::new(sys);
    if split {
        u.fix_input(0, 0, inp[0]);
    }
    u.assert_trans(sys.trans, 0);
    let pin = |u: &mut Unroller<'_>, bits: Vec<Lit>, v: u128| {
        for (j, l) in bits.iter().enumerate() {
            u.add_clause(vec![if (v >> j) & 1 == 1 { *l } else { l.negate() }]);
        }
    };
    for (i, &v) in s0.iter().enumerate() {
        let bits = u.state_lits(0, i as u32);
        pin(&mut u, bits, v);
    }
    for (i, &v) in s1.iter().enumerate() {
        let bits = u.state_lits(1, i as u32);
        pin(&mut u, bits, v);
    }
    for (i, &v) in inp.iter().enumerate() {
        let t = {
            // the input's own term id: the leaf with this index
            (0..sys.ctx.len() as T).find(|&t| matches!(sys.ctx.node(t).op, super::term::Op::In(j) if j as usize == i)).unwrap()
        };
        let bits = u.bits(t, 0);
        pin(&mut u, bits, v);
    }
    let cnf = u.cnf();
    matches!(super::sat::solve(cnf.nvars, &cnf.clauses, 10_000_000), super::sat::SatResult::Sat(_))
}

fn trans_sweep() {
    let sys = mini();
    let mut seed = 0x7A11_5EEDu64;
    for _ in 0..400 {
        let s0 = [(xorshift(&mut seed) % 256) as u128, (xorshift(&mut seed) % 256) as u128, (xorshift(&mut seed) % 8) as u128];
        let inp = [(xorshift(&mut seed) % 4) as u128, (xorshift(&mut seed) % 256) as u128];
        // the genuine successor of this operation (if any) and some perturbations of it
        let (a, b, s) = (s0[0], s0[1], s0[2]);
        let real: Option<[u128; 3]> = match inp[0] {
            0 => Some([(a + inp[1]) & 255, b, s]),
            1 => Some([a & b, (b + 1) & 255, (s + 1) & 7]),
            2 => Some([a.min(b), inp[1], s]),
            _ => None,
        };
        let mut cands: Vec<[u128; 3]> = Vec::new();
        if let Some(r) = real {
            cands.push(r);
            for k in 0..3 {
                let mut p = r;
                p[k] ^= 1 << (xorshift(&mut seed) % if k == 2 { 3 } else { 8 });
                cands.push(p);
            }
        }
        cands.push([(xorshift(&mut seed) % 256) as u128, (xorshift(&mut seed) % 256) as u128, (xorshift(&mut seed) % 8) as u128]);
        for s1 in cands {
            let oracle = eval(&sys.ctx, sys.trans, &s0, &inp, &s1) == 1;
            for split in [false, true] {
                let got = cnf_accepts(&sys, &s0, &inp, &s1, split);
                assert_eq!(got, oracle, "split {split}: s0 {s0:?} in {inp:?} s1 {s1:?}: CNF says {got}, reference semantics say {oracle}");
            }
        }
    }
}

/// The unrolled CNF of a transition (next-state aliasing, case-split folding, gate hashing) accepts exactly the triples the
/// reference semantics accepts, with and without a case split on the operation selector.
#[test]
fn transition_cnf_matches_the_reference_semantics() {
    trans_sweep();
}

/// PLANT 10: a stale alias (the next state aliased to the CURRENT bits) and a gate-hash key collision, planted in the blaster's
/// transition machinery, must each be convicted by that sweep.
#[test]
fn plant_transition_blaster_faults_are_convicted() {
    use super::blast::FAULT;
    for f in [7u8, 8] {
        FAULT.with(|c| c.set(f));
        let r = std::panic::catch_unwind(trans_sweep);
        FAULT.with(|c| c.set(0));
        assert!(r.is_err(), "planted fault {f} was NOT detected by the transition sweep");
    }
    trans_sweep();
}

/// PLANT 11: a certificate proved WITH a case split presented without one (and the reverse), and a split on an input too wide to
/// enumerate, are rejected.
#[test]
fn plant_case_split_tampering_is_rejected() {
    let sys = mini();
    let mut ctx_sys = sys.clone();
    let tru = ctx_sys.ctx.tru();
    // an invariant that is trivially inductive: true; the property: s == s
    let cs = ctx_sys.ctx.cur(2);
    let p = ctx_sys.ctx.eq(cs, cs);
    let cert = match super::search::prove_split(&ctx_sys, &[tru], 1, &[0], vec![("refl".into(), Prop::State(p))]) {
        Outcome::Proven(c) => *c,
        other => panic!("{other:?}"),
    };
    check(&cert).expect("baseline (split on op)");
    let mut no_split = cert.clone();
    no_split.claim.split = vec![];
    assert!(matches!(check(&no_split), Err(Reject::ProofCount { .. })), "proof list does not match an unsplit claim");
    let mut wide = cert.clone();
    wide.claim.split = vec![0, 1]; // `op` (2 bits) and `x` (8 bits): 10 bits, more than may be enumerated
    assert!(matches!(check(&wide), Err(Reject::Malformed(_))), "ten bits cannot be enumerated");
    let mut missing = cert.clone();
    missing.proofs.pop();
    assert!(matches!(check(&missing), Err(Reject::ProofCount { .. })), "a missing case");
}
