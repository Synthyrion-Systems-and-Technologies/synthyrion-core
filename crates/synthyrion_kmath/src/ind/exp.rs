// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! MEASUREMENTS (ignored by default): how the SAT core scales on the arithmetic identities the models need. These are the
//! numbers behind the design choices recorded in `models/pmm.rs` (ghost prefix counts) and `models/ipc.rs` (counter width).
use super::cert::check;
use super::search::{prove, Outcome};
use super::term::{Ctx, Prop, System};
use std::time::Instant;

/// popcount(w | bit) == popcount(w) + 1 for a clear bit, with ripple or tree popcount.
fn popcount_lemma(tree: bool) -> u128 {
    let mut c = Ctx::new();
    let d = c.var("d", 1);
    let (cd, nd) = (c.cur(d), c.nxt(d));
    let w = c.input("w", 64);
    let i = c.input("i", 64);
    let (w, i) = (c.inp(w), c.inp(i));
    let one = c.konst(64, 1);
    let bit = c.shl(one, i);
    let hit = c.and(w, bit);
    let zero = c.konst(64, 0);
    let clear = c.eq(hit, zero);
    let k64 = c.konst(64, 64);
    let inr = c.ult(i, k64);
    let w2 = c.or(w, bit);
    let (p1, p0) = if tree { (c.popcount_tree(w2, 64), c.popcount_tree(w, 64)) } else { (c.popcount(w2, 64), c.popcount(w, 64)) };
    let p0p = c.add(p0, one);
    let eq = c.eq(p1, p0p);
    let pre = c.and(clear, inr);
    let q = c.implies(pre, eq);
    let z1 = c.konst(1, 0);
    let init = c.eq(cd, z1);
    let trans = c.eq(nd, cd);
    let t = c.tru();
    let sys = System { name: "pc".into(), ctx: c, init, trans };
    let t0 = Instant::now();
    match prove(&sys, &[t], 1, vec![("pc".into(), Prop::Step(q))]) {
        Outcome::Proven(cert) => {
            let ms = t0.elapsed().as_millis();
            check(&cert).expect("check");
            eprintln!("popcount lemma tree={tree}: {ms} ms");
            ms
        }
        other => panic!("{other:?}"),
    }
}

/// a + (t) ... the flow identity `(orph + t) + (infl - t) == orph + infl` at width `w`.
fn flow_identity(w: u32) -> u128 {
    let mut c = Ctx::new();
    let d = c.var("d", 1);
    let (cd, nd) = (c.cur(d), c.nxt(d));
    let (o, i, t) = (c.input("o", w), c.input("i", w), c.input("t", w));
    let (o, i, t) = (c.inp(o), c.inp(i), c.inp(t));
    let a = c.add(o, t);
    let b = c.sub(i, t);
    let l = c.add(a, b);
    let r = c.add(o, i);
    let q = c.eq(l, r);
    let z1 = c.konst(1, 0);
    let init = c.eq(cd, z1);
    let trans = c.eq(nd, cd);
    let tr = c.tru();
    let sys = System { name: "flow".into(), ctx: c, init, trans };
    let t0 = Instant::now();
    match prove(&sys, &[tr], 1, vec![("flow".into(), Prop::Step(q))]) {
        Outcome::Proven(cert) => {
            let ms = t0.elapsed().as_millis();
            check(&cert).expect("check");
            eprintln!("flow identity width {w}: {ms} ms");
            ms
        }
        other => panic!("{other:?}"),
    }
}

#[test]
#[ignore]
fn popcount_lemma_cost() {
    popcount_lemma(true);
    popcount_lemma(false);
}

#[test]
#[ignore]
fn flow_identity_cost() {
    for w in [8, 16, 32, 64, 128] {
        flow_identity(w);
    }
}
