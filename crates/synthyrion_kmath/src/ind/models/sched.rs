// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The stride scheduler (V-558's model), unbounded in every number it touches.**
//!
//! `synthyrion_kmath::schedref` (V-558) checks the REAL `Kernel` scheduler glue refines a model over weights
//! `{1, 2, 4}` and passes relative to the virtual time. This module proves the properties of that model's
//! arithmetic for EVERY `u64` pass, weight and virtual time, including the saturation at `u64::MAX`, and for
//! runs of any length. The model is built from the real pure functions of `microkernel/src/pure.rs`:
//!
//! * `stride_next` -- the first runnable task with the smallest pass (strictly-less replaces, so ties go to the lowest index);
//! * `stride_advance(pass, w) = pass.saturating_add(STRIDE1 / max(w, 1))`, `STRIDE1 = 2^20`;
//! * `stride_join(pass, vtime) = max(pass, vtime)`, applied on a wake;
//! * `stride_spawn_pass(vtime, w) = stride_advance(max(0, vtime), w)`;
//! * the glue: a dispatch sets `vtime = max(vtime, pass of the chosen task)` and advances its pass;
//!   `set_weight` clamps to `>= 1`.
//!
//! # The stride, abstracted by three PROVED facts
//!
//! A 64-bit divider inside every transition makes the SAT search hopeless (measured: a debug-build run of the first version did not finish
//! in 25 minutes), and the properties need only three facts about `s = STRIDE1 / max(w,1)`: `s <= STRIDE1`;
//! `s >= 1` when `w <= STRIDE1`; `s == 0` when `w > STRIDE1`. The scheduling system therefore carries each slot's
//! stride as a variable constrained by exactly those facts (an over-approximation: any stride they allow may
//! occur), and [`stride_division`] proves the three facts of the real division, once, for every `u64` weight.
//!
//! # What is bounded here, stated
//!
//! THREE task slots (a slot is reused by exit then spawn). The numbers are not bounded; the NUMBER OF TASKS is.
//! Every property below is per-task or a comparison between tasks, so three slots exhibit every interaction a
//! pair of tasks and a third can have; but "any number of tasks" is argued, not proved. And the link from this
//! model to the real `Kernel` (its `BTreeMap` of tasks, the IPC wake path, partitions) is still V-558's BOUNDED
//! refinement: this proves the specification the refinement targets, not the Rust around it.
//!
//! # A finding the unbounded proof surfaced, and its fix (2026-10-20)
//!
//! `STRIDE1 / weight` is `0` for `weight > 2^20`. `set_weight` and `spawn_weighted` used to clamp only from below, so a
//! task of weight `2^21` had stride 0: its pass never advanced, it stayed the minimum, and every other runnable
//! task starved. V-558's domain (weights 1, 2, 4) could not reach it. The kernel now clamps to `[1, STRIDE1]` (`MAX_WEIGHT`, commit 619d6ca82; the
//! checked setter refuses a larger weight), and this model follows it: a weight is clamped at BOTH ends before it is stored, so [`weight_cap_finding`]'s
//! property "every weight is at most STRIDE1" is now PROVED (it was REFUTED), and `sched_weight_above_stride1_is_clamped_on_the_real_kernel` checks the real kernel.
//!
//! | name | statement |
//! |---|---|
//! | `sched.next_is_min` | the dispatched task is runnable, has the least pass among runnable tasks, and the lowest index among ties; none iff nothing is runnable |
//! | `sched.lead_bound` | every task's pass is at most `vtime + STRIDE1`, always (a joiner leads by at most one stride) |
//! | `sched.runnable_not_behind` | every runnable task's pass is at least `vtime` |
//! | `sched.vtime_monotone` | virtual time never goes backwards |
//! | `sched.advance_monotone` | a dispatched task's pass never decreases (the saturating add never wraps) |
//! | `sched.join_clamps` | a woken task's pass is `max(pass, vtime)` |
//! | `sched.spawn_strictly_ahead` | for `1 <= weight <= STRIDE1` and `vtime < u64::MAX`, a spawned task starts strictly ahead of `vtime` (KM6-D4) |
//! | `sched.stride_le_stride1` / `sched.stride_positive_iff_weight_capped` / `sched.stride_zero_above_cap` | the division facts the abstraction rests on ([`stride_division`]) |

use super::super::term::{Ctx, Prop, System, T};
use super::{function_form, inp, sv, Model, Xref};

pub const STRIDE1: u128 = 1 << 20;
const MAXV: u128 = u64::MAX as u128;
const N: usize = 3;
/// State variables per slot: pass, weight, stride, runnable.
const PER: usize = 4;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `stride_next` breaks ties toward the HIGHEST index (`>` instead of `>=` kept).
    TieHigh,
    /// `stride_join` is `min` (a woken task keeps a stale low pass: the starvation bug the join rule was written to fix).
    JoinIsMin,
    /// `stride_advance` wraps instead of saturating.
    AdvanceWraps,
    /// The spawn rule is the old `stride_join(0, vtime)` (a newcomer AT `vtime`, KM6-D4).
    SpawnAtVtime,
    /// A dispatched task advances by TWO strides (it leaps past the one-stride lead bound).
    AdvanceDouble,
    /// A dispatch moves virtual time BACKWARDS (`vtime - 1`).
    VtimeDecrements,
}

/// A defect to plant in the division facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DivPlant {
    None,
    /// The stride is `2 * STRIDE1 / w` (exceeds `STRIDE1` at weight 1).
    TooBig,
    /// The divisor is `w + 1`.
    DivPlus1,
    /// The stride is clamped UP to 1 (a task above the cap still advances).
    AtLeastOne,
}

pub struct Fns {
    pub spawn_pass: T,
}

fn sat_add(c: &mut Ctx, a: T, b: T) -> T {
    let s = c.add(a, b);
    let ov = c.ult(s, a);
    let m = c.konst(64, MAXV);
    c.ite(ov, m, s)
}

/// The three facts a stride `s` of weight `w` (already clamped to `>= 1`) satisfies.
fn stride_ok(c: &mut Ctx, w: T, s: T) -> T {
    let s1 = c.konst(64, STRIDE1);
    let zero = c.konst(64, 0);
    let one = c.konst(64, 1);
    let le = c.ule(s, s1);
    let capped = c.ule(w, s1);
    let pos = c.ule(one, s);
    let a = c.implies(capped, pos);
    let ncap = c.not(capped);
    let sz = c.eq(s, zero);
    let b = c.implies(ncap, sz);
    c.and_all(&[le, a, b])
}

pub fn model(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    let mut p = Vec::new();
    let mut wv = Vec::new();
    let mut sv_ = Vec::new();
    let mut r = Vec::new();
    for i in 0..N {
        p.push(sv(&mut c, &format!("p{i}"), 64));
        wv.push(sv(&mut c, &format!("w{i}"), 64));
        sv_.push(sv(&mut c, &format!("s{i}"), 64));
        r.push(sv(&mut c, &format!("r{i}"), 1));
    }
    let vt = sv(&mut c, "vt", 64);
    let op = inp(&mut c, "op", 3);
    let who = inp(&mut c, "who", 2);
    let win = inp(&mut c, "win", 64);
    let sn = inp(&mut c, "sn", 64);
    // a WITNESS input: which slot the dispatch picks. The guard requires it to equal the scan's answer, so it adds no behaviour;
    // it lets the case split fix the dispatched slot, which turns the min-selection circuit into a hypothesis instead of the goal.
    let pick = inp(&mut c, "pick", 2);
    let (zero, one) = (c.konst(64, 0), c.konst(64, 1));
    let maxv = c.konst(64, MAXV);
    let s1 = c.konst(64, STRIDE1);

    // w1(x) = clamp(x, 1, STRIDE1)  (the kernel's `weight.clamp(1, MAX_WEIGHT)`)
    let w1 = |c: &mut Ctx, x: T| {
        let z = c.eq(x, zero);
        let lo = c.ite(z, one, x);
        let big = c.ult(s1, lo);
        c.ite(big, s1, lo)
    };
    let advance_by = |c: &mut Ctx, pass: T, stride: T| {
        let stride = if plant == Plant::AdvanceDouble { c.add(stride, stride) } else { stride };
        if plant == Plant::AdvanceWraps {
            c.add(pass, stride)
        } else {
            sat_add(c, pass, stride)
        }
    };
    let join = |c: &mut Ctx, pass: T, v: T| {
        let lt = c.ult(pass, v);
        if plant == Plant::JoinIsMin {
            c.ite(lt, pass, v)
        } else {
            c.ite(lt, v, pass)
        }
    };

    // ---- stride_next over the three slots: the scan of `pure.rs`, literally ----
    let f1 = c.fls();
    let mut have = f1;
    let mut best_p = zero;
    let mut best_i = c.konst(2, 0);
    for i in 0..N {
        let (pass, run) = (p[i].1, r[i].1);
        // `Some((p, _)) if pass >= p => {}` keeps the best; otherwise (None or pass < p) replaces it
        let take = {
            let lt = c.ult(pass, best_p);
            let le = c.ule(pass, best_p);
            let nh = c.not(have);
            let better = c.or(nh, if plant == Plant::TieHigh { le } else { lt });
            c.and(run, better)
        };
        best_p = c.ite(take, pass, best_p);
        let ki = c.konst(2, i as u128);
        best_i = c.ite(take, ki, best_i);
        have = c.or(have, take);
    }
    // one-hot dispatch flags
    let d: Vec<T> = (0..N)
        .map(|j| {
            let kj = c.konst(2, j as u128);
            let sel = c.eq(best_i, kj);
            c.and(have, sel)
        })
        .collect();

    let pick_d: Vec<T> = (0..N)
        .map(|j| {
            let kj = c.konst(2, j as u128);
            let sel = c.eq(pick, kj);
            c.and(have, sel)
        })
        .collect();
    let scan_ok = {
        let same = c.eq(best_i, pick);
        c.implies(have, same)
    };

    // ---- the ops ----
    let opk = |c: &mut Ctx, v: u128| {
        let k = c.konst(3, v);
        c.eq(op, k)
    };
    let (o_disp, o_blk, o_wake, o_setw, o_spawn, o_exit) = (opk(&mut c, 0), opk(&mut c, 1), opk(&mut c, 2), opk(&mut c, 3), opk(&mut c, 4), opk(&mut c, 5));
    let is_who: Vec<T> = (0..N)
        .map(|j| {
            let kj = c.konst(2, j as u128);
            c.eq(who, kj)
        })
        .collect();
    let win1 = w1(&mut c, win);
    // the stride chosen for a new weight must satisfy the three division facts (proved of the real division by `stride_division`)
    let sn_ok = stride_ok(&mut c, win1, sn);
    let spawn_pass = if plant == Plant::SpawnAtVtime {
        join(&mut c, zero, vt.1)
    } else {
        let j = join(&mut c, zero, vt.1);
        advance_by(&mut c, j, sn)
    };
    let disp_p = {
        let mut v = zero;
        for j in 0..N {
            v = c.ite(pick_d[j], p[j].1, v);
        }
        v
    };
    let disp_ge = c.ult(vt.1, disp_p);
    let vt_after = if plant == Plant::VtimeDecrements { c.sub(vt.1, one) } else { c.ite(disp_ge, disp_p, vt.1) };

    let mut all: Vec<u32> = Vec::new();
    for i in 0..N {
        all.push(p[i].0);
        all.push(wv[i].0);
        all.push(sv_[i].0);
        all.push(r[i].0);
    }
    all.push(vt.0);
    let mut cases: Vec<(T, Vec<(u32, T)>)> = Vec::new();
    // dispatch (or an idle tick when nothing is runnable)
    {
        let mut ups = Vec::new();
        for j in 0..N {
            let adv = advance_by(&mut c, p[j].1, sv_[j].1);
            let np = c.ite(pick_d[j], adv, p[j].1);
            ups.push((p[j].0, np));
        }
        let nv = c.ite(have, vt_after, vt.1);
        ups.push((vt.0, nv));
        let g = c.and(o_disp, scan_ok);
        cases.push((g, ups));
    }
    // block / exit
    for o in [o_blk, o_exit] {
        for j in 0..N {
            let g = c.and(o, is_who[j]);
            let z1 = c.konst(1, 0);
            cases.push((g, vec![(r[j].0, z1)]));
        }
    }
    // wake
    for j in 0..N {
        let g = c.and(o_wake, is_who[j]);
        let was_blocked = c.not(r[j].1);
        let jp = join(&mut c, p[j].1, vt.1);
        let np = c.ite(was_blocked, jp, p[j].1);
        let o1 = c.konst(1, 1);
        cases.push((g, vec![(p[j].0, np), (r[j].0, o1)]));
    }
    // set weight
    for j in 0..N {
        let g0 = c.and(o_setw, is_who[j]);
        let g = c.and(g0, sn_ok);
        cases.push((g, vec![(wv[j].0, win1), (sv_[j].0, sn)]));
    }
    // spawn into slot j
    for j in 0..N {
        let g0 = c.and(o_spawn, is_who[j]);
        let g = c.and(g0, sn_ok);
        let o1 = c.konst(1, 1);
        cases.push((g, vec![(p[j].0, spawn_pass), (wv[j].0, win1), (sv_[j].0, sn), (r[j].0, o1)]));
    }
    // ops 6, 7: stutter; and `who == 3` (no slot) for the slot ops: stutter
    let six = c.konst(3, 6);
    let hi = c.ule(six, op);
    cases.push((hi, vec![]));
    let three = c.konst(2, 3);
    let no_slot = c.eq(who, three);
    let slot_ops = c.or_all(&[o_blk, o_wake, o_setw, o_spawn, o_exit]);
    let g = c.and(slot_ops, no_slot);
    cases.push((g, vec![]));
    let trans = function_form(&mut c, &cases, &all);

    // ---- invariants ----
    let vt65 = c.zext(vt.1, 65);
    let s165 = c.konst(65, STRIDE1);
    let lim = c.add(vt65, s165);
    let mut l1 = Vec::new();
    let mut l2 = Vec::new();
    let mut l3 = Vec::new();
    let mut l4 = Vec::new();
    for i in 0..N {
        let p65 = c.zext(p[i].1, 65);
        l1.push(c.ule(p65, lim));
        let behind = c.ult(p[i].1, vt.1);
        let nb = c.not(behind);
        l2.push(c.implies(r[i].1, nb));
        l3.push(c.ule(one, wv[i].1));
        l3.push(c.ule(wv[i].1, s1));
        l4.push(stride_ok(&mut c, wv[i].1, sv_[i].1));
    }
    let i_lead = c.and_all(&l1);
    let i_ahead = c.and_all(&l2);
    let i_w = c.and_all(&l3);
    let i_s = c.and_all(&l4);
    let init = c.and_all(&[i_lead, i_ahead, i_w, i_s]);

    // ---- step properties ----
    let any_run = c.or_all(&[r[0].1, r[1].1, r[2].1]);
    let q_min = {
        let mut parts = Vec::new();
        for j in 0..N {
            let mut ok = vec![r[j].1];
            for k in 0..N {
                let le = c.ule(p[j].1, p[k].1);
                let lt = c.ult(p[j].1, p[k].1);
                let cond = if k < j { lt } else { le };
                ok.push(c.implies(r[k].1, cond));
            }
            let all_ok = c.and_all(&ok);
            parts.push(c.implies(d[j], all_ok));
        }
        let none = c.not(have);
        let nr = c.not(any_run);
        parts.push(c.eq(none, nr));
        c.and_all(&parts)
    };
    let q_vt = c.ule(vt.1, vt.2);
    let q_adv = {
        let mut parts = Vec::new();
        for j in 0..N {
            let g = c.and(o_disp, pick_d[j]);
            let ok = c.ule(p[j].1, p[j].2);
            parts.push(c.implies(g, ok));
        }
        c.and_all(&parts)
    };
    let q_join = {
        let mut parts = Vec::new();
        for j in 0..N {
            let g = c.and(o_wake, is_who[j]);
            let nr = c.not(r[j].1);
            let g = c.and(g, nr);
            let m = {
                let lt = c.ult(p[j].1, vt.1);
                c.ite(lt, vt.1, p[j].1)
            };
            let ok = c.eq(p[j].2, m);
            parts.push(c.implies(g, ok));
        }
        c.and_all(&parts)
    };
    let q_spawn = {
        let mut parts = Vec::new();
        for j in 0..N {
            let g = c.and(o_spawn, is_who[j]);
            let wok = c.ule(win1, s1);
            let vlt = c.ult(vt.1, maxv);
            let pre = c.and_all(&[g, wok, vlt, sn_ok]);
            let ahead = c.ult(vt.1, p[j].2);
            parts.push(c.implies(pre, ahead));
        }
        c.and_all(&parts)
    };

    let sys = System { name: "sched.stride".into(), ctx: c, init, trans };
    let props = vec![
        ("sched.lead_bound".to_string(), Prop::State(i_lead)),
        ("sched.runnable_not_behind".to_string(), Prop::State(i_ahead)),
        ("sched.next_is_min".to_string(), Prop::Step(q_min)),
        ("sched.vtime_monotone".to_string(), Prop::Step(q_vt)),
        ("sched.advance_monotone".to_string(), Prop::Step(q_adv)),
        ("sched.join_clamps".to_string(), Prop::Step(q_join)),
        ("sched.spawn_strictly_ahead".to_string(), Prop::Step(q_spawn)),
    ];
    // atomic conjuncts (one per slot per fact): each is refuted on its own cone
    let mut cands: Vec<T> = Vec::new();
    cands.extend(l1.iter().copied());
    cands.extend(l2.iter().copied());
    cands.extend(l3.iter().copied());
    cands.extend(l4.iter().copied());
    (Model { name: "sched.stride", sys, cands, k: 1, props, split: vec![0, 4], xref: Xref { verus: "-", lean: "-" } }, Fns { spawn_pass })
}

/// **The division facts the stride abstraction rests on**, proved of the real `STRIDE1 / max(w, 1)` (a restoring
/// divider in the blaster) for every `u64` weight.
pub fn stride_division() -> Model {
    stride_division_with(DivPlant::None)
}

/// [`stride_division`] with a planted defect.
pub fn stride_division_with(plant: DivPlant) -> Model {
    let mut c = Ctx::new();
    let d = sv(&mut c, "d", 1);
    let w = inp(&mut c, "w", 64);
    let (zero, one) = (c.konst(64, 0), c.konst(64, 1));
    let s1 = c.konst(64, STRIDE1);
    let z = c.eq(w, zero);
    let w1 = c.ite(z, one, w);
    let s = match plant {
        DivPlant::TooBig => {
            let s2 = c.konst(64, 2 * STRIDE1);
            c.udiv(s2, w1)
        }
        DivPlant::DivPlus1 => {
            let w2 = c.add(w1, one);
            c.udiv(s1, w2)
        }
        DivPlant::AtLeastOne => {
            let q = c.udiv(s1, w1);
            let nz = c.ule(one, q);
            c.ite(nz, q, one)
        }
        DivPlant::None => c.udiv(s1, w1),
    };
    let q_le = c.ule(s, s1);
    let q_pos = {
        let capped = c.ule(w1, s1);
        let pos = c.ule(one, s);
        c.eq(pos, capped)
    };
    let q_zero = {
        let capped = c.ule(w1, s1);
        let ncap = c.not(capped);
        let sz = c.eq(s, zero);
        c.implies(ncap, sz)
    };
    let z1 = c.konst(1, 0);
    let init = c.eq(d.1, z1);
    let trans = c.eq(d.2, d.1);
    let sys = System { name: "sched.stride_division".into(), ctx: c, init, trans };
    let props = vec![
        ("sched.stride_le_stride1".to_string(), Prop::Step(q_le)),
        ("sched.stride_positive_iff_weight_capped".to_string(), Prop::Step(q_pos)),
        ("sched.stride_zero_above_cap".to_string(), Prop::Step(q_zero)),
    ];
    Model { name: "sched.stride_division", sys, cands: vec![], k: 1, props, split: vec![], xref: Xref { verus: "-", lean: "-" } }
}

/// The model plus the property the kernel does NOT enforce: every weight is at most `STRIDE1`. Expected: REFUTED
/// (`set_weight` / `spawn_weighted` clamp only from below). This is a recorded finding, not a proof.
pub fn weight_cap_finding() -> Model {
    let (mut m, _) = model(Plant::None);
    let s1 = m.sys.ctx.konst(64, STRIDE1);
    let mut parts = Vec::new();
    for i in 0..N {
        let w = m.sys.ctx.cur((PER * i + 1) as u32);
        parts.push(m.sys.ctx.ule(w, s1));
    }
    let all = m.sys.ctx.and_all(&parts);
    m.props = vec![("sched.weight_cap_enforced".to_string(), Prop::State(all))];
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ind::models::{convicted_by, run};
    use crate::ind::term::eval;
    use microkernel::{stride_advance, stride_join, stride_next, stride_spawn_pass};

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    #[test]
    fn sched_properties_are_proved_for_every_u64() {
        let p = run(model(Plant::None).0).expect("sched proved");
        eprintln!("sched.stride: {p:?}");
        assert_eq!(p.props.len(), 7);
        let d = run(stride_division()).expect("division facts proved");
        eprintln!("sched.stride_division: {d:?}");
        assert_eq!(d.props.len(), 3);
    }

    /// State layout: `[p0,w0,s0,r0, p1,w1,s1,r1, p2,w2,s2,r2, vt]`.
    fn reference(st: &[u64; 13], op: u64, who: u64, win: u64) -> [u64; 13] {
        let mut n = *st;
        let w1 = win.clamp(1, 1 << 20);
        let stride = |w: u64| (1u64 << 20) / w.clamp(1, 1 << 20);
        match op {
            0 => {
                let cands: Vec<(u64, u64, bool)> = (0..3).map(|i| (st[4 * i], st[4 * i + 1], st[4 * i + 3] == 1)).collect();
                if let Some(d) = stride_next(&cands) {
                    n[12] = st[12].max(st[4 * d]);
                    n[4 * d] = stride_advance(st[4 * d], st[4 * d + 1]);
                }
            }
            1 | 5 if who < 3 => n[4 * who as usize + 3] = 0,
            2 if who < 3 => {
                let j = who as usize;
                if st[4 * j + 3] == 0 {
                    n[4 * j] = stride_join(st[4 * j], st[12]);
                }
                n[4 * j + 3] = 1;
            }
            3 if who < 3 => {
                n[4 * who as usize + 1] = w1;
                n[4 * who as usize + 2] = stride(w1);
            }
            4 if who < 3 => {
                let j = who as usize;
                n[4 * j] = stride_spawn_pass(st[12], w1);
                n[4 * j + 1] = w1;
                n[4 * j + 2] = stride(w1);
                n[4 * j + 3] = 1;
            }
            _ => {}
        }
        n
    }

    /// The model's transition relation accepts what the real functions do (including the exact stride `STRIDE1 / w`, which
    /// the abstraction allows), and rejects perturbed successors (so the relation is not vacuous).
    #[test]
    fn sched_model_conforms_to_the_real_stride_functions() {
        let (m, _) = model(Plant::None);
        let ctx = &m.sys.ctx;
        let mut seed = 0x5EEDu64;
        let edge = [0u64, 1, 2, u64::MAX, u64::MAX - 1, 1 << 20, (1 << 20) - 1, (1 << 20) + 1, 1 << 21, u64::MAX - (1 << 20)];
        let rnd = |s: &mut u64| if xs(s).is_multiple_of(3) { edge[(xs(s) % edge.len() as u64) as usize] } else { xs(s) };
        for _ in 0..4000 {
            let mut st = [0u64; 13];
            for i in 0..3 {
                st[4 * i] = rnd(&mut seed);
                st[4 * i + 1] = rnd(&mut seed).max(1);
                st[4 * i + 2] = (1u64 << 20) / st[4 * i + 1].clamp(1, 1 << 20);
                st[4 * i + 3] = xs(&mut seed) % 2;
            }
            st[12] = rnd(&mut seed);
            let (op, who, win) = (xs(&mut seed) % 8, xs(&mut seed) % 4, rnd(&mut seed));
            let nx = reference(&st, op, who, win);
            let s: Vec<u128> = st.iter().map(|&x| x as u128).collect();
            let n: Vec<u128> = nx.iter().map(|&x| x as u128).collect();
            let stride_new = (1u64 << 20) / win.clamp(1, 1 << 20);
            let cands_now: Vec<(u64, u64, bool)> = (0..3).map(|i| (st[4 * i], st[4 * i + 1], st[4 * i + 3] == 1)).collect();
            let pickv = stride_next(&cands_now).unwrap_or(0);
            let inputs = vec![op as u128, who as u128, win as u128, stride_new as u128, pickv as u128];
            assert_eq!(eval(ctx, m.sys.trans, &s, &inputs, &n), 1, "reference step rejected: st {st:x?} op {op} who {who} win {win:x} -> {nx:x?}");
            // perturb one NON-stride component (a stride may be any value the division facts allow)
            let k = loop {
                let k = (xs(&mut seed) % 13) as usize;
                if k % 4 != 2 || k == 12 {
                    break k;
                }
            };
            let mut bad = n.clone();
            bad[k] = if k % 4 == 3 && k < 12 { bad[k] ^ 1 } else { bad[k] ^ (1 << (xs(&mut seed) % 64)) };
            assert_eq!(eval(ctx, m.sys.trans, &s, &inputs, &bad), 0, "perturbed successor accepted: op {op}, component {k}");
        }
    }

    #[test]
    fn sched_plants_are_refuted() {
        let mut covered = std::collections::BTreeSet::new();
        for (plant, must_name) in [
            (Plant::TieHigh, "sched.next_is_min"),
            (Plant::JoinIsMin, "sched.join_clamps"),
            (Plant::JoinIsMin, "sched.runnable_not_behind"),
            (Plant::AdvanceWraps, "sched.advance_monotone"),
            (Plant::SpawnAtVtime, "sched.spawn_strictly_ahead"),
            (Plant::AdvanceDouble, "sched.lead_bound"),
            (Plant::VtimeDecrements, "sched.vtime_monotone"),
        ] {
            let v = convicted_by(model(plant).0).expect("solver");
            eprintln!("{plant:?}: convicted by {v:?}");
            assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
            covered.extend(v);
        }
        crate::ind::models::assert_plant_coverage(&model(Plant::None).0.props, &covered);
        let mut dcovered = std::collections::BTreeSet::new();
        for (plant, must_name) in [
            (DivPlant::TooBig, "sched.stride_le_stride1"),
            (DivPlant::DivPlus1, "sched.stride_positive_iff_weight_capped"),
            (DivPlant::AtLeastOne, "sched.stride_zero_above_cap"),
        ] {
            let v = convicted_by(stride_division_with(plant)).expect("solver");
            eprintln!("{plant:?}: convicted by {v:?}");
            assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
            dcovered.extend(v);
        }
        crate::ind::models::assert_plant_coverage(&stride_division().props, &dcovered);
    }

    /// FIXED (was a finding): the kernel clamps every weight to `[1, STRIDE1]`, so "every weight <= STRIDE1" is PROVED for every state the model reaches.
    #[test]
    fn sched_weight_cap_is_a_kernel_invariant() {
        let p = run(weight_cap_finding()).expect("the weight cap is proved");
        assert_eq!(p.props.len(), 1);
    }

    /// ... and the consequence, on the REAL kernel: a weight above the cap is CLAMPED to it (a stride of 1, never 0), the checked setter refuses it, and a
    /// weight-1 task still runs (it was starved before the clamp existed).
    #[test]
    #[allow(deprecated)]
    fn sched_weight_above_stride1_is_clamped_on_the_real_kernel() {
        use microkernel::{Kernel, WeightError, MAX_WEIGHT};
        let mut k = Kernel::with_secret(*b"synt.proofs.fp.sched.finding0001synt.proofs.fp.sched.finding0001");
        let heavy = k.spawn_weighted(1 << 21);
        let light = k.spawn_weighted(1);
        assert_eq!(k.weight(heavy), MAX_WEIGHT, "clamped at the spawn");
        assert_eq!(k.set_weight_checked(light, 1 << 21), Err(WeightError::AboveMaximum));
        k.set_weight(light, u64::MAX);
        assert_eq!(k.weight(light), MAX_WEIGHT, "clamped by the unchecked setter");
        k.set_weight(light, 1);
        let mut ran_light = 0u64;
        let mut ran_heavy = 0u64;
        for _ in 0..3_000_000 {
            match k.schedule_weighted() {
                Some(id) if id == light => ran_light += 1,
                Some(id) if id == heavy => ran_heavy += 1,
                _ => {}
            }
        }
        eprintln!("weight 2^20 vs 1 over 3M quanta: heavy ran {ran_heavy}, light ran {ran_light}");
        assert!(ran_light > 0, "the weight-1 task runs: a stride of 0 no longer exists");
        assert!(ran_heavy > ran_light);
        // control: a weight within the cap shares the CPU (4 vs 1)
        let mut k2 = Kernel::with_secret(*b"synt.proofs.fp.sched.finding0002synt.proofs.fp.sched.finding0002");
        let a = k2.spawn_weighted(4);
        let b = k2.spawn_weighted(1);
        let (mut ra, mut rb) = (0u64, 0u64);
        for _ in 0..2000 {
            match k2.schedule_weighted() {
                Some(id) if id == a => ra += 1,
                Some(id) if id == b => rb += 1,
                _ => {}
            }
        }
        assert!(rb > 0 && ra > 0, "control: weights 4 and 1 must both run (ra {ra}, rb {rb})");
    }
}

#[cfg(test)]
mod diag {
    #[test]
    #[ignore]
    fn sched_consecution_cost() {
        super::super::diag_consecution(&super::model(super::Plant::None).0, 100_000);
    }
}
