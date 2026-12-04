// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`synthyrion_pmm`: no double allocation, no lost frame, exact accounting** -- the bitmap frame allocator,
//! proved for every bitmap word value, every frame count and every operation sequence.
//!
//! The real code (`crates/synthyrion_pmm/src/lib.rs`): a `Vec<u64>` bitmap (bit set = allocated), `total` frames,
//! `used` counter; the padding bits of the last word are PRE-SET; `alloc` takes `trailing_ones` of the first
//! non-full word and sets that bit; `free` refuses `f >= total` and clear bits; `reserve` sets each clear
//! frame of a run, counting once; `alloc_contiguous` sets a run it found free.
//!
//! # The system, and why one word is enough (the FRAME ARGUMENT)
//!
//! The state is ONE distinguished word of the bitmap, `w`, how many of its bits are real frames, `vn`
//! (`vn = 64` for a full word, less for the last), and the AGGREGATE of every other word: `rest` = frames
//! allocated in them, `rv` = real frames in them (so `total = vn + rv`), plus the global `used`.
//!
//! Soundness of that projection is argued, not machine-checked: every operation touches the frames of one
//! word; an operation on the active word is a step of `w`, an operation on any other word changes only the
//! aggregate (`rest` and `used` by the same amount, guarded by room / presence in the aggregate); the
//! invariant is a conjunction of per-word conditions (I1, I2) and one sum (I3), and each word's projection
//! of a reachable global state satisfies the system's initial condition (`new(total)`: only padding set,
//! `rest = used = 0`). Everything about the active word -- the 2^64 bitmap values, the 64 bit positions, the
//! counter widths -- is proved symbolically, with wrapping 64-bit arithmetic exactly as the machine does it.
//!
//! # The ghost prefix counts (why the proof is feasible at all)
//!
//! `used == popcount(w & valid) + rest` is the accounting claim. Comparing two popcount circuits that differ in one
//! symbolic bit is the hard core of it (MEASURED, `ind/exp.rs`: the lemma `popcount(w | bit) == popcount(w) + 1` takes the
//! SAT core 15 s in a release build with the balanced-tree popcount, and did not finish in 20 minutes in a debug build with
//! the ripple form). Rather than pay that inside every operation case, the system carries GHOST variables `cnt[1..=64]`,
//! `cnt[j]` = how many of the low `j` bits are set, updated by the obvious rule (`+1` above a bit that is set, `-1` above
//! one that is cleared). The invariant says `cnt[j+1] = cnt[j] + bit_j(w)` for every `j`, which makes `cnt` the true prefix
//! counts BY INDUCTION; the property `pmm.used_matches_bitmap` is then stated against the REAL popcount circuit, so the
//! ghost is scaffolding, not part of the claim.
//!
//! What is NOT proved here: the SCAN that `alloc_contiguous` runs to find its free run. A granted run is
//! modelled as the sequence of single-frame sets its loop performs (`reserve`'s body: a clear valid frame is
//! set and counted once), enabled only for a frame that is clear; that the scan returns a free run is the
//! scan's own loop (bounded tests and the panic-freedom rows stay the evidence).
//!
//! | name | statement |
//! |---|---|
//! | `pmm.padding_bits_stay_allocated` | the bits past `total` are set in every reachable state: nothing past `total` is ever handed out |
//! | `pmm.used_matches_bitmap` | `used` is exactly the number of allocated real frames (REAL popcount), always |
//! | `pmm.used_le_total` | never more used than there are frames |
//! | `pmm.alloc_is_free_and_valid` | `alloc` returns a frame whose bit was CLEAR (no double allocation) and which is `< total` |
//! | `pmm.alloc_is_lowest_free_in_word` | `alloc` returns the LOWEST clear bit of the word it scans (Verus: "returns the LOWEST free frame") |
//! | `pmm.alloc_sets_exactly_one_bit` | `alloc` changes exactly the returned frame's bit, and `used` rises by exactly 1 |
//! | `pmm.free_only_allocated` | `free` succeeds only on an allocated real frame, clears exactly that bit, `used` falls by 1; a double free changes nothing |
//! | `pmm.reserve_counts_once` | `reserve` / a contiguous run sets only a clear real frame and counts it exactly once |
//! | `pmm.no_frame_lost` | no operation but a successful `free` clears any bit; `free` clears only the freed frame's |
//! | `pmm.counters_do_not_wrap` | every increment / decrement of `used` is the plain one (the `saturating_*` forms never saturate) |

use super::super::term::{Ctx, Prop, System, T};
use super::{inp, sv, Model, Xref};

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `alloc` forgets to set the bit it hands out.
    AllocNoSet,
    /// `alloc` hands out the first SET bit (an already-allocated frame).
    AllocFirstSet,
    /// `free` drops the `f >= total` check (a padding frame can be freed, then handed out).
    FreeNoRangeCheck,
    /// `free` drops the "is allocated" check (a double free decrements `used` again).
    FreeNoDoubleFreeCheck,
    /// `reserve` sets the bit but forgets to count it.
    ReserveNoCount,
    /// `reserve` counts a frame it found already set (the "already-used frames count zero" rule dropped).
    ReserveCountsSet,
    /// `free` clears the whole word (every frame but the padding), not just the freed one.
    FreeClearsWord,
}

/// Terms the conformance test evaluates against the real allocator.
pub struct Fns {
    pub enabled: T,
    pub f_w: T,
    pub f_used: T,
    pub tz: T,
    pub free_ok: T,
    pub reserve_ok: T,
    /// The ghost prefix-count successors `cnt[1..=64]` (index 0 unused).
    pub f_cnt: Vec<T>,
    /// Index of `w`, `vn`, `used`, `rest`, `rv`; the ghosts follow.
    pub vars: [u32; 5],
}

const MAXV: u128 = u64::MAX as u128;

pub fn model(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    let (w_i, w, wn) = sv(&mut c, "w", 64);
    let (vn_i, vn, vnn) = sv(&mut c, "vn", 64);
    let (used_i, used, usedn) = sv(&mut c, "used", 64);
    let (rest_i, rest, restn) = sv(&mut c, "rest", 64);
    let (rv_i, rv, rvn) = sv(&mut c, "rv", 64);
    // ghost prefix counts: cnt[j] for j in 1..=64 (cnt[0] is the constant 0)
    let mut cnt: Vec<(u32, T, T)> = vec![(u32::MAX, c.konst(7, 0), c.konst(7, 0))];
    for j in 1..=64 {
        cnt.push(sv(&mut c, &format!("cnt{j}"), 7));
    }
    let op = inp(&mut c, "op", 4);
    let b = inp(&mut c, "b", 64);
    let fo = inp(&mut c, "fo", 1);
    let k = |c: &mut Ctx, v: u128| c.konst(64, v);
    let (zero, one, ones, k64) = (k(&mut c, 0), k(&mut c, 1), k(&mut c, MAXV), k(&mut c, 64));

    // valid-frame mask of the active word
    let full = c.eq(vn, k64);
    let sh = c.shl(one, vn);
    let low = c.sub(sh, one);
    let vmask = c.ite(full, ones, low);
    let pad = c.not(vmask);
    let live = c.and(w, vmask);
    let pc_real = c.popcount(live, 64);

    // ghost count of the low `vn` bits: a 64-way select
    let pc_ghost = {
        let mut acc = c.konst(7, 0);
        for j in (1..=64usize).rev() {
            let kj = k(&mut c, j as u128);
            let is = c.eq(vn, kj);
            acc = c.ite(is, cnt[j].1, acc);
        }
        c.zext(acc, 64)
    };

    // ---- op 0: alloc ----
    let not_full_word = c.ne(w, ones);
    let src = if plant == Plant::AllocFirstSet { c.not(w) } else { w };
    let tz = c.trailing_ones(src, 64);
    let bm = c.shl(one, tz);
    let alloc_en = if plant == Plant::AllocFirstSet { c.ne(w, zero) } else { not_full_word };
    let alloc_w = if plant == Plant::AllocNoSet { w } else { c.or(w, bm) };
    let used_inc = c.add(used, one);
    // ---- op 2: free (in the active word) ----
    let b_lt_vn = c.ult(b, vn);
    let wb = c.lshr(w, b);
    let wb0 = c.ext(wb, 0, 0);
    let one1 = c.konst(1, 1);
    let bit_set = c.eq(wb0, one1);
    let free_ok = match plant {
        Plant::FreeNoRangeCheck => {
            let b_lt_64 = c.ult(b, k64);
            c.and(b_lt_64, bit_set)
        }
        Plant::FreeNoDoubleFreeCheck => b_lt_vn,
        _ => c.and(b_lt_vn, bit_set),
    };
    let bbit = c.shl(one, b);
    let nbbit = c.not(bbit);
    let free_w = if plant == Plant::FreeClearsWord { pad } else { c.and(w, nbbit) };
    let used_dec = c.sub(used, one);
    // ---- op 4: reserve (in the active word) ----
    let nbs = c.not(bit_set);
    let reserve_ok = if plant == Plant::ReserveCountsSet { b_lt_vn } else { c.and(b_lt_vn, nbs) };
    let set_w = c.or(w, bbit);
    // ---- ops 1,3,5: the same on the aggregate of the other words ----
    let rest_lt_rv = c.ult(rest, rv);
    let rest_nz = c.ne(rest, zero);
    let free_o_ok = c.and(fo, rest_nz);
    let res_o_ok = c.and(fo, rest_lt_rv);
    let rest_inc = c.add(rest, one);
    let rest_dec = c.sub(rest, one);

    let opk = |c: &mut Ctx, v: u128| {
        let k = c.konst(4, v);
        c.eq(op, k)
    };
    let (o0, o1, o2, o3, o4, o5) = (opk(&mut c, 0), opk(&mut c, 1), opk(&mut c, 2), opk(&mut c, 3), opk(&mut c, 4), opk(&mut c, 5));
    let six = c.konst(4, 6);
    let o_stutter = c.ule(six, op);

    let reserve_used = if plant == Plant::ReserveNoCount { used } else { used_inc };
    let f_w = {
        let a = c.ite(reserve_ok, set_w, w);
        let f = c.ite(free_ok, free_w, w);
        let ch = c.ite(o4, a, w);
        let ch = c.ite(o2, f, ch);
        c.ite(o0, alloc_w, ch)
    };
    let f_used = {
        let a = c.ite(reserve_ok, reserve_used, used);
        let f = c.ite(free_ok, used_dec, used);
        let fo_ = c.ite(free_o_ok, used_dec, used);
        let ro = c.ite(res_o_ok, used_inc, used);
        let mut ch = c.ite(o5, ro, used);
        ch = c.ite(o4, a, ch);
        ch = c.ite(o3, fo_, ch);
        ch = c.ite(o2, f, ch);
        ch = c.ite(o1, used_inc, ch);
        c.ite(o0, used_inc, ch)
    };
    let f_rest = {
        let fo_ = c.ite(free_o_ok, rest_dec, rest);
        let ro = c.ite(res_o_ok, rest_inc, rest);
        let mut ch = c.ite(o5, ro, rest);
        ch = c.ite(o3, fo_, ch);
        c.ite(o1, rest_inc, ch)
    };
    // ghost update: +1 above a bit that was set, -1 above one that was cleared
    let alloc_taken = c.and(o0, alloc_en);
    let reserve_taken = c.and(o4, reserve_ok);
    let free_taken = c.and(o2, free_ok);
    let inc = c.or(alloc_taken, reserve_taken);
    let pos = c.ite(o0, tz, b);
    let mut f_cnt: Vec<T> = vec![cnt[0].1];
    #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
    for j in 1..=64usize {
        let kj = k(&mut c, j as u128);
        let below_set = c.ult(pos, kj);
        let below_free = c.ult(b, kj);
        let up = c.and(inc, below_set);
        let dn = c.and(free_taken, below_free);
        let upz = c.zext(up, 7);
        let dnz = c.zext(dn, 7);
        let a = c.add(cnt[j].1, upz);
        f_cnt.push(c.sub(a, dnz));
    }
    let enabled = {
        let a = c.and(o0, alloc_en);
        let b1 = c.and(o1, rest_lt_rv);
        c.or_all(&[a, b1, o2, o3, o4, o5, o_stutter])
    };
    let mut tparts = vec![enabled];
    tparts.push(c.eq(wn, f_w));
    tparts.push(c.eq(usedn, f_used));
    tparts.push(c.eq(restn, f_rest));
    tparts.push(c.eq(vnn, vn));
    tparts.push(c.eq(rvn, rv));
    for j in 1..=64usize {
        tparts.push(c.eq(cnt[j].2, f_cnt[j]));
    }
    let trans = c.and_all(&tparts);

    // ---- init: `new(total)` seen from one word ----
    let vn_ge1 = c.ule(one, vn);
    let vn_le64 = c.ule(vn, k64);
    let w_pad = c.eq(w, pad);
    let used0 = c.eq(used, zero);
    let rest0 = c.eq(rest, zero);
    let maxrv = k(&mut c, MAXV - 64);
    let rv_ok0 = c.ule(rv, maxrv);
    // ghost counts of the initial word: the number of set bits below j, i.e. `max(0, j - vn)`: the padding bits.
    let mut init_parts = vec![vn_ge1, vn_le64, w_pad, used0, rest0, rv_ok0];
    #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
    for j in 1..=64usize {
        // cnt[j] == (j > vn ? j - vn : 0)  (7-bit)
        let kj = c.konst(7, j as u128);
        let vn7 = c.ext(vn, 6, 0);
        let gt = c.ult(vn7, kj);
        let diff = c.sub(kj, vn7);
        let z7 = c.konst(7, 0);
        let want = c.ite(gt, diff, z7);
        init_parts.push(c.eq(cnt[j].1, want));
    }
    let init = c.and_all(&init_parts);

    // ---- invariant conjuncts / state properties ----
    let i_vn = c.and(vn_ge1, vn_le64);
    let i_pad = {
        let pw = c.and(w, pad);
        c.eq(pw, pad)
    };
    let sum_ghost = c.add(pc_ghost, rest);
    let i_used_ghost = c.eq(used, sum_ghost);
    let sum_real = c.add(pc_real, rest);
    let i_used = c.eq(used, sum_real);
    let i_rest = c.ule(rest, rv);
    let i_rv = rv_ok0;
    let total = c.add(vn, rv);
    let i_total = c.ule(used, total);
    let i_pcg = c.ule(pc_ghost, vn);
    // chain / bound / exactness conjuncts of the ghost counts
    let mut chain = Vec::new();
    let mut bounds = Vec::new();
    let mut exact = Vec::new();
    for j in 0..64usize {
        let bj = c.bit(w, j as u32);
        let bz = c.zext(bj, 7);
        let s = c.add(cnt[j].1, bz);
        chain.push(c.eq(cnt[j + 1].1, s));
    }
    #[allow(clippy::needless_range_loop)] // the index is used to address several parallel arrays at once
    for j in 1..=64usize {
        let kj = c.konst(7, j as u128);
        bounds.push(c.ule(cnt[j].1, kj));
        let full_j = c.eq(cnt[j].1, kj);
        let lowj = if j == 64 { MAXV } else { (1u128 << j) - 1 };
        let lowk = k(&mut c, lowj);
        let wl = c.and(w, lowk);
        let allset = c.eq(wl, lowk);
        exact.push(c.implies(full_j, allset));
    }
    let g_chain = c.and_all(&chain);
    let g_bounds = c.and_all(&bounds);
    let g_exact = c.and_all(&exact);

    // ---- step properties ----
    let q_alloc_free_valid = {
        let hit = c.and(w, bm);
        let clear = c.eq(hit, zero);
        let valid = c.ult(tz, vn);
        let both = c.and(clear, valid);
        c.implies(alloc_taken, both)
    };
    let q_alloc_lowest = {
        // every bit below the returned one is already set: it is the LOWEST clear bit of the word
        let below = c.sub(bm, one);
        let got = c.and(w, below);
        let all_lower_set = c.eq(got, below);
        c.implies(alloc_taken, all_lower_set)
    };
    let q_alloc_one_bit = {
        let x = c.xor(w, wn);
        let a = c.eq(x, bm);
        let u = c.eq(usedn, used_inc);
        let both = c.and(a, u);
        c.implies(alloc_taken, both)
    };
    let q_free = {
        let x = c.xor(w, wn);
        let a = c.eq(x, bbit);
        let u = c.eq(usedn, used_dec);
        let nz = c.ne(used, zero);
        let succ = c.and_all(&[b_lt_vn, bit_set, a, u, nz]);
        let same_w = c.eq(wn, w);
        let same_u = c.eq(usedn, used);
        let nochange = c.and(same_w, same_u);
        let ok_case = c.implies(free_ok, succ);
        let bad = c.not(free_ok);
        let bad_case = c.implies(bad, nochange);
        let both = c.and(ok_case, bad_case);
        c.implies(o2, both)
    };
    let q_reserve = {
        let hit = c.and(w, bbit);
        let clear = c.eq(hit, zero);
        let x = c.xor(w, wn);
        let a = c.eq(x, bbit);
        let u = c.eq(usedn, used_inc);
        let ok = c.and_all(&[b_lt_vn, clear, a, u]);
        c.implies(reserve_taken, ok)
    };
    let q_no_lost = {
        let lost = {
            let nwn = c.not(wn);
            c.and(w, nwn)
        };
        let nobody = c.eq(lost, zero);
        let only_freed = c.eq(lost, bbit);
        let free_case = c.and(o2, only_freed);
        let not_sel = c.or(nobody, free_case);
        let active_word_ops = c.or_all(&[o0, o2, o4]);
        c.implies(active_word_ops, not_sel)
    };
    let q_wrap = {
        let inc_ops = {
            let a = c.and(o0, alloc_en);
            let b1 = c.and(o1, rest_lt_rv);
            let cc = c.and(o4, reserve_ok);
            let d = c.and(o5, res_o_ok);
            c.or_all(&[a, b1, cc, d])
        };
        let dec_ops = {
            let a = c.and(o2, free_ok);
            let b1 = c.and(o3, free_o_ok);
            c.or(a, b1)
        };
        let inc_ok = c.ult(used, usedn);
        let dec_ok = c.ult(usedn, used);
        let a = c.implies(inc_ops, inc_ok);
        let b1 = c.implies(dec_ops, dec_ok);
        c.and(a, b1)
    };

    let sys = System { name: "pmm.word".into(), ctx: c, init, trans };
    let props = vec![
        ("pmm.padding_bits_stay_allocated".to_string(), Prop::State(i_pad)),
        ("pmm.used_matches_bitmap".to_string(), Prop::State(i_used)),
        ("pmm.used_le_total".to_string(), Prop::State(i_total)),
        ("pmm.alloc_is_free_and_valid".to_string(), Prop::Step(q_alloc_free_valid)),
        ("pmm.alloc_is_lowest_free_in_word".to_string(), Prop::Step(q_alloc_lowest)),
        ("pmm.alloc_sets_exactly_one_bit".to_string(), Prop::Step(q_alloc_one_bit)),
        ("pmm.free_only_allocated".to_string(), Prop::Step(q_free)),
        ("pmm.reserve_counts_once".to_string(), Prop::Step(q_reserve)),
        ("pmm.no_frame_lost".to_string(), Prop::Step(q_no_lost)),
        ("pmm.counters_do_not_wrap".to_string(), Prop::Step(q_wrap)),
    ];
    let cands = vec![i_vn, i_pad, g_chain, g_bounds, g_exact, i_used_ghost, i_rest, i_rv, i_pcg, i_total];
    let _ = (used_i, rest_i, rv_i, vn_i);
    (
        Model { name: "pmm.word", sys, cands, k: 1, props, split: vec![0], xref: Xref { verus: "pmm: (none landed in proofs/verus yet)", lean: "-" } },
        Fns { enabled, f_w, f_used, tz, free_ok, reserve_ok, f_cnt, vars: [w_i, vn_i, used_i, rest_i, rv_i] },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ind::models::{convicted_by, run};
    use crate::ind::term::Evaluator;
    use synthyrion_pmm::{Frame, FrameAllocator};

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    #[test]
    fn pmm_properties_are_proved_for_every_bitmap_word_and_op_sequence() {
        let p = run(model(Plant::None).0).expect("pmm proved");
        eprintln!("pmm.word: {p:?}");
        assert_eq!(p.props.len(), 10);
    }

    /// The model's successor terms are the real allocator: random op sequences on `FrameAllocator`
    /// (`total` 1..=64, one bitmap word) agree with the model step for step; the ghost counts stay the
    /// true prefix counts.
    #[test]
    fn pmm_model_conforms_to_the_real_allocator() {
        let (m, f) = model(Plant::None);
        // roots: enabled, f_w, f_used, tz, free_ok, reserve_ok, then f_cnt[1..=64]
        let mut roots = vec![f.enabled, f.f_w, f.f_used, f.tz, f.free_ok, f.reserve_ok];
        roots.extend((1..=64usize).map(|j| f.f_cnt[j]));
        let mut ev = Evaluator::new(&m.sys.ctx, &roots);
        let mut seed = 0xFEEDu64;
        for round in 0..300 {
            let total = 1 + (xs(&mut seed) % 64) as usize;
            let mut real = FrameAllocator::new(total);
            let pad = if total == 64 { 0 } else { u64::MAX << total };
            let mut st: Vec<u128> = vec![pad as u128, total as u128, 0, 0, 0];
            let prefix = |w: u64| -> Vec<u128> { (1..=64usize).map(|j| (if j == 64 { w } else { w & ((1u64 << j) - 1) }).count_ones() as u128).collect() };
            st.extend(prefix(pad));
            for _ in 0..150 {
                let b = if xs(&mut seed).is_multiple_of(4) { xs(&mut seed) % 130 } else { xs(&mut seed) % (total as u64 + 2) };
                let which = xs(&mut seed) % 3;
                let opn = [0u128, 2, 4][which as usize];
                let inputs: Vec<u128> = vec![opn, b as u128, 0];
                let out = ev.run(&st, &inputs, &st);
                let (en, nw, nu) = (out[0], out[1], out[2]);
                match which {
                    0 => {
                        let r = real.alloc();
                        match r {
                            Some(Frame(fr)) => {
                                assert_eq!(en, 1, "round {round}: real allocated, model refuses");
                                assert_eq!(fr as u128, out[3], "frame index");
                            }
                            None => assert_eq!(en, 0, "round {round}: real exhausted, model enabled"),
                        }
                        if r.is_none() {
                            continue;
                        }
                    }
                    1 => {
                        let r = real.free(Frame(b as usize));
                        assert_eq!(r, out[4] == 1, "free({b}) total {total}");
                    }
                    _ => {
                        let n = real.reserve(Frame(b as usize), 1);
                        assert_eq!(n == 1, out[5] == 1, "reserve({b}) total {total}");
                    }
                }
                // the successor of the ghost counts must be the true prefix counts of the new word
                let pcs = prefix(nw as u64);
                for (j, &want) in pcs.iter().enumerate() {
                    assert_eq!(out[6 + j], want, "ghost cnt[{}] after op {which} (round {round}, total {total})", j + 1);
                }
                st[0] = nw;
                st[2] = nu;
                for (j, &want) in pcs.iter().enumerate() {
                    st[5 + j] = want;
                }
                assert_eq!(real.used() as u128, st[2], "used after op {which} (round {round}, total {total})");
            }
        }
    }

    /// One plant per property: the defective model must be convicted by name.
    #[test]
    fn pmm_plants_are_refuted() {
        let mut covered = std::collections::BTreeSet::new();
        for (plant, must_name) in [
            (Plant::AllocNoSet, "pmm.alloc_sets_exactly_one_bit"),
            (Plant::AllocFirstSet, "pmm.alloc_is_free_and_valid"),
            (Plant::AllocFirstSet, "pmm.alloc_is_lowest_free_in_word"),
            (Plant::FreeNoRangeCheck, "pmm.padding_bits_stay_allocated"),
            (Plant::FreeNoDoubleFreeCheck, "pmm.free_only_allocated"),
            (Plant::ReserveNoCount, "pmm.reserve_counts_once"),
            (Plant::ReserveCountsSet, "pmm.reserve_counts_once"),
            (Plant::FreeClearsWord, "pmm.no_frame_lost"),
        ] {
            let v = convicted_by(model(plant).0).expect("solver");
            eprintln!("{plant:?}: convicted by {v:?}");
            assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
            covered.extend(v);
        }
        crate::ind::models::assert_plant_coverage(&model(Plant::None).0.props, &covered);
    }
}
