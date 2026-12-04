// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`synthyrion_vmm`: mapping permissions and address arithmetic**, proved for every 64-bit PTE, every walk of
//! four entries, and every pair of virtual addresses.
//!
//! The real code (`crates/synthyrion_vmm/src/lib.rs`) is bit arithmetic over `u64`:
//! `make_pte(p, f) = (p & PHYS_MASK) | (f & !PHYS_MASK)`, `pte_addr(e) = e & PHYS_MASK`,
//! `pte_flags(e) = e & !PHYS_MASK`, the four 9-bit `*_index` fields, `is_canonical`, and
//! `effective_perms` (write and user are the AND down the walk, execute is the NEGATION of the OR of the XD
//! bits). Every one is a term here, so each property below is a statement about all 2^64 (or 2^256, for a
//! walk) inputs, not a sweep.
//!
//! The combinational properties need no induction: they are `trans = true` systems whose properties are
//! `Step` obligations over free inputs (the certificate's Prop goals), and the checker still re-verifies the
//! refutation.
//!
//! | name | statement |
//! |---|---|
//! | `vmm.pte_addr_preserved` | `pte_addr(make_pte(p,f)) == p & PHYS_MASK`: stray flag bits never move the target frame |
//! | `vmm.pte_flags_preserved` | `pte_flags(make_pte(p,f)) == f & !PHYS_MASK`: an address never leaks into the flags |
//! | `vmm.pte_roundtrip` | `make_pte(pte_addr(e), pte_flags(e)) == e` |
//! | `vmm.map_marks_present` | a mapped leaf is present |
//! | `vmm.walk_writable_is_and` / `vmm.walk_user_is_and` | writable / user iff the bit is set at EVERY level |
//! | `vmm.walk_exec_is_not_or` | executable iff the XD bit is clear at EVERY level |
//! | `vmm.walk_some_iff_all_present` | a permission answer exists iff every level is present (a present page is readable: execute-only cannot be expressed) |
//! | `vmm.mapped_perms_are_leaf_perms` | under `map`'s intermediate entries (P/W/U, no XD) the effective perms ARE the leaf's flags: a leaf cannot gain a right from its parents |
//! | `vmm.canonical_iff_sign_extended` | `is_canonical(v)` iff bits 63..48 all equal bit 47 |
//! | `vmm.indices_roundtrip` | the four indices plus the page offset reassemble the (canonical, aligned) address |
//! | `vmm.indices_injective` | two distinct canonical aligned addresses never share an index tuple, so `map` cannot overwrite another page's entry |
//! | `vmm.offset_disjoint_from_frame` | `pte_addr(e) & page_offset(v) == 0`, so `translate`'s OR is an addition |

use super::super::term::{Ctx, Prop, System, T};
use super::{inp, sv, Model, Xref};

pub const PHYS_MASK: u128 = 0x000F_FFFF_FFFF_F000;
const PRESENT: u128 = 1;
const WRITABLE: u128 = 2;
const USER: u128 = 4;
const NO_EXECUTE: u128 = 1 << 63;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `make_pte` ORs `flags` in whole (the bug recorded in its own doc comment).
    FlagsUnmasked,
    /// The walk ORs the write bits instead of ANDing them.
    WritableIsOr,
    /// The walk ANDs the XD bits instead of ORing them.
    NxIsAnd,
    /// `is_canonical` accepts only the low half.
    CanonicalLowOnly,
    /// `pt_index` keeps 8 bits instead of 9.
    PtIndex8Bits,
    /// `descend` creates intermediate entries without clearing XD (it sets NO_EXECUTE on them): a leaf loses a right it asked for.
    ParentXd,
    /// `make_pte` leaves the physical address unmasked (an address leaks into the flag field).
    AddrUnmasked,
    /// `make_pte` drops the XD bit from the flags it keeps.
    DropsNx,
    /// `map` forgets to add PRESENT.
    MapNoPresent,
    /// The walk ORs the user bits instead of ANDing them.
    UserIsOr,
    /// `effective_perms` answers for a walk whose first level is not present.
    SomeIgnoresLevel0,
    /// `pte_addr` also keeps bit 11 (the physical frame overlaps the page offset).
    AddrKeepsBit11,
}

/// The terms the conformance test evaluates.
pub struct Fns {
    pub make_pte: T,
    pub addr: T,
    pub flags: T,
    pub canonical: T,
    pub i4: T,
    pub i3: T,
    pub i2: T,
    pub i1: T,
    pub off: T,
    pub eff_writable: T,
    pub eff_user: T,
    pub eff_exec: T,
    pub eff_some: T,
}

pub fn model(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    let (d_i, d, dn) = sv(&mut c, "d", 1);
    let p = inp(&mut c, "p", 64);
    let f = inp(&mut c, "f", 64);
    let e = inp(&mut c, "e", 64);
    let e0 = inp(&mut c, "e0", 64);
    let e1 = inp(&mut c, "e1", 64);
    let e2 = inp(&mut c, "e2", 64);
    let e3 = inp(&mut c, "e3", 64);
    let v1 = inp(&mut c, "v1", 64);
    let v2 = inp(&mut c, "v2", 64);
    let k64 = |c: &mut Ctx, v: u128| c.konst(64, v);
    let phys_mask = k64(&mut c, PHYS_MASK);
    let not_phys = c.not(phys_mask);

    // ---- PTE arithmetic ----
    let make_pte = |c: &mut Ctx, p: T, f: T| -> T {
        let a = if plant == Plant::AddrUnmasked { p } else { c.and(p, phys_mask) };
        let fl = if plant == Plant::FlagsUnmasked { f } else { c.and(f, not_phys) };
        let fl = if plant == Plant::DropsNx {
            let nnx = k64(c, u64::MAX as u128 & !NO_EXECUTE);
            c.and(fl, nnx)
        } else {
            fl
        };
        c.or(a, fl)
    };
    let pte_addr = |c: &mut Ctx, e: T| c.and(e, phys_mask);
    let pte_flags = |c: &mut Ctx, e: T| c.and(e, not_phys);
    let bit = |c: &mut Ctx, x: T, m: u128| -> T {
        let k = k64(c, m);
        let z = k64(c, 0);
        let a = c.and(x, k);
        c.ne(a, z)
    };

    let mk = make_pte(&mut c, p, f);
    let addr_of_mk = pte_addr(&mut c, mk);
    let flags_of_mk = pte_flags(&mut c, mk);
    let p_masked = c.and(p, phys_mask);
    let f_masked = c.and(f, not_phys);
    let q_addr = c.eq(addr_of_mk, p_masked);
    let q_flags = c.eq(flags_of_mk, f_masked);
    let q_roundtrip = {
        let a = pte_addr(&mut c, e);
        let fl = pte_flags(&mut c, e);
        let r = make_pte(&mut c, a, fl);
        c.eq(r, e)
    };
    let q_present = {
        let present_k = k64(&mut c, PRESENT);
        let ff = if plant == Plant::MapNoPresent { f } else { c.or(f, present_k) };
        let m = make_pte(&mut c, p, ff);
        bit(&mut c, m, PRESENT)
    };

    // ---- the walk ----
    let walk = [e0, e1, e2, e3];
    let all_present = {
        let ps: Vec<T> = walk.iter().map(|&x| bit(&mut c, x, PRESENT)).collect();
        if plant == Plant::SomeIgnoresLevel0 { c.and_all(&ps[1..]) } else { c.and_all(&ps) }
    };
    let wbits: Vec<T> = walk.iter().map(|&x| bit(&mut c, x, WRITABLE)).collect();
    let ubits: Vec<T> = walk.iter().map(|&x| bit(&mut c, x, USER)).collect();
    let xbits: Vec<T> = walk.iter().map(|&x| bit(&mut c, x, NO_EXECUTE)).collect();
    let eff_writable = if plant == Plant::WritableIsOr { c.or_all(&wbits) } else { c.and_all(&wbits) };
    let eff_user = if plant == Plant::UserIsOr { c.or_all(&ubits) } else { c.and_all(&ubits) };
    let nx = if plant == Plant::NxIsAnd { c.and_all(&xbits) } else { c.or_all(&xbits) };
    let eff_exec = c.not(nx);
    let w_ref = c.and_all(&wbits);
    let u_ref = c.and_all(&ubits);
    let nx_ref = c.or_all(&xbits);
    let x_ref = c.not(nx_ref);
    let q_w = c.eq(eff_writable, w_ref);
    let q_u = c.eq(eff_user, u_ref);
    let q_x = c.eq(eff_exec, x_ref);
    // `effective_perms` answers Some exactly when every level is present: the model of the Option is the guard itself.
    let eff_some = all_present;
    let q_some = {
        // a level that is not present always yields None, whatever the other bits say
        let np: Vec<T> = walk.iter().map(|&x| { let b = bit(&mut c, x, PRESENT); c.not(b) }).collect();
        let any_np = c.or_all(&np);
        let none = c.not(eff_some);
        c.eq(any_np, none)
    };

    // ---- what `map` builds: intermediates P|W|U (no XD), leaf = make_pte(paddr, flags | PRESENT) ----
    let q_mapped = {
        let inter_flags = k64(&mut c, PRESENT | WRITABLE | USER | if plant == Plant::ParentXd { NO_EXECUTE } else { 0 });
        let child = k64(&mut c, 0x1000);
        let i0 = make_pte(&mut c, child, inter_flags);
        let present_k = k64(&mut c, PRESENT);
        let lf = c.or(f, present_k);
        let leaf = make_pte(&mut c, p, lf);
        let ws = [i0, i0, i0, leaf];
        let wb: Vec<T> = ws.iter().map(|&x| bit(&mut c, x, WRITABLE)).collect();
        let ub: Vec<T> = ws.iter().map(|&x| bit(&mut c, x, USER)).collect();
        let xb: Vec<T> = ws.iter().map(|&x| bit(&mut c, x, NO_EXECUTE)).collect();
        let w = c.and_all(&wb);
        let u = c.and_all(&ub);
        let nxo = c.or_all(&xb);
        let ex = c.not(nxo);
        // the leaf's own flags as the caller asked for them (bits that lie outside PHYS_MASK)
        let lw = bit(&mut c, f, WRITABLE);
        let lu = bit(&mut c, f, USER);
        let lnx = bit(&mut c, f, NO_EXECUTE);
        let lex = c.not(lnx);
        let a = c.eq(w, lw);
        let b = c.eq(u, lu);
        let x = c.eq(ex, lex);
        c.and_all(&[a, b, x])
    };

    // ---- addresses ----
    let canonical = |c: &mut Ctx, v: T| -> T {
        // top = v >> 47 (17 bits): top == 0 || top == 0x1FFFF
        let top = c.ext(v, 63, 47);
        let z = c.konst(17, 0);
        let ones = c.konst(17, 0x1FFFF);
        let lo = c.eq(top, z);
        if plant == Plant::CanonicalLowOnly {
            return lo;
        }
        let hi = c.eq(top, ones);
        c.or(lo, hi)
    };
    let idx = |c: &mut Ctx, v: T, shift: u32, width: u32| -> T {
        let hi = shift + width - 1;
        let w = if plant == Plant::PtIndex8Bits && shift == 12 { width - 1 } else { width };
        let hi = if plant == Plant::PtIndex8Bits && shift == 12 { shift + w - 1 } else { hi };
        let x = c.ext(v, hi, shift);
        c.zext(x, 64)
    };
    let (i4a, i3a, i2a, i1a) = (idx(&mut c, v1, 39, 9), idx(&mut c, v1, 30, 9), idx(&mut c, v1, 21, 9), idx(&mut c, v1, 12, 9));
    let (i4b, i3b, i2b, i1b) = (idx(&mut c, v2, 39, 9), idx(&mut c, v2, 30, 9), idx(&mut c, v2, 21, 9), idx(&mut c, v2, 12, 9));
    let can1 = canonical(&mut c, v1);
    let can2 = canonical(&mut c, v2);
    let q_canonical = {
        // reference: bits 63..48 equal bit 47 replicated
        let b47 = c.bit(v1, 47);
        let hi16 = c.ext(v1, 63, 48);
        let ones16 = c.konst(16, 0xFFFF);
        let z16 = c.konst(16, 0);
        let rep = c.ite(b47, ones16, z16);
        let sign_ext = c.eq(hi16, rep);
        c.eq(can1, sign_ext)
    };
    let aligned = |c: &mut Ctx, v: T| -> T {
        let lo = c.ext(v, 11, 0);
        let z = c.konst(12, 0);
        c.eq(lo, z)
    };
    let (al1, al2) = (aligned(&mut c, v1), aligned(&mut c, v2));
    let q_roundtrip_idx = {
        let sh = |c: &mut Ctx, x: T, s: u128| {
            let k = k64(c, s);
            c.shl(x, k)
        };
        let a = sh(&mut c, i4a, 39);
        let b = sh(&mut c, i3a, 30);
        let cc = sh(&mut c, i2a, 21);
        let d_ = sh(&mut c, i1a, 12);
        let ab = c.or(a, b);
        let cd = c.or(cc, d_);
        let all = c.or(ab, cd);
        let m = k64(&mut c, 0x0000_FFFF_FFFF_F000);
        let want = c.and(v1, m);
        let eq = c.eq(all, want);
        let pre = c.and(can1, al1);
        c.implies(pre, eq)
    };
    let q_injective = {
        let e4 = c.eq(i4a, i4b);
        let e3_ = c.eq(i3a, i3b);
        let e2_ = c.eq(i2a, i2b);
        let e1_ = c.eq(i1a, i1b);
        let same_idx = c.and_all(&[e4, e3_, e2_, e1_]);
        let pre = c.and_all(&[can1, can2, al1, al2, same_idx]);
        let same = c.eq(v1, v2);
        c.implies(pre, same)
    };
    let q_offset = {
        let off = {
            let m = k64(&mut c, 0xFFF);
            c.and(v1, m)
        };
        let a = if plant == Plant::AddrKeepsBit11 {
            let m = k64(&mut c, PHYS_MASK | 0x800);
            c.and(e, m)
        } else {
            pte_addr(&mut c, e)
        };
        let x = c.and(a, off);
        let z = k64(&mut c, 0);
        c.eq(x, z)
    };

    let zero1 = c.konst(1, 0);
    let init = c.eq(d, zero1);
    let trans = c.eq(dn, d);
    let sys = System { name: "vmm.arith".into(), ctx: c, init, trans };
    let props = vec![
        ("vmm.pte_addr_preserved".to_string(), Prop::Step(q_addr)),
        ("vmm.pte_flags_preserved".to_string(), Prop::Step(q_flags)),
        ("vmm.pte_roundtrip".to_string(), Prop::Step(q_roundtrip)),
        ("vmm.map_marks_present".to_string(), Prop::Step(q_present)),
        ("vmm.walk_writable_is_and".to_string(), Prop::Step(q_w)),
        ("vmm.walk_user_is_and".to_string(), Prop::Step(q_u)),
        ("vmm.walk_exec_is_not_or".to_string(), Prop::Step(q_x)),
        ("vmm.walk_some_iff_all_present".to_string(), Prop::Step(q_some)),
        ("vmm.mapped_perms_are_leaf_perms".to_string(), Prop::Step(q_mapped)),
        ("vmm.canonical_iff_sign_extended".to_string(), Prop::Step(q_canonical)),
        ("vmm.indices_roundtrip".to_string(), Prop::Step(q_roundtrip_idx)),
        ("vmm.indices_injective".to_string(), Prop::Step(q_injective)),
        ("vmm.offset_disjoint_from_frame".to_string(), Prop::Step(q_offset)),
    ];
    let model = Model { name: "vmm.arith", sys, cands: vec![], k: 1, props, split: vec![], xref: Xref { verus: "vmm: (none landed in proofs/verus yet)", lean: "-" } };
    let fns = Fns { make_pte: mk, addr: addr_of_mk, flags: flags_of_mk, canonical: can1, i4: i4a, i3: i3a, i2: i2a, i1: i1a, off: 0, eff_writable, eff_user, eff_exec, eff_some };
    let _ = d_i;
    (model, fns)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ind::models::run;
    use crate::ind::term::eval;
    use synthyrion_vmm as real;

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    #[test]
    fn vmm_properties_are_proved_for_all_ptes_walks_and_addresses() {
        let p = run(model(Plant::None).0).expect("vmm proved");
        eprintln!("vmm.arith: {p:?}");
        assert_eq!(p.props.len(), 13);
    }

    /// The model's terms ARE the real functions: same answers on edge values and random 64-bit inputs.
    #[test]
    fn vmm_model_conforms_to_the_real_code() {
        let (m, f) = model(Plant::None);
        let ctx = &m.sys.ctx;
        let st = vec![0u128];
        let mut seed = 0xBADC0DEu64;
        let edge = [0u64, u64::MAX, real::PHYS_MASK, !real::PHYS_MASK, 1 << 63, 1 << 47, 0xFFFF_8000_0000_0000, 0x0000_7FFF_FFFF_F000, 0x1000, 0xFFF];
        let mut vals: Vec<u64> = edge.to_vec();
        for _ in 0..3000 {
            vals.push(xs(&mut seed));
        }
        for (n, &a) in vals.iter().enumerate() {
            let b = vals[(n * 7 + 3) % vals.len()];
            let c4 = vals[(n * 13 + 5) % vals.len()];
            let d4 = vals[(n * 17 + 11) % vals.len()];
            let e5 = vals[(n * 19 + 1) % vals.len()];
            // inputs: p f e e0 e1 e2 e3 v1 v2
            let inputs = [a, b, c4, c4, d4, e5, a ^ b, a, b].map(|x| x as u128).to_vec();
            let g = |t| eval(ctx, t, &st, &inputs, &st) as u64;
            assert_eq!(g(f.make_pte), real::make_pte(a, b));
            assert_eq!(g(f.addr), real::pte_addr(real::make_pte(a, b)));
            assert_eq!(g(f.flags), real::pte_flags(real::make_pte(a, b)));
            assert_eq!(g(f.canonical) == 1, real::is_canonical(a));
            let (i4, i3, i2, i1) = real::indices(a);
            assert_eq!((g(f.i4) as usize, g(f.i3) as usize, g(f.i2) as usize, g(f.i1) as usize), (i4, i3, i2, i1));
            let walk = [c4, d4, e5, a ^ b];
            let eff = real::effective_perms(&walk);
            assert_eq!(g(f.eff_some) == 1, eff.is_some(), "walk {walk:x?}");
            if let Some(e) = eff {
                assert_eq!(g(f.eff_writable) == 1, e.writable);
                assert_eq!(g(f.eff_user) == 1, e.user);
                assert_eq!(g(f.eff_exec) == 1, e.executable);
            }
        }
        // the walk terms are over e0..e3 = (c4, c4, d4, e5); also check an all-present walk explicitly
        let all = [0x7u64, 0x7, 0x7, 0x3];
        let inputs: Vec<u128> = [0, 0, 0, all[0], all[1], all[2], all[3], 0, 0].map(|x| x as u128).to_vec();
        let e = real::effective_perms(&all).unwrap();
        assert_eq!(eval(ctx, f.eff_writable, &st, &inputs, &st) == 1, e.writable);
        assert_eq!(eval(ctx, f.eff_user, &st, &inputs, &st) == 1, e.user);
        assert_eq!(eval(ctx, f.eff_exec, &st, &inputs, &st) == 1, e.executable);
    }

    /// One plant per property family: each defective model must be refuted, naming the property.
    #[test]
    fn vmm_plants_are_refuted() {
        let mut covered = std::collections::BTreeSet::new();
        for (plant, must_name) in [
            (Plant::FlagsUnmasked, "vmm.pte_addr_preserved"),
            (Plant::WritableIsOr, "vmm.walk_writable_is_and"),
            (Plant::NxIsAnd, "vmm.walk_exec_is_not_or"),
            (Plant::CanonicalLowOnly, "vmm.canonical_iff_sign_extended"),
            (Plant::PtIndex8Bits, "vmm.indices_roundtrip"),
            (Plant::ParentXd, "vmm.mapped_perms_are_leaf_perms"),
            (Plant::AddrUnmasked, "vmm.pte_flags_preserved"),
            (Plant::DropsNx, "vmm.pte_roundtrip"),
            (Plant::MapNoPresent, "vmm.map_marks_present"),
            (Plant::UserIsOr, "vmm.walk_user_is_and"),
            (Plant::SomeIgnoresLevel0, "vmm.walk_some_iff_all_present"),
            (Plant::AddrKeepsBit11, "vmm.offset_disjoint_from_frame"),
        ] {
            let v = crate::ind::models::convicted_by(model(plant).0).expect("solver");
            eprintln!("{plant:?}: convicted by {v:?}");
            assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
            covered.extend(v);
        }
        crate::ind::models::assert_plant_coverage(&model(Plant::None).0.props, &covered);
    }
}
