// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`synthyrion_caps`: rights never amplify** -- the capability rights algebra, proved for EVERY 32-bit rights
//! value and every length of delegation chain.
//!
//! The real code (`crates/synthyrion_caps/src/lib.rs`): `Rights` is a `u32` whose constructors are the declared
//! flags, `from_bits_truncate(b) = b & ALL`, `intersection = &`, `union = |`, `contains(o) = (bits & o) == o`;
//! `Cap::attenuate(keep) = rights.intersection(keep)` with kind and object copied.
//!
//! # The system
//!
//! One LINEAGE: a root cap's rights `root`, and the cap `cur` currently at the end of a chain of attenuations
//! (every derived cap in a delegation TREE is the end of some chain, so a property of every chain of every
//! length is a property of the tree). A step either attenuates `cur` by `Rights::from_bits_truncate(raw)` for
//! an arbitrary `raw: u32`, or does nothing. `obj`/`kind` are carried and must come out unchanged.
//!
//! # Properties (cross-referenced by name to the Verus / Lean routes)
//!
//! | name | statement |
//! |---|---|
//! | `caps.attenuate_no_amplify` | every attenuation's result is a subset of the parent AND of `keep` |
//! | `caps.derived_within_root` | after any chain, `cur` is a subset of the root's rights |
//! | `caps.rights_within_all` | no chain ever yields a bit outside `ALL` |
//! | `caps.object_kind_preserved` | the object id and kind never change along a chain |
//! | `caps.truncate_in_all` / `caps.truncate_idempotent` | `from_bits_truncate` lands in `ALL` and is idempotent |
//! | `caps.contains_iff_subset` | `contains` is exactly the subset test |
//! | `caps.union_in_all` / `caps.intersection_lower_bound` | closure of `union` / `intersection` |

use super::super::term::{Ctx, Prop, System, T};
use super::{case, inp, sv, Model, Xref};

/// The seven declared rights (`READ..DECRYPT`, bits 0..6).
pub const ALL: u128 = 0x7F;

/// A defect to plant (the property each one must violate is named).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `attenuate` ORs instead of ANDs: authority appears out of nowhere.
    Amplify,
    /// `from_bits_truncate` forgets the mask (the bug the crate's own doc comment records).
    NoTruncateMask,
    /// `attenuate` also rewrites the object id.
    ObjectRewrite,
    /// `contains` tests `(bits & o) != 0` (any-of instead of all-of).
    ContainsAny,
    /// `attenuate` ORs the UNMASKED raw value in: authority outside every declared right appears.
    AmplifyUntruncated,
    /// `from_bits_truncate` shifts as well as masks (not idempotent).
    TruncateShifts,
    /// `intersection` is computed as a union (the algebra's lower bound fails).
    InterIsUnion,
}

/// Terms the conformance test evaluates against the real code.
pub struct Fns {
    pub truncate: T,
    pub attenuate: T,
    pub contains: T,
    pub cur_var: u32,
    pub raw_in: u32,
    pub ra_in: u32,
    pub rb_in: u32,
}

pub fn model(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    let (root_i, root, _) = sv(&mut c, "root", 32);
    let (cur_i, cur, _) = sv(&mut c, "cur", 32);
    let (obj_i, obj, _) = sv(&mut c, "obj", 64);
    let (kind_i, kind, _) = sv(&mut c, "kind", 3);
    let (obj0_i, obj0, _) = sv(&mut c, "obj0", 64);
    let (kind0_i, kind0, _) = sv(&mut c, "kind0", 3);
    let raw_t = inp(&mut c, "raw", 32);
    let raw_in = 0;
    let op = inp(&mut c, "op", 1);
    let ra = inp(&mut c, "a", 32);
    let rb = inp(&mut c, "b", 32);
    let new_obj = inp(&mut c, "new_obj", 64);
    let all = c.konst(32, ALL);

    // from_bits_truncate(b) = b & ALL
    let truncate = match plant {
        Plant::NoTruncateMask | Plant::AmplifyUntruncated => raw_t,
        Plant::TruncateShifts => {
            let m = c.and(raw_t, all);
            let one32 = c.konst(32, 1);
            c.shl(m, one32)
        }
        _ => c.and(raw_t, all),
    };
    // Cap::attenuate: rights.intersection(keep), kind/object copied
    let attenuate = if plant == Plant::Amplify || plant == Plant::AmplifyUntruncated { c.or(cur, truncate) } else { c.and(cur, truncate) };
    let obj_after = if plant == Plant::ObjectRewrite { new_obj } else { obj };
    // Rights::contains: (bits & other) == other
    let contains = if plant == Plant::ContainsAny {
        let x = c.and(ra, rb);
        let z = c.konst(32, 0);
        c.ne(x, z)
    } else {
        let x = c.and(ra, rb);
        c.eq(x, rb)
    };

    let vars = [root_i, cur_i, obj_i, kind_i, obj0_i, kind0_i];
    let zero1 = c.konst(1, 0);
    let is_att = c.eq(op, zero1);
    let ng = c.not(is_att);
    let att_case = case(&mut c, is_att, &[(cur_i, attenuate), (obj_i, obj_after)], &vars);
    let stutter = case(&mut c, ng, &[], &vars);
    let trans = c.or(att_case, stutter);

    // init: a freshly minted cap: rights are declared flags only
    let r_in_all = super::subset(&mut c, root, all);
    let cur_eq_root = c.eq(cur, root);
    let obj_eq = c.eq(obj, obj0);
    let kind_eq = c.eq(kind, kind0);
    let init = c.and_all(&[r_in_all, cur_eq_root, obj_eq, kind_eq]);

    // ---- properties ----
    let cur_next = c.nxt(cur_i);
    let p_within_root = super::subset(&mut c, cur, root);
    let p_within_all = super::subset(&mut c, cur, all);
    let obj_kind = {
        let a = c.eq(obj, obj0);
        let b = c.eq(kind, kind0);
        c.and(a, b)
    };
    let q_no_amp = {
        let sub_parent = super::subset(&mut c, cur_next, cur);
        let sub_keep = super::subset(&mut c, cur_next, truncate);
        let both = c.and(sub_parent, sub_keep);
        c.implies(is_att, both)
    };
    let q_trunc_in_all = super::subset(&mut c, truncate, all);
    let q_trunc_idem = {
        // truncate(truncate(raw)) == truncate(raw), with the same (possibly planted) mask
        let again = match plant {
            Plant::NoTruncateMask | Plant::AmplifyUntruncated => truncate,
            Plant::TruncateShifts => {
                let m = c.and(truncate, all);
                let one32 = c.konst(32, 1);
                c.shl(m, one32)
            }
            _ => c.and(truncate, all),
        };
        c.eq(again, truncate)
    };
    let q_contains = {
        let sub = super::subset(&mut c, rb, ra);
        c.eq(contains, sub)
    };
    let q_union = {
        let (ta, tb) = if plant == Plant::NoTruncateMask { (ra, rb) } else { (c.and(ra, all), c.and(rb, all)) };
        let u = c.or(ta, tb);
        super::subset(&mut c, u, all)
    };
    let q_inter = {
        let i = if plant == Plant::InterIsUnion { c.or(ra, rb) } else { c.and(ra, rb) };
        let s1 = super::subset(&mut c, i, ra);
        let s2 = super::subset(&mut c, i, rb);
        c.and(s1, s2)
    };

    let t = c.tru();
    let sys = System { name: "caps.chain".into(), ctx: c, init, trans };
    let props = vec![
        ("caps.derived_within_root".to_string(), Prop::State(p_within_root)),
        ("caps.rights_within_all".to_string(), Prop::State(p_within_all)),
        ("caps.object_kind_preserved".to_string(), Prop::State(obj_kind)),
        ("caps.attenuate_no_amplify".to_string(), Prop::Step(q_no_amp)),
        ("caps.truncate_in_all".to_string(), Prop::Step(q_trunc_in_all)),
        ("caps.truncate_idempotent".to_string(), Prop::Step(q_trunc_idem)),
        ("caps.contains_iff_subset".to_string(), Prop::Step(q_contains)),
        ("caps.union_in_all".to_string(), Prop::Step(q_union)),
        ("caps.intersection_lower_bound".to_string(), Prop::Step(q_inter)),
    ];
    let _ = t;
    let cands = vec![p_within_root, p_within_all, obj_kind];
    (
        Model { name: "caps.chain", sys, cands, k: 1, props, split: vec![1], xref: Xref { verus: "caps.rs: lemma_and_subset, lemma_or_superset", lean: "-" } },
        Fns { truncate, attenuate, contains, cur_var: cur_i, raw_in, ra_in: 2, rb_in: 3 },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ind::models::run;
    use crate::ind::term::eval;
    use synthyrion_caps::{Cap, ObjKind, Rights};

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    #[test]
    fn caps_properties_are_proved_for_all_rights_and_chains() {
        let p = run(model(Plant::None).0).expect("caps proved");
        eprintln!("caps.chain: {p:?}");
        assert_eq!(p.props.len(), 9);
    }

    /// The model's terms are the real code: evaluate them against `synthyrion_caps` on edge and random inputs.
    #[test]
    fn caps_model_conforms_to_the_real_code() {
        let (m, f) = model(Plant::None);
        let ctx = &m.sys.ctx;
        let mut seed = 0xC0FFEEu64;
        let mut cases: Vec<(u32, u32, u32)> = vec![(0, 0, 0), (ALL as u32, ALL as u32, ALL as u32), (u32::MAX, u32::MAX, u32::MAX), (0x7F, 0x80, 0x1)];
        for _ in 0..4000 {
            cases.push((xs(&mut seed) as u32, xs(&mut seed) as u32, xs(&mut seed) as u32));
        }
        for (cur_bits, raw, other) in cases {
            let cur_bits = cur_bits & ALL as u32; // a Rights value always lies within ALL
            // truncate
            let mut st = vec![0u128; m.sys.ctx.vars.len()];
            st[f.cur_var as usize] = cur_bits as u128;
            let inputs = vec![raw as u128, 0, other as u128, raw as u128, 0];
            let t = eval(ctx, f.truncate, &st, &inputs, &st);
            assert_eq!(t as u32, Rights::from_bits_truncate(raw).bits());
            // attenuate
            let a = eval(ctx, f.attenuate, &st, &inputs, &st);
            let cap = Cap::new(ObjKind::Device, 7, Rights::from_bits_truncate(cur_bits));
            assert_eq!(a as u32, cap.attenuate(Rights::from_bits_truncate(raw)).rights().bits());
            // contains: a = inputs[2] (ra), b = inputs[3] (rb)
            let ra = Rights::from_bits_truncate(other);
            let rb = Rights::from_bits_truncate(raw);
            let inputs2 = vec![0, 0, ra.bits() as u128, rb.bits() as u128, 0];
            let ct = eval(ctx, f.contains, &st, &inputs2, &st);
            assert_eq!(ct == 1, ra.contains(rb));
        }
    }

    /// One plant per property: the model with the defect must be REFUTED, naming the property.
    #[test]
    fn caps_plants_are_refuted() {
        let mut covered = std::collections::BTreeSet::new();
        for (plant, must_name) in [
            (Plant::Amplify, "caps.derived_within_root"),
            (Plant::NoTruncateMask, "caps.truncate_in_all"),
            (Plant::ObjectRewrite, "caps.object_kind_preserved"),
            (Plant::ContainsAny, "caps.contains_iff_subset"),
            (Plant::AmplifyUntruncated, "caps.rights_within_all"),
            (Plant::TruncateShifts, "caps.truncate_idempotent"),
            (Plant::InterIsUnion, "caps.intersection_lower_bound"),
        ] {
            let v = crate::ind::models::convicted_by(model(plant).0).expect("solver");
            eprintln!("{plant:?}: convicted by {v:?}");
            assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
            covered.extend(v);
        }
        crate::ind::models::assert_plant_coverage(&model(Plant::None).0.props, &covered);
    }
}
