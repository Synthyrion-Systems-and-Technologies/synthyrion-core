// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Separation, consent and the file door (V-551, V-555, V-561) for ANY number of frames, roots and boxes.**
//!
//! `synthyrion_kmath::sep` checks the REAL `microkernel` address-space code refines the abstract separation model
//! of `sepkernel_model.rs` over a fixed arena (3 frames, 4 roots, 5-6 operations deep). This module proves the
//! model's invariant for every frame, every 64-bit root id, any number of boxes and runs of any length.
//!
//! # The system: ONE generic frame (the FRAME ARGUMENT)
//!
//! `sepkernel_model::invariant_holds` is a conjunction over frames; every transition (`MapAnon`, `Attach`,
//! `Unmap`, `MapFile`) rewrites ONE frame's holder set and origin, and `Publish` only ADDS to the published
//! relation, which the invariant reads only positively. So the invariant is proved by tracking one generic
//! frame whose neighbours cannot change it:
//!
//! * `org` -- the frame's origin (its allocating root; `0` = the file's page, `FILE_OWNER`);
//! * `org_holds` -- the origin still maps it; `nk` -- the kernel root holds it (0/1); `nb` -- how many BOX
//!   roots hold it (a 64-bit counter: nothing bounds it but the invariant);
//! * `refs` -- the kernel's reference count, updated by each operation on its own (V-551's coupling invariant);
//! * `named` -- every holder other than the origin was named by the origin's `share_publish`. Recorded at
//!   `Attach` from the guard, never recomputed: the published relation only grows, so once true it stays true;
//! * `agr` -- every holder of a file frame holds the file grant (recorded at join from the guard).
//!
//! The roots are free 64-bit inputs, the published relation is a free input bit at each `Attach` (the guard
//! `published(owner, peer)`), so no root id, box count or publication history is assumed.
//!
//! What is argued, not machine-checked: that tracking one frame is enough (frame locality, above), and the
//! link from this model to the real `Kernel` -- V-551/V-555/V-561's BOUNDED refinement remains the evidence
//! for "every concrete step is one of these". Also disclosed: a box-holder counter is kept below
//! `0xFFFF_FFFF_FFFF_0000` by a guard (there are fewer distinct box roots than that), so a 2^64 wrap is not
//! a case the model has to consider.
//!
//! | name | row | statement |
//! |---|---|---|
//! | `sep.kernel_box_disjoint` | V-551 | the kernel root never co-holds a frame with a box |
//! | `sep.anon_holders_bounded` | V-551 | an anonymous frame has at most two holders |
//! | `sep.refs_match_holders` | V-551 | the reference count IS the holder count, after every operation |
//! | `sep.alloc_only_free_frame` | V-551 | `map_anonymous` is only ever granted a frame nobody holds |
//! | `sep.consent_named` | V-555 | every holder other than the origin was named by the origin: a page cannot be passed on |
//! | `sep.file_holders_granted` | V-561 | every holder of a file frame holds the file grant |
//! | `sep.file_door_one_side` | V-561 | a file frame is never held by the kernel and a box together |
//! | `sep.holders_grow_only_by_authorised_ops` | V-551 | the holder count rises only by `map_anonymous` / `attach` / `map_file`, each with its guard |

use super::super::term::{Ctx, Prop, System, T};
use super::{inp, sv, Model, Xref};

pub const KERNEL_ROOT: u128 = 0x1000;
pub const BOX_A: u128 = 0x1_0000;
pub const BOX_BOUND: u128 = 0xFFFF_FFFF_FFFF_0000;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `Attach` no longer requires the attacher to be the frame's ORIGIN (a peer can pass the page on).
    ConsentGuardRemoved,
    /// `map_file` lets the kernel root join a frame a box holds (and the reverse).
    FileDoorOpen,
    /// `map_file` no longer refuses a root without the file grant.
    UngrantedJoin,
    /// `attach` forgets to count the new holder in `refs`.
    AttachNoRef,
    /// `map_anonymous` is granted a frame that is already held.
    AllocHeldFrame,
    /// `attach` lets the kernel root attach to a box's page (the origin check on `is_box` is dropped).
    AttachToKernel,
    /// `attach` no longer requires the owner to hold the frame ALONE (a third holder can join).
    AttachNotSole,
}

pub struct Fns {
    pub enabled: T,
    pub succ: Vec<T>,
}

#[allow(clippy::too_many_lines)]
pub fn model(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    let org = sv(&mut c, "org", 64);
    let orgh = sv(&mut c, "org_holds", 1);
    let nk = sv(&mut c, "nk", 1);
    let nb = sv(&mut c, "nb", 64);
    let refs = sv(&mut c, "refs", 64);
    let named = sv(&mut c, "named", 1);
    let agr = sv(&mut c, "agr", 1);
    let op = inp(&mut c, "op", 4);
    let r = inp(&mut c, "r", 64);
    let o = inp(&mut c, "o", 64);
    let pubv = inp(&mut c, "pub", 1);
    let g = inp(&mut c, "g", 1);
    let fresh = inp(&mut c, "fresh", 1);
    let pub_org = inp(&mut c, "pub_org", 1);
    let vars = [org.0, orgh.0, nk.0, nb.0, refs.0, named.0, agr.0];

    let k64 = |c: &mut Ctx, v: u128| c.konst(64, v);
    let (zero, one) = (k64(&mut c, 0), k64(&mut c, 1));
    let (kroot, boxmin, bound) = (k64(&mut c, KERNEL_ROOT), k64(&mut c, BOX_A), k64(&mut c, BOX_BOUND));
    let (t1, f1) = (c.tru(), c.fls());
    let is_k = |c: &mut Ctx, x: T| c.eq(x, kroot);
    let is_box = |c: &mut Ctx, x: T| c.ule(boxmin, x);
    let root_ok = |c: &mut Ctx, x: T| {
        let a = c.eq(x, kroot);
        let b = c.ule(boxmin, x);
        c.or(a, b)
    };
    let nkz = c.zext(nk.1, 64);
    let n = c.add(nkz, nb.1);
    let free = c.eq(n, zero);
    let org_nz = c.ne(org.1, zero);
    let org_is_file = c.eq(org.1, zero);
    let b2z = |c: &mut Ctx, b: T| c.zext(b, 64);
    let orghz = b2z(&mut c, orgh.1);

    let opk = |c: &mut Ctx, v: u128| {
        let k = c.konst(4, v);
        c.eq(op, k)
    };
    let (o_map, o_uorg, o_upeer, o_att, o_file, o_ufile) = (opk(&mut c, 0), opk(&mut c, 1), opk(&mut c, 2), opk(&mut c, 3), opk(&mut c, 4), opk(&mut c, 5));

    // `after`: apply the free-frame reset to a tentative successor
    let finish = |c: &mut Ctx, nk2: T, nb2: T, orgh2: T, org2: T, refs2: T, named2: T, agr2: T| -> Vec<(u32, T)> {
        let nkz2 = c.zext(nk2, 64);
        let n2 = c.add(nkz2, nb2);
        let z = c.eq(n2, zero);
        let (org3, orgh3, named3, agr3) = {
            let o3 = c.ite(z, zero, org2);
            let h3 = c.ite(z, f1, orgh2);
            let n3 = c.ite(z, t1, named2);
            let a3 = c.ite(z, t1, agr2);
            (o3, h3, n3, a3)
        };
        vec![(org.0, org3), (orgh.0, orgh3), (nk.0, nk2), (nb.0, nb2), (refs.0, refs2), (named.0, named3), (agr.0, agr3)]
    };
    let refs_inc = c.add(refs.1, one);
    let refs_dec = c.sub(refs.1, one);
    let nb_inc = c.add(nb.1, one);
    let nb_dec = c.sub(nb.1, one);
    let nb_room = c.ult(nb.1, bound);

    // (guard, updates) pairs
    let mut cases: Vec<(T, Vec<(u32, T)>)> = Vec::new();

    // ---- MAP_ANON(r) ----
    let g_map = {
        let rk = root_ok(&mut c, r);
        let base = c.and(o_map, rk);
        if plant == Plant::AllocHeldFrame { base } else { c.and(base, free) }
    };
    {
        let rk = is_k(&mut c, r);
        let rb = is_box(&mut c, r);
        let nb2 = c.ite(rb, one, zero);
        // a granted-held frame: counters restart at the single new holder
        let ups = finish(&mut c, rk, nb2, t1, r, one, t1, t1);
        cases.push((g_map, ups));
    }
    // ---- UNMAP_ORG: the origin of an anonymous frame lets go ----
    let g_uorg = {
        let a = c.and(o_uorg, org_nz);
        c.and(a, orgh.1)
    };
    {
        let ok = is_k(&mut c, org.1);
        let obx = is_box(&mut c, org.1);
        let nk2 = c.ite(ok, f1, nk.1);
        let nb2 = c.ite(obx, nb_dec, nb.1);
        let ups = finish(&mut c, nk2, nb2, f1, org.1, refs_dec, named.1, agr.1);
        cases.push((g_uorg, ups));
    }
    // ---- UNMAP_PEER: a non-origin holder of an anonymous frame lets go ----
    let g_upeer = {
        let a = c.and(o_upeer, org_nz);
        let more = c.ult(orghz, n);
        let nbpos = c.ne(nb.1, zero);
        c.and_all(&[a, more, nbpos])
    };
    {
        let ups = finish(&mut c, nk.1, nb_dec, orgh.1, org.1, refs_dec, named.1, agr.1);
        cases.push((g_upeer, ups));
    }
    // ---- ATTACH(o, peer = r) ----
    let g_att = {
        let ob = is_box(&mut c, o);
        let rb = is_box(&mut c, r);
        let ne = c.ne(o, r);
        let sole = if plant == Plant::AttachNotSole { c.tru() } else { c.eq(n, one) };
        let mut v = vec![o_att, pubv, ob, ne, sole, nb_room];
        if plant != Plant::AttachToKernel {
            v.push(rb);
        } else {
            let rk = root_ok(&mut c, r);
            v.push(rk);
        }
        match plant {
            Plant::ConsentGuardRemoved => {
                // the sole holder is `o`: either the origin itself, or a non-origin holder that is `o`
                let by_org = {
                    let e = c.eq(o, org.1);
                    c.and_all(&[e, orgh.1, org_nz])
                };
                let by_peer = {
                    let e = c.ne(o, org.1);
                    let no = c.not(orgh.1);
                    c.and_all(&[e, no, org_nz])
                };
                let who = c.or(by_org, by_peer);
                v.push(who);
            }
            _ => {
                let e = c.eq(o, org.1);
                v.push(c.and_all(&[e, orgh.1, org_nz]));
            }
        }
        c.and_all(&v)
    };
    {
        let named2 = if plant == Plant::ConsentGuardRemoved {
            // the new holder is named by `o`; by the origin only if `o` is the origin or the origin happens to have named it too
            let by_org = c.eq(o, org.1);
            let nm = c.ite(by_org, t1, pub_org);
            c.and(named.1, nm)
        } else {
            named.1
        };
        let rk = is_k(&mut c, r);
        let nk2 = if plant == Plant::AttachToKernel { c.or(nk.1, rk) } else { nk.1 };
        let rbx = is_box(&mut c, r);
        let nb2 = if plant == Plant::AttachToKernel { c.ite(rbx, nb_inc, nb.1) } else { nb_inc };
        let refs2 = if plant == Plant::AttachNoRef { refs.1 } else { refs_inc };
        let ups = finish(&mut c, nk2, nb2, orgh.1, org.1, refs2, named2, agr.1);
        cases.push((g_att, ups));
    }
    // ---- MAP_FILE(r, granted = g, fresh) ----
    let rk_in = root_ok(&mut c, r);
    let rk = is_k(&mut c, r);
    let rbx = is_box(&mut c, r);
    let grant_ok = if plant == Plant::UngrantedJoin { t1 } else { g };
    let agr_new = c.and(agr.1, g);
    {
        // page-in of a free frame
        let guard = c.and_all(&[o_file, rk_in, grant_ok, free]);
        let nb2 = c.ite(rbx, one, zero);
        let ups = finish(&mut c, rk, nb2, f1, zero, one, t1, g);
        cases.push((guard, ups));
    }
    {
        // join an existing file frame
        let held = c.not(free);
        let side_ok = if plant == Plant::FileDoorOpen {
            t1
        } else {
            let nbz = c.eq(nb.1, zero);
            let nkz_ = c.not(nk.1);
            let k_ok = c.and(rk, nbz);
            let b_ok = c.and(rbx, nkz_);
            c.or(k_ok, b_ok)
        };
        let kern_new = c.not(nk.1);
        let k_fresh = c.implies(rk, kern_new);
        let fr = c.and(fresh, nb_room);
        let b_fresh = c.implies(rbx, fr);
        let guard = c.and_all(&[o_file, rk_in, grant_ok, held, org_is_file, side_ok, k_fresh, b_fresh]);
        let nk2 = c.or(nk.1, rk);
        let nb2 = c.ite(rbx, nb_inc, nb.1);
        let ups = finish(&mut c, nk2, nb2, f1, zero, refs_inc, named.1, agr_new);
        cases.push((guard, ups));
    }
    // ---- UNMAP_FILE(r) ----
    {
        let kpart = c.and(rk, nk.1);
        let nbp = c.ne(nb.1, zero);
        let bpart = c.and(rbx, nbp);
        let holds = c.or(kpart, bpart);
        let guard = c.and_all(&[o_ufile, org_is_file, holds]);
        let nk2 = c.ite(rk, f1, nk.1);
        let nb2 = c.ite(rbx, nb_dec, nb.1);
        let ups = finish(&mut c, nk2, nb2, f1, zero, refs_dec, named.1, agr.1);
        cases.push((guard, ups));
    }
    // ---- stutter ----
    let six = c.konst(4, 6);
    let hi = c.ule(six, op);
    cases.push((hi, vec![]));

    // successor function per variable: first matching guard wins (guards are exclusive by op code)
    let var_ids = vars;
    let mut succ = Vec::new();
    for (vi, &v) in var_ids.iter().enumerate() {
        let mut acc = match vi {
            0 => org.1,
            1 => orgh.1,
            2 => nk.1,
            3 => nb.1,
            4 => refs.1,
            5 => named.1,
            _ => agr.1,
        };
        for (gd, ups) in cases.iter().rev() {
            if let Some(&(_, t)) = ups.iter().find(|(i, _)| *i == v) {
                acc = c.ite(*gd, t, acc);
            }
        }
        succ.push(acc);
    }
    let guards: Vec<T> = cases.iter().map(|(gd, _)| *gd).collect();
    let enabled = c.or_all(&guards);
    let nexts = [org.2, orgh.2, nk.2, nb.2, refs.2, named.2, agr.2];
    let mut tparts = vec![enabled];
    for (nx, s) in nexts.iter().zip(&succ) {
        tparts.push(c.eq(*nx, *s));
    }
    let trans = c.and_all(&tparts);

    // ---- init: a free frame ----
    let i_org = c.eq(org.1, zero);
    let i_orgh = c.not(orgh.1);
    let i_nk = c.not(nk.1);
    let i_nb = c.eq(nb.1, zero);
    let i_refs = c.eq(refs.1, zero);
    let init = c.and_all(&[i_org, i_orgh, i_nk, i_nb, i_refs, named.1, agr.1]);

    // ---- invariant conjuncts ----
    let a1 = {
        let nbnz = c.ne(nb.1, zero);
        let both = c.and(nk.1, nbnz);
        c.not(both)
    };
    let a2 = {
        let two = k64(&mut c, 2);
        let le2 = c.ule(n, two);
        c.implies(org_nz, le2)
    };
    let a3 = c.implies(org_nz, named.1);
    let a4 = {
        let held = c.not(free);
        let pre = c.and(org_is_file, held);
        let noh = c.not(orgh.1);
        let ok = c.and(agr.1, noh);
        c.implies(pre, ok)
    };
    let a5 = c.eq(refs.1, n);
    let a6 = {
        let held = c.not(free);
        c.implies(orgh.1, held)
    };
    let a7 = {
        let rst = {
            let o = c.eq(org.1, zero);
            let noh = c.not(orgh.1);
            c.and_all(&[o, noh, named.1, agr.1])
        };
        c.implies(free, rst)
    };
    let a8 = {
        let ok = is_k(&mut c, org.1);
        let pre = c.and(org_nz, nk.1);
        let post = c.and(orgh.1, ok);
        c.implies(pre, post)
    };
    let a9 = {
        let ok = is_k(&mut c, org.1);
        let obx = is_box(&mut c, org.1);
        let pre = c.and(org_nz, orgh.1);
        let k_part = c.implies(ok, nk.1);
        let nbp = c.ne(nb.1, zero);
        let b_part = c.implies(obx, nbp);
        let both = c.and(k_part, b_part);
        c.implies(pre, both)
    };
    let a10 = {
        let two = k64(&mut c, 2);
        let is2 = c.eq(n, two);
        let pre = c.and(org_nz, is2);
        let nok = c.not(nk.1);
        let post = c.and(orgh.1, nok);
        c.implies(pre, post)
    };
    let a11 = c.ule(nb.1, bound);
    // org is a real root or the file mark
    let a12 = {
        let ok = root_ok(&mut c, org.1);
        c.or(org_is_file, ok)
    };
    // a file frame has no origin holder; an anonymous holder-less frame cannot exist (covered by a7)
    let cands = vec![a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12];

    // ---- properties ----
    let p_file_one_side = c.implies(org_is_file, a1);
    // step properties
    let nn = {
        let z = c.zext(nk.2, 64);
        c.add(z, nb.2)
    };
    let q_alloc = {
        let taken = c.and(o_map, enabled);
        let r0 = c.eq(refs.1, zero);
        let ok = c.and(free, r0);
        c.implies(taken, ok)
    };
    let q_grow = {
        let grew = c.ult(n, nn);
        let fen = c.and(o_file, enabled);
        let authorised = c.or_all(&[g_map, g_att, fen]);
        c.implies(grew, authorised)
    };
    let sys = System { name: "sep.frame".into(), ctx: c, init, trans };
    let props = vec![
        ("sep.kernel_box_disjoint".to_string(), Prop::State(a1)),
        ("sep.anon_holders_bounded".to_string(), Prop::State(a2)),
        ("sep.refs_match_holders".to_string(), Prop::State(a5)),
        ("sep.consent_named".to_string(), Prop::State(a3)),
        ("sep.file_holders_granted".to_string(), Prop::State(a4)),
        ("sep.file_door_one_side".to_string(), Prop::State(p_file_one_side)),
        ("sep.alloc_only_free_frame".to_string(), Prop::Step(q_alloc)),
        ("sep.holders_grow_only_by_authorised_ops".to_string(), Prop::Step(q_grow)),
    ];
    (Model { name: "sep.frame", sys, cands, k: 1, props, split: vec![0], xref: Xref { verus: "-", lean: "-" } }, Fns { enabled, succ })
}
