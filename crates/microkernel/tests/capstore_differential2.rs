// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **RETYPE, THE UNTYPED'S REVOKE AND THE BY-POINTER FORMS, DIFFERENTIAL AGAINST A HEAP REFERENCE** (HEAP-1 arena 2b+2d, ARENA-2B2D-MERGE-1; part 2 of `capstore_differential.rs`).
//! Retype is the operation that CREATES records in the frame store, and the by-pointer forms (`cs_*`) reach the store through the pointer-resolution path of a task's CSpace, so they are
//! compared too.
//!
//! A task's CSpace is the root CNode R (8 slots, radix 3). R0 holds a Memory capability for R itself, R1 the UNTYPED capability (a region of frames), R2 a Memory capability for a second
//! CNode S (8 slots): so `(cptr = slot, depth 3)` names a slot of R and `(cptr = 2 << 3 | slot, depth 6)` a slot of S (two-level resolution). The operations of part 1 are driven BY
//! POINTER (`cs_copy`, `cs_mint`, `cs_move`, `cs_mutate`, `cs_delete`, `cs_revoke_step`) on the generic slots R3..R7 and S0..S7, and `cs_retype` makes Frame objects out of the untyped into
//! R or S: one capability each, as CHILDREN of the untyped's capability. The model needs no object lifetime, only the slot-level effect:
//!   * retype installs `count` Memory capabilities (rights READ|WRITE|MAP) in the slots `dest_index ..`, children of R1 in that order; a range past the CNode or an occupied slot refuses
//!     (the slots checked in order) and NOTHING changes; an exhausted region (class B: a 4-frame region) refuses `Exhausted` and nothing changes;
//!   * the revoke of the untyped (run to completion) removes every capability derived from R1, whatever depth, and leaves R1.
//! Every generic operation's result and the full state of every slot (R3..R7, S0..S7, and R1's children) are compared after each step.
//!
//! Planted fault (feature `plant_cap_retype_wrong_slot`): retype installs each capability one slot past the one asked for -> RED.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CsError, Kernel, ObjError, RetypeKind, RevokeStep, SlotRetypeError};

const SLOTS: usize = 8;
const CNODES: usize = 2;
type At = (usize, usize);

fn ptr(a: At) -> (u64, u8) {
    if a.0 == 0 {
        (a.1 as u64, 3)
    } else {
        ((2u64 << 3) | a.1 as u64, 6)
    }
}

/// The pointer to the Memory capability for CNode `dcn` (R0 for R, R2 for S): what `cs_retype` takes as its destination.
fn dest_ptr(dcn: usize) -> (u64, u8) {
    if dcn == 0 {
        (0, 3)
    } else {
        (2, 3)
    }
}

#[derive(Clone)]
struct Slot2 {
    special: bool,
    m: Option<M2>,
}

#[derive(Clone)]
struct M2 {
    kind: ObjKind,
    rights: Rights,
    badge: u64,
    parent: Option<At>,
    children: Vec<At>,
}

#[derive(Clone)]
struct Model2 {
    s: Vec<Vec<Slot2>>,
    frames_left: usize,
}

impl Model2 {
    fn new(frames: usize) -> Self {
        let empty = Slot2 { special: false, m: None };
        let mut s = vec![vec![empty; SLOTS]; CNODES];
        for r in [0usize, 2] {
            s[0][r].special = true;
        }
        s[0][1].m = Some(M2 { kind: ObjKind::Memory, rights: Rights::ALL, badge: 0, parent: None, children: vec![] }); // the untyped
        Model2 { s, frames_left: frames }
    }
    fn g(&self, a: At) -> Option<&M2> {
        self.s[a.0][a.1].m.as_ref()
    }
    fn gm(&mut self, a: At) -> Option<&mut M2> {
        self.s[a.0][a.1].m.as_mut()
    }
    fn occupied(&self, a: At) -> bool {
        self.s[a.0][a.1].special || self.s[a.0][a.1].m.is_some()
    }

    fn install(&mut self, at: At, rights: Rights) -> Result<(), CsError> {
        if self.occupied(at) {
            return Err(CsError::Occupied);
        }
        self.s[at.0][at.1].m = Some(M2 { kind: ObjKind::Endpoint, rights, badge: 0, parent: None, children: vec![] });
        Ok(())
    }

    fn derive(&mut self, dest: At, src: At, mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let s = self.g(src).cloned().ok_or(CsError::Empty)?;
        if self.occupied(dest) {
            return Err(CsError::Occupied);
        }
        let nb = match badge {
            None => s.badge,
            Some(b) => {
                if b == 0 || s.badge != 0 || !matches!(s.kind, ObjKind::Endpoint | ObjKind::Notification) {
                    return Err(CsError::Invalid);
                }
                b
            }
        };
        self.s[dest.0][dest.1].m = Some(M2 { kind: s.kind, rights: s.rights.intersection(mask), badge: nb, parent: Some(src), children: vec![] });
        self.gm(src).unwrap().children.push(dest);
        Ok(())
    }

    fn mutate(&mut self, dest: At, src: At, mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let s = self.g(src).cloned().ok_or(CsError::Empty)?;
        if self.occupied(dest) {
            return Err(CsError::Occupied);
        }
        let narrows = s.rights.intersection(mask) != s.rights;
        if (narrows || badge.is_some()) && !s.children.is_empty() {
            return Err(CsError::Invalid);
        }
        if let Some(b) = badge {
            if b == 0 || s.badge != 0 || !matches!(s.kind, ObjKind::Endpoint | ObjKind::Notification) {
                return Err(CsError::Invalid);
            }
        }
        let mut moved = s.clone();
        moved.rights = s.rights.intersection(mask);
        if let Some(b) = badge {
            moved.badge = b;
        }
        self.s[src.0][src.1].m = None;
        self.s[dest.0][dest.1].m = Some(moved);
        if let Some(p) = s.parent {
            for c in self.gm(p).unwrap().children.iter_mut() {
                if *c == src {
                    *c = dest;
                }
            }
        }
        for c in s.children.iter() {
            self.gm(*c).unwrap().parent = Some(dest);
        }
        Ok(())
    }

    fn delete_node(&mut self, at: At) {
        let node = self.s[at.0][at.1].m.take().unwrap();
        for c in &node.children {
            self.gm(*c).unwrap().parent = node.parent;
        }
        if let Some(p) = node.parent {
            let pc = &mut self.gm(p).unwrap().children;
            let pos = pc.iter().position(|x| *x == at).unwrap();
            pc.remove(pos);
            for (k, c) in node.children.iter().enumerate() {
                pc.insert(pos + k, *c);
            }
        }
    }

    fn delete(&mut self, at: At) -> Result<(), CsError> {
        self.g(at).ok_or(CsError::Empty)?;
        self.delete_node(at);
        Ok(())
    }

    /// Revoke to completion: every descendant of `root` goes (deepest first), `root` stays.
    fn revoke_all(&mut self, root: At) -> Result<(), CsError> {
        self.g(root).ok_or(CsError::Empty)?;
        loop {
            let mut cur = root;
            while let Some(c) = self.g(cur).unwrap().children.last().copied() {
                cur = c;
            }
            if cur == root {
                return Ok(());
            }
            self.delete_node(cur);
        }
    }

    /// `cs_retype` of `count` Frames out of the untyped at R1 into CNode `dcn` from `dest_index`: the slot-level effect.
    fn retype(&mut self, dcn: usize, dest_index: usize, count: usize) -> Result<(), SlotRetypeError> {
        if count == 0 {
            return Err(SlotRetypeError::Obj(ObjError::Invalid));
        }
        let end = dest_index + count;
        for i in dest_index..end {
            if i >= SLOTS {
                return Err(SlotRetypeError::Cs(CsError::Range));
            }
            if self.occupied((dcn, i)) {
                return Err(SlotRetypeError::Cs(CsError::Occupied));
            }
        }
        if count > self.frames_left {
            return Err(SlotRetypeError::Obj(ObjError::Exhausted));
        }
        self.frames_left -= count;
        for i in dest_index..end {
            self.s[dcn][i].m = Some(M2 { kind: ObjKind::Memory, rights: Rights::READ.union(Rights::WRITE).union(Rights::MAP), badge: 0, parent: Some((0, 1)), children: vec![] });
            self.gm((0, 1)).unwrap().children.push((dcn, i));
        }
        Ok(())
    }
}

struct W2 {
    k: Kernel,
    t: u64,
    caps: Vec<SealedCap>,
    ids: Vec<u64>,
    srv: u64,
}

fn world2(frames: usize) -> W2 {
    let mut k = Kernel::with_secret(*b"synt.microkernel.capstore.diff02synt.microkernel.capstore.diff02");
    let srv = k.spawn();
    let t = k.spawn();
    let reg = k.create_root_untyped(16).unwrap();
    let ut = k.create_root_untyped_for(frames, frames).unwrap();
    let mut caps = Vec::new();
    for _ in 0..CNODES {
        caps.push(k.retype(&reg, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0));
    }
    let ids: Vec<u64> = caps.iter().map(|c| c.object()).collect();
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &caps[0], 0, ObjKind::Memory, ids[0], Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &caps[0], 1, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &caps[0], 2, ObjKind::Memory, ids[1], Rights::ALL, 0).unwrap();
    k.set_task_cspace(&auth, t, &caps[0]).unwrap();
    W2 { k, t, caps, ids, srv }
}

type Seen = (ObjKind, Rights, u64, Option<At>, Vec<At>);

fn observe2(w: &W2, a: At) -> Option<Seen> {
    let idx = |(cn, i): (u64, usize)| (w.ids.iter().position(|x| *x == cn).unwrap(), i);
    w.k.cnode_lookup(&w.caps[a.0], a.1).unwrap().map(|v| (v.kind, v.rights, v.badge, v.parent.map(idx), v.children.iter().copied().map(idx).collect()))
}

fn same2(w: &W2, m: &Model2, ctx: &str) {
    for cn in 0..CNODES {
        for i in 0..SLOTS {
            if cn == 0 && (i == 0 || i == 2) {
                continue; // the two CNode capabilities (immutable)
            }
            let want: Option<Seen> = m.g((cn, i)).map(|x| (x.kind, x.rights, x.badge, x.parent, x.children.clone()));
            assert_eq!(observe2(w, (cn, i)), want, "{ctx}: slot ({cn},{i}) differs");
        }
    }
    w.k.cspace_invariants().unwrap_or_else(|e| panic!("{ctx}: the kernel's audit: {e}"));
}

/// The objects of the retyped capabilities are the kernel's to choose: they must be distinct.
fn distinct_objects(w: &W2, at: &[At], ctx: &str) {
    let mut seen = Vec::new();
    for a in at {
        let v = w.k.cnode_lookup(&w.caps[a.0], a.1).ok().flatten().unwrap_or_else(|| panic!("{ctx}: the retyped slot {a:?} is empty"));
        assert!(!seen.contains(&v.object), "{ctx}: two retyped capabilities name one object");
        seen.push(v.object);
    }
}

fn run_part2(class_b: bool, sequences: u64, steps: usize, seed0: u64) -> ([u64; 10], [u64; 10]) {
    let mut seed = seed0;
    let mut rnd = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut ops, mut eff) = ([0u64; 10], [0u64; 10]);
    for sq in 0..sequences {
        let frames = if class_b { 4 } else { 200 };
        let mut w = world2(frames);
        let mut m = Model2::new(frames);
        let auth = w.k.sealed_schedule_cap(Rights::WRITE);
        let generic: Vec<At> = (0..CNODES).flat_map(|c| (0..SLOTS).map(move |i| (c, i))).filter(|a| !(a.0 == 0 && a.1 <= 2)).collect();
        for step in 0..steps {
            let empties: Vec<At> = generic.iter().copied().filter(|x| m.g(*x).is_none()).collect();
            let fulls: Vec<At> = generic.iter().copied().filter(|x| m.g(*x).is_some()).collect();
            let (ra, rb) = (rnd(), rnd());
            let a = if !empties.is_empty() && ra % 4 != 0 { empties[(ra >> 8) as usize % empties.len()] } else { generic[(ra >> 8) as usize % generic.len()] };
            let b = if !fulls.is_empty() && rb % 4 != 0 { fulls[(rb >> 8) as usize % fulls.len()] } else { generic[(rb >> 8) as usize % generic.len()] };
            let mask = Rights::from_bits_truncate(((rnd() >> 3) & 0x7) as u32);
            let badge = rnd() % 4;
            // class A: the generic operations and retype; class B: only retype and the untyped's revoke (the region is 4 frames)
            let kind: usize = if class_b { [7, 7, 7, 8][(rnd() % 4) as usize] } else { [0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 9][(rnd() % 20) as usize] };
            let ctx = format!("class {} sequence {sq} step {step} op {kind} dest {a:?} src {b:?} mask {mask:?} badge {badge}", if class_b { "B" } else { "A" });
            ops[kind] += 1;
            let ok = match kind {
                0 => {
                    let rights = Rights::from_bits_truncate(1 + (rnd() % 7) as u32);
                    let g = w.k.cnode_install_initial(&auth, &w.caps[a.0], a.1, ObjKind::Endpoint, w.srv, rights, 0);
                    let e = m.install(a, rights);
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                1 => {
                    let (g, e) = (w.k.cs_copy(w.t, ptr(a), ptr(b), mask), m.derive(a, b, mask, None));
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                2 => {
                    let (g, e) = (w.k.cs_mint(w.t, ptr(a), ptr(b), mask, badge), m.derive(a, b, mask, Some(badge)));
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                3 => {
                    let (g, e) = (w.k.cs_move(w.t, ptr(a), ptr(b)), m.mutate(a, b, Rights::ALL, None));
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                4 => {
                    let bd = if badge == 0 { None } else { Some(badge) };
                    let (g, e) = (w.k.cs_mutate(w.t, ptr(a), ptr(b), mask, bd), m.mutate(a, b, mask, bd));
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                5 => {
                    let (g, e) = (w.k.cs_delete(w.t, ptr(b)), m.delete(b));
                    assert_eq!(g, e, "{ctx}: the result");
                    g.is_ok()
                }
                6 => {
                    // by pointer, to completion (a revoke step also pays queued object destruction out of its budget, which the slot-level model does not count)
                    let e = m.revoke_all(b);
                    let mut g = w.k.cs_revoke_step(w.t, ptr(b), 3);
                    let mut guard = 0;
                    while let Ok(RevokeStep::More { .. }) = g {
                        guard += 1;
                        assert!(guard < 500, "{ctx}: the revoke does not finish");
                        g = w.k.cs_revoke_step(w.t, ptr(b), 3);
                    }
                    assert_eq!(g.map(|_| ()), e, "{ctx}: the result");
                    e.is_ok()
                }
                7 => {
                    let count = 1 + (rnd() % 3) as usize;
                    let dcn = a.0;
                    let di = if rnd() % 5 == 0 { (rnd() % SLOTS as u64) as usize } else { a.1 };
                    let g = w.k.cs_retype(w.t, (1, 3), RetypeKind::Frame, count, dest_ptr(dcn), di);
                    let e = m.retype(dcn, di, count);
                    assert_eq!(g, e, "{ctx}: the retype result (a difference here is a FINDING)");
                    if g.is_ok() {
                        same2(&w, &m, &ctx); // the slot-by-slot state comparison FIRST, so a misplaced child is named by it
                        let at: Vec<At> = (di..di + count).map(|i| (dcn, i)).collect();
                        distinct_objects(&w, &at, &ctx);
                    }
                    g.is_ok()
                }
                8 => {
                    // the UNTYPED's revoke, to completion: every capability derived from it goes
                    let e = m.revoke_all((0, 1));
                    let mut g = w.k.cs_revoke_step(w.t, (1, 3), 4);
                    let mut guard = 0;
                    while let Ok(RevokeStep::More { .. }) = g {
                        guard += 1;
                        assert!(guard < 500, "{ctx}: the untyped's revoke does not finish");
                        g = w.k.cs_revoke_step(w.t, (1, 3), 4);
                    }
                    assert_eq!(g.map(|_| ()), e, "{ctx}: the result");
                    if class_b {
                        m.frames_left = frames; // the region is whole again once everything made from it is gone
                    }
                    e.is_ok()
                }
                _ => {
                    // a refused-by-construction retype: two slots from the last one (a range past the CNode, or an occupied slot first)
                    let (dcn, di, count) = (a.0, SLOTS - 1, 2usize);
                    let g = w.k.cs_retype(w.t, (1, 3), RetypeKind::Frame, count, dest_ptr(dcn), di);
                    let e = m.retype(dcn, di, count);
                    assert_eq!(g, e, "{ctx}: the refusal");
                    g.is_ok()
                }
            };
            if ok {
                eff[kind] += 1;
            }
            same2(&w, &m, &ctx);
        }
    }
    (ops, eff)
}

/// **Retype, the untyped's revoke and the by-pointer forms equal the heap reference after every operation.** Class A: 1,500 sequences x 14 steps of the by-pointer operations, retype
/// (and two-level pointers into S) and revokes of capabilities and of the untyped; class B: 1,000 sequences x 10 steps of retype and untyped-revoke against a 4-frame region (so
/// `Exhausted`, an occupied destination and a range past the CNode all happen). Planted fault `plant_cap_retype_wrong_slot` -> RED.
#[test]
fn retype_the_untyped_revoke_and_the_by_pointer_forms_equal_the_heap_reference_after_every_operation() {
    let (oa, ea) = run_part2(false, 1_500, 14, 0x1F2E_3D4C_5B6A_7988);
    let (ob, eb) = run_part2(true, 1_000, 10, 0x0123_4567_89AB_CDEF);
    let names = ["install_initial", "cs_copy", "cs_mint", "cs_move", "cs_mutate", "cs_delete", "cs_revoke_step", "cs_retype", "untyped revoke", "retype (range/occupied)"];
    for i in 0..10 {
        println!("DIFFERENTIAL part 2 {:<24} class A: {:>5} operations, {:>5} took effect | class B: {:>5} operations, {:>5} took effect", names[i], oa[i], ea[i], ob[i], eb[i]);
    }
    for i in [1usize, 2, 3, 4, 5, 6, 7, 8] {
        assert!(ea[i] >= 150, "{} took effect too rarely in class A ({})", names[i], ea[i]);
    }
    assert!(eb[7] >= 400 && eb[8] >= 150, "class B: retype took effect {} times, the untyped's revoke {}", eb[7], eb[8]);
    println!("DIFFERENTIAL part 2: {} operations in all, every result and the full state compared after each", oa.iter().sum::<u64>() + ob.iter().sum::<u64>());
}
