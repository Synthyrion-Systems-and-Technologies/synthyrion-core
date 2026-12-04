// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CAPABILITY STORE, DIFFERENTIAL AGAINST A HEAP REFERENCE** (HEAP-1 arena 2b+2d, ARENA-2B2D-MERGE-1). The kernel keeps the capability records in the CNode's frames with intrusive
//! derivation links (`cspace/framenodes.rs`, `cspace/linktree.rs`); this test keeps the SPECIFICATION of the same operations as a plain heap model (slots, a `Vec` of children per node, no
//! frames, no links) and drives both with the same random sequences of `cnode_install_initial`, copy, mint, move, mutate, delete and budgeted revoke over TWO 8-slot CNodes. After EVERY
//! operation the result (`Ok` or the refusal) and the FULL observable state of every slot (kind, object, rights, badge, parent slot, children slots oldest first) must be equal, and the
//! kernel's own structural audit (`cspace_invariants`) must hold. The counts of operations and of the ones that took effect are printed.
//!
//! Planted fault (cargo feature `plant_cap_delete_drops_children`): a delete does not re-parent the deleted capability's children -> the differential goes RED.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CsError, Kernel, RetypeKind, RevokeStep, SlotView};

const SLOTS: usize = 8;
const CNODES: usize = 2;

#[derive(Clone)]
struct M {
    rights: Rights,
    badge: u64,
    object: u64,
    parent: Option<(usize, usize)>,
    children: Vec<(usize, usize)>,
}

/// The heap reference: the slot tables and the tree as the documentation of `cspace.rs` states them, written with the simplest data structures.
#[derive(Default, Clone)]
struct Model {
    slot: [[Option<M>; SLOTS]; CNODES],
}

type At = (usize, usize);

impl Model {
    fn get(&self, a: At) -> Option<&M> {
        self.slot[a.0][a.1].as_ref()
    }
    fn get_mut(&mut self, a: At) -> Option<&mut M> {
        self.slot[a.0][a.1].as_mut()
    }

    fn install(&mut self, at: At, rights: Rights, object: u64) -> Result<(), CsError> {
        if self.get(at).is_some() {
            return Err(CsError::Occupied);
        }
        self.slot[at.0][at.1] = Some(M { rights, badge: 0, object, parent: None, children: vec![] });
        Ok(())
    }

    fn derive(&mut self, dest: At, src: At, mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let s = self.get(src).cloned().ok_or(CsError::Empty)?;
        if self.get(dest).is_some() {
            return Err(CsError::Occupied);
        }
        let new_badge = match badge {
            None => s.badge,
            Some(b) => {
                if b == 0 || s.badge != 0 {
                    return Err(CsError::Invalid); // every capability here is an endpoint
                }
                b
            }
        };
        self.slot[dest.0][dest.1] = Some(M { rights: s.rights.intersection(mask), badge: new_badge, object: s.object, parent: Some(src), children: vec![] });
        self.get_mut(src).unwrap().children.push(dest);
        Ok(())
    }

    fn mutate(&mut self, dest: At, src: At, mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let s = self.get(src).cloned().ok_or(CsError::Empty)?;
        if self.get(dest).is_some() {
            return Err(CsError::Occupied);
        }
        let narrows = s.rights.intersection(mask) != s.rights;
        if (narrows || badge.is_some()) && !s.children.is_empty() {
            return Err(CsError::Invalid);
        }
        if let Some(b) = badge {
            if b == 0 || s.badge != 0 {
                return Err(CsError::Invalid);
            }
        }
        let mut moved = s.clone();
        moved.rights = s.rights.intersection(mask);
        if let Some(b) = badge {
            moved.badge = b;
        }
        self.slot[src.0][src.1] = None;
        self.slot[dest.0][dest.1] = Some(moved);
        // every reference to the old place follows the capability
        if let Some(p) = s.parent {
            for c in self.get_mut(p).unwrap().children.iter_mut() {
                if *c == src {
                    *c = dest;
                }
            }
        }
        for c in s.children.iter() {
            self.get_mut(*c).unwrap().parent = Some(dest);
        }
        Ok(())
    }

    fn delete_node(&mut self, at: At) {
        let node = self.slot[at.0][at.1].take().unwrap();
        for c in &node.children {
            self.get_mut(*c).unwrap().parent = node.parent;
        }
        if let Some(p) = node.parent {
            let pc = &mut self.get_mut(p).unwrap().children;
            let pos = pc.iter().position(|x| *x == at).unwrap();
            pc.remove(pos);
            for (k, c) in node.children.iter().enumerate() {
                pc.insert(pos + k, *c);
            }
        }
    }

    fn delete(&mut self, at: At) -> Result<(), CsError> {
        self.get(at).ok_or(CsError::Empty)?;
        self.delete_node(at);
        Ok(())
    }

    fn revoke(&mut self, root: At, budget: usize) -> Result<RevokeStep, CsError> {
        self.get(root).ok_or(CsError::Empty)?;
        if budget == 0 {
            return Err(CsError::Invalid);
        }
        let mut deleted = 0usize;
        while deleted < budget {
            let mut cur = root;
            while let Some(c) = self.get(cur).unwrap().children.last().copied() {
                cur = c;
            }
            if cur == root {
                break;
            }
            self.delete_node(cur);
            deleted += 1;
        }
        let mut left = 0usize;
        let mut stack = self.get(root).unwrap().children.clone();
        while let Some(x) = stack.pop() {
            left += 1;
            stack.extend(self.get(x).unwrap().children.iter().copied());
        }
        Ok(if left == 0 { RevokeStep::Done { deleted, work: deleted } } else { RevokeStep::More { deleted, work: deleted, remaining: left } })
    }
}

struct World {
    k: Kernel,
    caps: Vec<SealedCap>,
    ids: Vec<u64>,
    srv: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.capstore.diff01synt.microkernel.capstore.diff01");
    let srv = k.spawn();
    let ut = k.create_root_untyped(16).unwrap();
    let mut caps = Vec::new();
    for _ in 0..CNODES {
        caps.push(k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0));
    }
    let ids = caps.iter().map(|c| c.object()).collect();
    World { k, caps, ids, srv }
}

fn view_at(w: &World, a: At) -> Option<SlotView> {
    w.k.cnode_lookup(&w.caps[a.0], a.1).unwrap()
}

/// The kernel's slot `a` as the model's `M` (parent and children as indexes into the two CNodes).
fn observe(w: &World, a: At) -> Option<(Rights, u64, u64, Option<At>, Vec<At>)> {
    let idx = |(cn, i): (u64, usize)| (w.ids.iter().position(|x| *x == cn).unwrap(), i);
    view_at(w, a).map(|v| {
        assert_eq!(v.kind, ObjKind::Endpoint);
        (v.rights, v.badge, v.object, v.parent.map(idx), v.children.iter().copied().map(idx).collect())
    })
}

fn same_state(w: &World, m: &Model, ctx: &str) {
    for cn in 0..CNODES {
        for i in 0..SLOTS {
            let want = m.get((cn, i)).map(|x| (x.rights, x.badge, x.object, x.parent, x.children.clone()));
            assert_eq!(observe(w, (cn, i)), want, "{ctx}: slot ({cn},{i}) differs");
        }
    }
    w.k.cspace_invariants().unwrap_or_else(|e| panic!("{ctx}: the kernel's audit: {e}"));
}

/// **The kernel's capability store equals the heap reference after every operation**: 3,000 random sequences of 14 operations over two 8-slot CNodes.
#[test]
fn the_frame_store_equals_the_heap_reference_after_every_operation() {
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let mut rnd = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut ops, mut took_effect) = ([0u64; 7], [0u64; 7]);
    let mut sequences = 0u64;
    for _ in 0..3_000 {
        let mut w = world();
        let mut m = Model::default();
        let auth = w.k.sealed_schedule_cap(Rights::WRITE);
        sequences += 1;
        for step in 0..14 {
            let pick = |r: u64| ((r % CNODES as u64) as usize, ((r >> 8) % SLOTS as u64) as usize);
            // the sequences must DO things: three times in four a destination is an empty slot and a source an occupied one (when there is one), else any slot (refusals are compared too)
            let all: Vec<At> = (0..CNODES).flat_map(|c| (0..SLOTS).map(move |i| (c, i))).collect();
            let empties: Vec<At> = all.iter().copied().filter(|x| m.get(*x).is_none()).collect();
            let fulls: Vec<At> = all.iter().copied().filter(|x| m.get(*x).is_some()).collect();
            let (ra, rb) = (rnd(), rnd());
            let a = if !empties.is_empty() && ra % 4 != 0 { empties[(ra >> 8) as usize % empties.len()] } else { pick(ra) };
            let b = if !fulls.is_empty() && rb % 4 != 0 { fulls[(rb >> 8) as usize % fulls.len()] } else { pick(rb) };
            let mask = Rights::from_bits_truncate(((rnd() >> 3) & 0x7) as u32);
            let badge = rnd() % 4;
            let kind = [0u64, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6][(rnd() % 20) as usize];
            let ctx = format!("sequence {sequences} step {step} op {kind} dest {a:?} src {b:?} mask {mask:?} badge {badge}");
            ops[kind as usize] += 1;
            let (got, want): (Result<(), CsError>, Result<(), CsError>) = match kind {
                0 => {
                    let rights = Rights::from_bits_truncate(1 + (rnd() % 7) as u32);
                    (w.k.cnode_install_initial(&auth, &w.caps[a.0], a.1, ObjKind::Endpoint, w.srv, rights, 0), m.install(a, rights, w.srv))
                }
                1 => (w.k.cnode_copy((&w.caps[a.0], a.1), (&w.caps[b.0], b.1), mask), m.derive(a, b, mask, None)),
                2 => (w.k.cnode_mint((&w.caps[a.0], a.1), (&w.caps[b.0], b.1), mask, badge), m.derive(a, b, mask, Some(badge))),
                3 => (w.k.cnode_move((&w.caps[a.0], a.1), (&w.caps[b.0], b.1)), m.mutate(a, b, Rights::ALL, None)),
                4 => {
                    let bd = if badge == 0 { None } else { Some(badge) };
                    (w.k.cnode_mutate((&w.caps[a.0], a.1), (&w.caps[b.0], b.1), mask, bd), m.mutate(a, b, mask, bd))
                }
                5 => (w.k.cnode_delete(&w.caps[b.0], b.1), m.delete(b)),
                _ => {
                    let budget = 1 + (rnd() % 3) as usize;
                    let g = w.k.cnode_revoke_step(&w.caps[b.0], b.1, budget);
                    let e = m.revoke(b, budget);
                    assert_eq!(g, e, "{ctx}: the revoke step's answer");
                    (g.map(|_| ()), e.map(|_| ()))
                }
            };
            assert_eq!(got, want, "{ctx}: the result");
            if got.is_ok() {
                took_effect[kind as usize] += 1;
            }
            same_state(&w, &m, &ctx);
        }
    }
    let names = ["install_initial", "copy", "mint", "move", "mutate", "delete", "revoke_step"];
    for (i, n) in names.iter().enumerate() {
        println!("DIFFERENTIAL {n}: {} operations, {} took effect", ops[i], took_effect[i]);
        assert!(took_effect[i] >= 300, "{n} took effect too rarely ({}) for the sequence to mean anything", took_effect[i]);
    }
    println!("DIFFERENTIAL: {sequences} sequences, {} operations, every result and the full state of {} slots compared after each", ops.iter().sum::<u64>(), CNODES * SLOTS);
}
