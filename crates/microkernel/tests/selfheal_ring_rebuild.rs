// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! The sibling-ring rebuild of a capability's children, two ways, on the SAME damaged tree. The OLD in-call algorithm (`ring_rebuild_free`: a scan to count, then a scan per segment head: up to
//! children x MAX_CAP_NODES reads in one call; kept as `selfheal_ring_rebuild_oracle`, `fault_injection` only) and the NEW resumable machine of the containment job (`selfheal_ring_rebuild_resumable`:
//! one record or one placement per step, its cursor and a few words in the job). For every tree shape below, and for hundreds of random corruptions of the parent's `first` word and its children's
//! `next` and `prev` words (segments out of order, a ring that is a pure cycle, links to nothing, links to records that are gone), the ring order and EVERY link word must be identical.
//! Planted: `plant_ring_chain_prev` (the machine follows `prev` instead of `next`) must turn this RED.
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind};

fn rwg() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

/// A 64-slot CNode with a root capability in slot 0 and the tree below it, each line `(slot, parent slot)`.
fn world(tree: &[(usize, usize)]) -> (Kernel, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ring.rebuild.01synt.microkernel.ring.rebuild.01");
    let srv = k.spawn();
    let ut = k.create_root_untyped(16).unwrap();
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 6 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rwg(), 0).unwrap();
    for &(slot, parent) in tree {
        k.cnode_copy((&cn, slot), (&cn, parent), Rights::ALL).unwrap();
    }
    (k, cn)
}

fn wide() -> Vec<(usize, usize)> {
    (1..=14).map(|s| (s, 0)).collect()
}
fn deep() -> Vec<(usize, usize)> {
    (1..=10).map(|s| (s, s - 1)).collect()
}
fn single() -> Vec<(usize, usize)> {
    vec![(1, 0)]
}
fn mixed() -> Vec<(usize, usize)> {
    vec![(1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 1), (7, 4), (8, 4), (9, 2)]
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// The children of `p`, from the parent words of every record.
fn children_of(k: &Kernel, p: u64) -> Vec<u64> {
    k.selfheal_node_ids().into_iter().filter(|id| k.selfheal_node_links(*id).is_some_and(|l| l.0 == p)).collect()
}

/// Damage the rings the same way on both kernels: the parent's `first` and each child's `next`/`prev` become arbitrary (a child, nothing, or a record that is gone).
fn corrupt(k: &mut Kernel, p: u64, kids: &[u64], rng: &mut Rng, gone: u64) {
    let pick = |rng: &mut Rng| -> u64 {
        match rng.below(kids.len() + 3) {
            n if n < kids.len() => kids[n],
            n if n == kids.len() => 0,
            _ => gone,
        }
    };
    let first = pick(rng);
    let l = k.selfheal_node_links(p).unwrap();
    assert!(k.selfheal_set_links(p, first, l.2, l.3));
    for &c in kids {
        let (nx, pv) = (pick(rng), pick(rng));
        let l = k.selfheal_node_links(c).unwrap();
        assert!(k.selfheal_set_links(c, l.1, nx, pv));
    }
}

fn all_links(k: &Kernel) -> Vec<(u64, Option<(u64, u64, u64, u64)>)> {
    k.selfheal_node_ids().into_iter().map(|id| (id, k.selfheal_node_links(id))).collect()
}

/// How many (tree, parent, corruption) cases ran is printed and asserted: the test must not pass by running nothing.
#[test]
fn the_resumable_ring_rebuild_equals_the_old_in_call_one_on_every_tree() {
    let shapes: [(&str, Vec<(usize, usize)>); 4] = [("wide parent", wide()), ("deep chain", deep()), ("single child", single()), ("mixed", mixed())];
    let mut cases = 0usize;
    let mut max_steps = 0usize;
    for (name, tree) in &shapes {
        let (probe, _cn) = world(tree);
        let ids = probe.selfheal_node_ids();
        let parents: Vec<u64> = ids.iter().copied().filter(|p| !children_of(&probe, *p).is_empty()).collect();
        assert!(!parents.is_empty(), "{name}: the shape has a parent with children");
        for &p in &parents {
            for seed in 0..60u64 {
                let mut rng_a = Rng(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(seed + 1) | 1);
                let mut rng_b = Rng(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(seed + 1) | 1);
                let (mut a, _ca) = world(tree);
                let (mut b, _cb) = world(tree);
                let kids = children_of(&a, p);
                let gone = 0xDEAD_0000_0000_0001u64;
                corrupt(&mut a, p, &kids, &mut rng_a, gone);
                corrupt(&mut b, p, &kids, &mut rng_b, gone);
                assert_eq!(all_links(&a), all_links(&b), "{name}: both kernels start from the same damage");
                a.selfheal_ring_rebuild_oracle(p);
                let steps = b.selfheal_ring_rebuild_resumable(p);
                max_steps = max_steps.max(steps);
                assert_eq!(all_links(&a), all_links(&b), "{name}: parent {p:#x}, corruption seed {seed}: the resumable rebuild left a different ring order or link words than the old in-call one");
                a.cspace_invariants().unwrap_or_else(|e| panic!("{name}: the old rebuild left an inconsistent tree: {e}"));
                b.cspace_invariants().unwrap_or_else(|e| panic!("{name}: the resumable rebuild left an inconsistent tree: {e}"));
                cases += 1;
            }
        }
    }
    println!("RING REBUILD DIFFERENTIAL: {cases} (tree, parent, corruption) cases over 4 shapes; identical ring order and link words in all; the longest resumable run took {max_steps} steps");
    assert!(cases >= 400, "too few cases ran: {cases}");
}
