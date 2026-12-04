// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The seL4-style capability model, PROVEN FOR ALL SIZES (PROOF-VERUS lane, PROOF-PATH-1; owner ruling CAPS-SEL4-MODEL-1).
//!
//! This file is the ABSTRACT MODEL of `crates/microkernel/src/cspace.rs` (CNodes, capability slots, the derivation tree and
//! install / copy / mint / move / mutate / delete / revoke): the same facts the kernel keeps in flat tables, stated as a
//! mathematical state machine and proven to preserve its structural invariant under EVERY operation, by induction over
//! unbounded states. It complements `synthyrion_kmath::cspace`, which refines the real kernel against an independent model, but
//! only for one CNode of 4 slots to depth 5.
//!
//! WHAT THIS IS NOT (stated at the granularity of the mechanism): it is a model, not the Rust. The refinement link from the
//! kernel code to this model is the bounded one in `synthyrion_kmath::cspace` today; an unbounded refinement needs `cspace.rs` to
//! stand alone as a crate (it is welded into `Kernel`), recorded in docs/proofs/VERUS_PROGRESS.md.
use vstd::prelude::*;

verus! {

/// `ObjKind::Endpoint` in the kernel's kind encoding (the model only needs to tell endpoints apart).
pub open spec fn endpoint() -> int { 1 }

/// One capability record. `rights` are the rights bits; `parent` is the capability this one was derived from.
pub struct Nd {
    pub kind: int,
    pub object: int,
    pub rights: u32,
    pub badge: int,
    pub parent: Option<int>,
    pub cn: int,
    pub ix: int,
}

/// The kernel-wide capability state: every capability by id, the slot table, and the next fresh id.
pub struct CS {
    pub nodes: Map<int, Nd>,
    pub slots: Map<(int, int), int>,
    pub next: int,
}

pub open spec fn subset(a: u32, b: u32) -> bool {
    a & b == a
}

pub open spec fn has(cs: CS, n: int) -> bool {
    cs.nodes.contains_key(n)
}

/// The `k`-th ancestor of `m` (0 = `m` itself): follow the parent link `k` times.
pub open spec fn anc(cs: CS, m: int, k: nat) -> Option<int>
    decreases k,
{
    if k == 0 {
        Some(m)
    } else if cs.nodes.contains_key(m) && cs.nodes[m].parent is Some {
        anc(cs, cs.nodes[m].parent->Some_0, (k - 1) as nat)
    } else {
        None
    }
}

/// `m` is a STRICT descendant of `a`.
pub open spec fn is_desc(cs: CS, a: int, m: int) -> bool {
    exists|k: nat| k >= 1 && #[trigger] anc(cs, m, k) == Some(a)
}

/// The structural invariant (the model's `cspace_invariants`).
pub open spec fn wf(cs: CS) -> bool {
    // 1. every slot names a live capability, which names that slot back
    &&& forall|s: (int, int)| #[trigger] cs.slots.contains_key(s) ==> (
        cs.nodes.contains_key(cs.slots[s]) && (cs.nodes[cs.slots[s]].cn, cs.nodes[cs.slots[s]].ix) == s)
    // 2. every capability sits in the slot it names
    &&& forall|n: int| #[trigger] cs.nodes.contains_key(n) ==> (
        cs.slots.contains_key((cs.nodes[n].cn, cs.nodes[n].ix)) && cs.slots[(cs.nodes[n].cn, cs.nodes[n].ix)] == n)
    // 3. a child: its parent exists, same object and kind, no more rights, the parent's badge if badged
    &&& forall|n: int| #[trigger] cs.nodes.contains_key(n) && cs.nodes[n].parent is Some ==> {
        let p = cs.nodes[n].parent->Some_0;
        cs.nodes.contains_key(p) && cs.nodes[p].kind == cs.nodes[n].kind && cs.nodes[p].object == cs.nodes[n].object
            && subset(cs.nodes[n].rights, cs.nodes[p].rights)
            && (cs.nodes[p].badge != 0 ==> cs.nodes[n].badge == cs.nodes[p].badge)
    }
    // 4. ids are below `next` (a fresh id is really fresh)
    &&& forall|n: int| #[trigger] cs.nodes.contains_key(n) ==> n < cs.next
    // 5. the tree has no cycle: some rank strictly decreases up the parent link
    &&& exists|rank: spec_fn(int) -> int| #[trigger] ranks_ok(cs, rank)
}

/// `rank` strictly decreases along every parent link (so no capability is its own ancestor).
pub open spec fn ranks_ok(cs: CS, rank: spec_fn(int) -> int) -> bool {
    forall|n: int| #[trigger] cs.nodes.contains_key(n) && cs.nodes[n].parent is Some
        ==> rank(cs.nodes[n].parent->Some_0) < rank(n)
}

pub open spec fn empty_cs() -> CS {
    CS { nodes: Map::empty(), slots: Map::empty(), next: 0 }
}

/// The empty state satisfies the invariant.
pub proof fn lemma_empty_wf()
    ensures wf(empty_cs()),
{
    let f = |n: int| 0int;
    assert(ranks_ok(empty_cs(), f));
}

/// `a & m` is a subset of `a`, and subset is transitive: the algebra behind "rights never amplify".
pub proof fn lemma_and_subset(a: u32, m: u32)
    ensures subset(a & m, a),
{
    assert(((a & m) & a) == (a & m)) by (bit_vector);
}

pub proof fn lemma_subset_trans(a: u32, b: u32, c: u32)
    requires subset(a, b), subset(b, c),
    ensures subset(a, c),
{
    assert(a & b == a && b & c == b ==> a & c == a) by (bit_vector);
}

// ------------------------------------------------------------------------------------------------ install

/// The boot-time act: a root capability with no parent into an EMPTY slot.
pub open spec fn install(cs: CS, cn: int, ix: int, kind: int, object: int, rights: u32, badge: int) -> Option<CS> {
    if cs.slots.contains_key((cn, ix)) {
        None
    } else {
        let nn = Nd { kind, object, rights, badge, parent: None, cn, ix };
        Some(CS { nodes: cs.nodes.insert(cs.next, nn), slots: cs.slots.insert((cn, ix), cs.next), next: cs.next + 1 })
    }
}

pub proof fn lemma_install_wf(cs: CS, cn: int, ix: int, kind: int, object: int, rights: u32, badge: int)
    requires wf(cs), install(cs, cn, ix, kind, object, rights, badge) is Some,
    ensures wf(install(cs, cn, ix, kind, object, rights, badge)->Some_0),
{
    let c2 = install(cs, cn, ix, kind, object, rights, badge)->Some_0;
    let id = cs.next;
    assert(c2.nodes.contains_key(id));
    assert(c2.nodes[id].parent is None);
    assert forall|s: (int, int)| #[trigger] c2.slots.contains_key(s) implies (
        c2.nodes.contains_key(c2.slots[s]) && (c2.nodes[c2.slots[s]].cn, c2.nodes[c2.slots[s]].ix) == s) by {
        if s != (cn, ix) {
            assert(cs.slots.contains_key(s));
            assert(cs.nodes.contains_key(cs.slots[s]));
            assert(cs.slots[s] < cs.next);
        }
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) implies (
        c2.slots.contains_key((c2.nodes[n].cn, c2.nodes[n].ix)) && c2.slots[(c2.nodes[n].cn, c2.nodes[n].ix)] == n) by {
        if n != id {
            assert(cs.nodes.contains_key(n));
            assert(n < cs.next);
            // an old capability's slot is occupied in the old state, so it is not the (empty) slot we filled
            assert((cs.nodes[n].cn, cs.nodes[n].ix) != (cn, ix));
        }
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) && c2.nodes[n].parent is Some implies {
        let p = c2.nodes[n].parent->Some_0;
        c2.nodes.contains_key(p) && c2.nodes[p].kind == c2.nodes[n].kind && c2.nodes[p].object == c2.nodes[n].object
            && subset(c2.nodes[n].rights, c2.nodes[p].rights)
            && (c2.nodes[p].badge != 0 ==> c2.nodes[n].badge == c2.nodes[p].badge)
    } by {
        assert(n != id);
        assert(cs.nodes.contains_key(n));
        let p = cs.nodes[n].parent->Some_0;
        assert(cs.nodes.contains_key(p));
        assert(p != id);
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) implies n < c2.next by {
        if n != id { assert(n < cs.next); }
    }
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    assert(ranks_ok(c2, rank)) by {
        assert forall|n: int| #[trigger] c2.nodes.contains_key(n) && c2.nodes[n].parent is Some
            implies rank(c2.nodes[n].parent->Some_0) < rank(n) by {
            assert(n != id);
        }
    }
    assert(wf(c2));
}

// ------------------------------------------------------------------------------------------------ copy / mint

/// Copy (`badge = None`) and mint (`badge = Some(b)`): a new capability, a CHILD of the one in the source slot, in an empty slot,
/// with the source's rights masked and the source's badge (or, for mint from an unbadged endpoint, the new non-zero badge).
pub open spec fn derive(cs: CS, dcn: int, dix: int, scn: int, six: int, mask: u32, badge: Option<int>) -> Option<CS> {
    if !cs.slots.contains_key((scn, six)) {
        None
    } else if cs.slots.contains_key((dcn, dix)) {
        None
    } else {
        let sid = cs.slots[(scn, six)];
        let s = cs.nodes[sid];
        let ok = match badge {
            None => true,
            Some(b) => b != 0 && s.badge == 0 && s.kind == endpoint(),
        };
        if !ok {
            None
        } else {
            let nb = match badge { None => s.badge, Some(b) => b };
            let nn = Nd { kind: s.kind, object: s.object, rights: s.rights & mask, badge: nb, parent: Some(sid), cn: dcn, ix: dix };
            Some(CS { nodes: cs.nodes.insert(cs.next, nn), slots: cs.slots.insert((dcn, dix), cs.next), next: cs.next + 1 })
        }
    }
}

pub proof fn lemma_derive_wf(cs: CS, dcn: int, dix: int, scn: int, six: int, mask: u32, badge: Option<int>)
    requires wf(cs), derive(cs, dcn, dix, scn, six, mask, badge) is Some,
    ensures
        wf(derive(cs, dcn, dix, scn, six, mask, badge)->Some_0),
{
    let c2 = derive(cs, dcn, dix, scn, six, mask, badge)->Some_0;
    let id = cs.next;
    let sid = cs.slots[(scn, six)];
    let s = cs.nodes[sid];
    assert(cs.nodes.contains_key(sid));
    lemma_and_subset(s.rights, mask);
    assert(c2.nodes[id].parent == Some(sid));
    assert forall|sl: (int, int)| #[trigger] c2.slots.contains_key(sl) implies (
        c2.nodes.contains_key(c2.slots[sl]) && (c2.nodes[c2.slots[sl]].cn, c2.nodes[c2.slots[sl]].ix) == sl) by {
        if sl != (dcn, dix) {
            assert(cs.slots.contains_key(sl));
            assert(cs.slots[sl] < cs.next);
        }
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) implies (
        c2.slots.contains_key((c2.nodes[n].cn, c2.nodes[n].ix)) && c2.slots[(c2.nodes[n].cn, c2.nodes[n].ix)] == n) by {
        if n != id {
            assert(cs.nodes.contains_key(n));
            assert(n < cs.next);
            assert((cs.nodes[n].cn, cs.nodes[n].ix) != (dcn, dix));
        }
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) && c2.nodes[n].parent is Some implies {
        let p = c2.nodes[n].parent->Some_0;
        c2.nodes.contains_key(p) && c2.nodes[p].kind == c2.nodes[n].kind && c2.nodes[p].object == c2.nodes[n].object
            && subset(c2.nodes[n].rights, c2.nodes[p].rights)
            && (c2.nodes[p].badge != 0 ==> c2.nodes[n].badge == c2.nodes[p].badge)
    } by {
        if n == id {
            assert(c2.nodes[sid] == s);
        } else {
            assert(cs.nodes.contains_key(n));
            let p = cs.nodes[n].parent->Some_0;
            assert(cs.nodes.contains_key(p));
            assert(p != id);
        }
    }
    assert forall|n: int| #[trigger] c2.nodes.contains_key(n) implies n < c2.next by {
        if n != id { assert(n < cs.next); }
    }
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    let rank2 = |n: int| if n == id { rank(sid) + 1 } else { rank(n) };
    assert(ranks_ok(c2, rank2)) by {
        assert forall|n: int| #[trigger] c2.nodes.contains_key(n) && c2.nodes[n].parent is Some
            implies rank2(c2.nodes[n].parent->Some_0) < rank2(n) by {
            if n == id {
                assert(c2.nodes[n].parent->Some_0 == sid);
                assert(sid != id);
            } else {
                assert(cs.nodes.contains_key(n));
                assert(c2.nodes[n].parent->Some_0 != id);
            }
        }
    }
    assert(wf(c2));
}

// ------------------------------------------------------------------------------------------------ delete

/// Delete (seL4 `CNode_Delete`): remove the capability from its slot and from the tree; its children are RE-PARENTED to its parent.
pub open spec fn delete(cs: CS, cn: int, ix: int) -> Option<CS> {
    if !cs.slots.contains_key((cn, ix)) {
        None
    } else {
        let n = cs.slots[(cn, ix)];
        Some(CS {
            nodes: Map::new(
                cs.nodes.dom().filter(|m: int| m != n),
                |m: int| {
                    let x = cs.nodes[m];
                    if x.parent == Some(n) { Nd { parent: cs.nodes[n].parent, ..x } } else { x }
                },
            ),
            slots: cs.slots.remove((cn, ix)),
            next: cs.next,
        })
    }
}

pub proof fn lemma_delete_wf(cs: CS, cn: int, ix: int)
    requires wf(cs), delete(cs, cn, ix) is Some,
    ensures wf(delete(cs, cn, ix)->Some_0),
{
    let c2 = delete(cs, cn, ix)->Some_0;
    let n = cs.slots[(cn, ix)];
    assert(cs.nodes.contains_key(n));
    assert((cs.nodes[n].cn, cs.nodes[n].ix) == (cn, ix));
    assert forall|s: (int, int)| #[trigger] c2.slots.contains_key(s) implies (
        c2.nodes.contains_key(c2.slots[s]) && (c2.nodes[c2.slots[s]].cn, c2.nodes[c2.slots[s]].ix) == s) by {
        assert(s != (cn, ix));
        assert(cs.slots.contains_key(s));
        let m = cs.slots[s];
        assert(cs.nodes.contains_key(m));
        assert((cs.nodes[m].cn, cs.nodes[m].ix) == s);
        assert(m != n);
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies (
        c2.slots.contains_key((c2.nodes[m].cn, c2.nodes[m].ix)) && c2.slots[(c2.nodes[m].cn, c2.nodes[m].ix)] == m) by {
        assert(cs.nodes.contains_key(m) && m != n);
        assert(cs.slots[(cs.nodes[m].cn, cs.nodes[m].ix)] == m);
        assert((cs.nodes[m].cn, cs.nodes[m].ix) != (cn, ix));
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some implies {
        let p = c2.nodes[m].parent->Some_0;
        c2.nodes.contains_key(p) && c2.nodes[p].kind == c2.nodes[m].kind && c2.nodes[p].object == c2.nodes[m].object
            && subset(c2.nodes[m].rights, c2.nodes[p].rights)
            && (c2.nodes[p].badge != 0 ==> c2.nodes[m].badge == c2.nodes[p].badge)
    } by {
        let x = cs.nodes[m];
        assert(cs.nodes.contains_key(m) && m != n);
        if x.parent == Some(n) {
            // the new parent is n's parent g: kind/object equal through n, rights through n (transitivity), badge through n
            let g = cs.nodes[n].parent->Some_0;
            assert(cs.nodes.contains_key(g));
            lemma_subset_trans(x.rights, cs.nodes[n].rights, cs.nodes[g].rights);
            let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
            assert(rank(g) < rank(n));
            assert(rank(n) < rank(m));
            assert(g != n);
            assert(c2.nodes.contains_key(g));
        } else {
            let p = x.parent->Some_0;
            assert(cs.nodes.contains_key(p));
            assert(p != n);
            assert(c2.nodes.contains_key(p));
        }
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies m < c2.next by {
        assert(m < cs.next);
    }
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    assert(ranks_ok(c2, rank)) by {
        assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some
            implies rank(c2.nodes[m].parent->Some_0) < rank(m) by {
            let x = cs.nodes[m];
            if x.parent == Some(n) {
                let g = cs.nodes[n].parent->Some_0;
                assert(rank(g) < rank(n));
                assert(rank(n) < rank(m));
            }
        }
    }
    assert(wf(c2));
}

// ------------------------------------------------------------------------------------------------ move / mutate

pub open spec fn has_children(cs: CS, sid: int) -> bool {
    exists|m: int| #[trigger] cs.nodes.contains_key(m) && cs.nodes[m].parent == Some(sid)
}

/// Mutate (seL4 `CNode_Mutate`; move is `mutate` with the full mask and no badge): the capability changes slot, keeps its place in the
/// tree, and may be narrowed and/or badged. Narrowing or badging is REFUSED while it has children (they could then hold more than
/// their parent).
pub open spec fn mutate(cs: CS, dcn: int, dix: int, scn: int, six: int, mask: u32, badge: Option<int>) -> Option<CS> {
    if !cs.slots.contains_key((scn, six)) {
        None
    } else if cs.slots.contains_key((dcn, dix)) {
        None
    } else {
        let sid = cs.slots[(scn, six)];
        let s = cs.nodes[sid];
        let narrows = (s.rights & mask) != s.rights;
        if (narrows || badge is Some) && has_children(cs, sid) {
            None
        } else if badge is Some && !(badge->Some_0 != 0 && s.badge == 0 && s.kind == endpoint()) {
            None
        } else {
            let nb = match badge { Some(b) => b, None => s.badge };
            let n2 = Nd { rights: s.rights & mask, badge: nb, cn: dcn, ix: dix, ..s };
            Some(CS { nodes: cs.nodes.insert(sid, n2), slots: cs.slots.remove((scn, six)).insert((dcn, dix), sid), next: cs.next })
        }
    }
}

pub proof fn lemma_mutate_wf(cs: CS, dcn: int, dix: int, scn: int, six: int, mask: u32, badge: Option<int>)
    requires wf(cs), mutate(cs, dcn, dix, scn, six, mask, badge) is Some,
    ensures wf(mutate(cs, dcn, dix, scn, six, mask, badge)->Some_0),
{
    let c2 = mutate(cs, dcn, dix, scn, six, mask, badge)->Some_0;
    let sid = cs.slots[(scn, six)];
    let s = cs.nodes[sid];
    let n2 = c2.nodes[sid];
    assert(cs.nodes.contains_key(sid));
    assert((s.cn, s.ix) == (scn, six));
    assert((scn, six) != (dcn, dix));
    lemma_and_subset(s.rights, mask);
    assert forall|sl: (int, int)| #[trigger] c2.slots.contains_key(sl) implies (
        c2.nodes.contains_key(c2.slots[sl]) && (c2.nodes[c2.slots[sl]].cn, c2.nodes[c2.slots[sl]].ix) == sl) by {
        if sl != (dcn, dix) {
            assert(cs.slots.contains_key(sl));
            let m = cs.slots[sl];
            assert((cs.nodes[m].cn, cs.nodes[m].ix) == sl);
            assert(m != sid);
        }
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies (
        c2.slots.contains_key((c2.nodes[m].cn, c2.nodes[m].ix)) && c2.slots[(c2.nodes[m].cn, c2.nodes[m].ix)] == m) by {
        if m != sid {
            assert(cs.nodes.contains_key(m));
            assert((cs.nodes[m].cn, cs.nodes[m].ix) != (scn, six));
            assert((cs.nodes[m].cn, cs.nodes[m].ix) != (dcn, dix));
        }
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some implies {
        let p = c2.nodes[m].parent->Some_0;
        c2.nodes.contains_key(p) && c2.nodes[p].kind == c2.nodes[m].kind && c2.nodes[p].object == c2.nodes[m].object
            && subset(c2.nodes[m].rights, c2.nodes[p].rights)
            && (c2.nodes[p].badge != 0 ==> c2.nodes[m].badge == c2.nodes[p].badge)
    } by {
        assert(cs.nodes.contains_key(m));
        let p = cs.nodes[m].parent->Some_0;
        assert(cs.nodes.contains_key(p));
        if m == sid {
            // the mutated capability: its rights only shrink; a badge is only set when it had none, hence when its parent had none
            assert(n2.parent == s.parent);
            lemma_subset_trans(n2.rights, s.rights, cs.nodes[p].rights);
            if cs.nodes[p].badge != 0 { assert(s.badge == cs.nodes[p].badge); }
        } else if p == sid {
            // a child of the mutated capability: it exists only if no narrowing / badging happened, so nothing the child compares changed
            assert(has_children(cs, sid));
            assert(!((s.rights & mask) != s.rights));
            assert(badge is None);
            assert(n2.rights == s.rights);
            assert(n2.badge == s.badge);
        }
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies m < c2.next by {
        assert(cs.nodes.contains_key(m));
    }
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    assert(ranks_ok(c2, rank)) by {
        assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some
            implies rank(c2.nodes[m].parent->Some_0) < rank(m) by {
            assert(cs.nodes.contains_key(m));
        }
    }
    assert(wf(c2));
}

// ------------------------------------------------------------------------------------------------ descendants

/// A descendant, at any depth, holds no more rights than its ancestor, names the same object, and carries the ancestor's badge:
/// RIGHTS NEVER AMPLIFY ALONG ANY DERIVATION CHAIN.
pub proof fn lemma_chain_props(cs: CS, m: int, a: int, k: nat)
    requires
        wf(cs),
        has(cs, m),
        anc(cs, m, k) == Some(a),
    ensures
        has(cs, m) && has(cs, a),
        cs.nodes[m].kind == cs.nodes[a].kind,
        cs.nodes[m].object == cs.nodes[a].object,
        subset(cs.nodes[m].rights, cs.nodes[a].rights),
        cs.nodes[a].badge != 0 ==> cs.nodes[m].badge == cs.nodes[a].badge,
    decreases k,
{
    assert(anc(cs, m, k) == (if k == 0 { Some(m) } else if cs.nodes.contains_key(m) && cs.nodes[m].parent is Some { anc(cs, cs.nodes[m].parent->Some_0, (k - 1) as nat) } else { None::<int> }));
    assert(has(cs, m));
    if k == 0 {
        assert(a == m);
        assert(cs.nodes[m].rights & cs.nodes[m].rights == cs.nodes[m].rights) by (bit_vector);
    } else {
        let p = cs.nodes[m].parent->Some_0;
        assert(cs.nodes[m].parent is Some);
        assert(has(cs, p));
        assert(anc(cs, p, (k - 1) as nat) == Some(a));
        lemma_chain_props(cs, p, a, (k - 1) as nat);
        lemma_subset_trans(cs.nodes[m].rights, cs.nodes[p].rights, cs.nodes[a].rights);
    }
}

/// Along any ancestor chain the rank strictly decreases.
pub proof fn lemma_anc_rank(cs: CS, rank: spec_fn(int) -> int, m: int, a: int, k: nat)
    requires
        ranks_ok(cs, rank),
        k >= 1,
        anc(cs, m, k) == Some(a),
    ensures
        rank(a) < rank(m),
    decreases k,
{
    assert(anc(cs, m, k) == (if cs.nodes.contains_key(m) && cs.nodes[m].parent is Some { anc(cs, cs.nodes[m].parent->Some_0, (k - 1) as nat) } else { None::<int> }));
    assert(has(cs, m));
    let p = cs.nodes[m].parent->Some_0;
    assert(cs.nodes[m].parent is Some);
    assert(rank(p) < rank(m));
    if k > 1 {
        lemma_anc_rank(cs, rank, p, a, (k - 1) as nat);
    } else {
        assert(a == p);
    }
}

/// No capability is its own descendant.
pub proof fn lemma_not_self_desc(cs: CS, r: int)
    requires wf(cs),
    ensures !is_desc(cs, r, r),
{
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    if is_desc(cs, r, r) {
        let k = choose|k: nat| k >= 1 && anc(cs, r, k) == Some(r);
        lemma_anc_rank(cs, rank, r, r, k);
        assert(false);
    }
}

/// A capability whose parent is a descendant of `r` (or is `r`) is itself a descendant of `r`.
pub proof fn lemma_desc_child(cs: CS, r: int, m: int)
    requires
        has(cs, m),
        cs.nodes[m].parent is Some,
        cs.nodes[m].parent->Some_0 == r || is_desc(cs, r, cs.nodes[m].parent->Some_0),
    ensures
        is_desc(cs, r, m),
{
    let p = cs.nodes[m].parent->Some_0;
    if p == r {
        assert(anc(cs, m, 1) == anc(cs, p, 0));
        assert(anc(cs, m, 1) == Some(r));
    } else {
        let k = choose|k: nat| k >= 1 && anc(cs, p, k) == Some(r);
        assert(anc(cs, m, (k + 1) as nat) == anc(cs, p, k));
    }
}

// ------------------------------------------------------------------------------------------------ revoke

/// Revoke (seL4 `CNode_Revoke`), as one step: delete EVERY capability derived from `r` and keep `r` itself.
/// (The kernel's budgeted revoke does this a few leaves at a time; `lemma_revoke_leaf_step` shows each leaf deletion preserves it.)
pub open spec fn revoke_all(cs: CS, r: int) -> CS {
    CS {
        nodes: Map::new(cs.nodes.dom().filter(|m: int| !is_desc(cs, r, m)), |m: int| cs.nodes[m]),
        slots: Map::new(cs.slots.dom().filter(|s: (int, int)| !is_desc(cs, r, cs.slots[s])), |s: (int, int)| cs.slots[s]),
        next: cs.next,
    }
}

pub proof fn lemma_revoke_wf(cs: CS, r: int)
    requires wf(cs),
    ensures wf(revoke_all(cs, r)),
{
    let c2 = revoke_all(cs, r);
    assert forall|s: (int, int)| #[trigger] c2.slots.contains_key(s) implies (
        c2.nodes.contains_key(c2.slots[s]) && (c2.nodes[c2.slots[s]].cn, c2.nodes[c2.slots[s]].ix) == s) by {
        assert(cs.slots.contains_key(s));
        assert(!is_desc(cs, r, cs.slots[s]));
        assert(cs.nodes.contains_key(cs.slots[s]));
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies (
        c2.slots.contains_key((c2.nodes[m].cn, c2.nodes[m].ix)) && c2.slots[(c2.nodes[m].cn, c2.nodes[m].ix)] == m) by {
        assert(cs.nodes.contains_key(m));
        assert(!is_desc(cs, r, m));
        assert(cs.slots[(cs.nodes[m].cn, cs.nodes[m].ix)] == m);
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some implies {
        let p = c2.nodes[m].parent->Some_0;
        c2.nodes.contains_key(p) && c2.nodes[p].kind == c2.nodes[m].kind && c2.nodes[p].object == c2.nodes[m].object
            && subset(c2.nodes[m].rights, c2.nodes[p].rights)
            && (c2.nodes[p].badge != 0 ==> c2.nodes[m].badge == c2.nodes[p].badge)
    } by {
        assert(cs.nodes.contains_key(m) && !is_desc(cs, r, m));
        let p = cs.nodes[m].parent->Some_0;
        assert(cs.nodes.contains_key(p));
        // if the parent were `r` or a descendant of `r`, so would `m` be
        if p == r || is_desc(cs, r, p) {
            lemma_desc_child(cs, r, m);
        }
        assert(c2.nodes.contains_key(p) || is_desc(cs, r, p));
        if is_desc(cs, r, p) { lemma_desc_child(cs, r, m); }
    }
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies m < c2.next by {
        assert(cs.nodes.contains_key(m));
    }
    let rank = choose|rank: spec_fn(int) -> int| ranks_ok(cs, rank);
    assert(ranks_ok(c2, rank)) by {
        assert forall|m: int| #[trigger] c2.nodes.contains_key(m) && c2.nodes[m].parent is Some
            implies rank(c2.nodes[m].parent->Some_0) < rank(m) by {
            assert(cs.nodes.contains_key(m));
        }
    }
    assert(wf(c2));
}

/// EXACTLY the descendants go: a capability survives a revoke of `r` iff it existed and was not derived from `r`, the survivors are
/// untouched, and `r` itself survives.
pub proof fn lemma_revoke_exact(cs: CS, r: int)
    requires wf(cs), has(cs, r),
    ensures
        forall|m: int| #[trigger] revoke_all(cs, r).nodes.contains_key(m) <==> (has(cs, m) && !is_desc(cs, r, m)),
        forall|m: int| revoke_all(cs, r).nodes.contains_key(m) ==> revoke_all(cs, r).nodes[m] == cs.nodes[m],
        revoke_all(cs, r).nodes.contains_key(r),
{
    lemma_not_self_desc(cs, r);
}

/// The kernel's budgeted revoke deletes one childless descendant at a time (deepest first). Deleting such a leaf `d` changes nothing about
/// what the full revoke of `r` leaves: so any number of steps, in any budget split, ends at the full revoke.
pub proof fn lemma_anc_unchanged_by_leaf_delete(cs: CS, c2: CS, d: int, m: int, k: nat)
    requires
        wf(cs),
        has(cs, d),
        !has_children(cs, d),
        c2.nodes =~= Map::new(cs.nodes.dom().filter(|x: int| x != d), |x: int| cs.nodes[x]),
        has(cs, m),
        m != d,
    ensures
        anc(c2, m, k) == anc(cs, m, k),
    decreases k,
{
    if k > 0 {
        assert(c2.nodes.contains_key(m));
        assert(c2.nodes[m] == cs.nodes[m]);
        if cs.nodes[m].parent is Some {
            let p = cs.nodes[m].parent->Some_0;
            assert(has(cs, p));
            assert(p != d) by {
                if p == d { assert(has_children(cs, d)); }
            }
            lemma_anc_unchanged_by_leaf_delete(cs, c2, d, p, (k - 1) as nat);
        }
    }
}

/// Deleting a childless descendant `d` of `r` leaves the full revoke of `r` EXACTLY as it was.
pub proof fn lemma_revoke_leaf_step(cs: CS, cn: int, ix: int, r: int)
    requires
        wf(cs),
        cs.slots.contains_key((cn, ix)),
        is_desc(cs, r, cs.slots[(cn, ix)]),
        !has_children(cs, cs.slots[(cn, ix)]),
    ensures
        delete(cs, cn, ix) is Some,
        revoke_all(delete(cs, cn, ix)->Some_0, r) == revoke_all(cs, r),
{
    let d = cs.slots[(cn, ix)];
    let c2 = delete(cs, cn, ix)->Some_0;
    assert(has(cs, d));
    // no capability has `d` as its parent, so the delete re-parents nothing
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies c2.nodes[m] == cs.nodes[m] by {
        assert(cs.nodes.contains_key(m) && m != d);
        assert(cs.nodes[m].parent != Some(d)) by {
            if cs.nodes[m].parent == Some(d) { assert(has_children(cs, d)); }
        }
    }
    assert(c2.nodes =~= Map::new(cs.nodes.dom().filter(|x: int| x != d), |x: int| cs.nodes[x]));
    // descendant-ness of every surviving capability is unchanged
    assert forall|m: int| #[trigger] c2.nodes.contains_key(m) implies (is_desc(c2, r, m) <==> is_desc(cs, r, m)) by {
        assert(has(cs, m) && m != d);
        if is_desc(cs, r, m) {
            let k = choose|k: nat| k >= 1 && anc(cs, m, k) == Some(r);
            lemma_anc_unchanged_by_leaf_delete(cs, c2, d, m, k);
            assert(anc(c2, m, k) == Some(r));
        }
        if is_desc(c2, r, m) {
            let k = choose|k: nat| k >= 1 && anc(c2, m, k) == Some(r);
            lemma_anc_unchanged_by_leaf_delete(cs, c2, d, m, k);
            assert(anc(cs, m, k) == Some(r));
        }
    }
    let a = revoke_all(c2, r);
    let b = revoke_all(cs, r);
    assert forall|m: int| #[trigger] a.nodes.contains_key(m) == b.nodes.contains_key(m) by {
        if b.nodes.contains_key(m) {
            assert(has(cs, m) && !is_desc(cs, r, m));
            assert(m != d);
            assert(c2.nodes.contains_key(m));
        }
        if a.nodes.contains_key(m) {
            assert(c2.nodes.contains_key(m) && !is_desc(c2, r, m));
            assert(has(cs, m));
        }
    }
    assert(a.nodes =~= b.nodes) by {
        assert forall|m: int| a.nodes.contains_key(m) implies a.nodes[m] == b.nodes[m] by {
            assert(c2.nodes[m] == cs.nodes[m]);
        }
    }
    assert forall|s: (int, int)| #[trigger] a.slots.contains_key(s) == b.slots.contains_key(s) by {
        if b.slots.contains_key(s) {
            assert(cs.slots.contains_key(s) && !is_desc(cs, r, cs.slots[s]));
            assert(s != (cn, ix));
            assert(c2.slots.contains_key(s));
            assert(cs.nodes.contains_key(cs.slots[s]));
            assert(c2.nodes.contains_key(cs.slots[s]));
        }
        if a.slots.contains_key(s) {
            assert(c2.slots.contains_key(s) && !is_desc(c2, r, c2.slots[s]));
            assert(s != (cn, ix));
            assert(cs.slots.contains_key(s));
            assert(cs.nodes.contains_key(cs.slots[s]));
            assert(c2.nodes.contains_key(cs.slots[s]));
        }
    }
    assert(a.slots =~= b.slots);
    assert(a == b);
}

/// What delete does, exactly: `n` goes, every other capability stays, `n`'s children now hang from `n`'s parent, nothing else changes.
pub proof fn lemma_delete_semantics(cs: CS, cn: int, ix: int)
    requires wf(cs), delete(cs, cn, ix) is Some,
    ensures ({
        let n = cs.slots[(cn, ix)];
        let c2 = delete(cs, cn, ix)->Some_0;
        &&& !c2.nodes.contains_key(n)
        &&& !c2.slots.contains_key((cn, ix))
        &&& forall|m: int| has(cs, m) && m != n ==> #[trigger] c2.nodes.contains_key(m)
        &&& forall|m: int| #[trigger] c2.nodes.contains_key(m) && cs.nodes[m].parent == Some(n) ==> c2.nodes[m].parent == cs.nodes[n].parent
        &&& forall|m: int| #[trigger] c2.nodes.contains_key(m) && cs.nodes[m].parent != Some(n) ==> c2.nodes[m] == cs.nodes[m]
        &&& forall|s: (int, int)| s != (cn, ix) && cs.slots.contains_key(s) ==> c2.slots.contains_key(s) && c2.slots[s] == cs.slots[s]
    }),
{
}

} // verus!
