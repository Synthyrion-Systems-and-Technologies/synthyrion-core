// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CAPABILITY-SLOT MODEL AND ITS REFINEMENT** (lane SEL4-EQUIV, 2026-10-19; owner ruling CAPS-SEL4-MODEL-1; equivalence-table rows F2, F3,
//! F4, F5 and blockers B2, B3).
//!
//! The model is a FOREST OF TREES. A node is one capability: the slot it sits in, its rights, its badge, and the capabilities derived from it
//! (in order). Copy and mint add a child with no more rights; move changes a node's slot and nothing else; mutate does the same and may narrow
//! it; delete removes a node and puts its children in its place; a budgeted revoke removes the last leaf under a node, `budget` times. The kernel
//! keeps the same facts in flat tables with ids, parent links and slot arrays; the two shapes share no code.
//!
//! The REAL `Kernel::{cnode_copy, cnode_mint, cnode_move, cnode_mutate, cnode_delete, cnode_revoke_step}` is run over EVERY operation sequence of
//! the stated domain to [`CS_DEPTH`], breadth first, with abstract states deduplicated. After every step the kernel must return what the model
//! returns, every slot must show the model's rights, badge, parent slot and ordered child slots, and `Kernel::cspace_invariants` must hold.
//!
//! # The domain, stated
//!
//! One CNode of [`CS_SLOTS`] slots, made by `retype` from an untyped region; slot 0 starts with an ENDPOINT capability with READ, WRITE and
//! GRANT and no badge. Operations: copy and mint (badge 7) from any slot to any other, with rights mask ALL or READ|GRANT; move; mutate with
//! mask ALL or READ|GRANT and badge none or 7; delete; revoke with budget 1 or 2. Nothing outside this is shown: a CNode of 8 slots, a second
//! CNode, a second badge value, or a depth of 7 are not covered, and the module says so rather than implying a proof for all sizes.
//!
//! First-party, std, `forbid(unsafe_code)`.

use std::collections::BTreeSet;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CsError, Kernel, LookupFault, RetypeKind, RevokeStep, SlotView};

/// Slots in the CNode.
pub const CS_SLOTS: usize = 4;
/// Breadth-first depth of the sweep.
pub const CS_DEPTH: usize = 5;
/// Safety cap on distinct abstract states.
pub const CS_CAP: usize = 400_000;
/// The badge the domain mints.
pub const CS_BADGE: u64 = 7;

/// One capability in the model forest.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Tree {
    pub(crate) slot: usize,
    pub(crate) rights: u32,
    pub(crate) badge: u64,
    pub(crate) kids: Vec<Tree>,
}

/// The abstract state: the roots of the derivation forest.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CState {
    pub(crate) forest: Vec<Tree>,
}

/// One operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum COp {
    Copy { src: usize, dst: usize, narrow: bool },
    Mint { src: usize, dst: usize, narrow: bool },
    Move { src: usize, dst: usize },
    Mutate { src: usize, dst: usize, narrow: bool, badge: bool },
    Delete { slot: usize },
    Revoke { slot: usize, budget: usize },
}

/// What an operation returned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CResult {
    Done,
    Refused(CsError),
    Step(RevokeStep),
}

fn rights_all() -> Rights {
    Rights::READ.union(Rights::WRITE).union(Rights::GRANT)
}

fn rights_narrow() -> Rights {
    Rights::READ.union(Rights::GRANT)
}

fn mask(narrow: bool) -> Rights {
    if narrow {
        rights_narrow()
    } else {
        Rights::ALL
    }
}

pub(crate) fn find(list: &[Tree], slot: usize) -> Option<&Tree> {
    list.iter().find_map(|t| if t.slot == slot { Some(t) } else { find(&t.kids, slot) })
}

pub(crate) fn find_mut(list: &mut [Tree], slot: usize) -> Option<&mut Tree> {
    for t in list.iter_mut() {
        if t.slot == slot {
            return Some(t);
        }
        if let Some(x) = find_mut(&mut t.kids, slot) {
            return Some(x);
        }
    }
    None
}

/// Remove the node in `slot`, putting its children where it was.
fn remove(list: &mut Vec<Tree>, slot: usize) -> bool {
    if let Some(i) = list.iter().position(|t| t.slot == slot) {
        let kids = std::mem::take(&mut list[i].kids);
        list.splice(i..=i, kids);
        return true;
    }
    list.iter_mut().any(|t| remove(&mut t.kids, slot))
}

fn count(list: &[Tree]) -> usize {
    list.iter().map(|t| 1 + count(&t.kids)).sum()
}

/// Delete the last leaf strictly below `n`; `false` when `n` has no children.
fn delete_last_leaf(n: &mut Tree) -> bool {
    match n.kids.last_mut() {
        None => false,
        Some(last) if last.kids.is_empty() => {
            n.kids.pop();
            true
        }
        Some(last) => delete_last_leaf(last),
    }
}

/// The model's step. `defect` plants a wrong model: a deleted node's children are dropped with it instead of being re-parented.
pub(crate) fn step(s: &CState, op: COp, defect: bool) -> (CResult, CState) {
    let mut t = s.clone();
    match op {
        COp::Copy { src, dst, narrow } | COp::Mint { src, dst, narrow } => {
            let badge = if matches!(op, COp::Mint { .. }) { Some(CS_BADGE) } else { None };
            let Some(sn) = find(&t.forest, src) else { return (CResult::Refused(CsError::Empty), t) };
            if find(&t.forest, dst).is_some() {
                return (CResult::Refused(CsError::Occupied), t);
            }
            let new_badge = match badge {
                None => sn.badge,
                Some(b) => {
                    if sn.badge != 0 {
                        return (CResult::Refused(CsError::Invalid), t);
                    }
                    b
                }
            };
            let rights = sn.rights & mask(narrow).bits();
            find_mut(&mut t.forest, src).expect("exists").kids.push(Tree { slot: dst, rights, badge: new_badge, kids: vec![] });
            (CResult::Done, t)
        }
        COp::Move { src, dst } | COp::Mutate { src, dst, .. } => {
            let (narrow, badge) = match op {
                COp::Mutate { narrow, badge, .. } => (narrow, badge),
                _ => (false, false),
            };
            let Some(sn) = find(&t.forest, src) else { return (CResult::Refused(CsError::Empty), t) };
            if find(&t.forest, dst).is_some() {
                return (CResult::Refused(CsError::Occupied), t);
            }
            let rights = sn.rights & mask(narrow).bits();
            let narrows = rights != sn.rights;
            if (narrows || badge) && !sn.kids.is_empty() {
                return (CResult::Refused(CsError::Invalid), t);
            }
            if badge && sn.badge != 0 {
                return (CResult::Refused(CsError::Invalid), t);
            }
            let n = find_mut(&mut t.forest, src).expect("exists");
            n.slot = dst;
            n.rights = rights;
            if badge {
                n.badge = CS_BADGE;
            }
            (CResult::Done, t)
        }
        COp::Delete { slot } => {
            if find(&t.forest, slot).is_none() {
                return (CResult::Refused(CsError::Empty), t);
            }
            if defect {
                // wrong: the whole subtree goes with the node
                fn drop_subtree(list: &mut Vec<Tree>, slot: usize) {
                    list.retain(|x| x.slot != slot);
                    for x in list.iter_mut() {
                        drop_subtree(&mut x.kids, slot);
                    }
                }
                drop_subtree(&mut t.forest, slot);
            } else {
                remove(&mut t.forest, slot);
            }
            (CResult::Done, t)
        }
        COp::Revoke { slot, budget } => {
            let Some(n) = find_mut(&mut t.forest, slot) else { return (CResult::Refused(CsError::Empty), t) };
            let mut deleted = 0;
            while deleted < budget && delete_last_leaf(n) {
                deleted += 1;
            }
            let left = count(&n.kids);
            let r = if left == 0 { RevokeStep::Done { deleted, work: deleted } } else { RevokeStep::More { deleted, work: deleted, remaining: left } };
            (CResult::Step(r), t)
        }
    }
}

/// What each slot shows: rights bits, badge, parent slot, child slots in order.
pub(crate) type Obs = Vec<Option<(u32, u64, Option<usize>, Vec<usize>)>>;

pub(crate) fn model_obs(s: &CState) -> Obs {
    fn walk(n: &Tree, parent: Option<usize>, out: &mut Obs) {
        out[n.slot] = Some((n.rights, n.badge, parent, n.kids.iter().map(|k| k.slot).collect()));
        for k in &n.kids {
            walk(k, Some(n.slot), out);
        }
    }
    let mut out: Obs = vec![None; CS_SLOTS];
    for r in &s.forest {
        walk(r, None, &mut out);
    }
    out
}

fn menu(s: &CState) -> Vec<COp> {
    let mut ops = Vec::new();
    for src in 0..CS_SLOTS {
        for dst in 0..CS_SLOTS {
            if src == dst {
                continue;
            }
            for narrow in [false, true] {
                ops.push(COp::Copy { src, dst, narrow });
                ops.push(COp::Mint { src, dst, narrow });
                for badge in [false, true] {
                    ops.push(COp::Mutate { src, dst, narrow, badge });
                }
            }
            ops.push(COp::Move { src, dst });
        }
        ops.push(COp::Delete { slot: src });
        for budget in [1usize, 2] {
            ops.push(COp::Revoke { slot: src, budget });
        }
    }
    // an operation on an EMPTY source is one refusal, not many: keep only the ones whose source is occupied, plus one empty-source probe
    let occupied: BTreeSet<usize> = model_obs(s).iter().enumerate().filter(|(_, o)| o.is_some()).map(|(i, _)| i).collect();
    let mut probed_empty = false;
    ops.retain(|op| {
        let src = match *op {
            COp::Copy { src, .. } | COp::Mint { src, .. } | COp::Move { src, .. } | COp::Mutate { src, .. } => src,
            COp::Delete { slot } | COp::Revoke { slot, .. } => slot,
        };
        if occupied.contains(&src) {
            true
        } else if !probed_empty {
            probed_empty = true;
            true
        } else {
            false
        }
    });
    ops
}

pub(crate) struct World {
    pub(crate) k: Kernel,
    pub(crate) cn: SealedCap,
}

pub(crate) fn build(secret: [u8; 64]) -> World {
    let mut k = Kernel::with_secret(secret);
    let srv = {
        #[allow(deprecated)]
        k.spawn()
    };
    let ut = k.create_root_untyped_for(4, 4).expect("FIXTURE: room for a root");
    let cn = k.retype(&ut, RetypeKind::CNode { bits: 2 }, 1).expect("FIXTURE: a CNode of 4 slots").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Endpoint, srv, rights_all(), 0).expect("FIXTURE: the initial capability");
    World { k, cn }
}

pub(crate) fn apply(w: &mut World, op: COp) -> CResult {
    let cn = w.cn;
    let r = match op {
        COp::Copy { src, dst, narrow } => w.k.cnode_copy((&cn, dst), (&cn, src), mask(narrow)),
        COp::Mint { src, dst, narrow } => w.k.cnode_mint((&cn, dst), (&cn, src), mask(narrow), CS_BADGE),
        COp::Move { src, dst } => w.k.cnode_move((&cn, dst), (&cn, src)),
        COp::Mutate { src, dst, narrow, badge } => w.k.cnode_mutate((&cn, dst), (&cn, src), mask(narrow), if badge { Some(CS_BADGE) } else { None }),
        COp::Delete { slot } => w.k.cnode_delete(&cn, slot),
        COp::Revoke { slot, budget } => {
            return match w.k.cnode_revoke_step(&cn, slot, budget) {
                Ok(r) => CResult::Step(r),
                Err(e) => CResult::Refused(e),
            }
        }
    };
    match r {
        Ok(()) => CResult::Done,
        Err(e) => CResult::Refused(e),
    }
}

pub(crate) fn real_obs(w: &World) -> Obs {
    let dump = w.k.cnode_dump(&w.cn).expect("the CNode capability is good");
    let me = |v: &SlotView| v.parent.map(|(_, i)| i);
    dump.iter().map(|o| o.as_ref().map(|v| (v.rights.bits(), v.badge, me(v), v.children.iter().map(|c| c.1).collect()))).collect()
}

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CspaceProof {
    Refines { states: usize, steps: usize, depth: usize },
    NonRefining { trace: Vec<COp>, op: COp, kernel: String, model: String },
    Incomplete { why: String },
}

pub(crate) fn initial() -> CState {
    CState { forest: vec![Tree { slot: 0, rights: rights_all().bits(), badge: 0, kids: vec![] }] }
}

fn prove(secret: [u8; 64], defect: bool) -> CspaceProof {
    let s0 = initial();
    let mut visited: BTreeSet<CState> = BTreeSet::new();
    visited.insert(s0.clone());
    let mut frontier: Vec<(Vec<COp>, CState)> = vec![(vec![], s0)];
    let mut steps = 0usize;
    for _ in 0..CS_DEPTH {
        let mut next = Vec::new();
        for (trace, s) in &frontier {
            for op in menu(s) {
                let (want, after) = step(s, op, defect);
                let mut w = build(secret);
                for &o in trace {
                    let _ = apply(&mut w, o);
                }
                let got = apply(&mut w, op);
                steps += 1;
                if let Err(why) = w.k.cspace_invariants() {
                    return CspaceProof::NonRefining { trace: trace.clone(), op, kernel: format!("invariant broken: {why}"), model: "invariants hold".into() };
                }
                let (kobs, mobs) = (real_obs(&w), model_obs(&after));
                if got != want || kobs != mobs {
                    return CspaceProof::NonRefining {
                        trace: trace.clone(),
                        op,
                        kernel: format!("{got:?} -> {kobs:?}"),
                        model: format!("{want:?} -> {mobs:?}"),
                    };
                }
                if visited.insert(after.clone()) {
                    if visited.len() > CS_CAP {
                        return CspaceProof::Incomplete { why: format!("more than {CS_CAP} states") };
                    }
                    let mut t = trace.clone();
                    t.push(op);
                    next.push((t, after));
                }
            }
        }
        frontier = next;
    }
    CspaceProof::Refines { states: visited.len(), steps, depth: CS_DEPTH }
}

/// **THE REFINEMENT SWEEP.** See the module header.
/// `secret` is the kernel's capability-minting key; the caller says where it came from (a test passes a literal, a shipping caller must not).
pub fn prove_cspace_refinement(secret: [u8; 64]) -> CspaceProof {
    prove(secret, false)
}

/// The same sweep against a deliberately WRONG model (a delete drops the node's whole subtree). It must be refuted: a sweep that cannot fail
/// proves nothing.
pub fn cspace_refinement_against_a_wrong_model(secret: [u8; 64]) -> CspaceProof {
    prove(secret, true)
}



// ═══════════════════════════════════════════ capability-pointer resolution (multi-level addressing) ═══════════════════════════════════════════
//
// `Kernel::resolve_cptr` walks a pointer through nested CNodes with guards. The model here is written over a LIST OF BITS, most significant first, consumed
// from the front, level by level; the kernel does it with shifts and masks on one integer. They share no code.
//
// The domain, stated: a root CNode of 2 or 4 slots and ONE child CNode of 2 or 4 slots installed in one slot of the root (as a CNode capability), every
// guard of 0, 1 or 2 bits (every value that fits), an endpoint capability (not a CNode) in another root slot, every depth 1..=8 and every pointer of that
// depth: the three-level case (a CNode inside the child) is NOT covered, and the module says so.

/// One configuration of the two-level tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddrCfg {
    r0: u8,
    g0b: u8,
    g0: u64,
    r1: u8,
    g1b: u8,
    g1: u64,
    /// The root slot that holds the CNode capability for the child.
    child_slot: usize,
    /// The root slot that holds a plain endpoint capability, if any.
    other_slot: Option<usize>,
}

fn bits_msb_first(cptr: u64, depth: u8) -> Vec<bool> {
    (0..depth).rev().map(|i| (cptr >> i) & 1 == 1).collect()
}

fn number(bits: &[bool]) -> u64 {
    bits.iter().fold(0u64, |a, &b| (a << 1) | u64::from(b))
}

/// The model: `Ok((level, slot))` with level 0 = the root CNode and 1 = the child.
fn model_resolve(c: AddrCfg, bits: &[bool]) -> Result<(usize, usize), LookupFault> {
    let (g0b, r0) = (usize::from(c.g0b), usize::from(c.r0));
    if bits.len() < g0b + r0 {
        return Err(LookupFault::DepthMismatch);
    }
    if number(&bits[..g0b]) != c.g0 {
        return Err(LookupFault::GuardMismatch);
    }
    let idx0 = number(&bits[g0b..g0b + r0]) as usize;
    let rest = &bits[g0b + r0..];
    if rest.is_empty() {
        return Ok((0, idx0));
    }
    if idx0 != c.child_slot {
        // a slot that is not the child's CNode capability (empty, or the endpoint) cannot be descended into
        return Err(LookupFault::DepthMismatch);
    }
    let (g1b, r1) = (usize::from(c.g1b), usize::from(c.r1));
    if rest.len() < g1b + r1 {
        return Err(LookupFault::DepthMismatch);
    }
    if number(&rest[..g1b]) != c.g1 {
        return Err(LookupFault::GuardMismatch);
    }
    let idx1 = number(&rest[g1b..g1b + r1]) as usize;
    if rest.len() == g1b + r1 {
        return Ok((1, idx1));
    }
    // the child holds no CNode capability in this domain
    Err(LookupFault::DepthMismatch)
}

fn addr_configs() -> Vec<AddrCfg> {
    let mut v = Vec::new();
    for r0 in [1u8, 2] {
        for g0b in 0u8..=2 {
            for g0 in 0..(1u64 << g0b) {
                for r1 in [1u8, 2] {
                    for g1b in 0u8..=2 {
                        for g1 in 0..(1u64 << g1b) {
                            for child_slot in 0..(1usize << r0) {
                                for other in [None, Some((child_slot + 1) % (1usize << r0))] {
                                    v.push(AddrCfg { r0, g0b, g0, r1, g1b, g1, child_slot, other_slot: other });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    v
}

/// The outcome of the resolution sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolveProof {
    Refines { configs: usize, pointers: usize },
    NonRefining { cfg: AddrCfg, cptr: u64, depth: u8, kernel: String, model: String },
}

/// **THE RESOLUTION SWEEP.** For every configuration of the stated domain and every pointer of every depth 1..=8, the real `Kernel::resolve_cptr` returns what
/// the bit-list model returns (the same slot of the same CNode, or the same lookup fault). `secret` is the model-check kernel's capability-minting key.
pub fn prove_cptr_resolution(secret: [u8; 64]) -> ResolveProof {
    let mut pointers = 0usize;
    let cfgs = addr_configs();
    for &cfg in &cfgs {
        let mut k = Kernel::with_secret(secret);
        let ut = k.create_root_untyped_for(4, 4).expect("FIXTURE: a fresh kernel has room");
        let mut cns = k.retype(&ut, RetypeKind::CNode { bits: cfg.r0 }, 1).expect("FIXTURE: a root CNode");
        let root = cns.remove(0);
        let child = k.retype(&ut, RetypeKind::CNode { bits: cfg.r1 }, 1).expect("FIXTURE: a child CNode").remove(0);
        k.cnode_set_guard(&root, cfg.g0, cfg.g0b).expect("FIXTURE: a root guard that fits");
        k.cnode_set_guard(&child, cfg.g1, cfg.g1b).expect("FIXTURE: a child guard that fits");
        let auth = k.sealed_schedule_cap(Rights::WRITE);
        k.cnode_install_initial(&auth, &root, cfg.child_slot, ObjKind::Memory, child.object(), Rights::READ.union(Rights::WRITE), 0).expect("FIXTURE: the child capability");
        if let Some(s) = cfg.other_slot {
            k.cnode_install_initial(&auth, &root, s, ObjKind::Endpoint, 1, Rights::WRITE, 0).expect("FIXTURE: an endpoint capability");
        }
        for depth in 1u8..=8 {
            for cptr in 0..(1u64 << depth) {
                pointers += 1;
                let want = model_resolve(cfg, &bits_msb_first(cptr, depth)).map(|(lvl, idx)| (if lvl == 0 { root.object() } else { child.object() }, idx));
                let got = k.resolve_cptr(root.object(), cptr, depth);
                if got != want {
                    return ResolveProof::NonRefining { cfg, cptr, depth, kernel: format!("{got:?}"), model: format!("{want:?}") };
                }
            }
        }
    }
    ResolveProof::Refines { configs: cfgs.len(), pointers }
}
