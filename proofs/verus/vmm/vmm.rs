// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Verus proof copy of `crates/synthyrion_vmm/src/lib.rs` (PROOF-VERUS lane, PROOF-PATH-1) -- PART A: the pure
//! paging arithmetic (PTE encode/decode, the four table indices, canonical test) and `effective_perms`.
//! The `AddressSpace` tree (BTreeMap of tables) is part B (separate unit); until it lands the gate lists the
//! functions this file does NOT cover in `proofs/verus/pairs.tsv` via the `partial` column.
//!
//! Executable code = the shipped code verbatim; only specification text is added (stripped by
//! `check_identical.py` before the comparison).
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

pub const PRESENT: u64 = 1 << 0;
pub const WRITABLE: u64 = 1 << 1;
pub const USER: u64 = 1 << 2;
pub const WRITE_THROUGH: u64 = 1 << 3;
pub const NO_CACHE: u64 = 1 << 4;
pub const ACCESSED: u64 = 1 << 5;
pub const DIRTY: u64 = 1 << 6;
pub const HUGE: u64 = 1 << 7;
pub const GLOBAL: u64 = 1 << 8;
pub const NO_EXECUTE: u64 = 1 << 63;
pub const PHYS_MASK: u64 = 0x000F_FFFF_FFFF_F000;
pub const PAGE_SIZE: u64 = 4096;
pub const ENTRIES: usize = 512;

/// PHYS_MASK is exactly bits 12..51, so every flag this crate declares lies OUTSIDE it.
proof fn lemma_flags_outside_phys_mask()
    ensures
        PRESENT & PHYS_MASK == 0, WRITABLE & PHYS_MASK == 0, USER & PHYS_MASK == 0,
        WRITE_THROUGH & PHYS_MASK == 0, NO_CACHE & PHYS_MASK == 0, ACCESSED & PHYS_MASK == 0,
        DIRTY & PHYS_MASK == 0, HUGE & PHYS_MASK == 0, GLOBAL & PHYS_MASK == 0, NO_EXECUTE & PHYS_MASK == 0,
{
    assert(PRESENT & PHYS_MASK == 0) by (compute_only);
    assert(WRITABLE & PHYS_MASK == 0) by (compute_only);
    assert(USER & PHYS_MASK == 0) by (compute_only);
    assert(WRITE_THROUGH & PHYS_MASK == 0) by (compute_only);
    assert(NO_CACHE & PHYS_MASK == 0) by (compute_only);
    assert(ACCESSED & PHYS_MASK == 0) by (compute_only);
    assert(DIRTY & PHYS_MASK == 0) by (compute_only);
    assert(HUGE & PHYS_MASK == 0) by (compute_only);
    assert(GLOBAL & PHYS_MASK == 0) by (compute_only);
    assert(NO_EXECUTE & PHYS_MASK == 0) by (compute_only);
}

#[inline]
pub const fn make_pte(phys: u64, flags: u64) -> (r: u64)
    ensures
        r & PHYS_MASK == phys & PHYS_MASK,
        r & !PHYS_MASK == flags & !PHYS_MASK,
{
    proof {
        assert(PHYS_MASK == 0x000F_FFFF_FFFF_F000u64);
        assert(((phys & 0x000F_FFFF_FFFF_F000u64) | (flags & !0x000F_FFFF_FFFF_F000u64)) & 0x000F_FFFF_FFFF_F000u64 == phys & 0x000F_FFFF_FFFF_F000u64) by (bit_vector);
        assert(((phys & 0x000F_FFFF_FFFF_F000u64) | (flags & !0x000F_FFFF_FFFF_F000u64)) & !0x000F_FFFF_FFFF_F000u64 == flags & !0x000F_FFFF_FFFF_F000u64) by (bit_vector);
    }
    (phys & PHYS_MASK) | (flags & !PHYS_MASK)
}

#[inline]
pub const fn pte_addr(pte: u64) -> (r: u64)
    ensures
        r == pte & PHYS_MASK,
        r % 4096 == 0,
        r < 0x0010_0000_0000_0000u64,
{
    proof {
        assert(PHYS_MASK == 0x000F_FFFF_FFFF_F000u64);
        assert((pte & 0x000F_FFFF_FFFF_F000u64) % 4096 == 0) by (bit_vector);
        assert((pte & 0x000F_FFFF_FFFF_F000u64) < 0x0010_0000_0000_0000u64) by (bit_vector);
    }
    pte & PHYS_MASK
}

#[inline]
pub const fn pte_flags(pte: u64) -> (r: u64)
    ensures r == pte & !PHYS_MASK,
{
    pte & !PHYS_MASK
}

#[inline]
pub const fn pte_present(pte: u64) -> (r: bool)
    ensures r == (pte & PRESENT != 0),
{
    pte & PRESENT != 0
}

/// make_pte then pte_addr / pte_flags round-trips the (masked) inputs: a stray flag bit can never move the
/// physical address, and an unaligned address can never touch the flags (the 1 MiB silent-redirect bug).
pub proof fn lemma_pte_roundtrip(phys: u64, flags: u64)
    ensures
        make_pte_spec(phys, flags) & PHYS_MASK == phys & PHYS_MASK,
        make_pte_spec(phys, flags) & !PHYS_MASK == flags & !PHYS_MASK,
{
    assert(PHYS_MASK == 0x000F_FFFF_FFFF_F000u64);
    assert(((phys & 0x000F_FFFF_FFFF_F000u64) | (flags & !0x000F_FFFF_FFFF_F000u64)) & 0x000F_FFFF_FFFF_F000u64 == phys & 0x000F_FFFF_FFFF_F000u64) by (bit_vector);
    assert(((phys & 0x000F_FFFF_FFFF_F000u64) | (flags & !0x000F_FFFF_FFFF_F000u64)) & !0x000F_FFFF_FFFF_F000u64 == flags & !0x000F_FFFF_FFFF_F000u64) by (bit_vector);
}

pub open spec fn make_pte_spec(phys: u64, flags: u64) -> u64 {
    (phys & PHYS_MASK) | (flags & !PHYS_MASK)
}

#[inline]
pub const fn pml4_index(v: u64) -> (r: usize)
    ensures r == (v >> 39) & 0x1FF, r < 512,
{
    proof { assert(((v >> 39) & 0x1FFu64) < 512) by (bit_vector); }
    (v.wrapping_shr(39) & 0x1FF) as usize
}

#[inline]
pub const fn pdpt_index(v: u64) -> (r: usize)
    ensures r == (v >> 30) & 0x1FF, r < 512,
{
    proof { assert(((v >> 30) & 0x1FFu64) < 512) by (bit_vector); }
    (v.wrapping_shr(30) & 0x1FF) as usize
}

#[inline]
pub const fn pd_index(v: u64) -> (r: usize)
    ensures r == (v >> 21) & 0x1FF, r < 512,
{
    proof { assert(((v >> 21) & 0x1FFu64) < 512) by (bit_vector); }
    (v.wrapping_shr(21) & 0x1FF) as usize
}

#[inline]
pub const fn pt_index(v: u64) -> (r: usize)
    ensures r == (v >> 12) & 0x1FF, r < 512,
{
    proof { assert(((v >> 12) & 0x1FFu64) < 512) by (bit_vector); }
    (v.wrapping_shr(12) & 0x1FF) as usize
}

#[inline]
pub const fn page_offset(v: u64) -> (r: u64)
    ensures r == v & 0xFFF, r < 4096,
{
    proof { assert((v & 0xFFFu64) < 4096) by (bit_vector); }
    v & 0xFFF
}

#[inline]
pub const fn indices(v: u64) -> (r: (usize, usize, usize, usize))
    ensures
        r.0 == (v >> 39) & 0x1FF,
        r.1 == (v >> 30) & 0x1FF,
        r.2 == (v >> 21) & 0x1FF,
        r.3 == (v >> 12) & 0x1FF,
        r.0 < 512 && r.1 < 512 && r.2 < 512 && r.3 < 512,
{
    (pml4_index(v), pdpt_index(v), pd_index(v), pt_index(v))
}

/// The four indices plus the page offset reassemble the low 48 bits of the virtual address exactly: a walk
/// through `indices` visits precisely the entries that address, no two addresses share a path and offset.
pub proof fn lemma_indices_reassemble(v: u64)
    ensures
        v & 0xFFFF_FFFF_FFFFu64
            == ((((v >> 39) & 0x1FF) << 39) | (((v >> 30) & 0x1FF) << 30) | (((v >> 21) & 0x1FF) << 21)
                | (((v >> 12) & 0x1FF) << 12) | (v & 0xFFF)),
{
    assert(v & 0xFFFF_FFFF_FFFFu64
        == ((((v >> 39) & 0x1FF) << 39) | (((v >> 30) & 0x1FF) << 30) | (((v >> 21) & 0x1FF) << 21)
            | (((v >> 12) & 0x1FF) << 12) | (v & 0xFFF))) by (bit_vector);
}

#[inline]
pub const fn is_canonical(v: u64) -> (r: bool)
    ensures
        r == (v >> 47 == 0 || v >> 47 == 0x1_FFFFu64),
        // sign-extension of bit 47: bits 48..63 all equal bit 47
        r == (((v >> 48) == 0xFFFFu64 && (v >> 47) & 1 == 1) || ((v >> 48) == 0 && (v >> 47) & 1 == 0)),
{
    proof {
        assert((v >> 47 == 0 || v >> 47 == 0x1_FFFFu64) == (((v >> 48) == 0xFFFFu64 && (v >> 47) & 1 == 1) || ((v >> 48) == 0 && (v >> 47) & 1 == 0))) by (bit_vector);
    }
    let top = v.wrapping_shr(47);
    top == 0 || top == 0x1_FFFF
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EffectivePerms {
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    pub user: bool,
    pub page_bytes: u64,
}

impl EffectivePerms {
    pub const fn is_write_execute(&self) -> (r: bool)
        ensures r == (self.writable && self.executable),
    {
        self.writable && self.executable
    }
}

/// Every entry of `walk[..n]` is present.
pub open spec fn all_present(walk: Seq<u64>, n: int) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] walk[k] & PRESENT != 0
}
/// The W / U bit is set at every one of the first `n` levels.
pub open spec fn all_have(walk: Seq<u64>, n: int, bit: u64) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] walk[k] & bit != 0
}
/// The XD bit is set at some one of the first `n` levels.
pub open spec fn any_has(walk: Seq<u64>, n: int, bit: u64) -> bool {
    exists|k: int| 0 <= k < n && #[trigger] walk[k] & bit != 0
}

pub fn effective_perms(walk: &[u64]) -> (r: Option<EffectivePerms>)
    ensures
        (walk@.len() != 2 && walk@.len() != 3 && walk@.len() != 4) ==> r is None,
        (walk@.len() == 2 || walk@.len() == 3 || walk@.len() == 4) ==> ((r is Some) == all_present(walk@, walk@.len() as int)),
        (r is Some) ==> (
            r->Some_0.readable
            && (r->Some_0.writable == all_have(walk@, walk@.len() as int, WRITABLE))
            && (r->Some_0.user == all_have(walk@, walk@.len() as int, USER))
            && (r->Some_0.executable == !any_has(walk@, walk@.len() as int, NO_EXECUTE))
            && (r->Some_0.page_bytes == (if walk@.len() == 2 { 1u64 << 30 } else if walk@.len() == 3 { 1u64 << 21 } else { 1u64 << 12 }))),
{
    let page_bytes = match walk.len() {
        2 => 1 << 30, // PML4E -> PDPTE(HUGE): 1 GiB
        3 => 1 << 21, // ...  -> PDE(HUGE):    2 MiB
        4 => 1 << 12, // ...  -> PTE:          4 KiB
        _ => return None,
    };
    let mut writable = true;
    let mut user = true;
    let mut nx = false;
    for &e in it: walk
        invariant
            walk@.len() == 2 || walk@.len() == 3 || walk@.len() == 4,
            0 <= *it.index <= walk@.len(),
            all_present(walk@, *it.index),
            writable == all_have(walk@, *it.index, WRITABLE),
            user == all_have(walk@, *it.index, USER),
            nx == any_has(walk@, *it.index, NO_EXECUTE),
            page_bytes == (if walk@.len() == 2 { 1u64 << 30 } else if walk@.len() == 3 { 1u64 << 21 } else { 1u64 << 12 }),
    {
        proof {
            assert(e == walk@[*it.index]);
        }
        if !pte_present(e) {
            proof {
                let n = *it.index;
                assert(walk@[n] & PRESENT == 0);
                assert(!all_present(walk@, walk@.len() as int)) by {
                    assert(0 <= n < walk@.len());
                    assert(walk@[n] & PRESENT == 0);
                }
            }
            return None; // a not-present level: there is no page here, not a permission answer
        }
        writable &= e & WRITABLE != 0;
        user &= e & USER != 0;
        nx |= e & NO_EXECUTE != 0;
        proof {
            let n = *it.index;
            assert forall|k: int| 0 <= k < n + 1 implies #[trigger] walk@[k] & PRESENT != 0 by {
                if k == n { assert(e & PRESENT != 0); }
            }
            assert(all_have(walk@, n + 1, WRITABLE) == (all_have(walk@, n, WRITABLE) && walk@[n] & WRITABLE != 0)) by {
                if all_have(walk@, n, WRITABLE) && walk@[n] & WRITABLE != 0 {
                    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] walk@[k] & WRITABLE != 0 by {}
                }
            }
            assert(all_have(walk@, n + 1, USER) == (all_have(walk@, n, USER) && walk@[n] & USER != 0)) by {
                if all_have(walk@, n, USER) && walk@[n] & USER != 0 {
                    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] walk@[k] & USER != 0 by {}
                }
            }
            assert(any_has(walk@, n + 1, NO_EXECUTE) == (any_has(walk@, n, NO_EXECUTE) || walk@[n] & NO_EXECUTE != 0)) by {
                if walk@[n] & NO_EXECUTE != 0 { assert(walk@[n] & NO_EXECUTE != 0 && 0 <= n < n + 1); }
            }
        }
    }
    Some(EffectivePerms {
        // Not a simplification and not a default: a present x86-64 page IS readable, full stop.
        readable: true,
        writable,
        executable: !nx,
        user,
        page_bytes,
    })
}

// ============================ PART B: the per-process address space ============================
//
// Model. A "node" is a table reached from the root by a path of indices `p` (len 0 = the root PML4, len 1 = a
// PDPT, len 2 = a PD, len 3 = a PT whose entries are leaf PTEs). `nd(p)` is the table address at the end of the
// path (None if some entry on the way is not present). The invariant `wf` says: the root exists, every table
// key is below `next_frame` (so a fresh table is really fresh), every child of a node of depth <= 2 exists, and
// nodes are reached by exactly ONE path (the tree is a tree: no sharing, no cycles, no table at two levels).

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapError {
    NonCanonical,
    Unaligned,
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug)]
pub struct AddressSpace {
    root: u64,
    tables: BTreeMap<u64, [u64; ENTRIES]>,
    next_frame: u64,
}

impl AddressSpace {
    pub closed spec fn ent(self, t: u64, i: int) -> u64 {
        if self.tables@.contains_key(t) && 0 <= i < 512 { self.tables@[t]@[i] } else { 0 }
    }
    pub closed spec fn nxt(self, t: u64, i: int) -> Option<u64> {
        if self.ent(t, i) & PRESENT != 0 { Some(self.ent(t, i) & PHYS_MASK) } else { None }
    }
    pub closed spec fn nxt_o(self, t: Option<u64>, i: int) -> Option<u64> {
        match t { Some(t) => self.nxt(t, i), None => None }
    }
    /// The table at the end of index path `p` from the root.
    pub closed spec fn nd(self, p: Seq<int>) -> Option<u64>
        decreases p.len(),
    {
        if p.len() == 0 { Some(self.root) } else { self.nxt_o(self.nd(p.drop_last()), p.last()) }
    }
    pub closed spec fn idx4(v: u64) -> Seq<int> {
        seq![((v >> 39) & 0x1FF) as int, ((v >> 30) & 0x1FF) as int, ((v >> 21) & 0x1FF) as int]
    }
    pub closed spec fn canon(v: u64) -> bool {
        v >> 47 == 0 || v >> 47 == 0x1_FFFFu64
    }
    /// The hardware walk of a canonical address: the leaf PTE of the PT at path idx4(v).
    pub closed spec fn walk(self, v: u64) -> Option<(u64, u64)> {
        match self.nd(Self::idx4(v)) {
            Some(pt) => {
                let leaf = self.ent(pt, ((v >> 12) & 0x1FF) as int);
                if leaf & PRESENT != 0 { Some(((leaf & PHYS_MASK) | (v & 0xFFF), leaf & !PHYS_MASK)) } else { None }
            },
            None => None,
        }
    }
    pub closed spec fn translate_spec(self, v: u64) -> Option<(u64, u64)> {
        if Self::canon(v) { self.walk(v) } else { None }
    }
    pub closed spec fn root_s(self) -> u64 { self.root }
    pub closed spec fn nf(self) -> u64 { self.next_frame }
    pub closed spec fn in_dom(self, t: u64) -> bool { self.tables@.contains_key(t) }

    pub closed spec fn wf(self) -> bool {
        &&& self.tables@.contains_key(self.root)
        &&& self.next_frame % 4096 == 0
        &&& self.next_frame % 4096 == 0
        &&& forall|k: u64| self.tables@.contains_key(k) ==> k < self.next_frame
        &&& forall|p: Seq<int>, i: int|
            p.len() <= 2 && #[trigger] self.nd(p) is Some && 0 <= i < 512 && #[trigger] self.nxt(self.nd(p)->Some_0, i) is Some
                ==> self.tables@.contains_key(self.nxt(self.nd(p)->Some_0, i)->Some_0)
        &&& forall|p: Seq<int>, q: Seq<int>|
            p.len() <= 3 && q.len() <= 3 && #[trigger] self.nd(p) is Some && self.nd(p) == #[trigger] self.nd(q) ==> p == q
    }
}

proof fn lemma_nxt_some_range(a: AddressSpace, t: u64, i: int)
    requires a.nxt(t, i) is Some,
    ensures 0 <= i < 512, a.in_dom(t),
{
    assert(0u64 & PRESENT == 0) by (compute_only);
    if !(a.in_dom(t) && 0 <= i < 512) { assert(a.ent(t, i) == 0u64); }
}

/// Every node of depth <= 3 is a table that exists.
proof fn lemma_nd_in_dom(a: AddressSpace, p: Seq<int>)
    requires a.wf(), p.len() <= 3, a.nd(p) is Some,
    ensures a.in_dom(a.nd(p)->Some_0),
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        lemma_nd_in_dom_le2(a, q);
        let t = a.nd(q)->Some_0;
        assert(a.nxt(t, p.last()) is Some);
        lemma_nxt_some_range(a, t, p.last());
    }
}

proof fn lemma_nd_in_dom_le2(a: AddressSpace, p: Seq<int>)
    requires a.wf(), p.len() <= 2, a.nd(p) is Some,
    ensures a.in_dom(a.nd(p)->Some_0),
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        lemma_nd_in_dom_le2(a, q);
        let t = a.nd(q)->Some_0;
        assert(a.nxt(t, p.last()) is Some);
        lemma_nxt_some_range(a, t, p.last());
    }
}

/// If no table has a present entry, no path of length >= 1 reaches a table.
proof fn lemma_empty_nd(a: AddressSpace, p: Seq<int>)
    requires forall|t: u64, i: int| #[trigger] a.ent(t, i) & PRESENT == 0, p.len() >= 1,
    ensures a.nd(p) is None,
    decreases p.len(),
{
    let q = p.drop_last();
    if q.len() >= 1 {
        lemma_empty_nd(a, q);
    }
    if q.len() == 0 { assert(a.ent(a.root, p.last()) & PRESENT == 0); }
}

impl AddressSpace {
    pub fn new(root: u64) -> (r: Self)
        ensures
            r.wf(),
            r.root_s() == root & PHYS_MASK,
            r.nf() == (root & PHYS_MASK) + 4096,
            forall|v: u64| r.translate_spec(v) is None,
    {
        let base = root & PHYS_MASK;
        let mut tables = BTreeMap::new();
        tables.insert(base, [0u64; ENTRIES]);
        proof {
            assert(base == root & 0x000F_FFFF_FFFF_F000u64);
            assert(base < 4503599627370496u64) by (bit_vector) requires base == root & 0x000F_FFFF_FFFF_F000u64;
            assert(base % 4096 == 0) by (bit_vector) requires base == root & 0x000F_FFFF_FFFF_F000u64;
            assert(base % 4096 == 0) by (bit_vector) requires base == root & 0x000F_FFFF_FFFF_F000u64;
            let nf = (base + 4096) as u64;
            assert(nf == base + 4096);
            let a = AddressSpace { root: base, tables, next_frame: nf };
            assert(a.tables@.contains_key(base));
            assert forall|t: u64, i: int| #[trigger] a.ent(t, i) & PRESENT == 0 by {
                assert(0u64 & PRESENT == 0) by (compute_only);
                if t == base && 0 <= i < 512 {
                    assert(a.tables@[base]@[i] == 0u64);
                }
            }
            assert forall|p: Seq<int>| p.len() >= 1 implies a.nd(p) is None by { lemma_empty_nd(a, p); }
            assert forall|p: Seq<int>| #[trigger] a.nd(p) is Some implies p.len() == 0 by {
                if p.len() >= 1 { lemma_empty_nd(a, p); }
            }
            assert forall|k: u64| a.tables@.contains_key(k) implies k < a.next_frame by {
                assert(k == base);
            }
            assert forall|p: Seq<int>, i: int| p.len() <= 2 && #[trigger] a.nd(p) is Some && 0 <= i < 512 && #[trigger] a.nxt(a.nd(p)->Some_0, i) is Some
                implies a.tables@.contains_key(a.nxt(a.nd(p)->Some_0, i)->Some_0) by {
                assert(p.len() == 0);
                assert(a.ent(a.root, i) & PRESENT == 0);
            }
            assert forall|p: Seq<int>, q: Seq<int>| p.len() <= 3 && q.len() <= 3 && #[trigger] a.nd(p) is Some && a.nd(p) == #[trigger] a.nd(q)
                implies p == q by {
                assert(p.len() == 0);
                assert(q.len() == 0);
                assert(p =~= q);
            }
            assert(a.next_frame % 4096 == 0);
            assert(a.next_frame % 4096 == 0);
            assert(a.wf());
            assert forall|v: u64| a.translate_spec(v) is None by {
                if AddressSpace::canon(v) { assert(a.nd(AddressSpace::idx4(v)) is None); }
            }
        }
        AddressSpace { root: base, tables, next_frame: base.wrapping_add(PAGE_SIZE) }
    }

    pub fn root(&self) -> (r: u64)
        ensures r == self.root_s(),
    {
        self.root
    }

    fn alloc_table(&mut self) -> (f: u64)
        requires old(self).wf(), old(self).nf() <= u64::MAX - 4096,
        ensures
            f == old(self).nf(),
            final(self).nf() == old(self).nf() + 4096,
            final(self).nf() % 4096 == 0,
            final(self).root_s() == old(self).root_s(),
            !old(self).in_dom(f),
            final(self).in_dom(f),
            forall|t: u64| final(self).in_dom(t) <==> (old(self).in_dom(t) || t == f),
            forall|t: u64, i: int| t != f ==> final(self).ent(t, i) == old(self).ent(t, i),
            forall|i: int| final(self).ent(f, i) == 0,
    {
        let f = self.next_frame;
        self.next_frame = self.next_frame.wrapping_add(PAGE_SIZE);
        self.tables.insert(f, [0u64; ENTRIES]);
        f
    }
}


proof fn lemma_nd_unfold(a: AddressSpace, i4: int, i3: int, i2: int)
    ensures
        a.nd(seq![]) == Some(a.root_s()),
        a.nd(seq![i4]) == a.nxt(a.root_s(), i4),
        a.nd(seq![i4, i3]) == a.nxt_o(a.nxt(a.root_s(), i4), i3),
        a.nd(seq![i4, i3, i2]) == a.nxt_o(a.nxt_o(a.nxt(a.root_s(), i4), i3), i2),
{
    assert(seq![i4].drop_last() =~= seq![]);
    assert(seq![i4, i3].drop_last() =~= seq![i4]);
    assert(seq![i4, i3, i2].drop_last() =~= seq![i4, i3]);
    assert(seq![i4].last() == i4);
    assert(seq![i4, i3].last() == i3);
    assert(seq![i4, i3, i2].last() == i2);
}

/// `p.push(i)` extends a path by one index: its table is the child of the table at `p`.
proof fn lemma_nd_push(a: AddressSpace, p: Seq<int>, i: int)
    ensures a.nd(p.push(i)) == a.nxt_o(a.nd(p), i),
{
    assert(p.push(i).drop_last() =~= p);
    assert(p.push(i).last() == i);
}

/// Allocating a fresh zeroed table `c` and hooking it under the (absent) entry `(table, idx)` of the node
/// reached by `p0` adds exactly ONE node, the path `p0 ++ [idx]`; every other path of depth <= 3 is unchanged.
proof fn lemma_nd_after_hook(old: AddressSpace, new: AddressSpace, table: u64, idx: int, c: u64, p0: Seq<int>, p: Seq<int>)
    requires
        old.wf(),
        p0.len() <= 2,
        old.nd(p0) == Some(table),
        0 <= idx < 512,
        old.nxt(table, idx) is None,
        !old.in_dom(c),
        new.root_s() == old.root_s(),
        forall|t: u64, i: int| (t != table || i != idx) && t != c ==> #[trigger] new.ent(t, i) == old.ent(t, i),
        forall|i: int| #[trigger] new.ent(c, i) == 0,
        new.ent(table, idx) & PRESENT != 0,
        new.ent(table, idx) & PHYS_MASK == c,
        p.len() <= 3,
    ensures
        new.nd(p) == if p == p0.push(idx) { Some(c) } else { old.nd(p) },
    decreases p.len(),
{
    lemma_nd_in_dom_le2(old, p0);
    assert(old.in_dom(table));
    if p.len() == 0 {
        assert(p != p0.push(idx));
    } else {
        let q = p.drop_last();
        lemma_nd_after_hook(old, new, table, idx, c, p0, q);
        let np0 = p0.push(idx);
        lemma_nd_push(old, p0, idx);
        assert(old.nd(np0) is None);
        if q == np0 {
            // q is the new node: its table is `c`, whose entries are all zero
            assert(new.nd(q) == Some(c));
            assert(new.nxt(c, p.last()) is None) by { assert(0u64 & PRESENT == 0) by (compute_only); }
            assert(p != np0);
            assert(old.nd(p) is None) by { assert(old.nd(q) is None); }
        } else {
            let o = old.nd(q);
            assert(new.nd(q) == o);
            if o is Some {
                let t2 = o->Some_0;
                // `t2` is a table of depth <= 2 (q has depth <= 2), so it exists in the old space and is not `c`
                lemma_nd_in_dom_le2(old, q);
                assert(t2 != c);
                if t2 == table && p.last() == idx {
                    // INJ: the same table reached by q and by p0 means q == p0, so p == p0 ++ [idx]
                    assert(q =~= p0);
                    assert(p =~= np0);
                    assert(new.nd(p) == Some(c));
                } else {
                    assert(new.ent(t2, p.last()) == old.ent(t2, p.last()));
                    assert(new.nxt(t2, p.last()) == old.nxt(t2, p.last()));
                    assert(p != np0) by {
                        if p == np0 { assert(q == p0); assert(t2 == table); }
                    }
                }
            } else {
                assert(new.nd(p) is None);
                assert(old.nd(p) is None);
                assert(p != np0) by { if p == np0 { assert(q == p0); } }
            }
        }
    }
}


/// The invariant survives hooking a fresh zeroed table under an absent entry.
proof fn lemma_wf_after_hook(old: AddressSpace, new: AddressSpace, table: u64, idx: int, c: u64, p0: Seq<int>)
    requires
        old.wf(),
        p0.len() <= 2,
        old.nd(p0) == Some(table),
        0 <= idx < 512,
        old.nxt(table, idx) is None,
        !old.in_dom(c),
        c == old.nf(),
        new.nf() == old.nf() + 4096,
        new.root_s() == old.root_s(),
        forall|t: u64| new.in_dom(t) <==> (old.in_dom(t) || t == c),
        forall|t: u64, i: int| (t != table || i != idx) && t != c ==> #[trigger] new.ent(t, i) == old.ent(t, i),
        forall|i: int| #[trigger] new.ent(c, i) == 0,
        new.ent(table, idx) & PRESENT != 0,
        new.ent(table, idx) & PHYS_MASK == c,
    ensures
        new.wf(),
{
    let np0 = p0.push(idx);
    lemma_nd_in_dom_le2(old, p0);
    assert(new.in_dom(new.root_s()));
    assert forall|k: u64| new.in_dom(k) implies k < new.nf() by {
        if k != c { assert(old.in_dom(k)); }
    }
    assert forall|p: Seq<int>, i: int|
        p.len() <= 2 && #[trigger] new.nd(p) is Some && 0 <= i < 512 && #[trigger] new.nxt(new.nd(p)->Some_0, i) is Some
        implies new.in_dom(new.nxt(new.nd(p)->Some_0, i)->Some_0) by {
        lemma_nd_after_hook(old, new, table, idx, c, p0, p);
        if p == np0 {
            assert(new.nd(p) == Some(c));
            assert(0u64 & PRESENT == 0) by (compute_only);
            assert(new.ent(c, i) & PRESENT == 0);
            assert(false);
        } else {
            let t = old.nd(p)->Some_0;
            lemma_nd_in_dom_le2(old, p);
            assert(t != c);
            if t == table && i == idx {
                assert(new.nxt(t, i) == Some(c));
            } else {
                assert(new.ent(t, i) == old.ent(t, i));
                assert(old.nxt(t, i) is Some);
            }
        }
    }
    assert forall|p: Seq<int>, q: Seq<int>|
        p.len() <= 3 && q.len() <= 3 && #[trigger] new.nd(p) is Some && new.nd(p) == #[trigger] new.nd(q)
        implies p == q by {
        lemma_nd_after_hook(old, new, table, idx, c, p0, p);
        lemma_nd_after_hook(old, new, table, idx, c, p0, q);
        if p == np0 {
            if q != np0 {
                assert(old.nd(q) == Some(c));
                lemma_nd_in_dom(old, q);
                assert(false);
            }
        } else {
            if q == np0 {
                assert(old.nd(p) == Some(c));
                lemma_nd_in_dom(old, p);
                assert(false);
            }
        }
    }
    assert(new.tables@.contains_key(new.root));
    assert forall|k: u64| new.tables@.contains_key(k) implies k < new.next_frame by {
        assert(new.in_dom(k));
        assert(k < new.nf());
    }
    assert(new.next_frame % 4096 == 0);
    assert(new.next_frame % 4096 == 0);
    assert(new.wf());
}


proof fn lemma_aligned_mask(x: u64)
    requires x % 4096 == 0, x < 4503599627370496u64,
    ensures x & 0x000F_FFFF_FFFF_F000u64 == x,
{
    assert(x % 4096 == 0 && x < 4503599627370496u64 ==> x & 0x000F_FFFF_FFFF_F000u64 == x) by (bit_vector);
}

/// A PTE built by `make_pte` from flags that include PRESENT is present, and its address field is the (masked) address.
proof fn lemma_pte_present_addr(r: u64, child: u64, flags: u64)
    requires
        r & PHYS_MASK == child & PHYS_MASK,
        r & !PHYS_MASK == flags & !PHYS_MASK,
        flags & PRESENT != 0,
        child % 4096 == 0,
        child < 4503599627370496u64,
    ensures
        r & PRESENT != 0,
        r & PHYS_MASK == child,
{
    lemma_aligned_mask(child);
    assert(PHYS_MASK == 0x000F_FFFF_FFFF_F000u64);
    assert(PRESENT == 1u64) by (compute_only);
    assert(r & 0x000F_FFFF_FFFF_F000u64 == child & 0x000F_FFFF_FFFF_F000u64 && r & !0x000F_FFFF_FFFF_F000u64 == flags & !0x000F_FFFF_FFFF_F000u64 && flags & 1u64 != 0 ==> r & 1u64 != 0) by (bit_vector);
}

proof fn lemma_intermediate_flags()
    ensures (PRESENT | WRITABLE | USER) & PRESENT != 0,
{
    assert((PRESENT | WRITABLE | USER) & PRESENT != 0) by (compute_only);
}

proof fn lemma_ent_missing(a: AddressSpace, t: u64, i: int)
    requires !a.in_dom(t),
    ensures a.nxt(t, i) is None, a.ent(t, i) == 0,
{
    assert(0u64 & PRESENT == 0) by (compute_only);
}

/// Everything `descend` promises about the state change `old -> new` hooking `child` under entry `(table, idx)`.
pub open spec fn desc_post(old: AddressSpace, new: AddressSpace, table: u64, idx: int, child: u64) -> bool {
    &&& new.wf()
    &&& new.root_s() == old.root_s()
    &&& new.nf() >= old.nf()
    &&& new.nf() <= old.nf() + 4096
    &&& forall|p0: Seq<int>| p0.len() <= 2 && old.nd(p0) == Some(table) ==> (
        new.nd(p0.push(idx)) == Some(child)
        && (forall|p: Seq<int>| p.len() <= 3 && p != p0.push(idx) ==> new.nd(p) == old.nd(p)))
    &&& forall|t: u64, i: int| (t != table || i != idx) && old.in_dom(t) ==> #[trigger] new.ent(t, i) == old.ent(t, i)
    &&& forall|t: u64| old.in_dom(t) ==> new.in_dom(t)
    &&& forall|t: u64| new.in_dom(t) ==> (old.in_dom(t) || t == old.nf())
    &&& new.in_dom(child)
    &&& (old.nxt(table, idx) is Some ==> new == old)
    &&& (old.nxt(table, idx) is Some ==> child == old.nxt(table, idx)->Some_0)
    &&& (old.in_dom(child) <==> old.nxt(table, idx) is Some)
    &&& forall|t: u64, i: int| !old.in_dom(t) && new.in_dom(t) ==> #[trigger] new.ent(t, i) == 0
}

impl AddressSpace {
    fn step(&self, table: u64, idx: usize) -> (r: Option<u64>)
        requires idx < ENTRIES,
        ensures r == self.nxt(table, idx as int),
    {
        let e = match self.tables.get(&table) {
            Some(t) => t[idx],
            None => {
                proof { lemma_ent_missing(*self, table, idx as int); }
                return None;
            },
        };
        if pte_present(e) { Some(pte_addr(e)) } else { None }
    }

    pub fn translate(&self, vaddr: u64) -> (r: Option<(u64, u64)>)
        ensures r == self.translate_spec(vaddr),
    {
        if !is_canonical(vaddr) {
            return None;
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        proof {
            lemma_nd_unfold(*self, i4 as int, i3 as int, i2 as int);
            assert(Self::idx4(vaddr) =~= seq![i4 as int, i3 as int, i2 as int]);
        }
        let pdpt = match self.step(self.root, i4) {
            Some(x) => x,
            None => return None,
        };
        let pd = match self.step(pdpt, i3) {
            Some(x) => x,
            None => return None,
        };
        let pt = match self.step(pd, i2) {
            Some(x) => x,
            None => return None,
        };
        let leaf = match self.tables.get(&pt) {
            Some(t) => t[i1],
            None => {
                proof { lemma_ent_missing(*self, pt, i1 as int); }
                return None;
            },
        };
        proof {
            assert(self.nd(Self::idx4(vaddr)) == Some(pt));
            assert(leaf == self.ent(pt, i1 as int));
        }
        if pte_present(leaf) { Some((pte_addr(leaf) | page_offset(vaddr), pte_flags(leaf))) } else { None }
    }

    fn descend(&mut self, table: u64, idx: usize) -> (child: u64)
        requires
            old(self).wf(),
            idx < ENTRIES,
            old(self).nf() + 4096 <= 4503599627370496u64,
            exists|p0: Seq<int>| p0.len() <= 2 && old(self).nd(p0) == Some(table),
        ensures
            desc_post(*old(self), *final(self), table, idx as int, child),
    {
        let entry = match self.tables.get(&table) {
            Some(t) => t[idx],
            None => 0,
        };
        proof {
            let p0 = choose|p0: Seq<int>| p0.len() <= 2 && old(self).nd(p0) == Some(table);
            lemma_nd_in_dom_le2(*old(self), p0);
            assert(self.in_dom(table));
            assert(entry == self.ent(table, idx as int));
        }
        if pte_present(entry) {
            proof {
                assert(self.nxt(table, idx as int) is Some);
                let p0 = choose|p0: Seq<int>| p0.len() <= 2 && old(self).nd(p0) == Some(table);
                assert(0 <= idx < 512);
                assert(self.in_dom(self.nxt(table, idx as int)->Some_0));
                assert(self.nxt(table, idx as int)->Some_0 == entry & PHYS_MASK);
                assert forall|p0: Seq<int>| p0.len() <= 2 && old(self).nd(p0) == Some(table)
                    implies (self.nd(p0.push(idx as int)) == Some(entry & PHYS_MASK)) by {
                    lemma_nd_push(*self, p0, idx as int);
                }
            }
            pte_addr(entry)
        } else {
            let ghost before = *self;
            let child = self.alloc_table();
            let ghost mid = *self;
            // Intermediate entries permit user + write; the LEAF flags decide the actual page rights.
            if let Some(t) = self.tables.get_mut(&table) {
                t[idx] = make_pte(child, PRESENT | WRITABLE | USER);
            }
            proof {
                let p0 = choose|p0: Seq<int>| p0.len() <= 2 && before.nd(p0) == Some(table);
                assert(before.nxt(table, idx as int) is None);
                assert(child == before.nf());
                lemma_intermediate_flags();
                assert(self.tables@.dom() == mid.tables@.dom());
                assert(forall|k: u64| k != table && mid.tables@.contains_key(k) ==> self.tables@[k] == mid.tables@[k]);
                lemma_pte_present_addr(self.ent(table, idx as int), child, PRESENT | WRITABLE | USER);
                assert(child != table);
                assert forall|i: int| #[trigger] self.ent(child, i) == 0 by {
                    assert(mid.ent(child, i) == 0);
                    assert(self.tables@[child] == mid.tables@[child]);
                }
                assert forall|t: u64, i: int| !before.in_dom(t) && self.in_dom(t) implies self.ent(t, i) == 0 by {
                    assert(mid.in_dom(t));
                    assert(t == child);
                }
                lemma_wf_after_hook(before, *self, table, idx as int, child, p0);
                assert forall|q0: Seq<int>| q0.len() <= 2 && before.nd(q0) == Some(table)
                    implies (self.nd(q0.push(idx as int)) == Some(child)
                        && (forall|p: Seq<int>| p.len() <= 3 && p != q0.push(idx as int) ==> self.nd(p) == before.nd(p))) by {
                    lemma_nd_after_hook(before, *self, table, idx as int, child, q0, q0.push(idx as int));
                    assert forall|p: Seq<int>| p.len() <= 3 && p != q0.push(idx as int) implies self.nd(p) == before.nd(p) by {
                        lemma_nd_after_hook(before, *self, table, idx as int, child, q0, p);
                    }
                }
            }
            child
        }
    }
}


/// Two canonical addresses with the same table path and the same leaf index lie on the same page.
proof fn lemma_idx_page(v: u64, w: u64)
    requires
        AddressSpace::canon(v),
        AddressSpace::canon(w),
        AddressSpace::idx4(v) =~= AddressSpace::idx4(w),
        (v >> 12) & 0x1FF == (w >> 12) & 0x1FF,
    ensures
        v >> 12 == w >> 12,
{
    assert(((v >> 39) & 0x1FF) as int == ((w >> 39) & 0x1FF) as int);
    assert(((v >> 30) & 0x1FF) as int == ((w >> 30) & 0x1FF) as int);
    assert(((v >> 21) & 0x1FF) as int == ((w >> 21) & 0x1FF) as int);
    assert((v >> 47 == 0 || v >> 47 == 0x1_FFFFu64) && (w >> 47 == 0 || w >> 47 == 0x1_FFFFu64)
        && ((v >> 39) & 0x1FF) == ((w >> 39) & 0x1FF) && ((v >> 30) & 0x1FF) == ((w >> 30) & 0x1FF)
        && ((v >> 21) & 0x1FF) == ((w >> 21) & 0x1FF) && ((v >> 12) & 0x1FF) == ((w >> 12) & 0x1FF)
        ==> v >> 12 == w >> 12) by (bit_vector);
}

proof fn lemma_pte_leaf(e: u64, paddr: u64, f: u64)
    requires
        e & PHYS_MASK == paddr & PHYS_MASK,
        e & !PHYS_MASK == f & !PHYS_MASK,
        f & PRESENT != 0,
    ensures
        e & PRESENT != 0,
{
    assert(PHYS_MASK == 0x000F_FFFF_FFFF_F000u64);
    assert(PRESENT == 1u64) by (compute_only);
    assert(e & !0x000F_FFFF_FFFF_F000u64 == f & !0x000F_FFFF_FFFF_F000u64 && f & 1u64 != 0 ==> e & 1u64 != 0) by (bit_vector);
}

/// Rewriting one entry of a table that is a depth-3 node (a leaf PT) changes no node of depth <= 3.
proof fn lemma_nd_leaf_write(old: AddressSpace, new: AddressSpace, p3: Seq<int>, pt: u64, i: int, p: Seq<int>)
    requires
        old.wf(),
        p3.len() == 3,
        old.nd(p3) == Some(pt),
        new.root_s() == old.root_s(),
        forall|t: u64, j: int| (t != pt || j != i) ==> #[trigger] new.ent(t, j) == old.ent(t, j),
        p.len() <= 3,
    ensures
        new.nd(p) == old.nd(p),
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        lemma_nd_leaf_write(old, new, p3, pt, i, q);
        if old.nd(q) is Some {
            let t2 = old.nd(q)->Some_0;
            assert(t2 != pt) by {
                if t2 == pt { assert(q =~= p3); }
            }
            assert(new.ent(t2, p.last()) == old.ent(t2, p.last()));
        }
    }
}

proof fn lemma_wf_after_leaf(old: AddressSpace, new: AddressSpace, p3: Seq<int>, pt: u64, i: int)
    requires
        old.wf(),
        p3.len() == 3,
        old.nd(p3) == Some(pt),
        new.root_s() == old.root_s(),
        new.nf() == old.nf(),
        forall|t: u64| new.in_dom(t) <==> old.in_dom(t),
        forall|t: u64, j: int| (t != pt || j != i) ==> #[trigger] new.ent(t, j) == old.ent(t, j),
        forall|p: Seq<int>| p.len() <= 3 ==> #[trigger] new.nd(p) == old.nd(p),
    ensures
        new.wf(),
{
    assert(old.in_dom(old.root_s()));
    assert(new.in_dom(new.root_s()));
    assert(new.tables@.contains_key(new.root));
    assert forall|k: u64| new.tables@.contains_key(k) implies k < new.next_frame by {
        assert(new.in_dom(k));
        assert(old.in_dom(k));
        assert(k < old.nf());
    }
    assert forall|p: Seq<int>, j: int|
        p.len() <= 2 && #[trigger] new.nd(p) is Some && 0 <= j < 512 && #[trigger] new.nxt(new.nd(p)->Some_0, j) is Some
        implies new.in_dom(new.nxt(new.nd(p)->Some_0, j)->Some_0) by {
        assert(new.nd(p) == old.nd(p));
        let t = old.nd(p)->Some_0;
        assert(t != pt) by { if t == pt { assert(p =~= p3); } }
        assert(new.ent(t, j) == old.ent(t, j));
        assert(old.nxt(t, j) is Some);
    }
    assert forall|p: Seq<int>, q: Seq<int>|
        p.len() <= 3 && q.len() <= 3 && #[trigger] new.nd(p) is Some && new.nd(p) == #[trigger] new.nd(q)
        implies p == q by {
        assert(new.nd(p) == old.nd(p));
        assert(new.nd(q) == old.nd(q));
    }
    assert(new.next_frame % 4096 == 0);
    assert(new.wf());
}

/// `(t, i)` is one of the four entries `map` writes on the way to `v`: (root, i4), (pdpt, i3), (pd, i2), (pt, i1).
spec fn is_exc(a: AddressSpace, v: u64, t: u64, i: int) -> bool {
    (exists|k: int| 0 <= k < 3 && a.nd(AddressSpace::idx4(v).take(k)) == Some(t) && i == #[trigger] AddressSpace::idx4(v)[k])
        || (a.nd(AddressSpace::idx4(v)) == Some(t) && i == ((v >> 12) & 0x1FF) as int)
}


/// A depth-3 node's table is not the table of any shallower node.
proof fn lemma_len3_not_shallow(a: AddressSpace, p3: Seq<int>, t: u64, k: int)
    requires a.wf(), p3.len() == 3, a.nd(p3) == Some(t), 0 <= k < 3,
    ensures a.nd(p3.take(k)) != Some(t),
{
    if a.nd(p3.take(k)) == Some(t) {
        assert(p3.take(k) == p3);
        assert(p3.take(k).len() == k);
    }
}

proof fn lemma_not_exc_len3(a: AddressSpace, v: u64, t: u64, i: int, pw: Seq<int>)
    requires
        a.wf(),
        pw.len() == 3,
        a.nd(pw) == Some(t),
        pw != AddressSpace::idx4(v),
    ensures
        !is_exc(a, v, t, i),
{
    let p3 = AddressSpace::idx4(v);
    assert(p3.len() == 3);
    assert forall|k: int| 0 <= k < 3 implies a.nd(p3.take(k)) != Some(t) by {
        assert(p3.take(k).len() == k);
        if a.nd(p3.take(k)) == Some(t) { assert(p3.take(k) == pw); }
    }
    if a.nd(p3) == Some(t) { assert(p3 == pw); }
}

proof fn lemma_not_exc_leaf(a: AddressSpace, v: u64, pt: u64, i: int)
    requires
        a.wf(),
        a.nd(AddressSpace::idx4(v)) == Some(pt),
        i != ((v >> 12) & 0x1FF) as int,
    ensures
        !is_exc(a, v, pt, i),
{
    let p3 = AddressSpace::idx4(v);
    assert(p3.len() == 3);
    assert forall|k: int| 0 <= k < 3 implies a.nd(p3.take(k)) != Some(pt) by {
        lemma_len3_not_shallow(a, p3, pt, k);
    }
}

proof fn lemma_map_sep(s0: AddressSpace, s4: AddressSpace, v: u64, w: u64, pt: u64)
    requires
        s0.wf(),
        s4.wf(),
        AddressSpace::canon(v),
        w >> 12 != v >> 12,
        s4.nd(AddressSpace::idx4(v)) == Some(pt),
        forall|p: Seq<int>| p.len() <= 3 && p != AddressSpace::idx4(v).take(1) && p != AddressSpace::idx4(v).take(2) && p != AddressSpace::idx4(v)
            ==> #[trigger] s4.nd(p) == s0.nd(p),
        forall|t: u64, i: int| s0.in_dom(t) && !is_exc(s4, v, t, i) ==> #[trigger] s4.ent(t, i) == s0.ent(t, i),
        forall|t: u64, i: int| !s0.in_dom(t) && s4.in_dom(t) && !is_exc(s4, v, t, i) ==> #[trigger] s4.ent(t, i) == 0,
        s0.nd(AddressSpace::idx4(v)) is Some ==> s0.nd(AddressSpace::idx4(v)) == Some(pt),
        s0.in_dom(pt) ==> s0.nd(AddressSpace::idx4(v)) is Some,
    ensures
        s4.translate_spec(w) == s0.translate_spec(w),
{
    if AddressSpace::canon(w) {
        let pw = AddressSpace::idx4(w);
        let p3 = AddressSpace::idx4(v);
        let i1w = ((w >> 12) & 0x1FF) as int;
        assert(pw.len() == 3 && p3.len() == 3);
        assert(0u64 & PRESENT == 0) by (compute_only);
        if pw == p3 {
            assert(i1w != ((v >> 12) & 0x1FF) as int) by {
                if i1w == ((v >> 12) & 0x1FF) as int { lemma_idx_page(v, w); }
            }
            lemma_not_exc_leaf(s4, v, pt, i1w);
            lemma_nd_in_dom(s4, p3);
            if s0.in_dom(pt) {
                assert(s0.nd(p3) == Some(pt));
                assert(s4.ent(pt, i1w) == s0.ent(pt, i1w));
            } else {
                assert(s4.ent(pt, i1w) == 0);
                if s0.nd(p3) is Some {
                    assert(s0.nd(p3) == Some(pt));
                    lemma_nd_in_dom(s0, p3);
                }
                assert(s0.nd(p3) is None);
            }
        } else {
            assert(pw != p3.take(1) && pw != p3.take(2));
            assert(s4.nd(pw) == s0.nd(pw));
            if s0.nd(pw) is Some {
                let t = s0.nd(pw)->Some_0;
                lemma_nd_in_dom(s0, pw);
                lemma_not_exc_len3(s4, v, t, i1w, pw);
                assert(s4.ent(t, i1w) == s0.ent(t, i1w));
            }
        }
    }
}


/// The paths the three descends build for address `v`.
spec fn pth(v: u64, k: int) -> Seq<int> {
    AddressSpace::idx4(v).take(k)
}

/// If the full path already existed, the three descends changed nothing.
proof fn lemma_chain_existing(s0: AddressSpace, s1: AddressSpace, s2: AddressSpace, s3: AddressSpace, v: u64, pdpt: u64, pd: u64, pt: u64)
    requires
        s0.wf(),
        desc_post(s0, s1, s0.root_s(), ((v >> 39) & 0x1FF) as int, pdpt),
        desc_post(s1, s2, pdpt, ((v >> 30) & 0x1FF) as int, pd),
        desc_post(s2, s3, pd, ((v >> 21) & 0x1FF) as int, pt),
    ensures
        s0.nd(AddressSpace::idx4(v)) is Some ==> (s3 == s0 && s0.nd(AddressSpace::idx4(v)) == Some(pt)),
        s0.in_dom(pt) ==> (s3 == s0 && s0.nd(AddressSpace::idx4(v)) == Some(pt)),
{
    let i4 = ((v >> 39) & 0x1FF) as int;
    let i3 = ((v >> 30) & 0x1FF) as int;
    let i2 = ((v >> 21) & 0x1FF) as int;
    let p3 = AddressSpace::idx4(v);
    let p1 = seq![i4];
    let p2 = seq![i4, i3];
    assert(seq![].push(i4) =~= p1);
    assert(p1.push(i3) =~= p2);
    assert(p2.push(i2) =~= p3);
    lemma_nd_unfold(s0, i4, i3, i2);
    lemma_nd_unfold(s1, i4, i3, i2);
    lemma_nd_unfold(s2, i4, i3, i2);
    lemma_nd_unfold(s3, i4, i3, i2);
    assert(0u64 & PRESENT == 0) by (compute_only);
    assert(s1.nd(p1) == Some(pdpt));
    assert(s2.nd(p2) == Some(pd));
    assert(s3.nd(p3) == Some(pt));
    assert(s2.nd(p1) == s1.nd(p1));
    if s0.nd(p3) is Some {
        assert(s0.nd(p2) is Some);
        assert(s0.nd(p1) is Some);
        assert(s0.nxt(s0.root_s(), i4) is Some);
        assert(s1 == s0);
        assert(s1.nd(p2) == s0.nd(p2));
        assert(s1.nxt(pdpt, i3) is Some);
        assert(s2 == s1);
        assert(s2.nxt(pd, i2) is Some);
        assert(s3 == s2);
    }
    if s0.in_dom(pt) {
        assert(s1.in_dom(pt) && s2.in_dom(pt));
        assert(s2.nxt(pd, i2) is Some);
        assert(s3 == s2);
        if s1.nxt(pdpt, i3) is None {
            assert(!s1.in_dom(pd));
            assert(s2.ent(pd, i2) == 0);
            assert(false);
        }
        assert(s2 == s1);
        if s0.nxt(s0.root_s(), i4) is None {
            assert(!s0.in_dom(pdpt));
            assert(s1.ent(pdpt, i3) == 0);
            assert(false);
        }
        assert(s1 == s0);
        assert(s0.nd(p3) == Some(pt));
    }
}

/// Entry-level summary of the three descends: only the three hooked entries differ, new tables start zeroed.
proof fn lemma_chain_ents(s0: AddressSpace, s1: AddressSpace, s2: AddressSpace, s3: AddressSpace, v: u64, pdpt: u64, pd: u64, pt: u64, t: u64, i: int)
    requires
        s0.wf(),
        desc_post(s0, s1, s0.root_s(), ((v >> 39) & 0x1FF) as int, pdpt),
        desc_post(s1, s2, pdpt, ((v >> 30) & 0x1FF) as int, pd),
        desc_post(s2, s3, pd, ((v >> 21) & 0x1FF) as int, pt),
        t != s0.root_s() || i != ((v >> 39) & 0x1FF) as int,
        t != pdpt || i != ((v >> 30) & 0x1FF) as int,
        t != pd || i != ((v >> 21) & 0x1FF) as int,
    ensures
        s0.in_dom(t) ==> (s3.in_dom(t) && s3.ent(t, i) == s0.ent(t, i)),
        (!s0.in_dom(t) && s3.in_dom(t)) ==> s3.ent(t, i) == 0,
{
    if s0.in_dom(t) {
        assert(s1.in_dom(t) && s2.in_dom(t) && s3.in_dom(t));
        assert(s1.ent(t, i) == s0.ent(t, i));
        assert(s2.ent(t, i) == s1.ent(t, i));
        assert(s3.ent(t, i) == s2.ent(t, i));
    }
    if !s0.in_dom(t) && s3.in_dom(t) {
        if s1.in_dom(t) {
            assert(s1.ent(t, i) == 0);
            assert(s2.ent(t, i) == s1.ent(t, i));
            assert(s3.ent(t, i) == s2.ent(t, i));
        } else if s2.in_dom(t) {
            assert(s2.ent(t, i) == 0);
            assert(s3.ent(t, i) == s2.ent(t, i));
        } else {
            assert(s3.ent(t, i) == 0);
        }
    }
}

/// Node-level summary of the three descends.
proof fn lemma_chain_nodes(s0: AddressSpace, s1: AddressSpace, s2: AddressSpace, s3: AddressSpace, v: u64, pdpt: u64, pd: u64, pt: u64)
    requires
        s0.wf(),
        desc_post(s0, s1, s0.root_s(), ((v >> 39) & 0x1FF) as int, pdpt),
        desc_post(s1, s2, pdpt, ((v >> 30) & 0x1FF) as int, pd),
        desc_post(s2, s3, pd, ((v >> 21) & 0x1FF) as int, pt),
    ensures
        s3.nd(AddressSpace::idx4(v)) == Some(pt),
        s3.nd(pth(v, 2)) == Some(pd),
        s3.nd(pth(v, 1)) == Some(pdpt),
        forall|p: Seq<int>| p.len() <= 3 && p != pth(v, 1) && p != pth(v, 2) && p != AddressSpace::idx4(v) ==> #[trigger] s3.nd(p) == s0.nd(p),
{
    let i4 = ((v >> 39) & 0x1FF) as int;
    let i3 = ((v >> 30) & 0x1FF) as int;
    let i2 = ((v >> 21) & 0x1FF) as int;
    let p3 = AddressSpace::idx4(v);
    let p1 = seq![i4];
    let p2 = seq![i4, i3];
    assert(seq![].push(i4) =~= p1);
    assert(p1.push(i3) =~= p2);
    assert(p2.push(i2) =~= p3);
    assert(pth(v, 1) =~= p1);
    assert(pth(v, 2) =~= p2);
    lemma_nd_unfold(s0, i4, i3, i2);
    lemma_nd_unfold(s1, i4, i3, i2);
    lemma_nd_unfold(s2, i4, i3, i2);
    assert(s1.nd(p1) == Some(pdpt));
    assert(s2.nd(p2) == Some(pd));
    assert(s3.nd(p3) == Some(pt));
    assert(s2.nd(p1) == s1.nd(p1));
    assert(s3.nd(p2) == s2.nd(p2));
    assert(s3.nd(p1) == s2.nd(p1));
    assert forall|p: Seq<int>| p.len() <= 3 && p != p1 && p != p2 && p != p3 implies #[trigger] s3.nd(p) == s0.nd(p) by {
        assert(s3.nd(p) == s2.nd(p));
        assert(s2.nd(p) == s1.nd(p));
        assert(s1.nd(p) == s0.nd(p));
    }
}

proof fn lemma_not_exc_conj(a: AddressSpace, v: u64, t: u64, i: int, root: u64, pdpt: u64, pd: u64, pt: u64)
    requires
        !is_exc(a, v, t, i),
        a.nd(seq![]) == Some(root),
        a.nd(pth(v, 1)) == Some(pdpt),
        a.nd(pth(v, 2)) == Some(pd),
        a.nd(AddressSpace::idx4(v)) == Some(pt),
        pth(v, 0) =~= seq![],
    ensures
        t != root || i != AddressSpace::idx4(v)[0],
        t != pdpt || i != AddressSpace::idx4(v)[1],
        t != pd || i != AddressSpace::idx4(v)[2],
        t != pt || i != ((v >> 12) & 0x1FF) as int,
{
    assert(a.nd(AddressSpace::idx4(v).take(0)) == Some(root));
    assert(a.nd(AddressSpace::idx4(v).take(1)) == Some(pdpt));
    assert(a.nd(AddressSpace::idx4(v).take(2)) == Some(pd));
}

proof fn lemma_map_leaf(
    s3: AddressSpace, s4: AddressSpace, v: u64, paddr: u64, flags: u64, pt: u64,
)
    requires
        s3.wf(),
        AddressSpace::canon(v),
        v & 0xFFF == 0,
        s3.nd(AddressSpace::idx4(v)) == Some(pt),
        s4.root_s() == s3.root_s(),
        s4.nf() == s3.nf(),
        forall|t: u64| s4.in_dom(t) <==> s3.in_dom(t),
        forall|t: u64, j: int| (t != pt || j != ((v >> 12) & 0x1FF) as int) ==> #[trigger] s4.ent(t, j) == s3.ent(t, j),
        s4.ent(pt, ((v >> 12) & 0x1FF) as int) & PHYS_MASK == paddr & PHYS_MASK,
        s4.ent(pt, ((v >> 12) & 0x1FF) as int) & !PHYS_MASK == (flags | PRESENT) & !PHYS_MASK,
    ensures
        s4.wf(),
        forall|p: Seq<int>| p.len() <= 3 ==> #[trigger] s4.nd(p) == s3.nd(p),
        s4.translate_spec(v) == Some((paddr & PHYS_MASK, (flags | PRESENT) & !PHYS_MASK)),
{
    let i1 = ((v >> 12) & 0x1FF) as int;
    let p3 = AddressSpace::idx4(v);
    assert(p3.len() == 3);
    lemma_nd_in_dom(s3, p3);
    assert forall|p: Seq<int>| p.len() <= 3 implies #[trigger] s4.nd(p) == s3.nd(p) by {
        lemma_nd_leaf_write(s3, s4, p3, pt, i1, p);
    }
    lemma_wf_after_leaf(s3, s4, p3, pt, i1);
    let e = s4.ent(pt, i1);
    assert(PRESENT == 1u64) by (compute_only);
    assert((flags | 1u64) & 1u64 != 0) by (bit_vector);
    assert((flags | PRESENT) & PRESENT != 0);
    lemma_pte_leaf(e, paddr, flags | PRESENT);
    assert(((e & PHYS_MASK) | (v & 0xFFF)) == e & PHYS_MASK) by (bit_vector) requires v & 0xFFFu64 == 0;
    assert(s4.nd(p3) == Some(pt));
}

proof fn lemma_map_ents(
    s0: AddressSpace, s1: AddressSpace, s2: AddressSpace, s3: AddressSpace, s4: AddressSpace,
    v: u64, pdpt: u64, pd: u64, pt: u64,
)
    requires
        s0.wf(),
        s4.wf(),
        desc_post(s0, s1, s0.root_s(), ((v >> 39) & 0x1FF) as int, pdpt),
        desc_post(s1, s2, pdpt, ((v >> 30) & 0x1FF) as int, pd),
        desc_post(s2, s3, pd, ((v >> 21) & 0x1FF) as int, pt),
        s4.root_s() == s0.root_s(),
        s4.nd(seq![]) == Some(s0.root_s()),
        s4.nd(pth(v, 1)) == Some(pdpt),
        s4.nd(pth(v, 2)) == Some(pd),
        s4.nd(AddressSpace::idx4(v)) == Some(pt),
        forall|t: u64| s4.in_dom(t) <==> s3.in_dom(t),
        forall|t: u64, j: int| (t != pt || j != ((v >> 12) & 0x1FF) as int) ==> #[trigger] s4.ent(t, j) == s3.ent(t, j),
    ensures
        forall|t: u64, i: int| s0.in_dom(t) && !is_exc(s4, v, t, i) ==> #[trigger] s4.ent(t, i) == s0.ent(t, i),
        forall|t: u64, i: int| !s0.in_dom(t) && s4.in_dom(t) && !is_exc(s4, v, t, i) ==> #[trigger] s4.ent(t, i) == 0,
{
    let i4 = ((v >> 39) & 0x1FF) as int;
    let i3 = ((v >> 30) & 0x1FF) as int;
    let i2 = ((v >> 21) & 0x1FF) as int;
    let p3 = AddressSpace::idx4(v);
    assert(p3.len() == 3);
    assert(p3[0] == i4 && p3[1] == i3 && p3[2] == i2);
    assert(pth(v, 0) =~= seq![]);
    assert forall|t: u64, i: int| s0.in_dom(t) && !is_exc(s4, v, t, i) implies #[trigger] s4.ent(t, i) == s0.ent(t, i) by {
        lemma_not_exc_conj(s4, v, t, i, s0.root_s(), pdpt, pd, pt);
        lemma_chain_ents(s0, s1, s2, s3, v, pdpt, pd, pt, t, i);
    }
    assert forall|t: u64, i: int| !s0.in_dom(t) && s4.in_dom(t) && !is_exc(s4, v, t, i) implies #[trigger] s4.ent(t, i) == 0 by {
        lemma_not_exc_conj(s4, v, t, i, s0.root_s(), pdpt, pd, pt);
        lemma_chain_ents(s0, s1, s2, s3, v, pdpt, pd, pt, t, i);
    }
}

proof fn lemma_map_finish(
    s0: AddressSpace, s1: AddressSpace, s2: AddressSpace, s3: AddressSpace, s4: AddressSpace,
    v: u64, paddr: u64, flags: u64, pdpt: u64, pd: u64, pt: u64,
)
    requires
        s0.wf(),
        AddressSpace::canon(v),
        v & 0xFFF == 0,
        desc_post(s0, s1, s0.root_s(), ((v >> 39) & 0x1FF) as int, pdpt),
        desc_post(s1, s2, pdpt, ((v >> 30) & 0x1FF) as int, pd),
        desc_post(s2, s3, pd, ((v >> 21) & 0x1FF) as int, pt),
        s4.root_s() == s3.root_s(),
        s4.nf() == s3.nf(),
        forall|t: u64| s4.in_dom(t) <==> s3.in_dom(t),
        forall|t: u64, j: int| (t != pt || j != ((v >> 12) & 0x1FF) as int) ==> #[trigger] s4.ent(t, j) == s3.ent(t, j),
        s4.ent(pt, ((v >> 12) & 0x1FF) as int) & PHYS_MASK == paddr & PHYS_MASK,
        s4.ent(pt, ((v >> 12) & 0x1FF) as int) & !PHYS_MASK == (flags | PRESENT) & !PHYS_MASK,
    ensures
        s4.wf(),
        s4.translate_spec(v) == Some((paddr & PHYS_MASK, (flags | PRESENT) & !PHYS_MASK)),
        forall|w: u64| w >> 12 != v >> 12 ==> s4.translate_spec(w) == s0.translate_spec(w),
{
    let i4 = ((v >> 39) & 0x1FF) as int;
    let i3 = ((v >> 30) & 0x1FF) as int;
    let i2 = ((v >> 21) & 0x1FF) as int;
    let p3 = AddressSpace::idx4(v);
    lemma_chain_nodes(s0, s1, s2, s3, v, pdpt, pd, pt);
    lemma_chain_existing(s0, s1, s2, s3, v, pdpt, pd, pt);
    assert(s3.wf());
    lemma_map_leaf(s3, s4, v, paddr, flags, pt);
    lemma_nd_unfold(s4, i4, i3, i2);
    assert(s4.nd(seq![]) == Some(s4.root_s()));
    assert(s4.root_s() == s0.root_s());
    assert(s4.nd(pth(v, 1)) == Some(pdpt));
    assert(s4.nd(pth(v, 2)) == Some(pd));
    assert(s4.nd(p3) == Some(pt));
    lemma_map_ents(s0, s1, s2, s3, s4, v, pdpt, pd, pt);
    assert forall|w: u64| w >> 12 != v >> 12 implies s4.translate_spec(w) == s0.translate_spec(w) by {
        lemma_map_sep(s0, s4, v, w, pt);
    }
}

impl AddressSpace {
    pub fn map(&mut self, vaddr: u64, paddr: u64, flags: u64) -> (r: Result<(), MapError>)
        requires
            old(self).wf(),
            old(self).nf() + 3 * 4096 <= 4503599627370496u64,
        ensures
            final(self).wf(),
            !Self::canon(vaddr) ==> (r == Err::<(), MapError>(MapError::NonCanonical) && *final(self) == *old(self)),
            (Self::canon(vaddr) && vaddr & 0xFFF != 0) ==> (r == Err::<(), MapError>(MapError::Unaligned) && *final(self) == *old(self)),
            (Self::canon(vaddr) && vaddr & 0xFFF == 0) ==> (
                r is Ok
                && final(self).translate_spec(vaddr) == Some((paddr & PHYS_MASK, (flags | PRESENT) & !PHYS_MASK))
                && (forall|w: u64| w >> 12 != vaddr >> 12 ==> final(self).translate_spec(w) == old(self).translate_spec(w))),
    {
        if !is_canonical(vaddr) {
            return Err(MapError::NonCanonical);
        }
        if vaddr & 0xFFF != 0 {
            return Err(MapError::Unaligned);
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        let ghost s0 = *self;
        proof {
            lemma_nd_unfold(s0, i4 as int, i3 as int, i2 as int);
            assert(s0.nd(seq![]) == Some(s0.root_s()));
        }
        let pdpt = self.descend(self.root, i4);
        let ghost s1 = *self;
        proof { lemma_nd_unfold(s1, i4 as int, i3 as int, i2 as int); }
        let pd = self.descend(pdpt, i3);
        let ghost s2 = *self;
        proof { lemma_nd_unfold(s2, i4 as int, i3 as int, i2 as int); }
        let pt = self.descend(pd, i2);
        let ghost s3 = *self;
        if let Some(t) = self.tables.get_mut(&pt) {
            t[i1] = make_pte(paddr, flags | PRESENT);
        }
        proof {
            lemma_map_finish(s0, s1, s2, s3, *self, vaddr, paddr, flags, pdpt, pd, pt);
        }
        Ok(())
    }
}


impl AddressSpace {
    pub fn unmap(&mut self, vaddr: u64) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nf() == old(self).nf(),
            r == (old(self).translate_spec(vaddr) is Some),
            final(self).translate_spec(vaddr) is None,
            forall|w: u64| w >> 12 != vaddr >> 12 ==> final(self).translate_spec(w) == old(self).translate_spec(w),
    {
        if !is_canonical(vaddr) {
            return false;
        }
        let (i4, i3, i2, i1) = indices(vaddr);
        proof {
            lemma_nd_unfold(*self, i4 as int, i3 as int, i2 as int);
            assert(Self::idx4(vaddr) =~= seq![i4 as int, i3 as int, i2 as int]);
        }
        let pdpt = match self.step(self.root, i4) {
            Some(x) => x,
            None => return false,
        };
        let pd = match self.step(pdpt, i3) {
            Some(x) => x,
            None => return false,
        };
        let pt = match self.step(pd, i2) {
            Some(x) => x,
            None => return false,
        };
        let ghost s0 = *self;
        proof {
            let p3 = Self::idx4(vaddr);
            assert(s0.nd(p3) == Some(pt));
            lemma_nd_in_dom(s0, p3);
        }
        let Some(table) = self.tables.get_mut(&pt) else { return false };
        let was_present = pte_present(table[i1]);
        table[i1] = 0;
        proof {
            let p3 = Self::idx4(vaddr);
            let i1i = i1 as int;
            assert(0u64 & PRESENT == 0) by (compute_only);
            assert(self.tables@.dom() == s0.tables@.dom());
            assert(forall|k: u64| k != pt && s0.tables@.contains_key(k) ==> self.tables@[k] == s0.tables@[k]);
            assert(self.ent(pt, i1i) == 0);
            assert forall|p: Seq<int>| p.len() <= 3 implies #[trigger] self.nd(p) == s0.nd(p) by {
                lemma_nd_leaf_write(s0, *self, p3, pt, i1i, p);
            }
            lemma_wf_after_leaf(s0, *self, p3, pt, i1i);
            assert(self.nd(p3) == Some(pt));
            assert(self.translate_spec(vaddr) is None);
            assert forall|w: u64| w >> 12 != vaddr >> 12 implies self.translate_spec(w) == s0.translate_spec(w) by {
                if Self::canon(w) {
                    let pw = Self::idx4(w);
                    let i1w = ((w >> 12) & 0x1FF) as int;
                    assert(self.nd(pw) == s0.nd(pw));
                    if s0.nd(pw) is Some {
                        let t = s0.nd(pw)->Some_0;
                        if t == pt {
                            assert(pw =~= p3);
                            assert(i1w != i1i) by { if i1w == i1i { lemma_idx_page(vaddr, w); } }
                        }
                        assert(self.ent(t, i1w) == s0.ent(t, i1w));
                    }
                }
            }
        }
        was_present
    }

    pub fn is_writable(&self, vaddr: u64) -> (r: bool)
        ensures r == (self.translate_spec(vaddr) is Some && self.translate_spec(vaddr)->Some_0.1 & WRITABLE != 0),
    {
        match self.translate(vaddr) {
            Some((_, f)) => f & WRITABLE != 0,
            None => false,
        }
    }

    pub fn is_executable(&self, vaddr: u64) -> (r: bool)
        ensures r == (self.translate_spec(vaddr) is Some && self.translate_spec(vaddr)->Some_0.1 & NO_EXECUTE == 0),
    {
        match self.translate(vaddr) {
            Some((_, f)) => f & NO_EXECUTE == 0,
            None => false,
        }
    }
}

} // verus!
