// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Verus proof copy of `crates/synthyrion_caps/src/lib.rs` (PROOF-VERUS lane, PROOF-PATH-1).
//!
//! Every executable item below is the shipped item verbatim; ONLY specification text is added (requires /
//! ensures / invariant / decreases clauses, `proof` blocks, `assert`s, `spec fn` / `proof fn` items). The
//! gate `proofs/verus/check_identical.py` strips exactly that text and compares the rest to the shipped
//! crate token for token. The `bitflags_lite!` macro is written out at its expansion for `Rights`.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rights { bits: u32 }

impl Rights {
    pub exec const READ: Rights ensures Self::READ == Self::mk((1u32 << 0u32)) { Rights { bits: 1 << 0 } }
    pub exec const WRITE: Rights ensures Self::WRITE == Self::mk((1u32 << 1u32)) { Rights { bits: 1 << 1 } }
    pub exec const EXECUTE: Rights ensures Self::EXECUTE == Self::mk((1u32 << 2u32)) { Rights { bits: 1 << 2 } }
    pub exec const MAP: Rights ensures Self::MAP == Self::mk((1u32 << 3u32)) { Rights { bits: 1 << 3 } }
    pub exec const GRANT: Rights ensures Self::GRANT == Self::mk((1u32 << 4u32)) { Rights { bits: 1 << 4 } }
    pub exec const SIGN: Rights ensures Self::SIGN == Self::mk((1u32 << 5u32)) { Rights { bits: 1 << 5 } }
    pub exec const DECRYPT: Rights ensures Self::DECRYPT == Self::mk((1u32 << 6u32)) { Rights { bits: 1 << 6 } }
    pub exec const EMPTY: Rights ensures Self::EMPTY == Self::mk(0u32) { Rights { bits: 0 } }
    pub exec const ALL: Rights ensures Self::ALL == Self::mk(127u32) { proof { assert((0u32 | (1u32 << 0u32) | (1u32 << 1u32) | (1u32 << 2u32) | (1u32 << 3u32) | (1u32 << 4u32) | (1u32 << 5u32) | (1u32 << 6u32)) == 127u32) by (bit_vector); } Rights { bits: 0 | (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 6) } }

    pub closed spec fn all_spec() -> Rights { Rights { bits: 127u32 } }
    pub closed spec fn write_spec() -> Rights { Self::mk(1u32 << 1u32) }
    pub closed spec fn mk(bits: u32) -> Rights { Rights { bits } }
    /// Spec view of the raw bits.
    pub closed spec fn b(self) -> u32 { self.bits }
    /// Spec: every right `self` holds, `o` holds too.
    pub open spec fn subset(self, o: Rights) -> bool { self.b() & o.b() == self.b() }

    #[inline] pub const fn bits(&self) -> (r: u32)
        ensures r == self.b(),
    { self.bits }

    #[inline] pub const fn from_bits_truncate(b: u32) -> (r: Self)
        ensures
            r.b() == b & 127u32,
            r.subset(Rights::all_spec()),
    {
        proof {
            lemma_mask_subset(b);
        }
        Self { bits: b & Self::ALL.bits }
    }

    #[inline] pub const fn contains(&self, other: Self) -> (r: bool)
        ensures r == other.subset(*self),
    {
        proof { let (x, y) = (self.b(), other.b()); assert((x & y) == y <==> (y & x) == y) by (bit_vector); }
        (self.bits & other.bits) == other.bits
    }

    #[inline] pub const fn intersection(self, other: Self) -> (r: Self)
        ensures r.b() == self.b() & other.b(), r.subset(self), r.subset(other),
    {
        proof { lemma_and_subset(self.b(), other.b()); }
        Self { bits: self.bits & other.bits }
    }

    #[inline] pub const fn union(self, other: Self) -> (r: Self)
        ensures r.b() == self.b() | other.b(), self.subset(r), other.subset(r),
    {
        proof { lemma_or_superset(self.b(), other.b()); }
        Self { bits: self.bits | other.bits }
    }
}

proof fn lemma_and_subset(a: u32, b: u32)
    ensures (a & b) & a == (a & b), (a & b) & b == (a & b),
{ assert((a & b) & a == (a & b)) by (bit_vector); assert((a & b) & b == (a & b)) by (bit_vector); }

proof fn lemma_or_superset(a: u32, b: u32)
    ensures a & (a | b) == a, b & (a | b) == b,
{ assert(a & (a | b) == a) by (bit_vector); assert(b & (a | b) == b) by (bit_vector); }

proof fn lemma_mask_subset(b: u32)
    ensures (b & 127u32) & 127u32 == (b & 127u32),
{ assert((b & 127u32) & 127u32 == (b & 127u32)) by (bit_vector); }

/// `subset` is transitive: the algebra step behind "rights never amplify across a derivation chain".
pub proof fn lemma_subset_trans(a: Rights, b: Rights, c: Rights)
    requires a.subset(b), b.subset(c),
    ensures a.subset(c),
{
    let (x, y, z) = (a.b(), b.b(), c.b());
    assert(x & y == x && y & z == y ==> x & z == x) by (bit_vector);
}

/// A right absent from the parent is absent from anything `subset` of it (no bit appears from nowhere).
pub proof fn lemma_absent_stays_absent(a: Rights, p: Rights, bit: u32)
    requires a.subset(p), p.b() & bit == 0,
    ensures a.b() & bit == 0,
{
    let (x, y) = (a.b(), p.b());
    assert(x & y == x && y & bit == 0 ==> x & bit == 0) by (bit_vector);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjKind {
    Memory,
    Endpoint,
    Device,
    Vault,
    Task,
    Notification,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cap {
    kind: ObjKind,
    object: u64,
    rights: Rights,
}

impl Cap {
    pub closed spec fn k(self) -> ObjKind { self.kind }
    pub closed spec fn o(self) -> u64 { self.object }
    pub closed spec fn r(self) -> Rights { self.rights }

    pub const fn new(kind: ObjKind, object: u64, rights: Rights) -> (c: Self)
        ensures c.k() == kind, c.o() == object, c.r() == rights,
    {
        Self { kind, object, rights }
    }

    pub fn kind(&self) -> (r: ObjKind)
        ensures r == self.k(),
    {
        self.kind
    }
    pub fn object(&self) -> (r: u64)
        ensures r == self.o(),
    {
        self.object
    }
    pub fn rights(&self) -> (r: Rights)
        ensures r == self.r(),
    {
        self.rights
    }

    pub fn allows(&self, requested: Rights) -> (r: bool)
        ensures r == requested.subset(self.r()),
    {
        self.rights.contains(requested)
    }

    /// MONOTONE ATTENUATION (the core security property): the derived cap names the same object and kind,
    /// holds exactly `parent ∩ keep`, and therefore never a right the parent lacked.
    pub fn attenuate(&self, keep: Rights) -> (c: Self)
        ensures
            c.k() == self.k(),
            c.o() == self.o(),
            c.r().b() == self.r().b() & keep.b(),
            c.r().subset(self.r()),
            c.r().subset(keep),
    {
        Self { kind: self.kind, object: self.object, rights: self.rights.intersection(keep) }
    }
}

/// Attenuating twice never exceeds the original cap (the derivation chain is monotone).
pub proof fn lemma_attenuate_chain(p: Cap, k1: Rights, k2: Rights, c1: Cap, c2: Cap)
    requires
        c1.r().b() == p.r().b() & k1.b(),
        c2.r().b() == c1.r().b() & k2.b(),
    ensures
        c2.r().subset(p.r()),
{
    let (x, a, b) = (p.r().b(), k1.b(), k2.b());
    assert(((x & a) & b) & x == ((x & a) & b)) by (bit_vector);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateOp {
    VfsCreate,
    VfsUnlink,
    VfsWrite,
    CowOverwrite,
    BlockWrite,
}

pub trait WriteGate {
    spec fn permits(&self, op: GateOp) -> bool;
    fn permit(&self, op: GateOp) -> (r: bool)
        ensures r == self.permits(op);
}

pub struct AllowAll;
impl WriteGate for AllowAll {
    open spec fn permits(&self, op: GateOp) -> bool { true }
    fn permit(&self, _op: GateOp) -> bool {
        true
    }
}

pub struct DenyAll;
impl WriteGate for DenyAll {
    open spec fn permits(&self, op: GateOp) -> bool { false }
    fn permit(&self, _op: GateOp) -> bool {
        false
    }
}

pub struct RightsGate(pub Rights);
impl WriteGate for RightsGate {
    /// Permits an operation exactly when the held rights carry WRITE.
    open spec fn permits(&self, op: GateOp) -> bool { Rights::write_spec().subset(self.0) }
    fn permit(&self, _op: GateOp) -> bool {
        self.0.contains(Rights::WRITE)
    }
}

} // verus!
