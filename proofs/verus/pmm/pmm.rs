// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Verus proof copy of `crates/synthyrion_pmm/src/lib.rs` (PROOF-VERUS lane, PROOF-PATH-1).
//!
//! Executable code = the shipped code verbatim except where `proofs/verus/pins.tsv` pins a documented
//! substitution (`alloc`: the shipped `iter_mut().enumerate()` loop is written as an index loop because Verus
//! has no specification for `Enumerate`; both bodies are hash-pinned by the gate). Everything else is added
//! specification text, which `check_identical.py` strips before comparing.
//!
//! Properties proven (see docs/proofs/VERUS_PROGRESS.md): no frame is handed out twice, none is lost, `used`
//! always equals the number of allocated frames, padding bits are never handed out, `free` of a free or
//! out-of-range frame is a no-op, `alloc` returns the LOWEST free frame and fails only when every frame is
//! allocated, `alloc_contiguous` returns a run that was entirely free and fails only when no such run exists.
extern crate alloc;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

// TRUSTED (listed in docs/proofs/VERUS_PROGRESS.md): the standard-library semantics of `usize::div_ceil`.
pub assume_specification[ usize::div_ceil ](lhs: usize, rhs: usize) -> (r: usize)
    requires rhs != 0,
    ensures r == (lhs + rhs - 1) / (rhs as int);

pub const FRAME_SIZE: u64 = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Frame(pub usize);

impl Frame {
    pub const MAX_REPRESENTABLE: usize = (u64::MAX / FRAME_SIZE) as usize;

    /// Saturating, never wrapping: a frame past the representable range maps to the all-ones address.
    pub const fn addr(self) -> (r: u64)
        ensures
            self.0 <= 4503599627370495 ==> r == self.0 * 4096,
            self.0 > 4503599627370495 ==> r == u64::MAX,
    {
        (self.0 as u64).saturating_mul(FRAME_SIZE)
    }
    pub const fn containing(addr: u64) -> (r: Frame)
        ensures r.0 == addr / 4096,
    {
        Frame((addr / FRAME_SIZE) as usize)
    }
}

/// `addr` is exact and 4 KiB aligned over the whole representable range, and `containing` inverts it.
pub proof fn lemma_frame_addr_roundtrip(f: usize)
    requires f <= 4503599627370495,
    ensures
        (f * 4096) % 4096 == 0,
        (f * 4096) / 4096 == f,
        f * 4096 <= u64::MAX,
{
    assert((f * 4096) % 4096 == 0) by (nonlinear_arith);
    assert((f * 4096) / 4096 == f) by (nonlinear_arith);
}

/// `containing` rounds DOWN: the frame's base address is never above the address and within one frame of it.
pub proof fn lemma_containing_rounds_down(a: u64)
    ensures
        (a / 4096) * 4096 <= a,
        a - (a / 4096) * 4096 < 4096,
{
    assert((a / 4096) * 4096 <= a) by (nonlinear_arith);
    assert(a - (a / 4096) * 4096 < 4096) by (nonlinear_arith);
}

pub struct FrameAllocator {
    bitmap: Vec<u64>,
    total: usize,
    used: usize,
}

/// Bit `i` (0..64) of `w`, in the exact form the shipped `get` tests it.
pub open spec fn bit_of(w: u64, i: int) -> bool {
    w & (1u64 << (i as u64)) != 0
}

impl FrameAllocator {
    pub closed spec fn t(self) -> usize { self.total }
    pub closed spec fn u(self) -> usize { self.used }
    pub closed spec fn nwords(self) -> nat { self.bitmap@.len() }

    /// Frame `f` is allocated (or reserved).
    pub closed spec fn is_alloc(self, f: int) -> bool {
        0 <= f && f / 64 < self.bitmap@.len() && bit_of(self.bitmap@[f / 64], f % 64)
    }

    /// Number of allocated frames among `0..n`.
    pub closed spec fn cnt(self, n: nat) -> nat
        decreases n,
    {
        if n == 0 { 0nat } else { self.cnt((n - 1) as nat) + (if self.is_alloc((n - 1) as int) { 1nat } else { 0nat }) }
    }

    /// Some frame in the window `s .. s + n` is allocated.
    pub closed spec fn win_alloc(self, s: int, n: int) -> bool {
        exists|g: int| s <= g < s + n && self.is_alloc(g)
    }

    /// The allocator invariant.
    pub closed spec fn wf(self) -> bool {
        &&& self.total <= 4503599627370495
        &&& self.bitmap@.len() == (self.total + 63) / 64
        &&& self.used == self.cnt(self.total as nat)
        &&& forall|f: int| self.total <= f < self.bitmap@.len() * 64 ==> #[trigger] self.is_alloc(f)
    }
}

// ---- counting lemmas -------------------------------------------------------------------------------------

proof fn lemma_cnt_le(a: FrameAllocator, n: nat)
    ensures a.cnt(n) <= n,
    decreases n,
{
    if n > 0 { lemma_cnt_le(a, (n - 1) as nat); }
}

proof fn lemma_cnt_congr(a: FrameAllocator, b: FrameAllocator, n: nat)
    requires forall|f: int| 0 <= f < n ==> a.is_alloc(f) == b.is_alloc(f),
    ensures a.cnt(n) == b.cnt(n),
    decreases n,
{
    if n > 0 { lemma_cnt_congr(a, b, (n - 1) as nat); }
}

/// Changing the allocation state of ONE frame `g` changes the count by exactly that frame's delta (if g < n).
proof fn lemma_cnt_update(a: FrameAllocator, b: FrameAllocator, g: int, n: nat)
    requires forall|f: int| f != g ==> a.is_alloc(f) == b.is_alloc(f),
    ensures
        b.cnt(n) as int == a.cnt(n) as int
            + (if 0 <= g < n { (if b.is_alloc(g) { 1int } else { 0int }) - (if a.is_alloc(g) { 1int } else { 0int }) } else { 0int }),
    decreases n,
{
    if n > 0 { lemma_cnt_update(a, b, g, (n - 1) as nat); }
}

proof fn lemma_cnt_all(a: FrameAllocator, n: nat)
    requires forall|f: int| 0 <= f < n ==> a.is_alloc(f),
    ensures a.cnt(n) == n,
    decreases n,
{
    if n > 0 { lemma_cnt_all(a, (n - 1) as nat); }
}

proof fn lemma_cnt_none(a: FrameAllocator, n: nat)
    requires forall|f: int| 0 <= f < n ==> !a.is_alloc(f),
    ensures a.cnt(n) == 0,
    decreases n,
{
    if n > 0 { lemma_cnt_none(a, (n - 1) as nat); }
}

/// If any frame below `n` is free, the count is strictly below `n`.
proof fn lemma_cnt_lt(a: FrameAllocator, g: int, n: nat)
    requires 0 <= g < n, !a.is_alloc(g),
    ensures a.cnt(n) < n,
    decreases n,
{
    if n > 0 {
        if g == n - 1 { lemma_cnt_le(a, (n - 1) as nat); } else { lemma_cnt_lt(a, g, (n - 1) as nat); }
    }
}

/// If any frame below `n` is allocated, the count is at least 1.
proof fn lemma_cnt_pos(a: FrameAllocator, g: int, n: nat)
    requires 0 <= g < n, a.is_alloc(g),
    ensures a.cnt(n) >= 1,
    decreases n,
{
    if n > 0 && g != n - 1 { lemma_cnt_pos(a, g, (n - 1) as nat); }
}

// ---- word-level bit lemmas -------------------------------------------------------------------------------

proof fn lemma_word_set(x: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures
        (x | (1u64 << b)) & (1u64 << b) != 0,
        b != c ==> (((x | (1u64 << b)) & (1u64 << c)) != 0) == ((x & (1u64 << c)) != 0),
{
    assert((x | (1u64 << b)) & (1u64 << b) != 0) by (bit_vector) requires b < 64;
    assert(b < 64 && c < 64 && b != c ==> (((x | (1u64 << b)) & (1u64 << c)) != 0) == ((x & (1u64 << c)) != 0)) by (bit_vector);
}

proof fn lemma_word_clear(x: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures
        (x & !(1u64 << b)) & (1u64 << b) == 0,
        b != c ==> (((x & !(1u64 << b)) & (1u64 << c)) != 0) == ((x & (1u64 << c)) != 0),
{
    assert((x & !(1u64 << b)) & (1u64 << b) == 0) by (bit_vector);
    assert(b < 64 && c < 64 && b != c ==> (((x & !(1u64 << b)) & (1u64 << c)) != 0) == ((x & (1u64 << c)) != 0)) by (bit_vector);
}

/// `f / 64`, `f % 64` identify `f`.
proof fn lemma_div_mod_unique(f: int, g: int)
    requires f / 64 == g / 64, f % 64 == g % 64,
    ensures f == g,
{
}

impl FrameAllocator {
    pub fn new(total: usize) -> (r: Self)
        requires total <= 4503599627370495,
        ensures
            r.wf(),
            r.t() == total,
            r.u() == 0,
            forall|f: int| 0 <= f < total ==> !r.is_alloc(f),
    {
        let words = total.div_ceil(64);
        let mut bitmap = alloc::vec![0u64; words];
        let ghost z = bitmap@;
        if !total.is_multiple_of(64) {
            let valid = total % 64;
            let mask = u64::MAX << valid;
            if let Some(last) = bitmap.last_mut() {
                *last |= mask;
            }
        }
        proof {
            let r = FrameAllocator { bitmap, total, used: 0 };
            assert(r.bitmap@.len() == (total + 63) / 64);
            assert forall|f: int| 0 <= f < total implies !r.is_alloc(f) by {
                let c = (f % 64) as u64;
                if f / 64 < r.bitmap@.len() {
                    assert(z[f / 64] == 0u64);
                    assert((0u64 & (1u64 << c)) == 0u64) by (bit_vector);
                    if total % 64 != 0 && f / 64 == r.bitmap@.len() - 1 {
                        let valid = (total % 64) as u64;
                        assert(c < valid);
                        assert(((0u64 | (u64::MAX << valid)) & (1u64 << c)) == 0) by (bit_vector) requires c < valid, valid < 64;
                    }
                }
            }
            assert forall|f: int| total <= f < r.bitmap@.len() * 64 implies #[trigger] r.is_alloc(f) by {
                assert(total % 64 != 0);
                assert(f / 64 == r.bitmap@.len() - 1);
                let valid = (total % 64) as u64;
                let c = (f % 64) as u64;
                assert(c >= valid);
                assert(((0u64 | (u64::MAX << valid)) & (1u64 << c)) != 0) by (bit_vector) requires c >= valid, c < 64, valid < 64;
            }
            lemma_cnt_none(r, total as nat);
        }
        FrameAllocator { bitmap, total, used: 0 }
    }
}

impl FrameAllocator {
    fn get(&self, frame: usize) -> (r: bool)
        ensures r == self.is_alloc(frame as int),
    {
        match self.bitmap.get(frame / 64) {
            Some(w) => w & (1u64 << (frame % 64)) != 0,
            None => false,
        }
    }
    fn set(&mut self, frame: usize)
        ensures
            final(self).t() == old(self).t(),
            final(self).u() == old(self).u(),
            final(self).nwords() == old(self).nwords(),
            forall|g: int| g != frame ==> final(self).is_alloc(g) == old(self).is_alloc(g),
            frame / 64 < old(self).nwords() ==> final(self).is_alloc(frame as int),
    {
        let ghost ob = self.bitmap@;
        if let Some(w) = self.bitmap.get_mut(frame / 64) {
            *w |= 1u64 << (frame % 64);
        }
        proof {
            assert forall|g: int| g != frame implies self.is_alloc(g) == old(self).is_alloc(g) by {
                if g >= 0 && g / 64 == (frame / 64) as int && frame / 64 < ob.len() {
                    assert(g % 64 != (frame % 64) as int) by {
                        if g % 64 == (frame % 64) as int { lemma_div_mod_unique(g, frame as int); }
                    }
                    lemma_word_set(ob[(frame / 64) as int], (frame % 64) as u64, (g % 64) as u64);
                }
            }
            if frame / 64 < ob.len() {
                lemma_word_set(ob[(frame / 64) as int], (frame % 64) as u64, (frame % 64) as u64);
            }
        }
    }
    fn clear(&mut self, frame: usize)
        ensures
            final(self).t() == old(self).t(),
            final(self).u() == old(self).u(),
            final(self).nwords() == old(self).nwords(),
            forall|g: int| g != frame ==> final(self).is_alloc(g) == old(self).is_alloc(g),
            !final(self).is_alloc(frame as int),
    {
        let ghost ob = self.bitmap@;
        if let Some(w) = self.bitmap.get_mut(frame / 64) {
            *w &= !(1u64 << (frame % 64));
        }
        proof {
            assert forall|g: int| g != frame implies self.is_alloc(g) == old(self).is_alloc(g) by {
                if g >= 0 && g / 64 == (frame / 64) as int && frame / 64 < ob.len() {
                    assert(g % 64 != (frame % 64) as int) by {
                        if g % 64 == (frame % 64) as int { lemma_div_mod_unique(g, frame as int); }
                    }
                    lemma_word_clear(ob[(frame / 64) as int], (frame % 64) as u64, (g % 64) as u64);
                }
            }
            if frame / 64 < ob.len() {
                lemma_word_clear(ob[(frame / 64) as int], (frame % 64) as u64, (frame % 64) as u64);
            }
        }
    }

    pub fn free(&mut self, frame: Frame) -> (r: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).t() == old(self).t(),
            r == (frame.0 < old(self).t() && old(self).is_alloc(frame.0 as int)),
            r ==> !final(self).is_alloc(frame.0 as int),
            r ==> final(self).u() == old(self).u() - 1,
            r ==> forall|g: int| g != frame.0 ==> final(self).is_alloc(g) == old(self).is_alloc(g),
            !r ==> *final(self) == *old(self),
    {
        let f = frame.0;
        if f >= self.total || !self.get(f) {
            return false;
        }
        let ghost before = *self;
        self.clear(f);
        let ghost mid = *self;
        proof {
            lemma_cnt_update(before, mid, f as int, self.total as nat);
            lemma_cnt_pos(before, f as int, before.total as nat);
        }
        self.used = self.used.saturating_sub(1);
        proof {
            lemma_cnt_congr(mid, *self, self.total as nat);
            assert(before.wf());
            assert(before.used == before.cnt(before.total as nat));
            assert(self.total == before.total);
            assert(self.bitmap@.len() == before.bitmap@.len());
            assert(self.used == before.used - 1);
            assert(self.cnt(self.total as nat) as int == before.cnt(before.total as nat) as int - 1);
            assert forall|g: int| self.total <= g < self.bitmap@.len() * 64 implies #[trigger] self.is_alloc(g) by {
                assert(g != f as int);
                assert(before.is_alloc(g));
            }
        }
        true
    }

    pub fn total(&self) -> (r: usize)
        ensures r == self.t(),
    {
        self.total
    }
    pub fn used(&self) -> (r: usize)
        ensures r == self.u(),
    {
        self.used
    }
    pub fn free_count(&self) -> (r: usize)
        requires self.wf(),
        ensures r == self.t() - self.u(), self.u() <= self.t(),
    {
        proof { lemma_cnt_le(*self, self.total as nat); }
        self.total.saturating_sub(self.used)
    }
}

// ---- alloc ---------------------------------------------------------------------------------------------
// SUBSTITUTION (pinned in pins.tsv): the shipped body iterates `self.bitmap.iter_mut().enumerate()`; Verus has no
// specification for `Enumerate`, so the proof copy walks the same words by index. Same words, same order, same
// statements in the hit branch; the equivalence of the two loop headers is part of the stated trusted base.
proof fn lemma_max_word_bit(c: u64)
    requires c < 64,
    ensures u64::MAX & (1u64 << c) != 0,
{
    assert(c < 64 ==> u64::MAX & (1u64 << c) != 0) by (bit_vector);
}

proof fn lemma_low_ones(w: u64, b: u32, c: u64)
    requires b < 64, c < b, forall|i: u32| i < b ==> #[trigger] ((w >> i) & 1) == 1,
    ensures w & (1u64 << c) != 0,
{
    assert(((w >> (c as u32)) & 1) == 1);
    assert(c < 64 && ((w >> c) & 1) == 1 ==> w & (1u64 << c) != 0) by (bit_vector);
}

proof fn lemma_clear_bit_is_zero(w: u64, b: u32)
    requires b < 64, (w >> b) & 1 == 0,
    ensures w & (1u64 << b) == 0,
{
    assert(b < 64 && (w >> b) & 1 == 0 ==> w & (1u64 << b) == 0) by (bit_vector);
}

impl FrameAllocator {
    pub fn alloc(&mut self) -> (r: Option<Frame>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).t() == old(self).t(),
            (r is Some) ==> (
                r->Some_0.0 < old(self).t()
                && !old(self).is_alloc(r->Some_0.0 as int)
                && final(self).is_alloc(r->Some_0.0 as int)
                && (forall|g: int| 0 <= g < r->Some_0.0 ==> old(self).is_alloc(g))
                && (forall|g: int| g != r->Some_0.0 ==> final(self).is_alloc(g) == old(self).is_alloc(g))
                && final(self).u() == old(self).u() + 1),
            (r is None) ==> (
                *final(self) == *old(self)
                && old(self).u() == old(self).t()
                && (forall|g: int| 0 <= g < old(self).t() ==> old(self).is_alloc(g))),
    {
        let mut wi = 0usize;
        while wi < self.bitmap.len()
            invariant
                *self == *old(self),
                old(self).wf(),
                0 <= wi <= self.bitmap@.len(),
                forall|k: int| 0 <= k < wi ==> self.bitmap@[k] == u64::MAX,
            decreases self.bitmap@.len() - wi,
        {
            let word = self.bitmap[wi];
            if word != u64::MAX {
                let bit = word.trailing_ones();
                let ghost before = *self;
                self.bitmap.set(wi, word | 1u64.wrapping_shl(bit));
                self.used = self.used.saturating_add(1);
                let fr = wi.saturating_mul(64).saturating_add(bit as usize);
                proof {
                    let f = wi * 64 + bit as int;
                    assert(bit < 64);
                    assert(1u64.wrapping_shl(bit) == 1u64 << bit);
                    assert(before.bitmap@[wi as int] == word);
                    lemma_clear_bit_is_zero(word, bit);
                    assert(!before.is_alloc(f)) by {
                        assert(f / 64 == wi as int);
                        assert(f % 64 == bit as int);
                    }
                    // the padding bits are set, so the first free bit cannot be a padding bit
                    assert(f < before.total) by {
                        if f >= before.total {
                            assert(f < before.bitmap@.len() * 64);
                            assert(before.is_alloc(f));
                        }
                    }
                    lemma_word_set(word, bit as u64, bit as u64);
                    let mid = *self;
                    assert(mid.is_alloc(f)) by {
                        assert(f / 64 == wi as int);
                        assert(f % 64 == bit as int);
                    }
                    assert forall|g: int| g != f implies mid.is_alloc(g) == before.is_alloc(g) by {
                        if g >= 0 && g / 64 == wi as int {
                            assert(g % 64 != bit as int) by {
                                if g % 64 == bit as int { lemma_div_mod_unique(g, f); }
                            }
                            lemma_word_set(word, bit as u64, (g % 64) as u64);
                        }
                    }
                    assert forall|g: int| 0 <= g < f implies before.is_alloc(g) by {
                        if g / 64 < wi as int {
                            lemma_max_word_bit((g % 64) as u64);
                            assert(before.bitmap@[g / 64] == u64::MAX);
                        } else {
                            assert(g / 64 == wi as int);
                            lemma_low_ones(word, bit, (g % 64) as u64);
                        }
                    }
                    lemma_cnt_update(before, mid, f, before.total as nat);
                    assert(self.cnt(self.total as nat) == before.cnt(before.total as nat) + 1) by {
                        lemma_cnt_congr(mid, *self, self.total as nat);
                    }
                    lemma_cnt_le(before, before.total as nat);
                    assert forall|g: int| self.total <= g < self.bitmap@.len() * 64 implies #[trigger] self.is_alloc(g) by {
                        assert(g != f);
                        assert(before.is_alloc(g));
                    }
                }
                return Some(Frame(fr));
            }
            wi += 1;
        }
        proof {
            assert forall|g: int| 0 <= g < self.total implies self.is_alloc(g) by {
                assert(g / 64 < self.bitmap@.len());
                lemma_max_word_bit((g % 64) as u64);
            }
            lemma_cnt_all(*self, self.total as nat);
        }
        None
    }
}

impl FrameAllocator {
    pub fn reserve(&mut self, start: Frame, count: usize) -> (n: usize)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).t() == old(self).t(),
            n == final(self).u() - old(self).u(),
            n <= count,
            forall|g: int| start.0 <= g < old(self).t() && g < start.0 + count ==> final(self).is_alloc(g),
            forall|g: int| !(start.0 <= g < start.0 + count) ==> final(self).is_alloc(g) == old(self).is_alloc(g),
    {
        let end = start.0.saturating_add(count).min(self.total);
        let mut n = 0usize;
        for f in start.0..end
            invariant
                self.wf(),
                self.t() == old(self).t(),
                end <= start.0 + count && end <= self.total && (end == start.0 + count || end == self.total),
                start.0 < end ==> (start.0 <= f && f <= end),
                start.0 >= end ==> (n == 0 && *self == *old(self)),
                n == self.u() - old(self).u(),
                start.0 < end ==> n as int <= f - start.0,
                start.0 < end ==> (forall|g: int| start.0 <= g < f ==> self.is_alloc(g)),
                start.0 < end ==> (forall|g: int| !(start.0 <= g < f) ==> self.is_alloc(g) == old(self).is_alloc(g)),
        {
            let ghost before = *self;
            if !self.get(f) {
                self.set(f);
                let ghost mid = *self;
                self.used = self.used.saturating_add(1);
                n = n.saturating_add(1);
                proof {
                    lemma_cnt_update(before, mid, f as int, self.total as nat);
                    lemma_cnt_le(before, self.total as nat);
                    lemma_cnt_congr(mid, *self, self.total as nat);
                    assert forall|g: int| self.total <= g < self.bitmap@.len() * 64 implies #[trigger] self.is_alloc(g) by {
                        assert(g != f as int);
                        assert(before.is_alloc(g));
                    }
                    assert(f < self.total);
                    assert(mid.is_alloc(f as int)) by { assert(f / 64 < before.nwords()); }
                    assert(self.is_alloc(f as int));
                    assert forall|g: int| g != f implies self.is_alloc(g) == before.is_alloc(g) by {
                        assert(mid.is_alloc(g) == before.is_alloc(g));
                    }
                }
            }
            proof {
                assert(self.is_alloc(f as int));
                if start.0 < end {
                    assert forall|g: int| start.0 <= g < f + 1 implies self.is_alloc(g) by {
                        if g != f { assert(before.is_alloc(g)); assert(self.is_alloc(g)); }
                    }
                }
            }
        }
        n
    }
}

impl FrameAllocator {
    pub fn alloc_contiguous(&mut self, count: usize) -> (r: Option<Frame>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).t() == old(self).t(),
            (r is Some) ==> (
                count > 0
                && r->Some_0.0 + count <= old(self).t()
                && (forall|g: int| r->Some_0.0 <= g < r->Some_0.0 + count ==> !old(self).is_alloc(g) && final(self).is_alloc(g))
                && (forall|g: int| !(r->Some_0.0 <= g < r->Some_0.0 + count) ==> final(self).is_alloc(g) == old(self).is_alloc(g))
                && final(self).u() == old(self).u() + count),
            (r is None) ==> (
                *final(self) == *old(self)
                && (count == 0 || count > old(self).t() || forall|s: int|
                    0 <= s && s + count <= old(self).t() ==> #[trigger] old(self).win_alloc(s, count as int))),
    {
        if count == 0 || count > self.total {
            return None;
        }
        let (mut run, mut start) = (0usize, 0usize);
        for f in 0..self.total
            invariant
                *self == *old(self),
                self.wf(),
                0 < count <= self.total,
                run < count,
                start + run == f,
                forall|g: int| start <= g < f ==> !self.is_alloc(g),
                start == 0 || self.is_alloc(start - 1),
                forall|s: int| 0 <= s && s + count <= f ==> #[trigger] self.win_alloc(s, count as int),
        {
            if self.get(f) {
                run = 0;
                start = f.saturating_add(1);
            } else {
                run = run.saturating_add(1);
                if run == count {
                    let ghost before = *self;
                    proof { assert(before.wf()); }
                    for x in start..start.saturating_add(count)
                        invariant
                            before.wf(),
                            self.t() == before.t(),
                            self.u() == before.u(),
                            self.nwords() == before.nwords(),
                            start + count == f + 1,
                            f < self.total,
                            start <= x <= start + count,
                            forall|g: int| start <= g < x ==> self.is_alloc(g),
                            forall|g: int| !(start <= g < x) ==> self.is_alloc(g) == before.is_alloc(g),
                            forall|g: int| start <= g < start + count ==> !before.is_alloc(g),
                            self.cnt(self.total as nat) == before.cnt(before.total as nat) + (x - start),
                    {
                        let ghost prev = *self;
                        self.set(x);
                        proof {
                            assert(!before.is_alloc(x as int));
                            assert(!prev.is_alloc(x as int));
                            assert(prev.t() == before.t());
                            assert(before.nwords() == (before.total + 63) / 64);
                            assert(x < before.total);
                            assert(x / 64 < prev.nwords());
                            lemma_cnt_update(prev, *self, x as int, self.total as nat);
                        }
                    }
                    let ghost mid = *self;
                    proof {
                        assert(forall|g: int| start <= g < start + count ==> mid.is_alloc(g));
                        assert(forall|g: int| !(start <= g < start + count) ==> mid.is_alloc(g) == before.is_alloc(g));
                    }
                    self.used = self.used.saturating_add(count);
                    proof {
                        lemma_cnt_congr(mid, *self, self.total as nat);
                        lemma_cnt_le(before, before.total as nat);
                        assert forall|g: int| self.total <= g < self.bitmap@.len() * 64 implies #[trigger] self.is_alloc(g) by {
                            assert(!(start <= g < start + count));
                            assert(before.is_alloc(g));
                        }
                    }
                    proof {
                        assert(*old(self) == before);
                        assert(start + count <= old(self).t());
                        assert(forall|g: int| start <= g < start + count ==> !before.is_alloc(g));
                        assert(forall|g: int| start <= g < start + count ==> self.is_alloc(g)) by {
                            assert forall|g: int| start <= g < start + count implies self.is_alloc(g) by { assert(mid.is_alloc(g)); }
                        }
                        assert(forall|g: int| start <= g < start + count ==> !old(self).is_alloc(g) && self.is_alloc(g));
                        assert(forall|g: int| !(start <= g < start + count) ==> self.is_alloc(g) == old(self).is_alloc(g));
                        assert(self.u() == old(self).u() + count);
                        assert(self.wf());
                        assert(self.t() == old(self).t());
                    }
                    return Some(Frame(start));
                }
            }
            proof {
                if self.is_alloc(f as int) {
                    // `f` is allocated: the new run is empty, every window ending at f+1 contains f.
                    assert forall|s: int| 0 <= s && s + count <= f + 1 implies self.win_alloc(s, count as int) by {
                        if s + count <= f { } else { assert(s <= f < s + count); assert(self.is_alloc(f as int)); }
                    }
                } else {
                    assert forall|s: int| 0 <= s && s + count <= f + 1 implies self.win_alloc(s, count as int) by {
                        if s + count <= f { } else {
                            // the run [start, f+1) is shorter than `count`, so the window reaches below `start`
                            assert(s < start as int);
                            assert(start >= 1);
                            assert(self.is_alloc(start - 1));
                            assert(s <= start - 1 < s + count);
                        }
                    }
                }
            }
        }
        proof {
            assert(forall|s: int| 0 <= s && s + count <= self.total ==> #[trigger] self.win_alloc(s, count as int));
        }
        None
    }
}

} // verus!
