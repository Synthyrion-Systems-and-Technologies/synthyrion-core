// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ASID ALLOCATION (F25c ASIDs, unit U2). An AArch32 LPAE TTBR0 carries an 8-bit ASID (bits 55:48, `ttbr0_value`); a TLB entry for a non-global page is tagged with it, so switching tasks
//! needs NO full TLB flush as long as no two LIVE tasks share an ASID and no stale entry of a RECYCLED ASID survives. With only 255 usable values (0 is the kernel's own root) the pool
//! runs out; the standard answer is a GENERATION counter: when the pool is exhausted the generation advances, every earlier assignment becomes invalid at once (it is re-assigned the
//! next time its task is scheduled), and EVERY core flushes its whole TLB once before it uses any ASID of the new generation (the entries of the old generation may still sit in its TLB under
//! values that are about to be handed out again). Pure, safe, no `alloc`, no indexing that can panic. Facts: Arm ARM ARMv7-A B3.10 (ASIDs and TLB maintenance).
//!
//! PLANTS (proofs only): `plant_a32_asid_reuse` (the pool wraps WITHOUT starting a new generation, so a live task keeps an ASID that is handed out a second time) and
//! `plant_a32_asid_no_flush` (a core is never told to flush after a generation change). `tests/asid.rs` must go RED on each.

/// Cores the per-core "last generation flushed" table is sized for.
pub const CORES: usize = 8;
/// The highest ASID value (8 bits). 0 is reserved for the kernel's own root and is never assigned.
pub const ASID_MAX: u16 = 255;

/// An ASID and the generation it belongs to. Valid only while `gen` equals the allocator's current generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub asid: u8,
    pub gen: u32,
}

#[derive(Clone, Debug)]
pub struct AsidAlloc {
    gen: u32,
    next: u16,
    limit: u16,
    seen: [u32; CORES],
    rollovers: u32,
}

impl Default for AsidAlloc {
    fn default() -> Self {
        Self::new()
    }
}

impl AsidAlloc {
    /// A pool of every usable ASID (1..=255). Generation 1; no core has flushed yet, so every core flushes before its first use.
    pub const fn new() -> Self {
        Self { gen: 1, next: 1, limit: ASID_MAX, seen: [0; CORES], rollovers: 0 }
    }

    /// A smaller pool (1..=`limit`, clamped to 1..=255): how a proof forces rollovers with few tasks.
    pub const fn with_limit(limit: u16) -> Self {
        let l = if limit < 1 {
            1
        } else if limit > ASID_MAX {
            ASID_MAX
        } else {
            limit
        };
        Self { gen: 1, next: 1, limit: l, seen: [0; CORES], rollovers: 0 }
    }

    pub const fn generation(&self) -> u32 {
        self.gen
    }

    /// How many times the pool ran out and a new generation began.
    pub const fn rollovers(&self) -> u32 {
        self.rollovers
    }

    /// Is `a` still good: assigned in the current generation?
    pub const fn is_current(&self, a: &Assignment) -> bool {
        a.gen == self.gen
    }

    /// Hand out the next ASID. When the pool is exhausted a NEW GENERATION begins (every earlier assignment is invalid) and numbering restarts at 1.
    pub fn assign(&mut self) -> Assignment {
        if self.next > self.limit {
            // PLANT (`plant_a32_asid_reuse`, proofs only): wrap WITHOUT a new generation; ASIDs of live tasks are handed out a second time.
            if !cfg!(feature = "plant_a32_asid_reuse") {
                self.gen = self.gen.wrapping_add(1);
            }
            self.next = 1;
            self.rollovers = self.rollovers.wrapping_add(1);
        }
        let asid = u8::try_from(self.next).unwrap_or(u8::MAX);
        self.next = self.next.saturating_add(1);
        Assignment { asid, gen: self.gen }
    }

    /// The task's assignment if it is still current, otherwise a fresh one (stored back). The switch calls this for the incoming task.
    pub fn ensure(&mut self, slot: &mut Option<Assignment>) -> Assignment {
        if let Some(a) = *slot {
            if self.is_current(&a) {
                return a;
            }
        }
        let a = self.assign();
        *slot = Some(a);
        a
    }

    /// Must `core` flush its whole TLB before it runs a task under the current generation? True ONCE per generation per core (the core is then recorded as flushed); a core number
    /// outside the table is told to flush every time (never silently skipped).
    pub fn core_must_flush(&mut self, core: usize) -> bool {
        // PLANT (`plant_a32_asid_no_flush`, proofs only): a core is never told to flush.
        if cfg!(feature = "plant_a32_asid_no_flush") {
            return false;
        }
        match self.seen.get_mut(core) {
            Some(s) if *s == self.gen => false,
            Some(s) => {
                *s = self.gen;
                true
            }
            None => true,
        }
    }
}

/// The non-global (nG) bit of a long-descriptor page entry (bit 11): the entry is tagged with the ASID in the TLB. User pages carry it; kernel pages must NOT (they are shared by every ASID).
pub const NG_BIT: u64 = 1 << 11;

/// A page descriptor with the nG bit set.
pub const fn nonglobal(desc: u64) -> u64 {
    desc | NG_BIT
}

/// Is the nG bit set?
pub const fn is_nonglobal(desc: u64) -> bool {
    desc & NG_BIT != 0
}
