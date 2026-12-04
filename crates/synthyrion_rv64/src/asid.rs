// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The ASID pool of the RISC-V kernel (F25d item d). Facts: RISC-V Privileged spec, `satp.ASID` (0..2^ASIDLEN-1, ASIDLEN implementation-defined up to 16 on Sv39) and `sfence.vma rs1, rs2`
//! (rs2 names an ASID; the fence orders translations of THAT address space only). An address-space identifier tags TLB entries, so a context switch needs no global flush; the price is that
//! an identifier handed to a NEW owner may still tag stale entries of the OLD one, on every hart that ever ran it. The pool therefore says, for every grant, whether the number is CLEAN
//! (never used: nothing can be cached under it) or RECYCLED (used before: the caller must flush that ASID on every hart that ran it before the new owner runs).
//!
//! ASID 0 is the kernel's own and is never granted. Owners are caller-chosen non-zero tokens (a task id). An ASID that is pinned (its owner is running on some hart) is never taken from its owner.
//! Pure state, no CSR access: the boot root does the `satp` write and the fences, this crate decides WHICH number and WHETHER a flush is owed.

/// Most ASIDs one pool manages (the pool's size is chosen at construction, `1..=POOL_MAX`).
pub const POOL_MAX: usize = 64;

/// What `acquire` decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grant {
    /// The owner already holds this ASID (no flush owed: nothing changed hands).
    Held(u16),
    /// A number no one has ever used: no translation can be cached under it.
    Clean(u16),
    /// A number used before (freed or taken from another owner): FLUSH IT ON EVERY HART THAT RAN IT before the new owner runs. `from` is the owner it was taken from, if any.
    Recycled { asid: u16, from: Option<u64> },
    /// Every ASID is pinned (every owner is running): nothing can be granted now.
    Exhausted,
}

/// The pool: ASIDs `1..=n`.
#[derive(Clone, Debug)]
pub struct AsidPool {
    n: usize,
    owner: [u64; POOL_MAX + 1],
    pinned: [bool; POOL_MAX + 1],
    used: [bool; POOL_MAX + 1],
    hand: usize,
}

impl AsidPool {
    /// A pool of `n` ASIDs (clamped to `1..=POOL_MAX`).
    pub const fn new(n: usize) -> Self {
        let n = if n < 1 {
            1
        } else if n > POOL_MAX {
            POOL_MAX
        } else {
            n
        };
        AsidPool { n, owner: [0; POOL_MAX + 1], pinned: [false; POOL_MAX + 1], used: [false; POOL_MAX + 1], hand: 0 }
    }

    pub const fn size(&self) -> usize {
        self.n
    }

    /// The ASID `owner` holds, if any.
    pub fn lookup(&self, owner: u64) -> Option<u16> {
        if owner == 0 {
            return None;
        }
        (1..=self.n).find(|&a| self.owner[a] == owner).map(|a| a as u16)
    }

    /// Grant `owner` an ASID. `owner` must be non-zero (0 means free).
    pub fn acquire(&mut self, owner: u64) -> Grant {
        if owner == 0 {
            return Grant::Exhausted;
        }
        if let Some(a) = self.lookup(owner) {
            return Grant::Held(a);
        }
        // a free number first: never-used before recycled
        if let Some(a) = (1..=self.n).find(|&a| self.owner[a] == 0 && !self.used[a]) {
            return self.give(a, owner, Grant::Clean(a as u16));
        }
        if let Some(a) = (1..=self.n).find(|&a| self.owner[a] == 0) {
            return self.give(a, owner, Grant::Recycled { asid: a as u16, from: None });
        }
        // none free: take one from an owner that is not running, round-robin
        for k in 0..self.n {
            let a = 1 + (self.hand + k) % self.n;
            if !self.pinned[a] {
                self.hand = a % self.n;
                let from = self.owner[a];
                return self.give(a, owner, Grant::Recycled { asid: a as u16, from: Some(from) });
            }
        }
        Grant::Exhausted
    }

    fn give(&mut self, a: usize, owner: u64, g: Grant) -> Grant {
        self.owner[a] = owner;
        self.pinned[a] = false;
        self.used[a] = true;
        // PLANT (`plant_asid_recycle_clean`, proofs only): a number that was used before is reported CLEAN, so no flush is ever owed for it.
        if cfg!(feature = "plant_asid_recycle_clean") {
            if let Grant::Recycled { asid, .. } = g {
                return Grant::Clean(asid);
            }
        }
        g
    }

    /// The owner is running on a hart: its ASID cannot be taken.
    pub fn pin(&mut self, asid: u16) {
        if (1..=self.n).contains(&(asid as usize)) {
            self.pinned[asid as usize] = true;
        }
    }

    /// The owner is no longer running: its ASID may be taken (it stays the owner's until then, so a task that runs again keeps its cached translations).
    pub fn unpin(&mut self, asid: u16) {
        if (1..=self.n).contains(&(asid as usize)) {
            self.pinned[asid as usize] = false;
        }
    }

    /// The owner is gone (a task exited): its ASID is free again but still counts as USED, so the next grant of it is `Recycled`.
    pub fn release(&mut self, owner: u64) {
        if let Some(a) = self.lookup(owner) {
            self.owner[a as usize] = 0;
            self.pinned[a as usize] = false;
        }
    }
}
