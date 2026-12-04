// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE LOCK-PATH GUARD: A CORE THAT IS ALREADY WAITING FOR, OR HOLDING, A TICKET LOCK MUST NEVER ASK FOR IT AGAIN** (TLBK-DEADLOCK-1).
//!
//! A ticket lock is FIFO and not re-entrant: if the SAME core takes ticket `n + 1` while its own interrupted frame still owns ticket `n` (waiting for its turn, or holding the lock), the turn of `n + 1` can never come:
//! `n` is served only after the frame below returns, and that frame cannot resume until the nested wait ends. Every other core queues behind `n` for ever. This is not hypothetical: on 2026-11-27 the boot
//! image's scheduler tick handler (`tick_rs`, which takes the big kernel lock) was delivered into the interrupt window a lock WAITER opens (`sti; nop; cli`, so a lock holder's shootdown IPI can be answered) by a
//! stale periodic tick that was still latched after its timer had been stopped, and four vCPUs spun at one RIP for ever (1 run in 60 under host load, BSP `info lapic`: `ISR 224` with a stopped timer).
//!
//! The rule that makes the whole class impossible is per CORE, not per lock: every code path that is on the way to a lock, or inside it, bumps this core's depth ([`CoreLockPath::enter`]); an interrupt handler that
//! would take the lock first asks [`CoreLockPath::busy`] and DEFERS instead of waiting; anything else that arrives with the depth already above zero is a re-entry, and [`CoreLockPath::enter`] says so BY NAME
//! (`true`) so the caller refuses it with a report, never spins on it. `leave` pairs every `enter`; `reset` is for a contained fault that abandoned the frame.
use core::sync::atomic::{AtomicU32, Ordering};

/// Per-core depth of the lock path (waiting for the lock, or inside it).
pub struct CoreLockPath<const N: usize> {
    depth: [AtomicU32; N],
}

impl<const N: usize> Default for CoreLockPath<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> CoreLockPath<N> {
    pub const fn new() -> Self {
        CoreLockPath { depth: [const { AtomicU32::new(0) }; N] }
    }

    /// This core starts for the lock. `true` = it was ALREADY in the lock path: a RE-ENTRY the caller must refuse by name (it would deadlock on a ticket lock). The depth is raised either way, so the matching
    /// [`CoreLockPath::leave`] of the refused attempt keeps the books balanced. A core index past `N` counts as core `N - 1` (never a panic in ring 0).
    pub fn enter(&self, core: usize) -> bool {
        match self.depth.get(core.min(N.saturating_sub(1))) {
            // PLANT `plant_lockpath_never_busy`: the guard never reports a re-entry
            Some(d) => d.fetch_add(1, Ordering::SeqCst) != 0 && !cfg!(feature = "plant_lockpath_never_busy"),
            None => false,
        }
    }

    /// This core is done with one lock-path entry (saturating: a stray `leave` never wraps).
    pub fn leave(&self, core: usize) {
        if let Some(d) = self.depth.get(core.min(N.saturating_sub(1))) {
            let _ = d.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |v| Some(v.saturating_sub(1)));
        }
    }

    /// Is this core inside the lock path right now? An interrupt handler that takes the lock asks this first and defers when it is.
    pub fn busy(&self, core: usize) -> bool {
        // PLANT `plant_lockpath_never_busy`: no core is ever busy, so a tick handler goes for the lock its own core's frame waits on
        !cfg!(feature = "plant_lockpath_never_busy") && self.depth.get(core.min(N.saturating_sub(1))).is_some_and(|d| d.load(Ordering::SeqCst) != 0)
    }

    /// A contained fault abandoned the interrupted frame (and released the lock for it): its depth is gone.
    pub fn reset(&self, core: usize) {
        if let Some(d) = self.depth.get(core.min(N.saturating_sub(1))) {
            d.store(0, Ordering::SeqCst);
        }
    }

    /// The depth of a core (for reports and tests).
    pub fn depth(&self, core: usize) -> u32 {
        self.depth.get(core.min(N.saturating_sub(1))).map_or(0, |d| d.load(Ordering::SeqCst))
    }
}
