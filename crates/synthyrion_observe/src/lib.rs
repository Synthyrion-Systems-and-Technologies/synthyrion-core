// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — dynamic observability (`synthyrion_observe`).
//!
//! SYNTHYRION's answer to eBPF/kprobes: named probe points that can be attached and detached at runtime and
//! accumulate a running statistic (count / sum / min / max / mean) for whatever they measure — a syscall
//! latency, an allocation size, a packet drop. A disabled probe costs a map lookup and a bool, so probes
//! can be left in place across the system and lit up only when investigating (e.g. tracking every
//! `malloc`/`free` for a day to find a slow leak) without a reboot or a rebuild.
//!
//! The collected data is meant to be analyzed by the **in-kernel WASM VM** (`synthyrion_wasm`) — the safe,
//! sandboxed engine for injected analytics — and surfaced through the kernel trace (`synthyrion_ktrace`); the
//! connection tests below exercise both of those seams. Pure logic, `#![forbid(unsafe_code)]`, `no_std`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::collections::BTreeMap;

/// This crate's binding to the global ordering authority (`synthyrion_seqspine`) — stage 4.
pub mod spine;

/// A probe identifier.
pub type ProbeId = u32;

/// The running statistic a probe accumulates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stat {
    pub hits: u64,
    pub sum: u64,
    pub min: u64,
    pub max: u64,
}

impl Stat {
    const fn empty() -> Self {
        Stat { hits: 0, sum: 0, min: 0, max: 0 }
    }
    /// `pub` (not `pub(crate)`) so `tests/proofs.rs` — a separate compilation unit that sees only
    /// this crate's public API — can drive it directly rather than only through [`Observatory::fire`].
    pub fn record(&mut self, v: u64) {
        if self.hits == 0 {
            self.min = v;
            self.max = v;
        } else {
            if v < self.min {
                self.min = v;
            }
            if v > self.max {
                self.max = v;
            }
        }
        self.hits += 1;
        self.sum = self.sum.saturating_add(v);
    }
    /// Arithmetic mean of the recorded samples (0 if none).
    pub fn mean(&self) -> u64 {
        self.sum.checked_div(self.hits).unwrap_or(0)
    }
}

struct Probe {
    name: &'static str,
    enabled: bool,
    stat: Stat,
}

/// The registry of probe points and their statistics.
#[derive(Default)]
pub struct Observatory {
    probes: BTreeMap<ProbeId, Probe>,
}

impl Observatory {
    pub fn new() -> Self {
        Self { probes: BTreeMap::new() }
    }

    /// Register a probe point (initially disabled — attach it explicitly with [`Self::enable`]).
    pub fn register(&mut self, id: ProbeId, name: &'static str) {
        self.probes.entry(id).or_insert(Probe { name, enabled: false, stat: Stat::empty() });
    }

    /// Attach (`on = true`) or detach a probe at runtime.
    pub fn enable(&mut self, id: ProbeId, on: bool) {
        if let Some(p) = self.probes.get_mut(&id) {
            p.enabled = on;
        }
    }

    pub fn is_enabled(&self, id: ProbeId) -> bool {
        self.probes.get(&id).map(|p| p.enabled).unwrap_or(false)
    }
    pub fn name(&self, id: ProbeId) -> Option<&'static str> {
        self.probes.get(&id).map(|p| p.name)
    }

    /// Fire a probe with a sample. Near-zero cost when disabled (a lookup + a bool). Returns whether it
    /// was recorded (false if unknown or detached).
    pub fn fire(&mut self, id: ProbeId, value: u64) -> bool {
        match self.probes.get_mut(&id) {
            Some(p) if p.enabled => {
                p.stat.record(value);
                true
            }
            _ => false,
        }
    }

    pub fn stat(&self, id: ProbeId) -> Option<Stat> {
        self.probes.get(&id).map(|p| p.stat)
    }

    /// Clear a probe's accumulated statistic (keeps it registered and attached).
    pub fn reset(&mut self, id: ProbeId) {
        if let Some(p) = self.probes.get_mut(&id) {
            p.stat = Stat::empty();
        }
    }
}


