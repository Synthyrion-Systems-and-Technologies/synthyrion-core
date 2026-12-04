// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A test window over the memory regions a real-memory kernel was handed (the arch layer's half of the object-memory contract, `Kernel::attach_object_memory`): sparse words, a read of an
//! untouched word is zero, an access outside every region (or straddling a region's end) is REFUSED. Shared by the tests that boot a kernel built over real regions
//! (`#[path = "support/region_ram.rs"] mod region_ram;`).
#![allow(dead_code)]

use microkernel::{Kernel, PhysMem};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

pub struct RegionRam {
    regions: Vec<(u64, u64)>,
    words: BTreeMap<u64, u64>,
    /// When set: the number of WRITES still accepted (each `write` call takes one); at zero every write is REFUSED (a window that fails part-way through an operation).
    budget: Option<Rc<Cell<i64>>>,
}

impl RegionRam {
    pub fn new(regions: &[(u64, u64)]) -> Self {
        RegionRam { regions: regions.to_vec(), words: BTreeMap::new(), budget: None }
    }

    /// A window that accepts `budget` more writes and then refuses every one; the test keeps a clone of the cell to arm and re-arm it.
    pub fn with_budget(regions: &[(u64, u64)], budget: Rc<Cell<i64>>) -> Self {
        RegionRam { regions: regions.to_vec(), words: BTreeMap::new(), budget: Some(budget) }
    }

    fn covers(&self, pa: u64, len: u64) -> bool {
        pa.checked_add(len).is_some_and(|end| self.regions.iter().any(|&(s, f)| pa >= s && end <= s + f * 4096))
    }
}

/// Attach a window that refuses every write once `budget` writes have been made.
pub fn attach_budgeted(k: &mut Kernel, regions: &[(u64, u64)], budget: Rc<Cell<i64>>) {
    if k.attach_object_memory(Box::new(RegionRam::with_budget(regions, budget))).is_err() {
        panic!("the object-memory window attaches before anything exists");
    }
}

/// Attach a window over exactly `regions` to a freshly built real-memory kernel (nothing exists yet).
pub fn attach(k: &mut Kernel, regions: &[(u64, u64)]) {
    if k.attach_object_memory(Box::new(RegionRam::new(regions))).is_err() {
        panic!("the object-memory window attaches before anything exists");
    }
}

impl PhysMem for RegionRam {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        (pa % 8 == 0 && self.covers(pa, 8)).then(|| self.words.get(&pa).copied().unwrap_or(0))
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        if !self.covers(pa, out.len() as u64) {
            return false;
        }
        for (i, b) in out.iter_mut().enumerate() {
            let a = pa + i as u64;
            *b = self.words.get(&(a & !7)).copied().unwrap_or(0).to_le_bytes()[(a & 7) as usize];
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if !self.covers(pa, data.len() as u64) {
            return false;
        }
        if let Some(b) = &self.budget {
            if b.get() <= 0 {
                return false;
            }
            b.set(b.get() - 1);
        }
        for (i, b) in data.iter().enumerate() {
            let a = pa + i as u64;
            let mut w = self.words.get(&(a & !7)).copied().unwrap_or(0).to_le_bytes();
            w[(a & 7) as usize] = *b;
            self.words.insert(a & !7, u64::from_le_bytes(w));
        }
        true
    }
}
