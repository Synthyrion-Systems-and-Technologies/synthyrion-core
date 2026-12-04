// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE INSTALLED PARTITION SCHEDULE IN A FIXED STORE** (F29 A2, lane PHASE1-ROWS, 2026-11-16). `Kernel::partition_schedule` was a `Vec<Window>`: installing replaced it, and the replaced Vec
//! (and, on a refusal, the caller's) was FREED, which is allocator work with no cost model (WCET-DROP-HEAP-1), so `set_partition_schedule` was PENDING with no missing row but that one.
//!
//! Now the schedule is `MAX_PARTITION_WINDOWS` windows allocated ONCE at kernel construction, and a length. An install copies the caller's slice into the store with one counted loop; a
//! refusal never writes; nothing is allocated or freed after construction. The store is a boxed slice, NOT an inline array: 256 windows are 4 KB and `Kernel` is built on the stack by
//! `init_in*` (STACK-RED-MAIN-1, budget 16,384 B; measured 9,608 B before this unit, so an inline array would still fit, but it would eat 4 KB of that margin for every later unit; this is a margin
//! choice, NOT a correctness property, and no test claims otherwise). PLANT `plant_f29_partsched_write_first` (in `Kernel::install_partition_schedule`) writes the store before the validity scan: a
//! refused install then leaves a half-replaced schedule, and `partition_noheap` must convict it.
use crate::{Window, MAX_PARTITION_WINDOWS};

const EMPTY: Window = Window { partition: 0, ticks: 0 };

pub(crate) struct PartSched {
    w: alloc::boxed::Box<[Window]>,
    n: usize,
}

impl PartSched {
    /// The one allocation (kernel construction).
    pub(crate) fn new() -> Self {
        PartSched { w: alloc::vec![EMPTY; MAX_PARTITION_WINDOWS].into_boxed_slice(), n: 0 }
    }

    /// The installed windows (empty = not partitioned in time).
    pub(crate) fn as_slice(&self) -> &[Window] {
        self.w.get(..self.n).unwrap_or(&[])
    }

    pub(crate) fn len(&self) -> usize {
        self.n
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Back to unscheduled: the length drops, nothing is freed.
    pub(crate) fn clear(&mut self) {
        self.n = 0;
    }

    /// Copy `s` in. `false`, nothing written, when it does not fit. One counted loop over at most MAX_PARTITION_WINDOWS windows.
    pub(crate) fn install(&mut self, s: &[Window]) -> bool {
        if s.len() > MAX_PARTITION_WINDOWS {
            return false;
        }
        self.copy(s);
        self.n = s.len();
        true
    }

    pub(crate) fn copy(&mut self, s: &[Window]) {
        let mut i = 0usize;
        while i < s.len() && i < MAX_PARTITION_WINDOWS {
            if let (Some(d), Some(x)) = (self.w.get_mut(i), s.get(i)) {
                *d = *x;
            }
            i = i.saturating_add(1);
        }
    }
}
