// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 retire_task_cleanup: TEST-ONLY hooks of the task-state census (`taskstate.rs`). This file exists only in a test build (`#[cfg(test)] mod taskstate_hooks;` in the parent), so the
//! production kernel has no way to make a task appear in these tables, and the retype-rule census (`tests/f7_retype_only.rs`) does not see these inserts as object creation.
use super::*;

impl Kernel {
    pub(crate) fn footprint_o(&self, id: u64, out: &mut Vec<&'static str>) {
        if self.o.sc_of.get(&id).is_some() {
            out.push("KernelO.sc_of");
        }
        if self.ring_owned_by(id) {
            out.push("KernelO.rings");
        }
    }

    /// TEST HOOK: make `id` appear in every scheduling table that names a task.
    pub(crate) fn touch_o(&mut self, id: u64) {
        let _ = self.sc_of_insert(id, 7);
        if let Ok(ring) = synthyrion_ring::Ring::new(2, 2) {
            let frame = FRAME_OBJ_BASE | 0x7777;
            if self.ring_state_write(frame, Some(id), 0, &ring) {
                self.o.rings.insert(frame, frame);
            }
        }
    }
}
