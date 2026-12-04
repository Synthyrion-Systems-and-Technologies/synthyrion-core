// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 retire_task_cleanup: TEST-ONLY hooks of the task-state census (`taskstate.rs`). This file exists only in a test build (`#[cfg(test)] mod taskstate_hooks;` in the parent), so the
//! production kernel has no way to make a task appear in these tables, and the retype-rule census (`tests/f7_retype_only.rs`) does not see these inserts as object creation.
use super::*;

impl Kernel {
    /// The names (`taskstate.rs`) of the tables of this file that mention `id`.
    pub(crate) fn footprint_x(&self, id: u64, out: &mut Vec<&'static str>) {
        // the badged entries that name `id` as their target (found by the target word of the frame records)
        if let Ok(list) = self.x.badged.members_where(&self.spaces.obj_ram, 0, id) {
            if !list.is_empty() {
                out.push("KernelX.badged");
            }
        }
    }

    /// TEST HOOK: make `id` appear in every table of this file that names a task.
    pub(crate) fn touch_x(&mut self, id: u64) {
        // a badged entry naming `id`, in an allocator frame it owns (as a heap-created endpoint's is)
        if let Some(frame) = self.spaces.alloc_frame() {
            self.x.last_badged = self.x.last_badged.saturating_add(1);
            let pa = self.spaces.real_phys(frame);
            if self.x.badged.insert_at(&mut self.spaces.obj_ram, BADGED_TAG | self.x.last_badged, BadgedRec::new(id, 1), pa, Some(frame)).is_err() {
                let _ = self.spaces.free_frame(frame);
            }
        }
    }
}
