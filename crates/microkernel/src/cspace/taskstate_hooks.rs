// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 retire_task_cleanup: TEST-ONLY hooks of the task-state census (`taskstate.rs`). This file exists only in a test build (`#[cfg(test)] mod taskstate_hooks;` in the parent), so the
//! production kernel has no way to make a task appear in these tables, and the retype-rule census (`tests/f7_retype_only.rs`) does not see these inserts as object creation.
use super::*;

impl Kernel {
    /// F6F7: `KernelC` holds no collection keyed by a task id any more (the root binding is a word of the task's own sealed core and leaves with the row), so it adds nothing to the footprint.
    pub(crate) fn footprint_c(&self, _id: u64, _out: &mut Vec<&'static str>) {}

    /// F6F7: nothing in `KernelC` to touch (see `footprint_c`).
    pub(crate) fn touch_c(&mut self, _id: u64) {}
}
