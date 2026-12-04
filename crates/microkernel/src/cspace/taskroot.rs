// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TASK -> ROOT CNODE BINDING LIVES IN THE TASK'S OWN SEALED CORE** (F6F7 task-row family, unit 2). It was `KernelC::roots`, a heap map (`RootMap`, two guarded copies per binding) from a task id to
//! the CNode that is the root of its CSpace. A task object is charged for its frames, so the binding is now a field of the row that is already there: `TaskCore::root`, the tenth data word of the sealed core
//! (flag bit 6 says it is present, the word is the CNode's object id, a FULL word). The row's check words bind it to its place, the parity word rebuilds one bad word, and the task scrubber
//! (`Task::scrub_frame`) repairs it; a core that cannot be read at all reads as `TaskCore::dead()` (no root): the task has no CSpace, its authority is withdrawn, FAIL CLOSED, exactly what the old
//! map did with a binding it could not repair.
//!
//! The binding leaves with the task row (the frame is the task's own), so a task id that is reused starts with no root.
use super::*;

impl Kernel {
    /// The CNode `task`'s CSpace is rooted at, as the sealed core says (`None`: no such task, no binding, or a core that does not read).
    pub(crate) fn task_root(&self, task: u64) -> Option<u64> {
        match self.tasks.get(&task) {
            Some(t) => t.core(&self.spaces.obj_ram).root,
            None => None,
        }
    }

    /// Bind (or, with `None`, unbind) `task`'s CSpace root: one core update. `false` for a task that does not exist.
    pub(crate) fn set_task_root(&mut self, task: u64, root: Option<u64>) -> bool {
        match self.tasks.get_mut(&task) {
            Some(t) => {
                t.update_core(&mut self.spaces.obj_ram, |p| p.root = root);
                // PLANT (`plant_task_root_heap`, never shipped): the binding is also kept on the kernel heap again, which tests/task_root_in_frame.rs convicts
                #[cfg(feature = "plant_task_root_heap")]
                core::mem::forget(core::hint::black_box(alloc::boxed::Box::new([task, root.unwrap_or(0), 0, 0])));
                true
            }
            None => false,
        }
    }

    /// A CNode leaves every task's CSpace root at once: a counted walk over the task table (at most `MAX_TASKS` rows).
    pub(crate) fn drop_roots_of_cnode(&mut self, cn: u64) {
        let mut rows = self.tasks.values_mut();
        while let Some(t) = rows.next() {
            if t.core(&self.spaces.obj_ram).root == Some(cn) {
                t.update_core(&mut self.spaces.obj_ram, |p| p.root = None);
            }
        }
    }
}
