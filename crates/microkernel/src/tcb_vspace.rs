// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F8: the VSpace bind of a TCB, the seL4 way -- by CAPABILITY** (coordinator ruling CAPS-SEL4-MODEL-1 + rule 16). seL4's `TCB_Configure` takes a VSpace capability the caller holds. Here a VSpace is named by
//! the Task capability of a task that runs in it (F21), so the bind takes TWO capabilities found in the CALLER's own CSpace: the target Task capability (WRITE) and the donor Task capability (WRITE: the right a retyped Task capability is born with; the retyper of a task owns its address space) whose address space the target will run in. The kernel refuses, changing nothing:
//!   * a donor pointer that resolves to nothing the caller holds, a capability of another kind, or one without WRITE (`Denied`) -- a root can never be named by a number;
//!   * a donor that is not a task retyped out of an untyped region, or whose address space is the kernel's (root 0), or is not a page-table tree this kernel holds: no forged root (`Invalid`);
//!   * a donor that does not run in its own address space's partition (a task moved elsewhere by a partition override): that space is bound to ANOTHER partition (`Denied`);
//!   * a target that already carries a partition override naming another partition (`Denied`);
//!   * a bind that would put an armed, unscheduled kernel in a second partition (`SCHED-DOMAIN-1`, `Denied`);
//!   * a target that is not a fresh, unplaced task: the bind is the configuration of a fresh TCB, not a move (`Invalid`).
//! On success the target is placed in that space exactly as `place_authorized` places a task (`place_inner`: it joins the partition's virtual time) and can no longer be admitted a second time.
//!
//! PLANTS (cargo features, never shipped): `plant_vsbind_not_held` (a pointer that resolves to nothing is read as a raw task id), `plant_vsbind_cross_partition` (the partition checks are skipped),
//! `plant_vsbind_forged_root` (the retyped / kernel-root / known-tree checks are skipped).
use crate::*;
use synthyrion_caps::{ObjKind, Rights};

impl Kernel {
    /// **Bind a fresh task to the address space of the task named by `vspace`** (both pointers in `caller`'s CSpace). See the module header for every refusal.
    pub fn cs_tcb_bind_vspace(&mut self, caller: u64, target: (u64, u8), vspace: (u64, u8)) -> SysResult {
        let target = match self.cs_tcb_target_pub(caller, target, Rights::WRITE) {
            Ok(id) => id,
            Err(e) => return e,
        };
        let donor = match self.cs_cap(caller, vspace.0, vspace.1) {
            Ok((ObjKind::Task, object, rights, _)) if rights.contains(Rights::WRITE) => object,
            Ok(_) => return SysResult::Denied,
            #[cfg(feature = "plant_vsbind_not_held")]
            Err(_) => vspace.0,
            #[cfg(not(feature = "plant_vsbind_not_held"))]
            Err(_) => return SysResult::Denied,
        };
        if donor == target {
            return SysResult::Invalid;
        }
        let Some(d) = self.tasks.get(&donor) else { return SysResult::Invalid };
        let root = d.core(&self.spaces.obj_ram).aspace_root;
        let donor_partition = d.x(&self.spaces.obj_ram).sched_partition.unwrap_or(root);
        let donor_placed = !d.core(&self.spaces.obj_ram).awaiting_placement;
        #[cfg(not(feature = "plant_vsbind_forged_root"))]
        if !donor_placed || root == 0 || !self.is_retyped_task(donor) || !self.has_address_space(root) {
            return SysResult::Invalid;
        }
        #[cfg(feature = "plant_vsbind_forged_root")]
        let _ = donor_placed;
        let Some(t) = self.tasks.get(&target) else { return SysResult::Invalid };
        if !t.core(&self.spaces.obj_ram).awaiting_placement {
            return SysResult::Invalid;
        }
        #[cfg(not(feature = "plant_vsbind_cross_partition"))]
        if donor_partition != root || t.x(&self.spaces.obj_ram).sched_partition.is_some_and(|p| p != root) {
            return SysResult::Denied;
        }
        #[cfg(feature = "plant_vsbind_cross_partition")]
        let _ = donor_partition;
        if self.would_split_domains(root) {
            return SysResult::Denied;
        }
        if !self.place_inner(target, root) {
            return SysResult::Invalid;
        }
        self.o_fresh_remove(target);
        SysResult::Ok(0)
    }
}
