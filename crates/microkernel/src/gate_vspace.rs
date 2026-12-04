// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The kernel gate's root-path address-space calls: a root task gives the child it retyped a space of its own and hands it frames** (F24, the root-task address-space unit; VM strength with the
//! `boot_uefi` `rootas_scene`).
//!
//! * `task_set_vspace` 142: `rdi` = the schedule authority (a Task capability on `SCHEDULE_OBJECT`, WRITE), `args[0]` = a Task capability (WRITE) for a task the root retyped and ADMITTED CONFINED
//!   (`task_admit` 140 with `confined = 1`). The kernel places the task in a fresh address space whose ROOT TABLE IS A FRAME the caller retyped (`args[1]`, a Memory capability with WRITE; its model address is the root); the caller never names a
//!   bare number, and the tree is the task's alone (never the kernel's, never the caller's). `OK` returns the root as `value` (a label, not a physical address). When the kernel is armed and has no partition
//!   schedule, a second partition is refused: `DENIED` with the root the schedule must name in `value`; the root installs a schedule (row 32) naming it and calls again. A refusal changes nothing.
//! * `vspace_map_frame` 143: `rdi` = a frame (a Memory capability with MAP; WRITE for a writable mapping) retyped from an untyped, `args[0]` = a Task capability (WRITE) for the task whose own space
//!   receives it, `args[1]` = the 4 KiB aligned virtual address, `args[2]` = flags: bit 0 writable, no other bit (an executable mapping needs the freeze and the map-exec authority, which this row does
//!   not carry: `INVALID`). The target must be placed in a space of its own: the kernel's tree and a parked task are refused. Every rule of `cs_map_frame` (W^X, frozen frames, one frame per address)
//!   applies unchanged.
//!
//! * `frame_freeze` 146 (Memory capability, WRITE): drops the frame's write right for good; refused while a writable mapping of it is live.
//! * `vspace_map_exec` 147: maps a FROZEN frame read + execute (never writable) into a task that owns a space of its own; `args[2]` is the map-exec authority (a Task capability on `EXEC_MAP_OBJECT` with MAP and EXECUTE), `DENIED` without it, `NOT_FROZEN` (9) for a frame that still has its write right.
//!
//! No allocation beyond the kernel's own tables, no unchecked arithmetic: the root derivation is `checked_*` and refuses on overflow.
use super::*;
use crate::gate::{lookup_status, st, After, GateCall, GateReturn};
use synthyrion_caps::{ObjKind, Rights};

/// The selectors this file serves (both are in `gate::WIRED`).
pub const VSPACE_SELECTORS: [u32; 5] = [142, 143, 146, 147, 148];

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: After::Return }
}

fn map_status(e: MapError) -> u64 {
    match e {
        MapError::Denied | MapError::WrongColour => st::DENIED,
        MapError::Invalid | MapError::Corrupt => st::INVALID,
        MapError::Occupied => st::ALREADY_MAPPED,
        MapError::Exhausted => st::EXHAUSTED,
        MapError::WriteXorExecute => 7,
        MapError::NotFrozen => 9,
        MapError::Frozen => 10,
        MapError::FrozenOverlap => 11,
    }
}

impl Kernel {
    /// **The map-exec authority presented as a capability address** (shared by every gate row that can map a frame executable: `vspace_map_exec` 147 and, with `flags == 2`, `map_frame` 87 with the
    /// authority at `args[3]`). The slot `(cptr, depth)` of `caller`'s own CSpace must hold a Task capability on `EXEC_MAP_OBJECT` with MAP and EXECUTE; the sealed form the map path verifies is
    /// minted only from such a slot. `cptr == 0` (the null slot: nothing presented) and a wrong kind, object or right are `DENIED`; a slot that does not resolve is the lookup status. W^X is not
    /// decided here: the map path (`cs_map_frame`) still demands a frozen frame and refuses write + execute.
    pub(crate) fn exec_auth_at(&self, caller: u64, cptr: u64, depth: u8) -> Result<synthyrion_capauth::SealedCap, GateReturn> {
        if cptr == 0 {
            return Err(ret(st::DENIED, 0));
        }
        match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Task, o, r, _)) if o == crate::EXEC_MAP_OBJECT && (r.contains(Rights::MAP.union(Rights::EXECUTE)) || cfg!(feature = "plant_vspace_exec_noauth")) => {
                Ok(self.sealed_exec_map_cap(Rights::MAP.union(Rights::EXECUTE)))
            }
            Ok(_) => Err(ret(st::DENIED, 0)),
            Err(e) => Err(ret(lookup_status(e), 0)),
        }
    }

    /// A frame capability presented as a page-table page: a Memory capability with WRITE (the right to make the frame a table); PLANT `plant_vspace_table_unowned`: any Memory capability, whatever its rights.
    fn table_frame_at(&self, caller: u64, cptr: u64, depth: u8) -> Result<u64, GateReturn> {
        match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Memory, o, r, _)) if r.contains(Rights::WRITE) || cfg!(feature = "plant_vspace_table_unowned") => Ok(o),
            Ok(_) => Err(ret(st::DENIED, 0)),
            Err(e) => Err(ret(lookup_status(e), 0)),
        }
    }

    /// **RING-ONE-HEAVY-1: rows 142 (`vspace_place_task`) and 148 (`vspace_donate_table`), the two that carve a sidecar by retype.** They live apart from [`Kernel::gate_vspace`] so its light half never
    /// reaches the destroy queue.
    pub(crate) fn gate_vspace_heavy(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let depth = match u8::try_from(call.depth) {
            Ok(d) if (1..=64).contains(&d) => d,
            _ => return ret(st::INVALID, 0),
        };
        let task_of = |k: &Kernel, cptr: u64| -> Result<u64, GateReturn> {
            match k.cs_cap(caller, cptr, depth) {
                Ok((ObjKind::Task, t, r, _)) if r.contains(Rights::WRITE) => Ok(t),
                Ok(_) => Err(ret(st::DENIED, 0)),
                Err(e) => Err(ret(lookup_status(e), 0)),
            }
        };
        match call.selector {
            142 => {
                match self.cs_cap(caller, call.cptr, depth) {
                    Ok((ObjKind::Task, o, r, _)) if o == crate::SCHEDULE_OBJECT && r.contains(Rights::WRITE) => {}
                    Ok(_) => return ret(st::DENIED, 0),
                    Err(e) => return ret(lookup_status(e), 0),
                }
                let task = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                // the root table: a frame the caller retyped (Memory, WRITE) at args[1]; the new tree's root IS that frame
                let pml4 = match self.table_frame_at(caller, call.args[1], depth) {
                    Ok(f) => f,
                    Err(r) => return r,
                };
                match self.vspace_place_task(task, pml4) {
                    Ok(root) => ret(st::OK, root),
                    Err((SysResult::Denied, root)) => ret(st::DENIED, root),
                    Err((SysResult::WouldBlock, _)) => ret(st::EXHAUSTED, 0), // F7 step 3b-3a: the sidecar frame does not fit the root's untyped
                    Err((_, _)) => ret(st::INVALID, 0),
                }
            }
            // vspace_donate_table(task_cptr): the frame (Memory, WRITE) at rdi becomes a page-table page of the space of the task named by task_cptr (Task, WRITE)
            148 => {
                let task = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                let frame = match self.table_frame_at(caller, call.cptr, depth) {
                    Ok(f) => f,
                    Err(r) => return r,
                };
                match self.vspace_donate_table(task, frame) {
                    Ok(()) => ret(st::OK, 0),
                    Err(SysResult::Denied) => ret(st::DENIED, 0),
                    Err(SysResult::WouldBlock) => ret(st::EXHAUSTED, 0), // F7 step 3b-3a: the sidecar frame does not fit the donated frame's untyped
                    Err(_) => ret(st::INVALID, 0),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// Serve selectors 142, 143, 146, 147 and 148 for `caller`, resolving every cptr in `caller`'s own CSpace.
    pub(crate) fn gate_vspace(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let depth = match u8::try_from(call.depth) {
            Ok(d) if (1..=64).contains(&d) => d,
            _ => return ret(st::INVALID, 0),
        };
        let task_of = |k: &Kernel, cptr: u64| -> Result<u64, GateReturn> {
            match k.cs_cap(caller, cptr, depth) {
                Ok((ObjKind::Task, t, r, _)) if r.contains(Rights::WRITE) => Ok(t),
                Ok(_) => Err(ret(st::DENIED, 0)),
                Err(e) => Err(ret(lookup_status(e), 0)),
            }
        };
        match call.selector {
            143 => {
                // flags: bit 0 only
                let write = match call.args[2] {
                    0 => false,
                    1 => true,
                    _ => return ret(st::INVALID, 0),
                };
                let target = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                // a frame slot that does not resolve is a LOOKUP failure (cs_map_frame would fold it into DENIED)
                #[cfg(not(feature = "plant_noroot_map"))]
                let held = self.cs_cap(caller, call.cptr, depth);
                #[cfg(feature = "plant_noroot_map")]
                let held = self.cs_cap_any_task(caller, call.cptr, depth); // PLANT: a capability the caller's own CSpace does not hold is found in another task's
                if let Err(e) = held {
                    return ret(lookup_status(e), 0);
                }
                // the target must own a space of its own: the kernel's tree and a parked task are never a destination of this row
                if self.own_space_root(target).is_none() && !cfg!(feature = "plant_vspace_map_kernel_space") {
                    return ret(st::INVALID, 0);
                }
                match self.cs_map_frame(caller, call.cptr, depth, target, call.args[1], write, false, None) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(map_status(e), 0),
                }
            }
            // frame_freeze: the frame (Memory, WRITE) at rdi loses its write right for good (no live writable mapping may remain: unmap it first)
            146 => {
                let id = match self.cs_cap(caller, call.cptr, depth) {
                    Ok((ObjKind::Memory, o, r, _)) if r.contains(Rights::WRITE) => o,
                    Ok(_) => return ret(st::DENIED, 0),
                    Err(e) => return ret(lookup_status(e), 0),
                };
                match self.freeze_frame_id(id) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(map_status(e), 0),
                }
            }
            // vspace_map_exec: a FROZEN frame (Memory, MAP) is mapped read + execute into a task that owns a space; the map-exec authority (a Task capability on EXEC_MAP_OBJECT with MAP and EXECUTE) is the capability at args[2]
            147 => {
                let target = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                if let Err(e) = self.cs_cap(caller, call.cptr, depth) {
                    return ret(lookup_status(e), 0);
                }
                let auth = match self.exec_auth_at(caller, call.args[2], depth) {
                    Ok(a) => a,
                    Err(r) => return r,
                };
                if self.own_space_root(target).is_none() {
                    return ret(st::INVALID, 0);
                }
                match self.cs_map_frame(caller, call.cptr, depth, target, call.args[1], false, true, Some(&auth)) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(map_status(e), 0),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
