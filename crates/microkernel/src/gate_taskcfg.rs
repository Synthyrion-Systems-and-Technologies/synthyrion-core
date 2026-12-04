// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The kernel gate's task-configuration calls: a root task admits the task it retyped and gives it a CSpace** (ROWS lane, F24 part b; RELEASE-ALL-ROWS-1).
//!
//! `boot_root_task` hands the root task two authorities in its root CNode: the spawn authority (slot 4) and the schedule authority (slot 3). Until now only kernel code could use them
//! (`admit_task_object`, `set_task_cspace`), so a ring-3 root task could retype a Task object but never release or configure it. ABI-CPTR-1 presentation, as every wired call: `rdi` is the ADDRESS of the
//! authority capability in the CALLER'S OWN CSpace, `r9` its depth, every further capability a cptr at that same depth.
//!
//! * `task_admit` 140: `rdi` = the spawn authority (a Task capability on [`Kernel::SPAWN_OBJECT`], WRITE), `args[0]` = a Task capability (WRITE) for a freshly retyped task, `args[1]` = 1 when the
//!   task must be placed in a sandbox partition before it runs, 0 for the kernel partition. `OK` releases it (`admit_task_object`); a task that is not fresh, or a second admission, is `INVALID`; the kernel's
//!   own domain-isolation refusal (releasing an unconfined task into a second partition) is `DENIED`.
//! * `task_set_cspace` 141: `rdi` = the schedule authority (a Task capability on `SCHEDULE_OBJECT`, WRITE), `args[0]` = the Task capability (WRITE), `args[1]` = a CNode capability (a Memory capability,
//!   READ) that becomes the root of that task's CSpace.
//!
//! * `tcb_set_ipc_buffer` 144 (F8): `rdi` = the target Task capability (WRITE), `args[0]` = the buffer's virtual address (512-aligned, inside one range the target has mapped; 0 unbinds).
//! * `tcb_bind_vspace` 145 (F8): `rdi` = the target Task capability (WRITE, a fresh task the caller retyped), `args[0]` = a cptr of the DONOR Task capability (WRITE) whose address space the target will run in.
//!
//! Every number a caller passes is range-checked exactly (a confinement flag of 2 is `INVALID`, not 0). A refused call changes nothing. No allocation, no unchecked arithmetic.
use super::*;
use crate::gate::{lookup_status, st, After, GateCall, GateReturn};
use synthyrion_caps::{ObjKind, Rights};

/// The selectors this file serves (all are in `gate::WIRED`).
pub const TASKCFG_SELECTORS: [u32; 4] = [140, 141, 144, 145];

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: After::Return }
}

fn sys_status(r: Result<(), SysResult>) -> GateReturn {
    match r {
        Ok(()) => ret(st::OK, 0),
        Err(SysResult::Denied) => ret(st::DENIED, 0),
        Err(SysResult::Invalid) => ret(st::INVALID, 0),
        Err(SysResult::WouldBlock) => ret(st::WOULD_BLOCK, 0),
        Err(_) => ret(st::INVALID, 0),
    }
}

/// The ABI status of a `SysResult` answered by the F8 calls.
fn f8_status(r: SysResult) -> GateReturn {
    match r {
        SysResult::Ok(_) => ret(st::OK, 0),
        SysResult::Denied => ret(st::DENIED, 0),
        _ => ret(st::INVALID, 0),
    }
}

impl Kernel {
    /// Serve selectors 140, 141, 144 and 145 for `caller`, resolving every cptr in `caller`'s own CSpace.
    pub(crate) fn gate_taskcfg(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let depth = match u8::try_from(call.depth) {
            Ok(d) if (1..=64).contains(&d) => d,
            _ => return ret(st::INVALID, 0),
        };
        // the authority capability the slot holds: a Task capability with WRITE on the named authority object
        let authority = |k: &Kernel, object: u64| -> Result<(), GateReturn> {
            match k.cs_cap(caller, call.cptr, depth) {
                Ok((ObjKind::Task, o, r, _)) if (cfg!(feature = "plant_gate_taskcfg_noobject") || o == object) && (cfg!(feature = "plant_gate_taskcfg_norights") || r.contains(Rights::WRITE)) => Ok(()),
                Ok(_) => Err(ret(st::DENIED, 0)),
                Err(e) => Err(ret(lookup_status(e), 0)),
            }
        };
        let task_of = |k: &Kernel, cptr: u64| -> Result<u64, GateReturn> {
            match k.cs_cap(caller, cptr, depth) {
                Ok((ObjKind::Task, t, r, _)) if r.contains(Rights::WRITE) => Ok(t),
                Ok(_) => Err(ret(st::DENIED, 0)),
                Err(e) => Err(ret(lookup_status(e), 0)),
            }
        };
        match call.selector {
            140 => {
                let confined = match call.args[1] {
                    0 => false,
                    1 => true,
                    _ => return ret(st::INVALID, 0),
                };
                if let Err(r) = authority(self, Kernel::SPAWN_OBJECT) {
                    return r;
                }
                let task = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                let auth = self.sealed_spawn_cap(Rights::WRITE);
                sys_status(self.admit_task_object(&auth, task, confined))
            }
            141 => {
                if let Err(r) = authority(self, crate::SCHEDULE_OBJECT) {
                    return r;
                }
                let task = match task_of(self, call.args[0]) {
                    Ok(t) => t,
                    Err(r) => return r,
                };
                let cn = match self.cs_cap(caller, call.args[1], depth) {
                    Ok((ObjKind::Memory, o, r, _)) if r.contains(Rights::READ) => o,
                    Ok(_) => return ret(st::DENIED, 0),
                    Err(e) => return ret(lookup_status(e), 0),
                };
                if let Err(e) = self.set_task_cspace_object(task, cn) {
                    return ret(lookup_status(e), 0);
                }
                ret(st::OK, 0)
            }
            // F8: the target Task capability (WRITE) is at `rdi`; an empty slot is LOOKUP, another kind or a missing right DENIED, exactly as the other task rows answer.
            144 | 145 => {
                // PLANT (`plant_gate_f8_lookup`): the capability is not resolved here, so every failed lookup is answered by the method as DENIED instead of LOOKUP.
                #[cfg(not(feature = "plant_gate_f8_lookup"))]
                if let Err(r) = task_of(self, call.cptr) {
                    return r;
                }
                let r = if call.selector == 144 {
                    self.cs_tcb_set_ipc_buffer(caller, (call.cptr, depth), call.args[0])
                } else {
                    // the donor: a Task capability (WRITE) at the same depth
                    #[cfg(not(feature = "plant_gate_f8_lookup"))]
                    if let Err(r) = task_of(self, call.args[0]) {
                        return r;
                    }
                    self.cs_tcb_bind_vspace(caller, (call.cptr, depth), (call.args[0], depth))
                };
                f8_status(r)
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
