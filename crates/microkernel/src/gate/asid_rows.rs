// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21 U3, the ASID and VSpace rows**: 89 `asid_assign`, 90 `frame_flush`, 91 `frame_unify`, 92 `frame_unmap` (defined since B13, not served until now) and 106 `asid_pool_make` (new). Like `tcb_rows` and
//! `cnode_rows` they are the kernel's by-pointer methods (`asidcs.rs`) behind ABI 2.0 presentation: `rdi` is a `cptr` in the CALLER'S OWN CSpace at `r9` bits; a capability an argument names (the task of
//! rows 89 and 92, the untyped and the destination CNode of row 106) is resolved at the same depth. Every narrowing is `try_from` with an explicit refusal, and a refusal changes nothing.
use super::*;
use crate::asidcs::VsError;

/// Status words of the B13 rows that `st` does not name (`synthyrion_abi::def` row comments): the large-frame-over-frozen-code refusal and the two cache-range refusals.
const FROZEN_OVERLAP: u64 = 11;
const EMPTY: u64 = 12;
const OUT_OF_FRAME: u64 = 13;

fn map_status(e: MapError) -> u64 {
    match e {
        MapError::Denied | MapError::WrongColour => st::DENIED,
        MapError::Invalid | MapError::Corrupt => st::INVALID,
        MapError::Occupied => st::ALREADY_MAPPED,
        MapError::Exhausted => st::EXHAUSTED,
        MapError::WriteXorExecute => 7,
        MapError::NotFrozen => 9,
        MapError::Frozen => 10,
        MapError::FrozenOverlap => FROZEN_OVERLAP,
    }
}

fn vs_status(e: VsError) -> u64 {
    match e {
        VsError::Cs(e) => lookup_status(e),
        VsError::Obj(ObjError::Denied) => st::DENIED,
        VsError::Obj(ObjError::Invalid) => st::INVALID,
        VsError::Obj(ObjError::Exhausted) => st::EXHAUSTED,
        VsError::Obj(ObjError::Revoking) => st::WOULD_BLOCK,
        VsError::Flush(FlushError::Denied) => st::DENIED,
        VsError::Flush(FlushError::Invalid) => st::INVALID,
        VsError::Flush(FlushError::Empty) => EMPTY,
        VsError::Flush(FlushError::OutOfFrame) => OUT_OF_FRAME,
        VsError::Map(e) => map_status(e),
    }
}

impl Kernel {
    /// **RING-ONE-HEAVY-1: row 106 (`asid_pool_make`), the one ASID row that runs a retype.** It lives apart from [`Kernel::serve_asid_rows`] so the family's light half never reaches the destroy
    /// queue.
    pub(super) fn serve_asid_rows_heavy(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        if call.depth == 0 || call.depth > 64 {
            return ret(st::INVALID, 0);
        }
        let Ok(depth) = u8::try_from(call.depth) else { return ret(st::INVALID, 0) };
        let here = (call.cptr, depth);
        match call.selector {
            // asid_pool_make(ut_cptr, pcids, dest_cptr, dest_index): the ASID control (WRITE) at rdi.
            106 => {
                let (Ok(pcids), Ok(dest_index)) = (u16::try_from(call.args[1]), usize::try_from(call.args[3])) else { return ret(st::INVALID, 0) };
                match self.cs_asid_pool_make(caller, here, (call.args[0], depth), pcids, (call.args[2], depth), dest_index) {
                    Ok(()) => ret(st::OK, u64::from(pcids)),
                    Err(e) => ret(vs_status(e), 0),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// Serve one of rows 89, 90, 91, 92 and 106 (the caller, `serve`, passes only those).
    pub(super) fn serve_asid_rows(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        // (Layered with the CSpace lookup, which refuses a bad depth itself: no plant convicts this check alone, so it carries none.)
        if call.depth == 0 || call.depth > 64 {
            return ret(st::INVALID, 0);
        }
        let Ok(depth) = u8::try_from(call.depth) else { return ret(st::INVALID, 0) };
        let here = (call.cptr, depth);
        match call.selector {
            // asid_assign(task_cptr): the pool (WRITE) at rdi; the Task capability (WRITE) at task_cptr names whose address space is bound.
            89 => match self.cs_asid_assign(caller, here, (call.args[0], depth)) {
                Ok(()) => ret(st::OK, 0),
                Err(e) => ret(vs_status(e), 0),
            },
            // frame_flush(off, len) / frame_unify(off, len): the frame (READ) at rdi; Ok(line count), never an address.
            90 | 91 => match self.cs_frame_flush(caller, here, call.args[0], call.args[1], call.selector == 91) {
                Ok(lines) => ret(st::OK, lines),
                Err(e) => ret(vs_status(e), 0),
            },
            // map_frame(task_cptr, virt, flags, exec_auth_cptr): the frame (MAP; WRITE for a writable mapping) at rdi; the Task capability (WRITE) at task_cptr names the address space. flags: bit0
            // writable, bit1 executable, nothing above. Write + execute is WRITE_EXECUTE (the rule, whatever else is wrong). An EXECUTABLE mapping (flags == 2) presents the map-exec authority at
            // args[3] (`exec_auth_at`: MAP + EXECUTE on EXEC_MAP_OBJECT; 0 = nothing presented = DENIED) and needs a FROZEN frame (`cs_map_frame`: NOT_FROZEN otherwise).
            87 => {
                let flags = call.args[2];
                if flags >> 2 != 0 {
                    return ret(st::INVALID, 0);
                }
                // PLANT (`plant_gate_mapframe_wx`): write + execute is not refused by name here; the write bit alone goes on to the kernel and the page is mapped writable.
                if flags & 3 == 3 && !cfg!(feature = "plant_gate_mapframe_wx") {
                    return ret(7, 0);
                }
                let exec = flags & 2 != 0 && flags & 1 == 0;
                let auth = if exec {
                    match self.exec_auth_at(caller, call.args[3], depth) {
                        Ok(a) => Some(a),
                        Err(r) => return r,
                    }
                } else {
                    None
                };
                match self.cs_frame_map(caller, here, (call.args[0], depth), call.args[1], flags & 1 != 0, exec, auth.as_ref()) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(vs_status(e), 0),
                }
            }
            // frame_unmap(task_cptr, virt): the frame (MAP) at rdi; the Task capability (WRITE) at task_cptr names the address space.
            92 => match self.cs_frame_unmap(caller, here, (call.args[0], depth), call.args[1]) {
                Ok(()) => ret(st::OK, 0),
                Err(e) => ret(vs_status(e), 0),
            },
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
