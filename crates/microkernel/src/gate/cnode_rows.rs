// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 (F28a), the CNode and untyped family that is not yet wired**: rows 50 `destroy_root_untyped`, 60 `cnode_install_initial` and 68 `slot_send`. Like `tcb_rows`, they are the existing
//! `Kernel` methods behind ABI 2.0 presentation: `rdi` is a `cptr` in the CALLER'S OWN CSpace at `r9` bits, the kind and rights are checked here, a sealed capability is minted from exactly
//! what the slot holds, and the method verifies it again. A pointer goes through [`UserMem`]; every narrowing is `try_from` with an explicit refusal.
//!
//! Row 60 is the BOOT authority (the schedule authority) installing a root-of-derivation capability: through the gate it refuses a reserved authority object (the schedule, spawn, sandbox,
//! exec-map, IOMMU and hypervisor objects), so a task holding the schedule authority cannot mint itself another authority it was not given; everything else is the method's own rule.
use super::*;
use crate::is_reserved_authority;

/// Bytes of the `cnode_install_initial` spec: {kind, object, rights, badge}.
const SPEC_BYTES: usize = 4 * 8;

/// The kind a spec word names (`synthyrion_abi::def::CAP_KINDS`), or `None`.
fn kind_of_word(w: u64) -> Option<ObjKind> {
    Some(match w {
        1 => ObjKind::Memory,
        2 => ObjKind::Endpoint,
        3 => ObjKind::Device,
        4 => ObjKind::Vault,
        5 => ObjKind::Task,
        6 => ObjKind::Notification,
        _ => return None,
    })
}

impl Kernel {
    /// Serve one of rows 50, 60 and 68 (the caller, `serve`, passes only those).
    pub(super) fn serve_cnode_rows(&mut self, caller: u64, call: &GateCall, mem: &mut dyn UserMem) -> GateReturn {
        let depth = call.depth;
        match call.selector {
            // destroy_root_untyped(): the untyped region at rdi (Memory, WRITE); Ok(frames given back).
            50 => {
                let ut = match self.tcb_slot(caller, call.cptr, depth, ObjKind::Memory, Rights::WRITE) {
                    Ok((c, _)) => c,
                    Err(r) => return r,
                };
                match self.destroy_root_untyped(&ut) {
                    Ok(n) => ret(st::OK, n as u64),
                    Err(ObjError::Denied) => ret(st::DENIED, 0),
                    Err(ObjError::Invalid) => ret(st::INVALID, 0),
                    Err(ObjError::Exhausted) => ret(st::EXHAUSTED, 0),
                    Err(ObjError::Revoking) => ret(st::WOULD_BLOCK, 0),
                }
            }
            // cnode_install_initial(cnode_cptr, idx, spec_ptr): the schedule authority at rdi; the CNode (Memory, WRITE) at cnode_cptr; the spec {kind, object, rights, badge} from the caller's memory.
            60 => {
                let auth = match self.tcb_schedule(caller, call) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let cnode = match self.tcb_slot(caller, call.args[0], depth, ObjKind::Memory, Rights::WRITE) {
                    Ok((c, _)) => c,
                    Err(r) => return r,
                };
                let Ok(idx) = usize::try_from(call.args[1]) else { return ret(st::INVALID, 0) };
                let mut buf = [0u8; SPEC_BYTES];
                if !mem.read(call.args[2], &mut buf) {
                    return ret(st::INVALID, 0);
                }
                let mut w = [0u64; 4];
                // R15-H3: a counted `for` over the four spec words (it was `iter_mut().zip(words_of(..))`)
                for i in 0..4 {
                    if let Some(x) = w.get_mut(i) {
                        *x = super::tcb_rows::word_le(&buf, i);
                    }
                }
                let (Some(kind), Some(rights)) = (kind_of_word(w[0]), rights_mask(w[2])) else { return ret(st::INVALID, 0) };
                // PLANT (`plant_gate_install_reserved`): the reserved-authority refusal is skipped.
                if is_reserved_authority(w[1]) && !cfg!(feature = "plant_gate_install_reserved") {
                    return ret(st::DENIED, 0);
                }
                match self.cnode_install_initial(&auth, &cnode, idx, kind, w[1], rights, w[3]) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(lookup_status(e), 0),
                }
            }
            // slot_send(idx, msg): the CNode (Memory, READ) at rdi; sends through the Endpoint (WRITE) the slot idx holds, carrying that capability's badge.
            68 => {
                let cnode = match self.tcb_slot(caller, call.cptr, depth, ObjKind::Memory, Rights::READ) {
                    Ok((c, _)) => c,
                    Err(r) => return r,
                };
                let Ok(idx) = usize::try_from(call.args[0]) else { return ret(st::INVALID, 0) };
                from_sys(self.slot_send(caller, &cnode, idx, call.args[1]))
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
