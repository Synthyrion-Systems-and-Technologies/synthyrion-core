// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 (F28a), the TCB and scheduling family**: the kernel-gate rows 32, 33, 44-47, 51-53, 56-59, 82-86, 99 and 100. They are the existing `Kernel` methods behind ABI 2.0 presentation, and
//! nothing else: `serve` hands the selector to [`Kernel::serve_tcb`], which is the family's contiguous block (so another lane's arms in `serve` do not collide with it).
//!
//! **How a capability arrives.** `rdi` is a `cptr` in the CALLER'S OWN CSpace at `r9` bits (depth); every capability-valued argument of the same call is a `cptr` at that depth. The slot is resolved
//! by `cs_cap` (kind and rights as the CSpace holds them), the kind and the needed rights are checked HERE, and only then is a sealed capability minted from exactly what the slot holds - never more -
//! to call the method, which verifies it again. A pointer goes through [`UserMem`] and answers `INVALID` when any byte lies outside the caller's memory. Every narrowing is `try_from` / `checked_*`
//! with an explicit refusal; there is no saturating arithmetic in a permission or range decision.
//!
//! **A capability a call CREATES** (row 51) is installed in a CNode slot the caller names (the retype convention), never written out as bytes.
use super::*;
use crate::pure::Window;
use crate::{MAX_PARTITION_WINDOWS, TCB_REGS};
use synthyrion_capauth::SealedCap;

/// Bytes of one register image (`TCB_REGS` u64 words).
const REG_BYTES: usize = TCB_REGS * 8;
// R15-H3: the loop over the output bytes of tcb_read_registers is `for k in 0..144` (a literal the loop-row binder reads); this pins it to REG_BYTES.
const _: () = assert!(REG_BYTES == 144);
/// Bytes of one schedule window on the wire: {partition, ticks}.
const WINDOW_BYTES: usize = 16;
/// Bytes of the `tcb_configure` record: {present-mask, priority, mcp, weight, fault-handler cptr}.
const CONFIG_BYTES: usize = 5 * 8;

pub(super) fn slot_err(e: SlotRetypeError) -> GateReturn {
    match e {
        SlotRetypeError::Cs(e) => ret(lookup_status(e), 0),
        SlotRetypeError::Obj(ObjError::Denied) => ret(st::DENIED, 0),
        SlotRetypeError::Obj(ObjError::Invalid) => ret(st::INVALID, 0),
        SlotRetypeError::Obj(ObjError::Exhausted) => ret(st::EXHAUSTED, 0),
        SlotRetypeError::Obj(ObjError::Revoking) => ret(st::WOULD_BLOCK, 0),
    }
}

/// **R15-H3**: word `k` of `bytes`, little-endian (0 for a word that does not exist). One straight-line body: a `get` of the range, a fixed-size conversion and `from_le_bytes`, no iterator, no closure and
/// no loop (it replaces the `from_fn` adaptor `words_of`, whose closure position the analysis could not name). The callers walk the words with a counted `for`.
pub(super) fn word_le(bytes: &[u8], k: usize) -> u64 {
    let lo = k.saturating_mul(8);
    let hi = lo.saturating_add(8);
    let Some(c) = bytes.get(lo..hi) else { return 0 };
    match <[u8; 8]>::try_from(c) {
        Ok(a) => u64::from_le_bytes(a),
        Err(_) => 0,
    }
}

impl Kernel {
    /// The capability in the caller's slot `(cptr, depth)` as a sealed capability, if it is of `kind` and holds `need`. Returns it with the object it names.
    pub(super) fn tcb_slot(&self, caller: u64, cptr: u64, depth: u64, kind: ObjKind, need: Rights) -> Result<(SealedCap, u64), GateReturn> {
        let Ok(d) = u8::try_from(depth) else { return Err(ret(st::INVALID, 0)) };
        if d == 0 || d > 64 {
            return Err(ret(st::INVALID, 0));
        }
        match self.cs_cap(caller, cptr, d) {
            Ok((got, object, rights, _)) if got == kind => {
                if rights.contains(need) {
                    Ok((self.cap_authority.mint(kind, object, rights), object))
                } else {
                    Err(ret(st::DENIED, 0))
                }
            }
            // PLANT (`plant_gate_wrong_refusal`): a capability of the wrong kind is answered INVALID instead of DENIED.
            Ok(_) => Err(ret(if cfg!(feature = "plant_gate_wrong_refusal") { st::INVALID } else { st::DENIED }, 0)),
            Err(e) => Err(ret(lookup_status(e), 0)),
        }
    }

    /// Check the capability presented at `rdi` (kind and right) and answer the ABI status for a refusal; the operation itself is done by the `cs_tcb_*` method that resolves the same pointer.
    fn tcb_check(&self, caller: u64, call: &GateCall, kind: ObjKind, need: Rights) -> Result<(), GateReturn> {
        self.tcb_slot(caller, call.cptr, call.depth, kind, need).map(|_| ())
    }

    /// A Task capability with `need`, presented at `rdi`, as a sealed capability (for the methods that take one).
    fn tcb_task(&self, caller: u64, call: &GateCall, need: Rights) -> Result<SealedCap, GateReturn> {
        self.tcb_slot(caller, call.cptr, call.depth, ObjKind::Task, need).map(|(c, _)| c)
    }

    /// The partition-schedule authority, presented at `rdi`: a Task capability with WRITE whose object is the schedule object (any other Task capability is refused).
    pub(super) fn tcb_schedule(&self, caller: u64, call: &GateCall) -> Result<SealedCap, GateReturn> {
        match self.tcb_slot(caller, call.cptr, call.depth, ObjKind::Task, Rights::WRITE) {
            Ok((c, object)) if object == SCHEDULE_OBJECT => Ok(c),
            Ok(_) => Err(ret(st::DENIED, 0)),
            Err(r) => Err(r),
        }
    }

    /// **RING-ONE-HEAVY-1: row 51 (`create_sched_context`), the one TCB row that runs a retype** (and so can destroy what the slot held). It lives apart from [`Kernel::serve_tcb`] so the family's
    /// light half never reaches the destroy queue.
    pub(super) fn serve_tcb_heavy(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let depth = call.depth;
        match call.selector {
            // create_sched_context(budget, period, dest_cptr, dest_index): ABI 2.0 - the scheduling-context capability is installed in the CNode slot the caller names (the retype convention),
            // made out of the untyped region at rdi (WRITE).
            51 => {
                let (Ok(dest_index), Ok(d)) = (usize::try_from(call.args[3]), u8::try_from(depth)) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                let kind = RetypeKind::SchedContext { budget: call.args[0], period: call.args[1] };
                match self.cs_retype(caller, (call.cptr, d), kind, 1, (call.args[2], d), dest_index) {
                    Ok(()) => ret(st::OK, 1),
                    Err(e) => slot_err(e),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// Serve one TCB / scheduling row. The caller (`serve`) passes only the selectors of the family (`WIRED` lists them).
    pub(super) fn serve_tcb(&mut self, caller: u64, call: &GateCall, mem: &mut dyn UserMem) -> GateReturn {
        let depth = call.depth;
        // the plant: a disclosed exception (`KNOWN_OVER` in tests/stack_frames.rs) grows by 2 KiB
        #[cfg(feature = "plant_frame_known_grown")]
        let _pad = crate::FramePad::<2048>::new(caller as u8);
        match call.selector {
            // tcb_suspend() / tcb_resume() / tcb_write_registers(regs_ptr) / tcb_read_registers(out_ptr): the Task capability at rdi (WRITE; READ to read), by pointer in the caller's CSpace. The
            // operation is the existing `cs_tcb_*` method (one body, shared with the sealed call); the gate only gives the refusals their ABI statuses first (an empty slot is LOOKUP, depth 0 INVALID,
            // the wrong kind or right DENIED) and moves the register image through the caller's memory.
            82..=85 => {
                let need = if call.selector == 85 { Rights::READ } else { Rights::WRITE };
                if let Err(r) = self.tcb_check(caller, call, ObjKind::Task, need) {
                    return r;
                }
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                let at = (call.cptr, d);
                match call.selector {
                    82 => from_sys(self.cs_tcb_suspend(caller, at)),
                    83 => from_sys(self.cs_tcb_resume(caller, at)),
                    84 => {
                        let mut buf = [0u8; REG_BYTES];
                        if !mem.read(call.args[0], &mut buf) {
                            return ret(st::INVALID, 0);
                        }
                        let mut regs = [0u64; TCB_REGS];
                        // R15-H3: a counted `for` over the register words (it was `iter_mut().zip(words_of(..))`)
                        for i in 0..TCB_REGS {
                            if let Some(r) = regs.get_mut(i) {
                                *r = word_le(&buf, i);
                            }
                        }
                        from_sys(self.cs_tcb_write_registers(caller, at, &regs))
                    }
                    _ => {
                        let regs = match self.cs_tcb_read_registers(caller, at) {
                            Ok(r) => r,
                            Err(e) => return from_sys(e),
                        };
                        let mut out = [0u8; REG_BYTES];
                        // R15-H3: ONE counted `for` over the REG_BYTES output bytes (it was `chunks_exact_mut(8).zip(..)` with an inner `zip`): byte k is byte k % 8 of register word k / 8
                        for k in 0..144 {
                            let le = match regs.get(k / 8) {
                                Some(w) => w.to_le_bytes(),
                                None => [0u8; 8],
                            };
                            if let (Some(d), Some(s)) = (out.get_mut(k), le.get(k % 8)) {
                                *d = *s;
                            }
                        }
                        if mem.write(call.args[0], &out) { ret(st::OK, 0) } else { ret(st::INVALID, 0) }
                    }
                }
            }
            // set_fault_handler(handler_cptr): the task at rdi, WRITE; the handler is an Endpoint capability with WRITE at handler_cptr (same depth).
            44 => {
                let cap = match self.tcb_task(caller, call, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let handler = match self.tcb_slot(caller, call.args[0], depth, ObjKind::Endpoint, Rights::WRITE) {
                    Ok((c, _)) => c,
                    Err(r) => return r,
                };
                from_sys(self.set_fault_handler(&cap, &handler))
            }
            // set_timeout_handler(handler_cptr) (F10, seL4 TCB_SetTimeoutEndpoint): the task at rdi (WRITE), the handler's endpoint (WRITE) at handler_cptr.
            102 => {
                let cap = match self.tcb_task(caller, call, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let handler = match self.tcb_slot(caller, call.args[0], depth, ObjKind::Endpoint, Rights::WRITE) {
                    Ok((c, _)) => c,
                    Err(r) => return r,
                };
                from_sys(self.set_timeout_handler(&cap, &handler))
            }
            // clear_timeout_handler(): the task at rdi, WRITE.
            103 => {
                let cap = match self.tcb_task(caller, call, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                from_sys(self.clear_timeout_handler(&cap))
            }
            // clear_fault_handler() / restart_task(): the task at rdi, WRITE.
            45 | 46 => {
                let cap = match self.tcb_task(caller, call, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                from_sys(if call.selector == 45 { self.clear_fault_handler(&cap) } else { self.restart_task(&cap) })
            }
            // tcb_configure(config_ptr): the target Task capability (WRITE) at rdi; the CALLER is the authority (its own maximum controlled priority bounds priority and mcp); ALL-OR-NOTHING (the method
            // checks every field before it applies any). The record is {present-mask, priority, mcp, weight, fault-handler cptr}; the handler is an Endpoint capability (WRITE) at that cptr, same depth.
            86 => {
                if let Err(r) = self.tcb_check(caller, call, ObjKind::Task, Rights::WRITE) {
                    return r;
                }
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                let mut buf = [0u8; CONFIG_BYTES];
                if !mem.read(call.args[0], &mut buf) {
                    return ret(st::INVALID, 0);
                }
                let mut w = [0u64; 5];
                // R15-H3: a counted `for` over the five record words (it was `iter_mut().zip(words_of(..))`)
                for i in 0..5 {
                    if let Some(x) = w.get_mut(i) {
                        *x = word_le(&buf, i);
                    }
                }
                let mask = w[0];
                if mask > 0xF {
                    return ret(st::INVALID, 0); // a bit no field claims is the caller's arithmetic being wrong
                }
                let priority = if mask & 1 != 0 { match u8::try_from(w[1]) { Ok(p) => Some(p), Err(_) => return ret(st::INVALID, 0) } } else { None };
                let mcp = if mask & 2 != 0 { match u8::try_from(w[2]) { Ok(p) => Some(p), Err(_) => return ret(st::INVALID, 0) } } else { None };
                let weight = if mask & 4 != 0 { Some(w[3]) } else { None };
                let handler = if mask & 8 != 0 {
                    if let Err(r) = self.tcb_slot(caller, w[4], depth, ObjKind::Endpoint, Rights::WRITE) {
                        return r;
                    }
                    Some((w[4], d))
                } else {
                    None
                };
                from_sys(self.cs_tcb_configure(caller, (call.cptr, d), priority, mcp, handler, weight))
            }
            // set_task_priority(prio) / set_task_mcp(mcp): the target Task capability (WRITE) at rdi; the CALLER is the authority, so the value may not exceed ITS maximum controlled priority.
            56 | 57 => {
                if let Err(r) = self.tcb_check(caller, call, ObjKind::Task, Rights::WRITE) {
                    return r;
                }
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                let Ok(v) = u8::try_from(call.args[0]) else { return ret(st::INVALID, 0) };
                from_sys(if call.selector == 56 { self.cs_tcb_set_priority(caller, (call.cptr, d), v) } else { self.cs_tcb_set_mcp(caller, (call.cptr, d), v) })
            }
            // move_task_partition(task, partition): the schedule authority at rdi.
            47 => {
                let auth = match self.tcb_schedule(caller, call) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                from_sys(self.move_task_partition_sealed(&auth, call.args[0], call.args[1]))
            }
            // set_task_mcp_sealed(task, mcp) / clear_task_priority_sealed(task) / set_task_passive(task, passive) / bind_sched_context_notification(sched_context, notification).
            58 | 59 | 99 | 100 => {
                let auth = match self.tcb_schedule(caller, call) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                match call.selector {
                    58 => match u8::try_from(call.args[1]) {
                        Ok(m) => from_sys(self.set_task_mcp_sealed(&auth, call.args[0], m)),
                        Err(_) => ret(st::INVALID, 0),
                    },
                    59 => from_sys(self.clear_task_priority_sealed(&auth, call.args[0])),
                    99 => match call.args[1] {
                        0 => from_sys(self.set_task_passive(&auth, call.args[0], false)),
                        1 => from_sys(self.set_task_passive(&auth, call.args[0], true)),
                        _ => ret(st::INVALID, 0),
                    },
                    _ => from_sys(self.bind_sched_context_notification(&auth, call.args[0], call.args[1])),
                }
            }
            // set_partition_schedule(windows_ptr, count): the schedule authority at rdi; count windows of {partition, ticks} are read from the caller's memory.
            32 => {
                let auth = match self.tcb_schedule(caller, call) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let Ok(count) = usize::try_from(call.args[1]) else { return ret(st::INVALID, 0) };
                if count == 0 || count > MAX_PARTITION_WINDOWS {
                    return ret(st::INVALID, 0);
                }
                // F29 A2: the windows are decoded into a stack array of Windows (the same 4 KB the byte buffer took), one window per read: no heap value is built or dropped on any path (census R1: a
                // destructor may panic), and the kernel copies the slice into its fixed store. A failed read refuses the whole call before anything is installed.
                let mut sched = [Window { partition: 0, ticks: 0 }; MAX_PARTITION_WINDOWS];
                // R15-H3: a counted `for` of at most MAX_PARTITION_WINDOWS (count is refused above it), left at `count` (it was `while i < count` with a saturating counter, a closure chain and `words_of`)
                for i in 0..MAX_PARTITION_WINDOWS {
                    if i >= count {
                        break;
                    }
                    let mut raw = [0u8; WINDOW_BYTES];
                    let Ok(n) = u64::try_from(i) else { return ret(st::INVALID, 0) };
                    let Some(off) = n.checked_mul(WINDOW_BYTES as u64) else { return ret(st::INVALID, 0) };
                    let Some(at) = call.args[0].checked_add(off) else { return ret(st::INVALID, 0) };
                    if !mem.read(at, &mut raw) {
                        return ret(st::INVALID, 0);
                    }
                    if let Some(slot) = sched.get_mut(i) {
                        *slot = Window { partition: word_le(&raw, 0), ticks: word_le(&raw, 1) };
                    }
                }
                let Some(windows) = sched.get(..count) else { return ret(st::INVALID, 0) };
                from_sys(self.install_partition_schedule_sealed(&auth, windows))
            }
            // reset_partition_schedule(): the schedule authority at rdi.
            33 => match self.tcb_schedule(caller, call) {
                Ok(auth) => from_sys(self.reset_partition_schedule_sealed(&auth)),
                Err(r) => r,
            },
            // configure_sched_context(sc_cptr, budget, period, core) (F10 SchedControl, seL4 SchedControl_Configure; the core: per-core SchedControl): the schedule authority at rdi (WRITE), the scheduling context
            // (WRITE) at sc_cptr. The only way a context gets CPU time once object creation is sealed (a retype makes it unconfigured).
            101 => {
                let auth = match self.tcb_schedule(caller, call) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                match self.cs_configure_sched_context(caller, &auth, (call.args[0], d), call.args[3], call.args[1], call.args[2]) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => slot_err(e),
                }
            }
            // sched_context_consumed() (F10, seL4 SchedContext_Consumed): the scheduling context at rdi (WRITE); Ok(ticks consumed since the last read), and the count resets.
            104 => {
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                match self.cs_sched_context_consumed(caller, (call.cptr, d)) {
                    Ok(v) => ret(st::OK, v),
                    Err(e) => slot_err(e),
                }
            }
            // sched_context_yield_to() (F10, seL4 SchedContext_YieldTo): the scheduling context at rdi (WRITE); on OK the caller yields, and the task on that context runs first at its
            // priority.
            105 => {
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                match self.cs_sched_context_yield_to(caller, (call.cptr, d)) {
                    Ok(SysResult::Ok(_)) => GateReturn { status: st::OK, value: 0, after: After::Yield },
                    Ok(r) => from_sys(r),
                    Err(e) => slot_err(e),
                }
            }
            // bind_sched_context(task_cptr): the scheduling context at rdi (WRITE), the Task (WRITE) at task_cptr. unbind_sched_context(): the context at rdi.
            52 | 53 => {
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                let r = if call.selector == 52 {
                    self.cs_bind_sched_context(caller, (call.cptr, d), (call.args[0], d))
                } else {
                    self.cs_unbind_sched_context(caller, (call.cptr, d))
                };
                match r {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => slot_err(e),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}

/// R15-H3: `word_le` is the little-endian fold the `from_fn` adaptor it replaced computed, 0 past the end.
#[cfg(test)]
mod r15_h3_word_tests {
    use super::word_le;

    #[test]
    fn word_le_is_the_old_little_endian_fold() {
        let bytes: [u8; 21] = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(5));
        for k in 0..5 {
            let old = bytes.get(k * 8..k * 8 + 8).map(|h| h.iter().rev().fold(0u64, |acc, b| (acc << 8) | u64::from(*b))).unwrap_or(0);
            assert_eq!(word_le(&bytes, k), old, "word {k}");
        }
        assert_eq!(word_le(&[], 0), 0);
        assert_eq!(word_le(&bytes, usize::MAX), 0);
    }
}
