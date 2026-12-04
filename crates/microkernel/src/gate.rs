// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 / F28a: the kernel gate's dispatcher** (lane X86-KERNEL; owner rulings CAPS-SEL4-MODEL-1 "build seL4's model" and ABI-CPTR-1). A ring-3 program traps into the kernel
//! (the `syscall` instruction) with a register image; the arch layer decodes it into a [`GateCall`], hands the kernel a window onto the caller's memory ([`UserMem`]) and gets back a
//! [`GateReturn`]: the status word and value to put in `rax` / `rdx`, and what the CALLER does next (return, yield, block, exit).
//!
//! **ABI 2.0 presentation (ABI-CPTR-1).** A capability is NEVER passed as bytes: `rdi` is the capability address (`cptr`) in the CALLER'S OWN CSpace and `r9` the number of its
//! bits to resolve (`depth`, 1 ..= 64); the sealed capability stays inside the kernel. Every capability-valued argument of one call is resolved at that same depth. A capability that
//! a call CREATES is installed in a CNode slot the caller names, never written out as bytes. The status words are in `synthyrion_abi::def::status`.
//!
//! **What is wired, stated exactly** ([`WIRED`]): the selectors this dispatcher serves. Any other selector answers [`NOT_WIRED`] and changes nothing, BY NAME, never a silent no-op; a row of the
//! ABI definition may be marked `Wired` only if it is in [`WIRED`] (`synthyrion_abi/tests/wired_matches_dispatcher.rs` convicts both directions).
//!
//! **Pointers.** Every pointer the caller passes is read or written through [`UserMem`], which answers `false` for any byte outside memory the caller holds; the dispatcher then
//! answers `INVALID` and changes nothing. The page walk that implements `UserMem` on the machine is the arch layer's; a model implements it for the host tests.
use super::*;
use synthyrion_caps::{ObjKind, Rights};

mod cnode_rows;
mod io_rows;
mod tcb_rows;
mod asid_rows;

/// A window onto the CALLING task's memory. Both calls answer `false` (and transfer nothing) unless the whole range lies in memory the caller may access.
pub trait UserMem {
    /// Copy `out.len()` bytes from the caller's memory at `addr`.
    fn read(&self, addr: u64, out: &mut [u8]) -> bool;
    /// Copy `data` into the caller's memory at `addr`.
    fn write(&mut self, addr: u64, data: &[u8]) -> bool;
}

/// The register image of one trap, decoded: `rax` = selector, `rdi` = cptr, `r9` = depth, `rsi, rdx, r10, r8` = arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateCall {
    /// `rax`.
    pub selector: u64,
    /// `rdi`: the capability address in the caller's CSpace (ignored by rows that present no capability).
    pub cptr: u64,
    /// `r9`: how many bits of `cptr` to resolve.
    pub depth: u64,
    /// `rsi, rdx, r10, r8`.
    pub args: [u64; 4],
}

/// What the caller does after the trap returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum After {
    /// Resume the caller with the result.
    Return,
    /// Resume the caller at the back of its run queue.
    Yield,
    /// The caller is now blocked (it waits for a reply); resume it only when it is made runnable again.
    Block,
    /// The caller is gone (`exit`): never resume it.
    Exit(u64),
    /// **The kernel allowed an I/O port access and the ARCH LAYER performs it** (`ioport_in` / `ioport_out`, F19): the kernel decides, it never touches a port. For an `in` the arch layer
    /// puts the word it read in `rdx` (the returned `value` is 0 until then); an `out` has nothing to return. A refused call is `After::Return` and carries no access.
    Port(PortAccess),
}

/// The result of one trap: `rax` = `status`, `rdx` = `value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateReturn {
    pub status: u64,
    pub value: u64,
    pub after: After,
}

/// Status words of the gate: the ONE table in `synthyrion_abi::def::status`, re-exported (the kernel depends on `synthyrion_abi` already, no cycle). This used to be a local copy "so the kernel does not
/// depend on the definition crate" that a test was to pin equal; the copy had no such pin and the dependency exists, so the copy is gone and drift is impossible by construction.
/// (The old local list, kept here as the record: OK 0, DENIED 1, INVALID 2, WOULD_BLOCK 3, BOUNCED 4, EXHAUSTED 5, ALREADY_MAPPED 6, WRITE_EXECUTE 7, HITS_PROTECTED 8, UNMAPPED 9, PROTECTION 10,
/// NOT_WIRED 17, LOOKUP 18, MISSING_LEVEL 22.)
pub use synthyrion_abi::def::status as st;
pub use st::NOT_WIRED;
/// The `value` of an `INVALID` answer from a gate call whose undo could not put everything back (F27A-NEXT unit A). A plain refusal answers value 0; this is never 0, so a caller can tell
/// "nothing changed" from "something may remain" (the ASCII of "UNDO").
pub const UNDO_INCOMPLETE: u64 = 0x554E_444F;

/// **RING-ONE-HEAVY-1: the HEAVY selectors**, the ones whose arm can run the destroy queue or a revoke round: `retype` (48: retype-over destroys what the slot held), `cnode_copy` / `cnode_mint` /
/// `cnode_move` / `cnode_mutate` (61 - 64: an overwriting derive or move deletes the old occupant), `cnode_delete` (65) and `cnode_revoke_step` (66). [`Kernel::serve`] routes them to
/// `serve_heavy`; everything else is light (`serve_light`). A ring serves at most one heavy entry per `ring_enter`. The classification is TESTED from what each arm reaches
/// (`tests/ring_heavy.rs`, and the WCET row of `gate_serve_light`): a light arm that could reach the destroy queue would overflow the light bound.
pub const fn selector_is_heavy(selector: u64) -> bool {
    #[cfg(feature = "plant_gate_heavy_as_light")]
    {
        // the plant: delete and revoke are classified LIGHT (so a ring serves any number of them per call, and the light half answers NOT_WIRED)
        return matches!(selector, 48 | 51 | 37 | 54 | 106 | 136 | 142 | 148);
    }
    #[cfg(not(feature = "plant_gate_heavy_as_light"))]
    matches!(selector, 48 | 51 | 37 | 54 | 65 | 66 | 106 | 136 | 142 | 148)
}

/// The kernel-gate selectors this dispatcher serves. Append-only in step with the ABI definition's `Status::Wired` rows.
pub const WIRED: &[u32] = &[0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40, 41, 48, 54, 61, 62, 63, 64, 65, 66, 67, crate::ring::RING_CREATE, crate::ring::RING_ENTER,
    // the TCB and scheduling family (`gate/tcb_rows.rs`, `tcb_rows::TCB_ROWS`)
    32, 33, 44, 45, 46, 47, 51, 52, 53, 56, 57, 58, 59, 82, 83, 84, 85, 86, 99, 100, 101, 102, 103, 104, 105,
    // the CNode and untyped rows (`gate/cnode_rows.rs`)
    50, 60, 68,
    // the KERNEL-VIRT rows (`gate_virt.rs`)
    69, 72, 73, 75, 76, 77, 78, 79, 80, 81, 128, 129, 130, 131, 132, 133, 134, 136, 138, 149, 152, 153, 154, 155,
    // the IO spaces (F20, rows 93-98) and the I/O ports (F19, rows 110-113): `gate/io_rows.rs`
    93, 94, 95, 96, 97, 98, 110, 111, 112, 113,
    // the F18 IRQ rows (`irq_handler_*`, `irq_control_revoke`)
    114, 115, 116, 117, 118,
    // F24 b: a root task admits the task it retyped and gives it a CSpace (`gate_taskcfg.rs`)
    140, 141, 144, 145,
    // F28a U5: the driver report rows (`gate_driver.rs`)
    150, 151,
    // F24 root path: a root task gives its child an address space and hands it frames (`gate_vspace.rs`)
    142, 143, 146, 147, 148,
    // the ASID rows (`gate/asid_rows.rs`)
    87, 89, 90, 91, 92, 106];
/// **F29 ring enter: how many selectors [`WIRED`] holds** (a named capacity: `ring::ring_ok` scans it with ONE counted loop, whose WCET row is stated at this constant, `wcet_constants.tsv`). The assertion
/// below stops the BUILD when a selector is added to (or removed from) `WIRED` without this number following, so the loop row can never be understated by an append.
pub const WIRED_LEN: usize = 110;
const _: () = assert!(WIRED.len() == WIRED_LEN, "WIRED_LEN must equal the number of selectors in WIRED: update it and the WIRED_LEN row of docs/kernel/wcet/wcet_constants.tsv");

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: After::Return }
}

fn from_sys(r: SysResult) -> GateReturn {
    match r {
        SysResult::Ok(v) => ret(st::OK, v),
        SysResult::Denied => ret(st::DENIED, 0),
        SysResult::Invalid => ret(st::INVALID, 0),
        SysResult::WouldBlock => ret(st::WOULD_BLOCK, 0),
        SysResult::Bounced(v) => ret(st::BOUNCED, v),
    }
}

/// How a capability address that did not resolve is reported: a depth the CSpace cannot satisfy is `INVALID` (the caller's arithmetic is wrong); an address that
/// is well-formed but names nothing the caller holds (no root, a guard that does not match, an empty slot) is `LOOKUP`.
pub(crate) fn lookup_status(e: CsError) -> u64 {
    match e {
        CsError::Lookup(LookupFault::BadDepth) | CsError::Lookup(LookupFault::DepthMismatch) | CsError::Range | CsError::Invalid => st::INVALID,
        CsError::Denied => st::DENIED,
        CsError::Occupied => st::ALREADY_MAPPED, // the destination slot is not empty
        CsError::Busy => st::BUSY, // a containment job holds the parent (F29-CONTAIN-PREEMPT-1): retry
        CsError::Lookup(_) | CsError::Empty => st::LOOKUP,
    }
}

/// A rights mask from the caller: every bit must be one a right claims (a stray bit is the caller's arithmetic being wrong, `INVALID`, never silently dropped).
fn rights_mask(bits: u64) -> Option<Rights> {
    let b = u32::try_from(bits).ok()?;
    let r = Rights::from_bits_truncate(b);
    if u64::from(r.bits()) == bits { Some(r) } else { None }
}

/// Decode `retype`'s `kind` word (`synthyrion_abi::def::RETYPE_KIND_*`); `None` for a word that names nothing.
fn retype_kind(word: u64) -> Option<RetypeKind> {
    use synthyrion_abi::def::{RETYPE_KIND_ASID_CONTROL_FLAG, RETYPE_KIND_ASID_POOL_FLAG, RETYPE_KIND_CNODE_FLAG, RETYPE_KIND_LARGE_FRAME_FLAG, RETYPE_KIND_NOTIFICATION_FLAG, RETYPE_KIND_TASK_FLAG, RETYPE_KIND_VCPU_FLAG};
    let low = word & 0xFFFF_FFFF;
    let flags = word >> 32;
    match flags {
        0 if low == 0 => Some(RetypeKind::Frame),
        0 => Some(RetypeKind::Untyped { frames: low as usize }),
        f if f == RETYPE_KIND_CNODE_FLAG >> 32 => u8::try_from(low).ok().map(|bits| RetypeKind::CNode { bits }),
        f if f == RETYPE_KIND_LARGE_FRAME_FLAG >> 32 => match low {
            1 => Some(RetypeKind::Frame2M),
            2 => Some(RetypeKind::Frame1G),
            _ => None,
        },
        f if f == RETYPE_KIND_ASID_CONTROL_FLAG >> 32 => Some(RetypeKind::AsidControl),
        f if f == RETYPE_KIND_ASID_POOL_FLAG >> 32 => u16::try_from(low).ok().map(|pcids| RetypeKind::AsidPool { pcids }),
        f if f == RETYPE_KIND_TASK_FLAG >> 32 => Some(RetypeKind::Task),
        f if f == RETYPE_KIND_NOTIFICATION_FLAG >> 32 => Some(RetypeKind::Notification),
        // HEAP-1 E5: a paging-structure table of a guest-physical space
        f if f == synthyrion_abi::def::RETYPE_KIND_EPT_TABLE_FLAG >> 32 => Some(RetypeKind::EptTable),
        // F22a: the low word names the hardware family, exactly: 0 Intel (VT-x), 1 AMD (AMD-V), 2 ARM (F22 ARM); anything else names nothing. (RETYPE_KIND_EPT_FLAG is reserved for the EPT / NPT space, F22
        f if f == RETYPE_KIND_VCPU_FLAG >> 32 => match low {
            0 => Some(RetypeKind::Vcpu { backend: Backend::Vmx }),
            1 => Some(RetypeKind::Vcpu { backend: Backend::Svm }),
            // F25d: 3 = a RISC-V VCPU (H extension). 2 stays reserved for the ARM family (F22-ARM / F21).
            // PLANT (`plant_rv_retype_family_dropped`): family 3 names nothing -- a ring-3 VMM cannot make a RISC-V VCPU (gate_virt::retype_makes_a_vcpu_capability_in_the_named_slot...).
            #[cfg(not(feature = "plant_rv_retype_family_dropped"))]
            3 => Some(RetypeKind::RvVcpu),
            // F22 (ARM): family 2 = the ARM virtualization extensions (stage-2, GICv2 list registers). PLANT (`plant_gate_vcpu_family_any`): every family from 2 up names ARM.
            #[cfg(not(feature = "plant_gate_vcpu_family_any"))]
            2 => Some(RetypeKind::Vcpu { backend: Backend::Arm }),
            #[cfg(feature = "plant_gate_vcpu_family_any")]
            2.. => Some(RetypeKind::Vcpu { backend: Backend::Arm }),
            #[cfg(not(feature = "plant_gate_vcpu_family_any"))]
            _ => None,
        },
        _ => None,
    }
}

/// The `kind` word of a slot record (`synthyrion_abi::def::CAP_KINDS`).
fn kind_word(k: ObjKind) -> u64 {
    match k {
        ObjKind::Memory => 1,
        ObjKind::Endpoint => 2,
        ObjKind::Device => 3,
        ObjKind::Vault => 4,
        ObjKind::Task => 5,
        ObjKind::Notification => 6,
    }
}

/// Byte `k` of the little-endian bytes of the words `w` (0 past the last word): straight-line (R15-H3), shared by the two fixed-size encoders below, each a counted `for` over its own constant.
fn le_byte_of(w: &[u64], k: usize) -> u8 {
    let le = match w.get(k / 8) {
        Some(x) => x.to_le_bytes(),
        None => return 0,
    };
    match le.get(k % 8) {
        Some(b) => *b,
        None => 0,
    }
}

/// R15-H3: ONE counted `for k in 0..40` over the output bytes (it was an `iter().enumerate()` with a range-index `copy_from_slice` per word: an `IndexMut<Range>` and a `copy_from_slice` callee each); the bytes are the same.
fn words(w: [u64; 5]) -> [u8; 40] {
    let mut o = [0u8; 40];
    for k in 0..40 {
        if let Some(d) = o.get_mut(k) {
            *d = le_byte_of(&w, k);
        }
    }
    o
}

/// How many cptrs a message carries: `len`, at most [`MAX_XFER_CAPS`] (a longer list is the caller's mistake, `INVALID`).
fn cptr_count(len: u64) -> Result<usize, GateReturn> {
    match usize::try_from(len) {
        Ok(n) if n <= MAX_XFER_CAPS => Ok(n),
        _ => Err(ret(st::INVALID, 0)),
    }
}

/// Read the list of capability pointers a message carries: `len` little-endian words at `ptr` in the caller's memory, in one access (a range the caller cannot read is `INVALID`; nothing has
/// happened yet). Nothing is read for a list of length 0. The read goes through the memory trait (a dynamic call, not a curated panicking callee); the real implementer's own BLOCKED rows and callee-panic sites (`userwalk::<UserSpace as UserMem>::read`) are classified where they are defined.
fn read_cptr_list(mem: &mut dyn UserMem, ptr: u64, len: u64) -> Result<CptrList, GateReturn> {
    let n = cptr_count(len)?;
    let mut buf = [0u8; MAX_XFER_CAPS * 8];
    if n != 0 {
        let Some(dst) = buf.get_mut(..n.saturating_mul(8)) else { return Err(ret(st::INVALID, 0)) };
        if !mem.read(ptr, dst) {
            return Err(ret(st::INVALID, 0));
        }
    }
    Ok(CptrList::from_bytes(n, &buf))
}

/// The cptrs a message carries, held inline (no heap): at most [`MAX_XFER_CAPS`].
#[derive(Clone, Copy)]
struct CptrList {
    n: usize,
    v: [u64; MAX_XFER_CAPS],
}

impl CptrList {
    /// Word `k` of `buf`, little-endian (0 for a word that does not exist). No slice method that can panic: `get` with a range, then a fixed-size conversion.
    fn word(buf: &[u8; MAX_XFER_CAPS * 8], k: usize) -> u64 {
        let lo = k.saturating_mul(8);
        let hi = lo.saturating_add(8);
        match buf.get(lo..hi).and_then(|c| <[u8; 8]>::try_from(c).ok()) {
            Some(a) => u64::from_le_bytes(a),
            None => 0,
        }
    }

    /// The first `n` little-endian words of `buf` (`n` is at most [`MAX_XFER_CAPS`]; the rest stay 0).
    fn from_bytes(n: usize, buf: &[u8; MAX_XFER_CAPS * 8]) -> CptrList {
        let mut out = CptrList { n: n.min(MAX_XFER_CAPS), v: [0; MAX_XFER_CAPS] };
        // R15-H3: a counted `for` over MAX_XFER_CAPS words, left at `n` (it was `iter_mut().enumerate()`)
        for k in 0..MAX_XFER_CAPS {
            if k >= n {
                break;
            }
            if let Some(slot) = out.v.get_mut(k) {
                *slot = Self::word(buf, k);
            }
        }
        out
    }

    fn as_slice(&self) -> &[u64] {
        self.v.get(..self.n).unwrap_or(&[])
    }
}

/// Words of the record `receive` writes: {kind, from, msg, badge, ncaps_installed, task, ncaps_sent}.
const RECV_WORDS: usize = 7;
// R15-H3: `recv_bytes` loops `for k in 0..56` (a literal the loop-row binder reads); this pins it to RECV_WORDS * 8.
const _: () = assert!(RECV_WORDS * 8 == 56);

fn recv_bytes(w: [u64; RECV_WORDS]) -> [u8; RECV_WORDS * 8] {
    let mut o = [0u8; RECV_WORDS * 8];
    // R15-H3: ONE counted `for` over the RECV_WORDS * 8 output bytes (it was an `iter().enumerate()` with a range-index `copy_from_slice` per word)
    for k in 0..56 {
        if let Some(d) = o.get_mut(k) {
            *d = le_byte_of(&w, k);
        }
    }
    o
}

impl Kernel {
    /// **The gate's `receive`** (also the receive half of `reply_recv`): `cptr`/`depth` name an ENDPOINT capability with READ in the caller's CSpace, over the caller's OWN endpoint. The record goes to
    /// `out_ptr` (probed writable BEFORE anything is consumed). A Call / BadgedCall / Fault parks its reply capability in the caller's reply slot (one per task).
    fn gate_receive(&mut self, caller: u64, cptr: u64, depth: u8, out_ptr: u64, recv: (u64, usize), mem: &mut dyn UserMem) -> GateReturn {
        let (object, rights) = match self.cs_cap(caller, cptr, depth) {
            Ok((ObjKind::Endpoint, object, rights, _)) if rights.contains(Rights::READ) => (object, rights),
            Ok(_) => return ret(st::DENIED, 0),
            Err(e) => return ret(lookup_status(e), 0),
        };
        if object != caller {
            return ret(st::DENIED, 0); // only a task's own endpoint can be received on
        }
        if self.gate_reply_pending(caller) {
            return ret(st::INVALID, 0); // a reply is owed: answer it first (one reply slot per task)
        }
        if !mem.write(out_ptr, &[0u8; RECV_WORDS * 8]) {
            return ret(st::INVALID, 0); // the record could not be delivered: nothing is consumed
        }
        let sealed = self.cap_authority.mint(ObjKind::Endpoint, object, rights);
        let (received, taken) = match self.receive_taken(caller, &sealed) {
            Err(SysResult::Denied) => return ret(st::DENIED, 0),
            Err(_) => return ret(st::INVALID, 0),
            Ok(rt) => rt,
        };
        let mut put_reply = false;
        let mut rec = match received {
            Received::Empty => [0, 0, 0, 0, 0, 0, 0],
            Received::Msg { from, msg, .. } => [1, from, msg, 0, 0, 0, 0],
            Received::Call { from, msg, reply, .. } => {
                self.gate_reply_put(caller, reply);
                put_reply = true;
                [2, from, msg, 0, 0, 0, 0]
            }
            Received::Bounced(m) => [3, 0, m, 0, 0, 0, 0],
            Received::Signal(w) => [4, 0, w, 0, 0, 0, 0],
            Received::BadgedMsg { badge, from, msg, .. } => [5, from, msg, badge, 0, 0, 0],
            Received::BadgedCall { badge, from, msg, reply, .. } => {
                self.gate_reply_put(caller, reply);
                put_reply = true;
                [6, from, msg, badge, 0, 0, 0]
            }
            Received::Fault { task, reply, .. } => {
                self.gate_reply_put(caller, reply);
                put_reply = true;
                [7, 0, 0, 0, 0, task, 0]
            }
        };
        // the capabilities the message carried: installed in the slots the receiver named (copies, children of the sender's capabilities); what cannot be installed is not delivered and not counted
        let (sent, installed, journal) = self.gate_install_received_journaled(caller, recv.0, depth, recv.1);
        rec[4] = installed as u64;
        rec[6] = sent as u64;
        // The buffer was probed writable above, but the probe is not a lock: a concurrent unmap by another thread of the program between the probe and this write makes the write fail, with the
        // message already consumed (the record is built from it). That is reported as INVALID, never OK: answering OK with the record's kind would claim a delivery that did not happen
        // (ARC-KERN-031 TOCTOU audit). Under the big kernel lock the window does not exist (the unmap is itself a kernel entry); this is the backstop for a path that is not under it.
        if !mem.write(out_ptr, &recv_bytes(rec)) {
            // F27A-NEXT unit A: the call is ATOMIC. Everything the receive did is put back, in the reverse order: the installed copies, the reply slot, then the message itself (inbox entry, the
            // sender's in-flight slot, the signal word or the fault mark, the earlier transfer list). Each step is infallible by construction; a step that finds the state not as expected is
            // REPORTED (value `UNDO_INCOMPLETE`, never 0): the caller learns the restore is partial instead of getting a plain refusal.
            let mut whole = self.uninstall_xfer(&journal);
            // PLANT `plant_unreceive_skips_reply`: the reply capability stays parked
            if put_reply && !cfg!(feature = "plant_unreceive_skips_reply") {
                whole &= self.gate_reply_take(caller).is_some();
            }
            whole &= self.unreceive(caller, taken);
            return ret(st::INVALID, if whole { 0 } else { UNDO_INCOMPLETE });
        }
        ret(st::OK, rec[0])
    }

    /// **The gate's `reply`**: answer the call (or fault) the caller's last receive took. A refused reply keeps the slot (the right replier may retry).
    /// `list` are cptrs in the replier's own CSpace at `depth` (the reply carries them to the caller's receive slots, see [`Kernel::cs_reply_xfer`]; needs GRANT on the reply capability).
    fn gate_reply(&mut self, caller: u64, msg: u64, list: &[u64], depth: u8) -> GateReturn {
        let Some(cap) = self.gate_reply_take(caller) else { return ret(st::INVALID, 0) };
        let r = match self.cs_reply_xfer(caller, &cap, depth, msg, list) {
            Ok(r) => r,
            Err(e) => {
                self.gate_reply_put(caller, cap);
                return ret(lookup_status(e), 0);
            }
        };
        match r {
            SysResult::Ok(_) => ret(st::OK, 0),
            refused => {
                self.gate_reply_put(caller, cap);
                from_sys(refused)
            }
        }
    }

    /// What a task that was blocked in `call` sees when it is resumed: `(status, value)`: the reply word, or BOUNCED when the callee exited before answering. Consumes the call's result.
    /// The arch layer calls this when it resumes a woken caller (a task with no finished call gets `(OK, 0)`).
    pub fn gate_resume_value(&mut self, task: u64) -> (u64, u64) {
        if let Some(w) = self.gate_wait_take(task) {
            return match w {
                Ok(word) => (st::OK, word),
                Err(()) => (st::INVALID, 0), // the notification was destroyed under the wait
            };
        }
        match self.take_call_result(task) {
            Some(CallResult::Replied { msg, .. }) => {
                // PLANT `plant_xfer_reply_drops`: the reply's capabilities are discarded instead of installed
                if cfg!(feature = "plant_xfer_reply_drops") {
                    self.gate_set_call_recv(task, 0, 0, 0);
                } else {
                    let _installed = self.gate_install_reply(task); // land in the slots the call named; what cannot be installed is dropped, never the answer
                }
                (st::OK, msg)
            }
            Some(CallResult::Aborted) => {
                self.gate_set_call_recv(task, 0, 0, 0);
                (st::BOUNCED, 0)
            }
            None => (st::OK, 0),
        }
    }
}

impl Kernel {
    /// **The kernel gate** (the thin entry). `caller` is the trapping task (taken from the arch layer's per-core "current task", never from the register image). It decides nothing
    /// itself: it hands the call to [`Kernel::serve`], the one per-selector table. A selector that wraps the table (the submission ring) is handled HERE, before `serve`, so a ring entry,
    /// which calls `serve` directly, can never nest another ring.
    pub fn kernel_gate(&mut self, caller: u64, call: GateCall, mem: &mut dyn UserMem) -> GateReturn {
        // the submission ring (ASYNC-RING): its two selectors wrap `serve`, so they are handled HERE and are not in `serve`'s table; a ring entry calls `serve`, never this function.
        match call.selector {
            s if s == u64::from(crate::ring::RING_CREATE) => self.ring_create_call(caller, &call, mem),
            s if s == u64::from(crate::ring::RING_ENTER) => self.ring_enter_call(caller, &call, mem),
            _ => self.serve(caller, call, mem),
        }
    }

    /// **The per-selector table** ([`WIRED`] is its list; the single source). Serves exactly the selectors in [`WIRED`]; anything else is [`NOT_WIRED`] and changes nothing. Called by
    /// [`Kernel::kernel_gate`] and, once per submission entry, by the ring (which synthesizes one [`GateCall`] per entry): there is no second copy of the per-selector logic.
    pub fn serve(&mut self, caller: u64, call: GateCall, mem: &mut dyn UserMem) -> GateReturn {
        if selector_is_heavy(call.selector) {
            self.serve_heavy(caller, call, mem)
        } else {
            self.serve_light(caller, call, mem)
        }
    }

    /// **The HEAVY half of [`Kernel::serve`]** (RING-ONE-HEAVY-1): the selectors whose arm can run the destroy queue or a revoke round ([`selector_is_heavy`]). A ring serves at most ONE of these per
    /// `ring_enter`. Anything else answers `NOT_WIRED` and changes nothing.
    pub fn serve_heavy(&mut self, caller: u64, call: GateCall, mem: &mut dyn UserMem) -> GateReturn {
        let depth = call.depth;
        // a depth outside 1 ..= 64 is the caller's arithmetic being wrong; it must be refused BEFORE the narrowing to u8 (257 would otherwise wrap to 1). The plant drops this check.
        let depth_bad = !cfg!(feature = "plant_gate_depth_unchecked") && (depth == 0 || depth > 64);
        // the plant `plant_gate_wrong_root`: every task's pointers resolve in the FIRST task's CSpace
        #[cfg(feature = "plant_gate_wrong_root")]
        let caller_for_lookup = 1u64;
        #[cfg(not(feature = "plant_gate_wrong_root"))]
        let caller_for_lookup = caller;
        match call.selector {
            // retype(kind, count, dest_cptr, dest_index): untyped WRITE at rdi; the new capabilities go into the destination CNode.
            48 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                let Some(kind) = retype_kind(call.args[0]) else { return ret(st::INVALID, 0) };
                let (Ok(count), Ok(dest_index)) = (usize::try_from(call.args[1]), usize::try_from(call.args[3])) else { return ret(st::INVALID, 0) };
                match self.cs_retype(caller_for_lookup, (call.cptr, depth as u8), kind, count, (call.args[2], depth as u8), dest_index) {
                    Ok(()) => ret(st::OK, count as u64),
                    Err(SlotRetypeError::Cs(e)) => ret(lookup_status(e), 0),
                    Err(SlotRetypeError::Obj(ObjError::Denied)) => ret(st::DENIED, 0),
                    Err(SlotRetypeError::Obj(ObjError::Invalid)) => ret(st::INVALID, 0),
                    Err(SlotRetypeError::Obj(ObjError::Exhausted)) => ret(st::EXHAUSTED, 0),
                    Err(SlotRetypeError::Obj(ObjError::Revoking)) => ret(st::WOULD_BLOCK, 0),
                }
            }
            // cnode_delete(): the slot at rdi.
            65 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                match self.cs_delete(caller_for_lookup, (call.cptr, depth as u8)) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(lookup_status(e), 0),
                }
            }
            // cnode_revoke_step(budget): the slot at rdi; Ok(remaining).
            66 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                let Ok(budget) = usize::try_from(call.args[0]) else { return ret(st::INVALID, 0) };
                match self.cs_revoke_step(caller_for_lookup, (call.cptr, depth as u8), budget) {
                    Ok(RevokeStep::Done { .. }) => ret(st::OK, 0),
                    Ok(RevokeStep::More { remaining, .. }) => ret(st::OK, remaining as u64),
                    Err(e) => ret(lookup_status(e), 0),
                }
            }
            // receive(out_ptr, recv_cnode_cptr, first_index): the endpoint at rdi; the capabilities the message carried go into slots first_index.. of the CNode capability at recv_cnode_cptr (0 = none named).
            37 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                let first = usize::try_from(call.args[2]).unwrap_or(usize::MAX);
                self.gate_receive(caller_for_lookup, call.cptr, depth as u8, call.args[0], (call.args[1], first), mem)
            }
            // reply_recv(msg, out_ptr): the endpoint at rdi; both halves are checked first.
            54 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                // the receive half's refusals must not leave the reply made: check the endpoint, the pending reply and the buffer before replying
                match self.cs_cap(caller_for_lookup, call.cptr, depth as u8) {
                    Ok((ObjKind::Endpoint, object, rights, _)) if rights.contains(Rights::READ) && object == caller_for_lookup => {}
                    Ok(_) => return ret(st::DENIED, 0),
                    Err(e) => return ret(lookup_status(e), 0),
                }
                if !self.gate_reply_pending(caller_for_lookup) || !mem.write(call.args[1], &[0u8; RECV_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                let r = self.gate_reply(caller_for_lookup, call.args[0], &[], depth as u8);
                if r.status != st::OK {
                    return r;
                }
                self.gate_receive(caller_for_lookup, call.cptr, depth as u8, call.args[1], (0, 0), mem)
            }
            // the rows of a group that run a retype (each group keeps them in its own `*_heavy` function, so the group's light half never reaches the destroy queue):
            51 => self.serve_tcb_heavy(caller_for_lookup, &call),
            106 if !cfg!(feature = "plant_gate_asid_dropped") => self.serve_asid_rows_heavy(caller_for_lookup, &call),
            136 => self.gate_virt_heavy(caller_for_lookup, &call),
            142 | 148 => self.gate_vspace_heavy(caller_for_lookup, &call),
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// **The LIGHT half of [`Kernel::serve`]** (RING-ONE-HEAVY-1): every selector that is not [`selector_is_heavy`]. It never reaches the destroy queue or a revoke round (a heavy selector answers
    /// `NOT_WIRED` here and changes nothing), so a ring may serve up to `ENTER_BUDGET` of these in one `ring_enter`; the WCET table bounds it separately (`gate_serve_light`).
    pub fn serve_light(&mut self, caller: u64, call: GateCall, mem: &mut dyn UserMem) -> GateReturn {
        // the plant: the light half hands a heavy selector to the heavy half (so a light entry of a ring reaches the destroy queue)
        #[cfg(feature = "plant_gate_light_serves_heavy")]
        if selector_is_heavy(call.selector) {
            return self.serve_heavy(caller, call, mem);
        }
        let depth = call.depth;
        // a depth outside 1 ..= 64 is the caller's arithmetic being wrong; it must be refused BEFORE the narrowing to u8 (257 would otherwise wrap to 1). The plant drops this check.
        let depth_bad = !cfg!(feature = "plant_gate_depth_unchecked") && (depth == 0 || depth > 64);
        // the plant `plant_gate_wrong_root`: every task's pointers resolve in the FIRST task's CSpace
        #[cfg(feature = "plant_gate_wrong_root")]
        let caller_for_lookup = 1u64;
        #[cfg(not(feature = "plant_gate_wrong_root"))]
        let caller_for_lookup = caller;
        let presented = |k: &Kernel, kind: ObjKind, need: Rights| -> Result<(u64, u64, Rights), GateReturn> {
            #[cfg(not(feature = "plant_gate_depth_unchecked"))]
            if depth == 0 || depth > 64 {
                return Err(ret(st::INVALID, 0));
            }
            match k.cs_cap(caller_for_lookup, call.cptr, depth as u8) {
                Ok((got, object, rights, badge)) if cfg!(feature = "plant_gate_no_kind_check") || got == kind => {
                    if cfg!(feature = "plant_gate_rights_unchecked") || rights.contains(need) {
                        Ok((object, badge, rights))
                    } else {
                        Err(ret(st::DENIED, 0))
                    }
                }
                Ok(_) => Err(ret(st::DENIED, 0)), // the slot holds a capability of the wrong kind
                Err(e) => Err(ret(lookup_status(e), 0)),
            }
        };
        // the plant `plant_gate_wrong_arm`: a signal is routed to the send arm
        #[cfg(feature = "plant_gate_wrong_arm")]
        let selector = if call.selector == 38 { 1 } else { call.selector };
        #[cfg(not(feature = "plant_gate_wrong_arm"))]
        let selector = call.selector;
        match selector {
            // yield: no capability.
            0 => {
                if !self.tasks.contains_key(&caller) {
                    return ret(st::INVALID, 0);
                }
                let _ = self.dispatch(caller, Syscall::Yield, 0, [0; 4]);
                GateReturn { status: st::OK, value: 0, after: After::Yield }
            }
            // send(msg): endpoint WRITE.
            1 => match presented(self, ObjKind::Endpoint, Rights::WRITE) {
                Ok(_) => from_sys(self.cs_send(caller, call.cptr, depth as u8, call.args[0])),
                Err(r) => r,
            },
            // recv(): endpoint READ, and only on the caller's OWN endpoint.
            2 => match presented(self, ObjKind::Endpoint, Rights::READ) {
                Ok((object, _, _)) => from_sys(self.dispatch(caller, Syscall::Recv, object, [0; 4])),
                Err(r) => r,
            },
            // map_memory(vaddr, len, flags): memory MAP. (args[3] carries a share id for the share modes.)
            3 => match presented(self, ObjKind::Memory, Rights::MAP) {
                Ok((object, _, _)) => from_sys(self.dispatch(caller, Syscall::MapMemory, object, call.args)),
                Err(r) => r,
            },
            // unmap(vaddr, len): memory MAP.
            4 => match presented(self, ObjKind::Memory, Rights::MAP) {
                Ok((object, _, _)) => from_sys(self.dispatch(caller, Syscall::Unmap, object, call.args)),
                Err(r) => r,
            },
            // vault_op(w0, w1, w2, w3): vault SIGN. The kernel's four-word `VaultOp`: no user pointer; the evidence stays in the kernel.
            5 => match presented(self, ObjKind::Vault, Rights::SIGN) {
                Ok((object, _, _)) => from_sys(self.dispatch(caller, Syscall::VaultOp, object, call.args)),
                Err(r) => r,
            },
            // exit(status): no capability; the caller is retired and never resumed.
            6 => {
                if !self.tasks.contains_key(&caller) {
                    return ret(st::INVALID, 0);
                }
                let _ = self.dispatch(caller, Syscall::Exit, 0, [0; 4]);
                GateReturn { status: st::OK, value: 0, after: After::Exit(call.args[0]) }
            }
            // call(msg, caps_ptr, caps_len): endpoint WRITE. Carrying capabilities by cptr list is not wired yet: a non-empty list is INVALID, never silently dropped.
            34 => {
                // the capabilities to carry (pointers in the caller's own CSpace at this depth); read before anything is queued
                let list = match read_cptr_list(mem, call.args[1], call.args[2]) {
                    Ok(l) => l,
                    Err(r) => return r,
                };
                match presented(self, ObjKind::Endpoint, Rights::WRITE) {
                    Ok(_) => {
                        let r = match self.cs_call_xfer(caller, call.cptr, depth as u8, call.args[0], list.as_slice()) {
                            Ok(r) => r,
                            Err(e) => return ret(lookup_status(e), 0),
                        };
                        let mut g = from_sys(r);
                        if g.status == st::OK {
                            g.after = After::Block;
                            // args[3]: where the REPLY's capabilities should land: (receive CNode cptr << 16) | first slot; 0 names none (they are dropped, the answer still arrives)
                            self.gate_set_call_recv(caller, call.args[3] >> 16, depth as u8, (call.args[3] & 0xFFFF) as usize);
                        }
                        g
                    }
                    Err(r) => r,
                }
            }
            // wait(): notification READ. A pending word is the value (never 0) and clears; with none the caller BLOCKS (status OK, After::Block) and resumes with the word the waking signal handed it.
            39 => match presented(self, ObjKind::Notification, Rights::READ) {
                Ok(_) => match self.cs_wait(caller, call.cptr, depth as u8) {
                    SysResult::Ok(w) => ret(st::OK, w),
                    SysResult::WouldBlock => GateReturn { status: st::OK, value: 0, after: After::Block },
                    other => from_sys(other),
                },
                Err(r) => r,
            },
            // bind_notification(wait_cptr): the task capability (WRITE) at rdi, the notification capability (READ) at args[0], both at the same depth.
            40 => match presented(self, ObjKind::Task, Rights::WRITE) {
                Ok(_) => from_sys(self.cs_bind_notification(caller, call.cptr, call.args[0], depth as u8)),
                Err(r) => r,
            },
            // unbind_notification(): the task capability (WRITE) at rdi.
            41 => match presented(self, ObjKind::Task, Rights::WRITE) {
                Ok(_) => from_sys(self.cs_unbind_notification(caller, call.cptr, depth as u8)),
                Err(r) => r,
            },
            // signal(): notification WRITE with a non-zero badge.
            38 => match presented(self, ObjKind::Notification, Rights::WRITE) {
                Ok(_) => from_sys(self.cs_signal(caller, call.cptr, depth as u8)),
                Err(r) => r,
            },
            // ---- DISPATCH-1 (2/n): the capability-space calls. Every slot is a cptr resolved at the caller's depth (r9) in the caller's own CSpace. ----
            // cnode_copy(src, mask) / cnode_mint(src, mask, badge) / cnode_move(src) / cnode_mutate(src, mask, has_badge, badge): destination slot at rdi.
            61..=64 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                let (dest, src) = ((call.cptr, depth as u8), (call.args[0], depth as u8));
                let r = match call.selector {
                    61 => match rights_mask(call.args[1]) {
                        Some(m) => self.cs_copy(caller_for_lookup, dest, src, m),
                        None => return ret(st::INVALID, 0),
                    },
                    62 => match rights_mask(call.args[1]) {
                        Some(m) => self.cs_mint(caller_for_lookup, dest, src, m, call.args[2]),
                        None => return ret(st::INVALID, 0),
                    },
                    63 => self.cs_move(caller_for_lookup, dest, src),
                    _ => match (rights_mask(call.args[1]), call.args[2]) {
                        (Some(m), 0) => self.cs_mutate(caller_for_lookup, dest, src, m, None),
                        (Some(m), 1) => self.cs_mutate(caller_for_lookup, dest, src, m, Some(call.args[3])),
                        _ => return ret(st::INVALID, 0),
                    },
                };
                match r {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(lookup_status(e), 0),
                }
            }
            // ---- F18 (IRQControl / IRQHandler), 114..=118: irq_handler_get(line, dest_cptr) / irq_handler_set_notification(signal_cptr) / irq_handler_ack() / irq_handler_clear() / irq_control_revoke(line).
            // The control or handler capability is the slot at rdi; every other cptr is at the same depth (r9). The object checks (kind, rights, liveness, generation) are the kernel entries' own.
            114 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                #[cfg(feature = "plant_gate_irq_args_swapped")]
                let (line, dest) = (call.args[1], call.args[0]);
                #[cfg(not(feature = "plant_gate_irq_args_swapped"))]
                let (line, dest) = (call.args[0], call.args[1]);
                match self.cs_irq_handler_get(caller_for_lookup, (call.cptr, depth as u8), line, (dest, depth as u8)) {
                    Ok(()) => ret(st::OK, 0),
                    Err(e) => ret(lookup_status(e), 0),
                }
            }
            // The slot at rdi is looked up here, like every other row: an empty or unresolvable slot is LOOKUP, a capability of the wrong kind or without the right is DENIED (the kernel entries fold all
            // of those into DENIED; the gate must not). PLANT `plant_gate_irq_empty_is_denied`: the pre-check is skipped, so an empty slot answers DENIED.
            115 => match presented(self, ObjKind::Device, Rights::READ.union(Rights::WRITE)) {
                Ok(_) => {
                    // the signal capability is a pointer too: unresolvable is LOOKUP (a capability of the wrong kind is the kernel entry's DENIED)
                    #[cfg(not(feature = "plant_gate_irq_empty_is_denied"))]
                    if let Err(e) = self.cs_cap(caller_for_lookup, call.args[0], depth as u8) {
                        return ret(lookup_status(e), 0);
                    }
                    from_sys(self.cs_irq_handler_set_notification(caller_for_lookup, (call.cptr, depth as u8), (call.args[0], depth as u8)))
                }
                #[cfg(not(feature = "plant_gate_irq_empty_is_denied"))]
                Err(r) => r,
                #[cfg(feature = "plant_gate_irq_empty_is_denied")]
                Err(_) => from_sys(self.cs_irq_handler_set_notification(caller_for_lookup, (call.cptr, depth as u8), (call.args[0], depth as u8))),
            },
            116 => match presented(self, ObjKind::Device, Rights::READ.union(Rights::WRITE)) {
                Ok(_) => {
                    #[cfg(feature = "plant_gate_irq_ack_is_clear")]
                    return from_sys(self.cs_irq_handler_clear(caller_for_lookup, (call.cptr, depth as u8)));
                    #[cfg(not(feature = "plant_gate_irq_ack_is_clear"))]
                    from_sys(self.cs_irq_handler_ack(caller_for_lookup, (call.cptr, depth as u8)))
                }
                #[cfg(not(feature = "plant_gate_irq_empty_is_denied"))]
                Err(r) => r,
                #[cfg(feature = "plant_gate_irq_empty_is_denied")]
                Err(_) => from_sys(self.cs_irq_handler_ack(caller_for_lookup, (call.cptr, depth as u8))),
            },
            117 => match presented(self, ObjKind::Device, Rights::READ.union(Rights::WRITE)) {
                Ok(_) => from_sys(self.cs_irq_handler_clear(caller_for_lookup, (call.cptr, depth as u8))),
                #[cfg(not(feature = "plant_gate_irq_empty_is_denied"))]
                Err(r) => r,
                #[cfg(feature = "plant_gate_irq_empty_is_denied")]
                Err(_) => from_sys(self.cs_irq_handler_clear(caller_for_lookup, (call.cptr, depth as u8))),
            },
            118 => match presented(self, ObjKind::Device, Rights::WRITE) {
                Ok(_) => {
                    #[cfg(feature = "plant_gate_irq_revoke_wrong_line")]
                    let line = call.args[0].wrapping_add(1);
                    #[cfg(not(feature = "plant_gate_irq_revoke_wrong_line"))]
                    let line = call.args[0];
                    from_sys(self.cs_irq_handler_revoke(caller_for_lookup, (call.cptr, depth as u8), line))
                }
                #[cfg(not(feature = "plant_gate_irq_empty_is_denied"))]
                Err(r) => r,
                #[cfg(feature = "plant_gate_irq_empty_is_denied")]
                Err(_) => from_sys(self.cs_irq_handler_revoke(caller_for_lookup, (call.cptr, depth as u8), call.args[0])),
            },
            // cnode_lookup(out_ptr): the slot at rdi; five words written at out_ptr (nothing is written unless the whole record fits in the caller's memory).
            67 => {
                if depth_bad {
                    return ret(st::INVALID, 0);
                }
                // PLANT (feature `plant_gate_lookup_allocates`): the allocating view is built again (and thrown away)
                #[cfg(feature = "plant_gate_lookup_allocates")]
                let _ = self.cs_lookup(caller_for_lookup, call.cptr, depth as u8);
                let rec = match self.cs_lookup_head(caller_for_lookup, call.cptr, depth as u8) {
                    Ok(Some(v)) => [0, kind_word(v.kind), v.object, u64::from(v.rights.bits()), v.badge],
                    Ok(None) => [1, 0, 0, 0, 0],
                    Err(e) => return ret(lookup_status(e), 0),
                };
                if mem.write(call.args[0], &words(rec)) { ret(st::OK, 0) } else { ret(st::INVALID, 0) }
            }
            // send_caps(msg, caps_ptr, caps_len): endpoint WRITE (and GRANT to carry anything); the message and its capabilities are queued together, nothing blocks.
            36 => {
                let list = match read_cptr_list(mem, call.args[1], call.args[2]) {
                    Ok(l) => l,
                    Err(r) => return r,
                };
                match presented(self, ObjKind::Endpoint, Rights::WRITE) {
                    Ok(_) => match self.cs_send_xfer(caller, call.cptr, depth as u8, call.args[0], list.as_slice()) {
                        Ok(r) => from_sys(r),
                        Err(e) => ret(lookup_status(e), 0),
                    },
                    Err(r) => r,
                }
            }
            // ---- DISPATCH-1 2b: receive and reply by cptr (the reply capability lives in the caller's reply slot, never in memory) ----
            // reply(msg, caps_ptr, caps_len)
            35 => {
                let list = match read_cptr_list(mem, call.args[1], call.args[2]) {
                    Ok(l) => l,
                    Err(r) => return r,
                };
                self.gate_reply(caller_for_lookup, call.args[0], list.as_slice(), depth as u8)
            }
            // ---- the TCB and scheduling family: one contiguous block, served by `gate/tcb_rows.rs` ----
            // PLANT (`plant_gate_tcb_dropped`): the TCB rows 82..=86 fall through to NOT_WIRED.
            32 | 33 | 44..=47 | 51..=53 | 56..=59 | 99..=105 => self.serve_tcb(caller_for_lookup, &call, mem),
            82..=86 if !cfg!(feature = "plant_gate_tcb_dropped") => self.serve_tcb(caller_for_lookup, &call, mem),
            // ---- the CNode and untyped rows: `gate/cnode_rows.rs` ----
            50 | 60 | 68 => self.serve_cnode_rows(caller_for_lookup, &call, mem),
            // ---- KERNEL-VIRT: the VCPU and EPT / NPT objects (gate_virt.rs) ----
            69 | 72 | 73 | 75..=81 | 128..=134 | 136 | 138 | 149 | 152..=155 => self.gate_virt(caller_for_lookup, &call, mem),
            // ---- the IO-space and I/O-port rows: `gate/io_rows.rs` (one contiguous block; PLANT `plant_gate_io_dropped`: they fall through to NOT_WIRED) ----
            93..=98 | 110..=113 if !cfg!(feature = "plant_gate_io_dropped") => self.serve_io_rows(caller_for_lookup, &call),
            // ---- F24 b: a root task admits the task it retyped and gives it a CSpace (gate_taskcfg.rs) ----
            140 | 141 => self.gate_taskcfg(caller_for_lookup, &call),
            // ---- F24 root path: task_set_vspace 142, vspace_map_frame 143 (gate_vspace.rs) ----
            142 | 143 | 146 | 147 | 148 => self.gate_vspace(caller_for_lookup, &call),
            // F8: the IPC-buffer bind (144) and the VSpace bind (145), `gate_taskcfg.rs`. PLANT (`plant_gate_f8_dropped`): the rows fall through to NOT_WIRED.
            144 | 145 if !cfg!(feature = "plant_gate_f8_dropped") => self.gate_taskcfg(caller_for_lookup, &call),
            // ---- F28a U5: the driver report rows (gate_driver.rs); PLANT `plant_gate_driver_dropped`: they fall through to NOT_WIRED ----
            150 | 151 if !cfg!(feature = "plant_gate_driver_dropped") => self.gate_driver(caller_for_lookup, &call),
            // ---- the ASID and VSpace rows: `gate/asid_rows.rs` ----
            // PLANT (`plant_gate_asid_dropped`): the rows fall through to NOT_WIRED.
            87 if cfg!(feature = "plant_gate_mapframe_dropped") => ret(st::NOT_WIRED, 0),
            87 | 89..=92 | 106 if !cfg!(feature = "plant_gate_asid_dropped") => self.serve_asid_rows(caller_for_lookup, &call),
            #[cfg(feature = "plant_gate_unwired_ok")]
            _ => ret(st::OK, 0), // the plant: an unserved selector is answered as if it had worked
            #[cfg(not(feature = "plant_gate_unwired_ok"))]
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}

/// R15-H3: the encoders that became counted `for` loops give the bytes the `copy_from_slice` forms gave.
#[cfg(test)]
mod r15_h3_encoder_tests {
    use super::*;

    #[test]
    fn words_and_recv_bytes_are_the_little_endian_bytes_of_their_words() {
        let w5 = [0x0102_0304_0506_0708u64, u64::MAX, 0, 0x8000_0000_0000_0001, 42];
        let mut old = [0u8; 40];
        for (i, x) in w5.iter().enumerate() {
            old[i * 8..i * 8 + 8].copy_from_slice(&x.to_le_bytes());
        }
        assert_eq!(words(w5), old);
        let w7 = [1u64, 2, 0xdead_beef_0000_0001, 4, u64::MAX, 6, 0x0100];
        let mut old = [0u8; RECV_WORDS * 8];
        for (i, x) in w7.iter().enumerate() {
            old[i * 8..i * 8 + 8].copy_from_slice(&x.to_le_bytes());
        }
        assert_eq!(recv_bytes(w7), old);
    }

    #[test]
    fn cptr_list_from_bytes_takes_the_first_n_words() {
        let mut buf = [0u8; MAX_XFER_CAPS * 8];
        for (i, b) in buf.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(7).wrapping_add(1);
        }
        for n in 0..=MAX_XFER_CAPS + 2 {
            let l = CptrList::from_bytes(n, &buf);
            assert_eq!(l.n, n.min(MAX_XFER_CAPS));
            for k in 0..MAX_XFER_CAPS {
                let want = if k < n { u64::from_le_bytes(buf[k * 8..k * 8 + 8].try_into().unwrap()) } else { 0 };
                assert_eq!(l.v[k], want, "n {n} word {k}");
            }
        }
    }
}
