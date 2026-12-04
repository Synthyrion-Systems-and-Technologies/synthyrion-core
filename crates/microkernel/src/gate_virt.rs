// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The kernel gate's virtualisation calls: VCPU and EPT / NPT objects over the capability gate** (KERNEL-VIRT lane; owner ruling HYPERVISOR-PLACE-1: only the irreducible privileged part of
//! virtualisation is in the kernel, the VMM is a ring-3 program holding capabilities and calling these).
//!
//! ABI-CPTR-1 presentation, like every other wired call: `rdi` is the ADDRESS of the principal capability in the CALLER'S OWN CSpace and `r9` its depth; every further capability of a call is a cptr
//! resolved at that same depth; nothing is ever passed as sealed bytes. The VCPU and the EPT are MADE by the existing `retype` (selector 48, kind word `RETYPE_KIND_VCPU_FLAG`; `RETYPE_KIND_EPT_FLAG` is reserved for F22b): the capability lands in the destination slot already as the VCPU capability (kind Task, READ | WRITE) or the EPT capability (kind Memory, READ | WRITE | MAP | GRANT),
//! a child of the untyped's in the derivation tree, so revoking the untyped (or deleting the last capability) destroys the object.
//!
//! The rows this serves, by selector -- the ones the definition already had (`hv_protect` 69, `ept_unmap` 72, `ept_access` 73, `vcpu_set_regs` 75 .. `vcpu_exit_count` 81, whose conventions are
//! already ABI 2.0) and five new ones (`vcpu_bind` 128, `vcpu_inject` 129, `vcpu_inject_event` 130, `vcpu_pending` 131, `ept_map_frame` 132; `ept_destroy` 133 is Defined and waits for F22b). The older pointer-style rows
//! (`ept_create` 70, `ept_map` 71, `vcpu_create` 74) pass capabilities as pointers to sealed bytes, which ABI 2.0 forbids; they stay Defined and are superseded by `retype` and `ept_map_frame`.
//!
//! Every check here is on the capability the slot holds (kind, then the right the call needs); the kernel's own `vcpu_*` / `ept_*` methods then judge it again against the object (a slot
//! cannot outlive its object, but the second look costs nothing). Every number a caller passes is range-checked with an exact conversion (`u8::try_from`, a bit test), never masked, truncated or
//! saturated: a vector of 256 is `INVALID`, not vector 0. A refused call changes nothing. Memory records are probed writable BEFORE anything is read or changed (the receive pattern).
//!
//! Written for the kernel-math census: no allocation, no destructor, no unchecked arithmetic (`checked_*` and exact conversions; the only counters are loop indexes bounded by constants), so every
//! function here is meant to measure PROVEN or be named by the census.
use super::*;
use crate::gate::{lookup_status, st, After, GateCall, GateReturn, UserMem};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{ObjKind, Rights};
use hypervisor::inject::{Event, EventKind};
use hypervisor::{Access, AccessFault, Perms};

/// Words of a register image: `rip, rsp, rflags, rax rcx rdx rbx rbp rsi rdi r8..r15`.
const REG_WORDS: usize = 18;
/// Words of the exit record: reason, qualification, gpa, rip, instr_len.
const EXIT_WORDS: usize = 5;
/// Words of the `vcpu_pending` record.
const PENDING_WORDS: usize = 6;

/// The selectors `gate_virt` serves (all are in `gate::WIRED`; `synthyrion_abi/tests/wired_matches_dispatcher.rs` pins the list to the definition).
pub const VIRT_SELECTORS: [u32; 24] = [69, 72, 73, 75, 76, 77, 78, 79, 80, 81, 128, 129, 130, 131, 132, 133, 134, 136, 138, 149, 152, 153, 154, 155];

/// Words of a RISC-V register image: `pc, x1..x31`.
const RV_REG_WORDS: usize = 32;
/// Words of the RISC-V trap record: scause, stval, htval, htinst.
const RV_EXIT_WORDS: usize = 4;

/// The virtual interrupt LINE a gate word names: 0 software, 1 timer, 2 external; anything else names nothing (never masked into range). PLANT (`plant_gate_rvcpu_line_masked`): the word is cut to 2 bits first, so line 4 is
/// line 0 and line 5 is line 1.
fn rv_line(word: u64) -> Option<crate::RvVirq> {
    #[cfg(feature = "plant_gate_rvcpu_line_masked")]
    let word = word & 3;
    match word {
        0 => Some(crate::RvVirq::Software),
        1 => Some(crate::RvVirq::Timer),
        2 => Some(crate::RvVirq::External),
        _ => None,
    }
}

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: After::Return }
}

/// `HvError` -> the gate's status word (`synthyrion_abi::def::status`).
fn hv_status(e: HvError) -> u64 {
    match e {
        HvError::Denied => st::DENIED,
        HvError::Invalid => st::INVALID,
        HvError::Exhausted => st::EXHAUSTED,
        HvError::AlreadyMapped => st::ALREADY_MAPPED,
        HvError::WriteExecute => st::WRITE_EXECUTE,
        HvError::HitsProtected => st::HITS_PROTECTED,
        // HEAP-1 E5: a typed status of its own; the handlers put the missing level in `rdx`
        HvError::MissingLevel => st::MISSING_LEVEL,
    }
}

fn done(r: Result<(), HvError>) -> GateReturn {
    match r {
        Ok(()) => ret(st::OK, 0),
        Err(x) => ret(hv_status(x), 0),
    }
}

/// One little-endian word at `base + 8 * i` of the caller's memory, or `None` (out of the caller's memory, or the address arithmetic overflows).
fn rd_word(mem: &dyn UserMem, base: u64, i: usize) -> Option<u64> {
    let off = u64::try_from(i).ok()?.checked_mul(8)?;
    let mut w = [0u8; 8];
    if mem.read(base.checked_add(off)?, &mut w) {
        Some(u64::from_le_bytes(w))
    } else {
        None
    }
}

/// Write the word `v` at `base + 8 * i`.
fn wr_word(mem: &mut dyn UserMem, base: u64, i: usize, v: u64) -> bool {
    let Some(off) = u64::try_from(i).ok().and_then(|x| x.checked_mul(8)) else { return false };
    let Some(at) = base.checked_add(off) else { return false };
    mem.write(at, &v.to_le_bytes())
}

/// Write `words` at `out`, word by word. The caller has PROBED the whole record first, so a failure here cannot happen; it is still reported.
fn wr_record(mem: &mut dyn UserMem, out: u64, words: &[u64]) -> bool {
    let mut ok = true;
    // R15-H3: a counted `for` over at most RECORD_WORDS_MAX words, left at the end of `words` (it was `while i < words.len()` with a saturating counter). Every record the gate writes is one of the
    // arrays above (the widest is the RISC-V register image, RV_REG_WORDS); the assertion below pins the constant to them.
    for i in 0..32 {
        let Some(x) = words.get(i) else { break };
        ok = wr_word(mem, out, i, *x) && ok;
    }
    ok
}

/// The most words one gate record holds (R15-H3): the widest, the RISC-V register image. A record longer than this would be cut, and the assertion makes that a compile error for the named records.
const RECORD_WORDS_MAX: usize = RV_REG_WORDS;
const _: () = assert!(RECORD_WORDS_MAX == 32); // `wr_record` loops `for i in 0..32`, a literal the loop-row binder reads
const _: () = assert!(RECORD_WORDS_MAX >= REG_WORDS && RECORD_WORDS_MAX >= EXIT_WORDS && RECORD_WORDS_MAX >= PENDING_WORDS && RECORD_WORDS_MAX >= RV_EXIT_WORDS);

fn state_word(s: VcpuState) -> u64 {
    match s {
        VcpuState::Stopped => 0,
        VcpuState::Runnable => 1,
        VcpuState::Running => 2,
        VcpuState::Waiting => 3,
        VcpuState::Dead => 4,
    }
}

fn event_kind_word(k: EventKind) -> u64 {
    match k {
        EventKind::ExternalInterrupt => 0,
        EventKind::Nmi => 1,
        EventKind::HardwareException => 2,
        EventKind::SoftwareInterrupt => 3,
    }
}

impl Kernel {
    /// The capability a task presents at `cptr`: the sealed capability for (kind, object, rights) of the slot, if the slot holds a capability of `kind` with the right `need`. `depth` is r9.
    fn virt_cap(&self, caller: u64, cptr: u64, depth: u64, kind: ObjKind, need: Rights) -> Result<SealedCap, GateReturn> {
        let Ok(d) = u8::try_from(depth) else { return Err(ret(st::INVALID, 0)) };
        if d == 0 || d > 64 {
            return Err(ret(st::INVALID, 0));
        }
        // PLANTS: `plant_gate_virt_nokind` (the slot's capability kind is not compared: an endpoint or a task capability is accepted as a VCPU / EPT) and `plant_gate_virt_norights`
        // (the right is neither required NOR kept: the capability is minted with every right, so the kernel's own second look cannot catch it either -- a read-only capability writes).
        match self.cs_cap(caller, cptr, d) {
            // (`plant_gate_virt_norights_gate` drops ONLY the gate's check: the capability is still minted with the slot's real rights, so the kernel's own look refuses it -- the test for that plant
            // observes the refusal BEFORE the kernel is entered, through `hv_kernel_checks`.)
            Ok((got, object, rights, _))
                if (cfg!(feature = "plant_gate_virt_nokind") || got == kind)
                    && (cfg!(feature = "plant_gate_virt_norights") || cfg!(feature = "plant_gate_virt_norights_gate") || rights.contains(need)) =>
            {
                #[cfg(feature = "plant_gate_virt_norights")]
                let rights = Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT);
                Ok(self.cap_authority.mint(kind, object, rights))
            }
            Ok(_) => Err(ret(st::DENIED, 0)),
            Err(e) => Err(ret(lookup_status(e), 0)),
        }
    }

    /// **RING-ONE-HEAVY-1: row 136 (`ept_create` by retype), the one virtualisation row that runs a retype.** It lives apart from [`Kernel::gate_virt`] so the family's light half never reaches
    /// the destroy queue.
    pub(crate) fn gate_virt_heavy(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        let (cptr, depth, a) = (call.cptr, call.depth, call.args);
        match call.selector {
            // ept_retype(hv_cptr, family, dest_cptr, dest_index): the untyped at rdi (Memory, WRITE) is charged ONE frame for an EMPTY guest-physical space; its capability (Memory, READ | WRITE |
            // MAP | GRANT) lands in slot dest_index of the CNode dest_cptr names, a child of the untyped. hv_cptr names the hypervisor authority (Device, HV_OBJECT, WRITE); `family` is exactly 0 (Intel
            // EPT), 1 (AMD NPT) or 2 (ARM stage-2) and anything else INVALID, never masked. A refusal creates nothing. OK with 1 (the number of spaces made).
            136 => {
                let Ok(d) = u8::try_from(depth) else { return ret(st::INVALID, 0) };
                if d == 0 || d > 64 {
                    return ret(st::INVALID, 0);
                }
                // PLANT (`plant_gate_virt_family_masked`): the family word is cut to its low bit -- 2 becomes 0 (Intel) and 3 becomes 1 (AMD).
                #[cfg(feature = "plant_gate_virt_family_masked")]
                let family = a[1] & 1;
                #[cfg(not(feature = "plant_gate_virt_family_masked"))]
                let family = a[1];
                // PLANT (`plant_gate_virt_family_arm_is_vmx`): family 2 makes an INTEL space (the ARM family word is accepted but the space is made for the wrong hardware).
                #[cfg(feature = "plant_gate_virt_family_arm_is_vmx")]
                let arm = Backend::Vmx;
                #[cfg(not(feature = "plant_gate_virt_family_arm_is_vmx"))]
                let arm = Backend::Arm;
                let backend = match family {
                    0 => Backend::Vmx,
                    1 => Backend::Svm,
                    2 => arm,
                    _ => return ret(st::INVALID, 0),
                };
                let Ok(dest_index) = usize::try_from(a[3]) else { return ret(st::INVALID, 0) };
                match self.cs_retype_ept(caller, (cptr, d), (a[0], d), backend, (a[2], d), dest_index) {
                    Ok(()) => ret(st::OK, 1),
                    Err(SlotRetypeError::Cs(e)) => ret(lookup_status(e), 0),
                    Err(SlotRetypeError::Obj(ObjError::Denied)) => ret(st::DENIED, 0),
                    Err(SlotRetypeError::Obj(ObjError::Invalid)) => ret(st::INVALID, 0),
                    Err(SlotRetypeError::Obj(ObjError::Exhausted)) => ret(st::EXHAUSTED, 0),
                    Err(SlotRetypeError::Obj(ObjError::Revoking)) => ret(st::WOULD_BLOCK, 0),
                }
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }

    /// **The virtualisation selectors** ([`VIRT_SELECTORS`]), called by `Kernel::serve`. Any other selector answers `NOT_WIRED`.
    pub(crate) fn gate_virt(&mut self, caller: u64, call: &GateCall, mem: &mut dyn UserMem) -> GateReturn {
        let (cptr, depth, a) = (call.cptr, call.depth, call.args);
        match call.selector {
            // hv_protect(base, len): the hypervisor authority (device, object HV_OBJECT) with WRITE
            69 => match self.virt_cap(caller, cptr, depth, ObjKind::Device, Rights::WRITE) {
                Ok(hv) => done(self.hv_protect(&hv, a[0], a[1])),
                Err(r) => r,
            },
            // ept_unmap(gpa): EPT MAP
            72 => match self.virt_cap(caller, cptr, depth, ObjKind::Memory, Rights::MAP) {
                Ok(e) => done(self.ept_unmap(&e, a[0])),
                Err(r) => r,
            },
            // ept_access(gpa, access): EPT READ; access is exactly one of R = 1, W = 2, X = 4; OK with the host address in rdx, or UNMAPPED / PROTECTION
            73 => {
                let e = match self.virt_cap(caller, cptr, depth, ObjKind::Memory, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let access = match a[1] {
                    1 => Access::Read,
                    2 => Access::Write,
                    4 => Access::Execute,
                    _ => return ret(st::INVALID, 0),
                };
                match self.ept_access(&e, a[0], access) {
                    Ok(host) => ret(st::OK, host),
                    Err(AccessFault::Unmapped) => ret(st::UNMAPPED, 0),
                    Err(AccessFault::Protection) => ret(st::PROTECTION, 0),
                }
            }
            // vcpu_set_regs(regs_ptr): VCPU WRITE; 18 words. The whole image is read first; nothing changes if any word cannot be read.
            75 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let mut w = [0u64; REG_WORDS];
                let mut i = 0usize;
                while i < REG_WORDS {
                    let Some(x) = rd_word(mem, a[0], i) else { return ret(st::INVALID, 0) };
                    if let Some(slot) = w.get_mut(i) {
                        *slot = x;
                    }
                    i = i.saturating_add(1);
                }
                let mut gp = [0u64; 15];
                let mut j = 0usize;
                while j < 15 {
                    if let (Some(dst), Some(at)) = (gp.get_mut(j), j.checked_add(3)) {
                        if let Some(src) = w.get(at) {
                            *dst = *src;
                        }
                    }
                    j = j.saturating_add(1);
                }
                done(self.vcpu_set_regs(&v, VcpuRegs { rip: w[0], rsp: w[1], rflags: w[2], gp }))
            }
            // vcpu_regs(out_ptr): VCPU READ; the same 18 words
            76 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if !mem.write(a[0], &[0u8; REG_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                let Some(r) = self.vcpu_regs(&v) else { return ret(st::DENIED, 0) };
                let mut w = [0u64; REG_WORDS];
                w[0] = r.rip;
                w[1] = r.rsp;
                w[2] = r.rflags;
                let mut j = 0usize;
                while j < 15 {
                    if let (Some(src), Some(at)) = (r.gp.get(j), j.checked_add(3)) {
                        if let Some(dst) = w.get_mut(at) {
                            *dst = *src;
                        }
                    }
                    j = j.saturating_add(1);
                }
                let _ = wr_record(mem, a[0], &w);
                ret(st::OK, 0)
            }
            // vcpu_exit_info(out_ptr): VCPU READ; reason, qualification, gpa, rip, instr_len. INVALID while the VCPU has not exited yet.
            77 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if !mem.write(a[0], &[0u8; EXIT_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                let Some(e) = self.vcpu_exit_info(&v) else { return ret(st::INVALID, 0) };
                let rec = [u64::from(e.reason), e.qualification, e.gpa, e.rip, u64::from(e.instr_len)];
                let _ = wr_record(mem, a[0], &rec);
                ret(st::OK, 0)
            }
            // vcpu_start(): VCPU WRITE
            78 => match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                Ok(v) if self.rv_object(&v) => done(self.rvcpu_start(&v)),
                Ok(v) => done(self.vcpu_start(&v)),
                Err(r) => r,
            },
            // vcpu_destroy(): VCPU WRITE
            79 => match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                Ok(v) if self.rv_object(&v) => done(self.rvcpu_destroy(&v)),
                Ok(v) => done(self.vcpu_destroy(&v)),
                Err(r) => r,
            },
            // vcpu_state(): VCPU READ; OK with the VcpuState number in rdx
            80 => match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                Ok(v) if self.rv_object(&v) => match self.rvcpu_state(&v) {
                    Some(s) => ret(st::OK, state_word(s)),
                    None => ret(st::DENIED, 0),
                },
                Ok(v) => match self.vcpu_state(&v) {
                    Some(s) => ret(st::OK, state_word(s)),
                    None => ret(st::DENIED, 0),
                },
                Err(r) => r,
            },
            // vcpu_exit_count(): VCPU READ; OK with the count in rdx
            81 => match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                Ok(v) if self.rv_object(&v) => match self.rvcpu_exit_count(&v) {
                    Some(n) => ret(st::OK, n),
                    None => ret(st::DENIED, 0),
                },
                Ok(v) => match self.vcpu_exit_count(&v) {
                    Some(n) => ret(st::OK, n),
                    None => ret(st::DENIED, 0),
                },
                Err(r) => r,
            },
            // vcpu_bind(task_cptr, ept_cptr): VCPU WRITE at rdi, a Task capability with WRITE, an EPT capability with MAP
            128 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let t = match self.virt_cap(caller, a[0], depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let e = match self.virt_cap(caller, a[1], depth, ObjKind::Memory, Rights::MAP) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if self.rv_object(&v) {
                    return done(self.rvcpu_bind(&v, &t, &e));
                }
                done(self.vcpu_bind(&v, &t, &e))
            }
            // F25d -- rvcpu_set_regs(regs_ptr): VCPU WRITE; 32 words: pc, x1..x31. The whole image is read first; nothing changes if any word cannot be read.
            149 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let mut w = [0u64; RV_REG_WORDS];
                let mut i = 0usize;
                while i < RV_REG_WORDS {
                    let Some(x) = rd_word(mem, a[0], i) else { return ret(st::INVALID, 0) };
                    if let Some(slot) = w.get_mut(i) {
                        *slot = x;
                    }
                    i = i.saturating_add(1);
                }
                let mut x = [0u64; 32];
                let mut j = 1usize;
                while j < RV_REG_WORDS {
                    if let (Some(dst), Some(src)) = (x.get_mut(j), w.get(j)) {
                        *dst = *src;
                    }
                    j = j.saturating_add(1);
                }
                done(self.rvcpu_set_regs(&v, crate::RvRegs { pc: w[0], x }))
            }
            // F25d -- rvcpu_regs(out_ptr): VCPU READ; the same 32 words
            152 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if !mem.write(a[0], &[0u8; RV_REG_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                let Some(r) = self.rvcpu_regs(&v) else { return ret(st::DENIED, 0) };
                let mut w = [0u64; RV_REG_WORDS];
                w[0] = r.pc;
                let mut j = 1usize;
                while j < RV_REG_WORDS {
                    if let (Some(dst), Some(src)) = (w.get_mut(j), r.x.get(j)) {
                        *dst = *src;
                    }
                    j = j.saturating_add(1);
                }
                let _ = wr_record(mem, a[0], &w);
                ret(st::OK, 0)
            }
            // F25d -- rvcpu_inject(line) / rvcpu_clear(line): VCPU WRITE; line 0 software, 1 timer, 2 external, anything else INVALID
            153 | 154 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let Some(line) = rv_line(a[0]) else { return ret(st::INVALID, 0) };
                if call.selector == 153 {
                    done(self.rvcpu_inject(&v, line))
                } else {
                    done(self.rvcpu_clear(&v, line))
                }
            }
            // F25d -- rvcpu_exit_info(out_ptr): VCPU READ; scause, stval, htval, htinst. INVALID while the VCPU has not exited yet.
            155 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if !mem.write(a[0], &[0u8; RV_EXIT_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                // an x86 VCPU is not a RISC-V one: DENIED, as for the other RISC-V rows; a RISC-V VCPU that has not trapped yet is INVALID
                if !self.rv_object(&v) {
                    return ret(st::DENIED, 0);
                }
                let Some(e) = self.rvcpu_exit_info(&v) else { return ret(st::INVALID, 0) };
                let _ = wr_record(mem, a[0], &[e.scause, e.stval, e.htval, e.htinst]);
                ret(st::OK, 0)
            }
            // vcpu_inject(vector): VCPU WRITE; vector 0 ..= 255 exactly
            129 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                // PLANT (`plant_gate_virt_truncate`): the vector is cut to 8 bits -- 256 becomes vector 0.
                #[cfg(feature = "plant_gate_virt_truncate")]
                let vector = a[0] as u8;
                #[cfg(not(feature = "plant_gate_virt_truncate"))]
                let Ok(vector) = u8::try_from(a[0]) else { return ret(st::INVALID, 0) };
                done(self.vcpu_inject(&v, vector))
            }
            // vcpu_inject_event(kind, vector, error, insn_len): VCPU WRITE. kind 0 external, 1 NMI, 2 hardware exception, 3 software interrupt (anything else INVALID); error = code | 1 << 32 when an
            // error code is present (a code without the presence bit, or any bit from 33 up, is INVALID); vector and insn_len 0 ..= 255 exactly.
            130 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let kind = match a[0] {
                    0 => EventKind::ExternalInterrupt,
                    1 => EventKind::Nmi,
                    2 => EventKind::HardwareException,
                    3 => EventKind::SoftwareInterrupt,
                    _ => return ret(st::INVALID, 0),
                };
                let (Ok(vector), Ok(insn_len)) = (u8::try_from(a[1]), u8::try_from(a[3])) else { return ret(st::INVALID, 0) };
                let error_code = match a[2] >> 32 {
                    0 if a[2] == 0 => None,
                    1 => match u32::try_from(a[2] & 0xFFFF_FFFF) {
                        Ok(c) => Some(c),
                        Err(_) => return ret(st::INVALID, 0),
                    },
                    _ => return ret(st::INVALID, 0),
                };
                done(self.vcpu_inject_event(&v, Event { kind, vector, error_code, insn_len }))
            }
            // vcpu_inject_virq(intid, priority): VCPU WRITE; an ARM VCPU only; intid 16 ..= 1019 and priority 0 ..= 255 exactly (F22 ARM)
            134 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::WRITE) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                // PLANT (`plant_gate_virq_truncate`): the INTID and the priority are cut to 32 / 8 bits -- 2^32 + 42 becomes 42 and priority 256 becomes 0.
                #[cfg(feature = "plant_gate_virq_truncate")]
                let (intid, priority) = (a[0] as u32, a[1] as u8);
                #[cfg(not(feature = "plant_gate_virq_truncate"))]
                let (Ok(intid), Ok(priority)) = (u32::try_from(a[0]), u8::try_from(a[1])) else { return ret(st::INVALID, 0) };
                done(self.vcpu_inject_virq(&v, intid, priority))
            }
            // vcpu_pending(out_ptr): VCPU READ; 6 words: pending vectors, event present, kind, vector, error code | present << 32, insn_len
            131 => {
                let v = match self.virt_cap(caller, cptr, depth, ObjKind::Task, Rights::READ) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if !mem.write(a[0], &[0u8; PENDING_WORDS * 8]) {
                    return ret(st::INVALID, 0);
                }
                let (Some(irqs), Some(ev)) = (self.vcpu_pending_irqs(&v), self.vcpu_pending_event(&v)) else { return ret(st::DENIED, 0) };
                let rec = [
                    u64::from(irqs),
                    u64::from(ev.is_some()),
                    ev.map_or(0, |e| event_kind_word(e.kind)),
                    ev.map_or(0, |e| u64::from(e.vector)),
                    ev.map_or(0, |e| e.error_code.map_or(0, |c| u64::from(c) | (1u64 << 32))),
                    ev.map_or(0, |e| u64::from(e.insn_len)),
                ];
                let _ = wr_record(mem, a[0], &rec);
                ret(st::OK, 0)
            }
            // ept_map_frame(gpa, frame_cptr, perms): EPT MAP at rdi; a frame capability (Memory, MAP) at frame_cptr; perms R = 1, W = 2, X = 4 and no other bit
            132 => {
                let e = match self.virt_cap(caller, cptr, depth, ObjKind::Memory, Rights::MAP) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let f = match self.virt_cap(caller, a[1], depth, ObjKind::Memory, Rights::MAP) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                if a[2] >> 3 != 0 {
                    return ret(st::INVALID, 0);
                }
                match self.ept_map(&e, a[0], &f, Perms { read: a[2] & 1 != 0, write: a[2] & 2 != 0, execute: a[2] & 4 != 0 }) {
                    // HEAP-1 E5: the typed refusal names the level the holder must retype and install
                    Err(HvError::MissingLevel) => ret(st::MISSING_LEVEL, match self.ept_missing_level(&e, a[0], false).flatten() { Some(l) => u64::from(l), None => 0 }),
                    r => done(r),
                }
            }
            // ept_install_table(table_cptr, level, gpa): EPT MAP at rdi; the retyped table object (Memory, MAP) at table_cptr. Links the table into the space as the table of `level` (3 PDPT, 2 PD, 1 PT)
            // covering `gpa`; MISSING_LEVEL (rdx = the level above that is absent), ALREADY_MAPPED, INVALID, DENIED. HEAP-1 E5.
            138 => {
                let e = match self.virt_cap(caller, cptr, depth, ObjKind::Memory, Rights::MAP) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let t = match self.virt_cap(caller, a[0], depth, ObjKind::Memory, Rights::MAP) {
                    Ok(c) => c,
                    Err(r) => return r,
                };
                let Ok(level) = u8::try_from(a[1]) else { return ret(st::INVALID, 0) };
                match self.ept_install_table(&e, &t, level, a[2]) {
                    Err(HvError::MissingLevel) => ret(st::MISSING_LEVEL, u64::from(level.saturating_add(1))),
                    r => done(r),
                }
            }
            // ept_destroy(): EPT WRITE at rdi. Deletes the space, its mappings and every capability to it, and leaves each VCPU bound to it Dead (F22a/F22b: the space is a retyped object now).
            133 => match self.virt_cap(caller, cptr, depth, ObjKind::Memory, Rights::WRITE) {
                Ok(e) => done(self.ept_destroy(&e)),
                Err(r) => r,
            },
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
