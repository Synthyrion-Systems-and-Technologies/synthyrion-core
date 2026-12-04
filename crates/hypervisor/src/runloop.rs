// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Pure decision logic for a vCPU RUN LOOP (KERN-STEP-6): everything the loop needs to decide AFTER a
//! VM-exit, with no instruction executed and no memory touched. The asm that saves/restores the guest
//! registers and issues VMLAUNCH/VMRESUME lives in `synthyrion_hal`; it calls these functions with facts it
//! read from the VMCS, so the verdicts here are testable (a verdict decided inline inside the asm
//! caller would be unreachable by any test).
//!
//! Facts used (Intel SDM Vol.3): Table 27-5 "Exit Qualification for I/O Instructions"; §25.1.2
//! instructions that exit unconditionally (CPUID, and in VMX non-root RDMSR/WRMSR only via bitmaps or
//! when the bitmaps are off); Table 24-6 primary processor-based controls (bit 7 HLT exiting, bit 24
//! unconditional I/O exiting, bit 25 use I/O bitmaps); §27.1 basic exit reasons; the guest-register
//! save area is ours to define because VM-exit does not save general-purpose registers (§27.3).

use crate::{resolve_controls, controls_satisfy, vmcs_field, VmExitReason, VmcsError};

// ── Controls ─────────────────────────────────────────────────────────────────────────────────────

/// Primary controls bit 7 — HLT exiting (SDM Vol.3 Table 24-6).
pub const PROC_HLT_EXITING: u32 = 1 << 7;
/// Primary controls bit 24 — unconditional I/O exiting (Table 24-6). With bit 25 (use I/O bitmaps)
/// clear, every IN/OUT/INS/OUTS exits.
pub const PROC_UNCONDITIONAL_IO_EXITING: u32 = 1 << 24;
/// Primary controls bit 25 — use I/O bitmaps. Must be 0 for unconditional exiting to be the rule.
pub const PROC_USE_IO_BITMAPS: u32 = 1 << 25;
/// Primary controls bit 11 -- RDPMC exiting (SDM Vol.3 Table 24-6). With it clear a guest at CPL 0 executes RDPMC natively and reads the HOST's performance counters (ARC-KERN-031 G-PMC).
pub const PROC_RDPMC_EXITING: u32 = 1 << 11;
/// Primary processor-based control bit 12: RDTSC exiting (G-TSC). With it set every RDTSC and RDTSCP of the guest is a VM exit the VMM answers from its virtual clock.
pub const PROC_RDTSC_EXITING: u32 = 1 << 12;

/// Pin-based controls bit 6 -- activate the VMX-preemption timer (SDM Vol.3 Table 24-5). With it set the CPU counts the VMX-preemption timer value (VMCS field 482EH) down at a rate tied to the
/// TSC and takes a VM-exit of basic reason 52 when it reaches zero: a guest that never exits by itself (a spin loop) is taken off the CPU on a schedule.
pub const PIN_PREEMPTION_TIMER: u32 = 1 << 6;
/// VMCS field 482EH -- VMX-preemption timer value (32 bits, guest-state area).
pub const VMCS_PREEMPTION_TIMER_VALUE: u64 = 0x482E;

/// **Arm the VMX-preemption timer (F27a R5b)** in an already-assembled VMWRITE list: pin-based bit 6 is resolved against the capability MSR VALUE `caps_pinbased` and re-checked (a CPU that
/// withholds the control is an error, never silently dropped), and the timer value is written. `ticks == 0` changes nothing (preemption off). The "save VMX-preemption timer value" exit control
/// is NOT set, so the field keeps `ticks` across exits and every VM-entry restarts the countdown from it: one slice of `ticks` timer units per entry.
pub fn enable_preemption_timer(writes: &mut alloc::vec::Vec<(u64, u64)>, caps_pinbased: u64, ticks: u32) -> Result<(), VmcsError> {
    if ticks == 0 {
        return Ok(());
    }
    let Some(slot) = writes.iter_mut().find(|x| x.0 == vmcs_field::PIN_BASED_VM_EXEC_CONTROL) else {
        return Err(VmcsError::SecondaryControlsUnavailable);
    };
    let resolved = resolve_controls(slot.1 as u32 | PIN_PREEMPTION_TIMER, caps_pinbased);
    // PLANT (`plant_preempt_nobit`): the control bit is not set (the timer value is still written), so the timer never runs and no exit of reason 52 ever comes.
    #[cfg(not(feature = "plant_preempt_nobit"))]
    if !controls_satisfy(PIN_PREEMPTION_TIMER, resolved) {
        return Err(VmcsError::SecondaryControlsUnavailable); // closest typed refusal: the CPU withheld a required control
    }
    #[cfg(not(feature = "plant_preempt_nobit"))]
    {
        slot.1 = u64::from(resolved);
    }
    #[cfg(feature = "plant_preempt_nobit")]
    {
        slot.1 = u64::from(resolved & !PIN_PREEMPTION_TIMER);
    }
    match writes.iter_mut().find(|x| x.0 == VMCS_PREEMPTION_TIMER_VALUE) {
        Some(v) => v.1 = u64::from(ticks),
        None => writes.push((VMCS_PREEMPTION_TIMER_VALUE, u64::from(ticks))),
    }
    Ok(())
}

/// Turn on HLT exiting and unconditional I/O exiting in an already-assembled VMWRITE list, resolving
/// the new value against the primary-controls capability MSR VALUE `caps_procbased` and re-checking
/// that the CPU really allows both bits (a bit the CPU forbids is an error, never silently dropped).
/// Also forces bit 25 (use I/O bitmaps) clear, which unconditional exiting requires.
pub fn enable_runloop_controls(
    writes: &mut [(u64, u64)],
    caps_procbased: u64,
) -> Result<(), VmcsError> {
    // PLANT (`plant_rdpmc_not_intercepted`): RDPMC runs natively in the guest.
    #[cfg(not(feature = "plant_rdpmc_not_intercepted"))]
    let want = PROC_HLT_EXITING | PROC_UNCONDITIONAL_IO_EXITING | PROC_RDPMC_EXITING;
    #[cfg(feature = "plant_rdpmc_not_intercepted")]
    let want = PROC_HLT_EXITING | PROC_UNCONDITIONAL_IO_EXITING;
    for w in writes.iter_mut() {
        if w.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL {
            let resolved = resolve_controls((w.1 as u32 & !PROC_USE_IO_BITMAPS) | want, caps_procbased);
            if !controls_satisfy(want, resolved) || resolved & PROC_USE_IO_BITMAPS != 0 {
                return Err(VmcsError::SecondaryControlsUnavailable); // closest typed refusal: CPU withheld a required control
            }
            w.1 = resolved as u64;
            return Ok(());
        }
    }
    Err(VmcsError::SecondaryControlsUnavailable)
}

/// **G-TSC (ARC-KERN-031, F27A-NEXT unit D): make the guest's RDTSC (and RDTSCP) exit.** Sets primary control bit 12 in the `CPU_BASED_VM_EXEC_CONTROL` entry of `writes` and keeps every other bit, resolving the
/// new value against the capability MSR VALUE `caps_procbased`; a CPU that forbids the bit is an ERROR (the caller must refuse to run a guest it was asked to trap but cannot), never a silent drop, and `writes`
/// is left as it was. Without it the guest reads the hardware TSC natively: a full-resolution clock.
/// RED first against a stub that did nothing (3 of 4 tests RED: F27A-D_logs/*_RED2A.summary), then this.
/// PLANT (`plant_rdtsc_not_intercepted`): requests nothing, so the function returns Ok and the bit stays clear (the guest reads the hardware TSC).
pub fn enable_rdtsc_exiting(writes: &mut [(u64, u64)], caps_procbased: u64) -> Result<(), VmcsError> {
    #[cfg(not(feature = "plant_rdtsc_not_intercepted"))]
    let want = PROC_RDTSC_EXITING;
    #[cfg(feature = "plant_rdtsc_not_intercepted")]
    let want = 0u32;
    for w in writes.iter_mut() {
        if w.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL {
            let resolved = resolve_controls((w.1 as u32) | want, caps_procbased);
            if !controls_satisfy(want, resolved) {
                return Err(VmcsError::SecondaryControlsUnavailable); // the CPU withheld a control the caller needs: the list is not touched
            }
            w.1 = u64::from(resolved);
            return Ok(());
        }
    }
    Err(VmcsError::SecondaryControlsUnavailable)
}

// ── Guest registers ──────────────────────────────────────────────────────────────────────────────

/// The guest's general-purpose registers (RSP/RIP/RFLAGS live in the VMCS). `repr(C)` and the field
/// ORDER are a contract with the asm stub in `synthyrion_hal` (it stores/loads by byte offset: rax=0,
/// rcx=8, rdx=16, rbx=24, rbp=32, rsi=40, rdi=48, r8=56 … r15=112).
#[repr(C)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct GuestRegs {
    pub rax: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub rbx: u64,
    pub rbp: u64,
    pub rsi: u64,
    pub rdi: u64,
    pub r8: u64,
    pub r9: u64,
    pub r10: u64,
    pub r11: u64,
    pub r12: u64,
    pub r13: u64,
    pub r14: u64,
    pub r15: u64,
}

/// Byte size of [`GuestRegs`] the asm stub assumes (15 x 8).
pub const GUEST_REGS_BYTES: usize = 15 * 8;

// ── I/O instruction exit qualification ───────────────────────────────────────────────────────────

/// Decoded "Exit Qualification for I/O Instructions" (SDM Vol.3 Table 27-5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IoQual {
    /// Access size in bytes: 1, 2 or 4.
    pub size: u8,
    /// True for IN/INS (direction bit 3 set), false for OUT/OUTS.
    pub is_in: bool,
    /// String instruction (INS/OUTS), bit 4.
    pub string: bool,
    /// REP prefixed, bit 5.
    pub rep: bool,
    /// Operand encoding: true = immediate port (bit 6), false = port in DX.
    pub imm_operand: bool,
    /// Port number, bits 31:16.
    pub port: u16,
}

/// Decode an I/O-instruction exit qualification. `None` for the architecturally-undefined size
/// encoding 2 (bits 2:0: 0 = 1 byte, 1 = 2 bytes, 3 = 4 bytes) and for any value with the reserved
/// bits 63:32 or 15:7 set — a reserved bit set means this is not what we think it is.
pub const fn decode_io_qualification(q: u64) -> Option<IoQual> {
    if q >> 32 != 0 || (q >> 7) & 0x1FF != 0 {
        return None;
    }
    let size = match q & 7 {
        0 => 1,
        1 => 2,
        3 => 4,
        _ => return None,
    };
    Some(IoQual {
        size,
        is_in: q & (1 << 3) != 0,
        string: q & (1 << 4) != 0,
        rep: q & (1 << 5) != 0,
        imm_operand: q & (1 << 6) != 0,
        port: (q >> 16) as u16,
    })
}

// ── CPUID policy ─────────────────────────────────────────────────────────────────────────────────

/// Hypervisor vendor signature returned in leaf 0x40000000 EBX/ECX/EDX: "SYNTHYRIONSYNTHYRIONSYNTHYRION".
pub const HV_VENDOR: [u8; 12] = *b"SYNTSYNTSYNT";
/// CPUID.1:ECX bit 31 — "running under a hypervisor". We SET it (we are one, and a guest that wants
/// leaf 0x40000000 looks here first).
pub const CPUID1_ECX_HYPERVISOR: u32 = 1 << 31;

const fn vendor_word(o: usize) -> u32 {
    u32::from_le_bytes([HV_VENDOR[o], HV_VENDOR[o + 1], HV_VENDOR[o + 2], HV_VENDOR[o + 3]])
}

/// What the guest sees for a CPUID leaf: `[eax, ebx, ecx, edx]`. Policy, not pass-through:
/// * leaf 0: max basic leaf 1, vendor "SYNTHYRIONSYNTHYRIONSYNTHYRION" (EBX, EDX, ECX order);
/// * leaf 1: a minimal feature set (FPU, TSC, MSR, CX8 in EDX; only the hypervisor bit in ECX);
/// * leaf 0x40000000: max hypervisor leaf 0x40000000, vendor signature [`HV_VENDOR`];
/// * every other leaf: all zeroes (feature absent — never leak a host value we did not decide on).
pub const fn cpuid_policy(leaf: u32, _subleaf: u32) -> [u32; 4] {
    let w = vendor_word;
    match leaf {
        0 => [1, w(0), w(8), w(4)],
        1 => [0x0000_0F00, 0, CPUID1_ECX_HYPERVISOR, (1 << 0) | (1 << 4) | (1 << 5) | (1 << 8)],
        0x4000_0000 => [0x4000_0000, w(0), w(4), w(8)],
        _ => [0, 0, 0, 0],
    }
}

// ── Exit decision ────────────────────────────────────────────────────────────────────────────────

/// Host port the guest's virtual serial maps to (COM1 THR/data).
pub const GUEST_COM1_DATA: u16 = 0x3F8;
/// COM1 line-status register: reads as 0x60 (transmitter empty + holding empty) so a polling guest
/// never spins.
pub const GUEST_COM1_LSR: u16 = 0x3FD;

/// What the run loop does next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExitAction {
    /// Add `advance` to guest RIP (VM_EXIT_INSTRUCTION_LEN) and VMRESUME.
    Resume { advance: u32 },
    /// Leave the loop. `guest_halted` is true only for a clean HLT; false = an exit we do not handle.
    Stop { guest_halted: bool },
}

/// Side effects the loop must apply for a [`ExitAction::Resume`]. All register values are the new
/// full 64-bit value (CPUID results are zero-extended per SDM Vol.1 §3.4.1.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ExitEffects {
    pub rax: Option<u64>,
    pub rbx: Option<u64>,
    pub rcx: Option<u64>,
    pub rdx: Option<u64>,
    /// A byte to forward to the host serial (guest `out 0x3F8, al`).
    pub serial_byte: Option<u8>,
}

/// Decide what to do after a VM-exit, from facts only. `instr_len` is `VM_EXIT_INSTRUCTION_LEN`.
/// Handled: CPUID, OUT/IN (non-string, non-rep), HLT. Everything else (including string I/O and
/// undecodable I/O qualifications) is a `Stop { guest_halted: false }`.
pub fn decide_exit(
    reason: VmExitReason,
    qualification: u64,
    regs: &GuestRegs,
    instr_len: u32,
) -> (ExitAction, ExitEffects) {
    let stop = (ExitAction::Stop { guest_halted: false }, ExitEffects::default());
    match reason {
        VmExitReason::Cpuid => {
            let r = cpuid_policy(regs.rax as u32, regs.rcx as u32);
            (
                ExitAction::Resume { advance: instr_len },
                ExitEffects {
                    rax: Some(r[0] as u64),
                    rbx: Some(r[1] as u64),
                    rcx: Some(r[2] as u64),
                    rdx: Some(r[3] as u64),
                    serial_byte: None,
                },
            )
        }
        VmExitReason::IoInstruction => {
            let q = match decode_io_qualification(qualification) {
                Some(q) if !q.string && !q.rep => q,
                _ => return stop,
            };
            let mut fx = ExitEffects::default();
            if q.is_in {
                let v: u64 = if q.port == GUEST_COM1_LSR { 0x60 } else { 0xFFFF_FFFF };
                // Merge into RAX by operand size: 1/2 bytes keep the upper bits, 4 zero-extends.
                fx.rax = Some(match q.size {
                    1 => (regs.rax & !0xFF) | (v & 0xFF),
                    2 => (regs.rax & !0xFFFF) | (v & 0xFFFF),
                    _ => v & 0xFFFF_FFFF,
                });
            } else if q.port == GUEST_COM1_DATA && q.size == 1 {
                fx.serial_byte = Some(regs.rax as u8);
            }
            (ExitAction::Resume { advance: instr_len }, fx)
        }
        VmExitReason::Hlt => (ExitAction::Stop { guest_halted: true }, ExitEffects::default()),
        _ => stop,
    }
}

// ── Verdict ──────────────────────────────────────────────────────────────────────────────────────

/// Facts the run loop measured. The verdict is a function of these alone.
#[derive(Clone, Copy, Debug)]
pub struct RunLoopFacts<'a> {
    /// VMLAUNCH/VMRESUME actually transferred control at least once.
    pub entered: bool,
    pub exits: u32,
    pub cpuid: u32,
    pub io: u32,
    pub halt: u32,
    /// The exit that stopped the loop, if it was not a clean HLT (raw basic reason; entry failures
    /// carry bit 31 too).
    pub unexpected_exit: Option<u32>,
    /// Bytes the guest wrote to the virtual serial.
    pub output: &'a [u8],
}

/// What the scene expects of a correct guest.
#[derive(Clone, Copy, Debug)]
pub struct RunLoopExpect<'a> {
    pub cpuid: u32,
    pub io: u32,
    pub output: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunLoopVerdict {
    Ok,
    NeverEntered,
    UnexpectedExit(u32),
    NoHalt,
    CountMismatch,
    OutputMismatch,
}

/// The one place the pass/fail is decided. `Ok` requires: the guest entered, the loop ended on a clean
/// HLT (exactly one) with no unexpected exit, exits == cpuid+io+halt, every count equals the
/// expectation, and the guest output equals the expected bytes exactly.
pub fn runloop_verdict(f: &RunLoopFacts, e: &RunLoopExpect) -> RunLoopVerdict {
    if !f.entered {
        return RunLoopVerdict::NeverEntered;
    }
    if let Some(r) = f.unexpected_exit {
        return RunLoopVerdict::UnexpectedExit(r);
    }
    if f.halt != 1 {
        return RunLoopVerdict::NoHalt;
    }
    if f.exits != f.cpuid + f.io + f.halt || f.cpuid != e.cpuid || f.io != e.io {
        return RunLoopVerdict::CountMismatch;
    }
    if f.output != e.output {
        return RunLoopVerdict::OutputMismatch;
    }
    RunLoopVerdict::Ok
}

// ── MSR passthrough: MSR bitmap + the swapped-MSR areas (F27a U2c) ───────────────────────────────

/// Primary controls bit 28 -- use MSR bitmaps (SDM Vol.3 Table 24-6). With it clear EVERY RDMSR/WRMSR exits.
pub const PROC_USE_MSR_BITMAPS: u32 = 1 << 28;

/// MSRs whose guest value lives in the VMCS guest-state area: the hardware loads them on VM-entry and stores them on VM-exit, so the guest may touch them DIRECTLY (no exit) and the
/// value it wrote is the one it reads back, and the host's is untouched: FS_BASE, GS_BASE, SYSENTER_CS/ESP/EIP.
pub const MSRS_IN_VMCS: [u32; 5] = [0xC000_0100, 0xC000_0101, 0x174, 0x175, 0x176];
/// MSRs with no VMCS field: swapped through the MSR-load / MSR-store areas (guest values loaded on entry and stored on exit, host values loaded on exit), in this order:
/// KERNEL_GS_BASE, STAR, LSTAR, CSTAR, SFMASK (the syscall machinery a 64-bit OS sets up and the host kernel uses for its own ring-3).
pub const MSRS_SWAPPED: [u32; 5] = [0xC000_0102, 0xC000_0081, 0xC000_0082, 0xC000_0083, 0xC000_0084];

/// Why an MSR could not be given to the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MsrBitmapError {
    /// Only the two architectural ranges (0..=0x1FFF and 0xC0000000..=0xC0001FFF) have bitmap bits; anything else always exits.
    OutOfRange,
}

/// A fresh bitmap: every bit SET, so every RDMSR and WRMSR exits.
pub const fn msr_bitmap_all_exit() -> [u8; 4096] {
    [0xFF; 4096]
}

/// `(byte offset of the read bit's byte, byte offset of the write bit's byte, bit)` for `msr` (SDM Vol.3 24.6.9: read-low 0x000, read-high 0x400, write-low 0x800, write-high 0xC00).
fn msr_bit(msr: u32) -> Result<(usize, usize, u8), MsrBitmapError> {
    let (rd, wr, i) = match msr {
        0..=0x1FFF => (0x000usize, 0x800usize, msr),
        0xC000_0000..=0xC000_1FFF => (0x400, 0xC00, msr - 0xC000_0000),
        _ => return Err(MsrBitmapError::OutOfRange),
    };
    Ok((rd + (i / 8) as usize, wr + (i / 8) as usize, (i % 8) as u8))
}

/// Let the guest read AND write `msr` directly (clear both bits).
pub fn msr_bitmap_allow(bitmap: &mut [u8; 4096], msr: u32) -> Result<(), MsrBitmapError> {
    let (r, w, b) = msr_bit(msr)?;
    bitmap[r] &= !(1 << b);
    bitmap[w] &= !(1 << b);
    Ok(())
}

/// Whether a guest access of this kind to `msr` exits under `bitmap` (an MSR outside both ranges always exits).
pub fn msr_bitmap_exits(bitmap: &[u8; 4096], msr: u32, write: bool) -> bool {
    match msr_bit(msr) {
        Ok((r, w, b)) => bitmap[if write { w } else { r }] & (1 << b) != 0,
        Err(_) => true,
    }
}

/// Build the bitmap that lets the guest touch exactly [`MSRS_IN_VMCS`] and [`MSRS_SWAPPED`] directly. Everything else exits to the VMM.
pub fn msr_bitmap_for_guest() -> [u8; 4096] {
    let mut bm = msr_bitmap_all_exit();
    for m in MSRS_IN_VMCS.iter().chain(MSRS_SWAPPED.iter()) {
        let _ = msr_bitmap_allow(&mut bm, *m);
    }
    bm
}

/// Set `field` in the VMWRITE list (replace it if present, append it if not).
fn upsert(writes: &mut alloc::vec::Vec<(u64, u64)>, field: u64, value: u64) {
    match writes.iter_mut().find(|x| x.0 == field) {
        Some(x) => x.1 = value,
        None => writes.push((field, value)),
    }
}

/// Patch a VMCS write list so the guest runs with MSR bitmaps and the swapped-MSR areas: USE_MSR_BITMAPS in the primary controls (resolved against the CPU's capability value and RE-CHECKED:
/// a CPU that withholds it is an error, never a silent fall back to "everything exits"), the bitmap address, the entry-load / exit-store area (the GUEST's values, one array) and the exit-load
/// area (the HOST's values), with `count` entries each. `restore_host` false is a PLANT knob (the exit-load count is left 0, so the guest's syscall MSRs leak into the host).
pub fn apply_msr_passthrough(
    writes: &mut alloc::vec::Vec<(u64, u64)>,
    caps_procbased: u64,
    bitmap_addr: u64,
    guest_area_addr: u64,
    host_area_addr: u64,
    count: u64,
    restore_host: bool,
) -> Result<(), VmcsError> {
    let Some(proc_ix) = writes.iter().position(|x| x.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL) else {
        return Err(VmcsError::SecondaryControlsUnavailable);
    };
    let resolved = resolve_controls(writes[proc_ix].1 as u32 | PROC_USE_MSR_BITMAPS, caps_procbased);
    if !controls_satisfy(PROC_USE_MSR_BITMAPS, resolved) {
        return Err(VmcsError::SecondaryControlsUnavailable); // closest typed refusal: the CPU withheld a required control
    }
    writes[proc_ix].1 = u64::from(resolved);
    upsert(writes, vmcs_field::MSR_BITMAPS, bitmap_addr);
    upsert(writes, vmcs_field::VM_EXIT_MSR_STORE_ADDR, guest_area_addr);
    upsert(writes, vmcs_field::VM_ENTRY_MSR_LOAD_ADDR, guest_area_addr);
    upsert(writes, vmcs_field::VM_EXIT_MSR_LOAD_ADDR, host_area_addr);
    upsert(writes, vmcs_field::VM_EXIT_MSR_STORE_COUNT, count);
    upsert(writes, vmcs_field::VM_ENTRY_MSR_LOAD_COUNT, count);
    upsert(writes, vmcs_field::VM_EXIT_MSR_LOAD_COUNT, if restore_host { count } else { 0 });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{build_vmcs_flat, vmexit_basic_reason, GuestState, HostState, VmxCaps};

    fn qual(size_enc: u64, is_in: bool, string: bool, rep: bool, imm: bool, port: u16) -> u64 {
        size_enc | ((is_in as u64) << 3) | ((string as u64) << 4) | ((rep as u64) << 5)
            | ((imm as u64) << 6) | ((port as u64) << 16)
    }

    #[test]
    fn io_qualification_decodes_every_field() {
        let q = decode_io_qualification(qual(0, false, false, false, false, 0x3F8)).unwrap();
        assert_eq!(q, IoQual { size: 1, is_in: false, string: false, rep: false, imm_operand: false, port: 0x3F8 });
        let q = decode_io_qualification(qual(1, true, false, false, true, 0x60)).unwrap();
        assert_eq!((q.size, q.is_in, q.imm_operand, q.port), (2, true, true, 0x60));
        let q = decode_io_qualification(qual(3, true, true, true, false, 0xCF8)).unwrap();
        assert_eq!((q.size, q.string, q.rep, q.port), (4, true, true, 0xCF8));
    }

    #[test]
    fn io_qualification_rejects_undefined_size_and_reserved_bits() {
        assert_eq!(decode_io_qualification(2), None, "size encoding 2 is undefined");
        assert_eq!(decode_io_qualification(0x80), None, "reserved bit 7");
        assert_eq!(decode_io_qualification(1 << 40), None, "reserved bit 40");
        assert!(decode_io_qualification(0).is_some());
    }

    #[test]
    fn io_qualification_matches_a_known_real_value() {
        // `out dx, al` to 0x3F8 as KVM/QEMU report it: port<<16 | size 0 | direction OUT.
        assert_eq!(decode_io_qualification(0x03F8_0000).unwrap().port, 0x3F8);
        // `in al, dx` from 0x3FD: direction bit set.
        let q = decode_io_qualification(0x03FD_0008).unwrap();
        assert!(q.is_in && q.port == 0x3FD);
    }

    #[test]
    fn cpuid_policy_leaves() {
        let l0 = cpuid_policy(0, 0);
        assert_eq!(l0[0], 1);
        let mut v = [0u8; 12];
        v[0..4].copy_from_slice(&l0[1].to_le_bytes());
        v[4..8].copy_from_slice(&l0[3].to_le_bytes());
        v[8..12].copy_from_slice(&l0[2].to_le_bytes());
        assert_eq!(&v, &HV_VENDOR);
        assert_ne!(cpuid_policy(1, 0)[2] & CPUID1_ECX_HYPERVISOR, 0);
        assert_eq!(cpuid_policy(1, 0)[2] & !CPUID1_ECX_HYPERVISOR, 0, "no other ECX feature leaks");
        let h = cpuid_policy(0x4000_0000, 0);
        assert_eq!(h[0], 0x4000_0000);
        assert_eq!(h[1], 0x544E_5953, "EBX = 'SYNTHYRION' little-endian");
        assert_eq!(&h[1].to_le_bytes(), b"SYNT");
        assert_eq!(&h[2].to_le_bytes(), b"SYNT");
        assert_eq!(&h[3].to_le_bytes(), b"SYNT");
    }

    #[test]
    fn cpuid_policy_unknown_leaves_are_zero() {
        for leaf in [2u32, 7, 0xB, 0x8000_0000, 0x8000_0001, 0x4000_0001, 0xFFFF_FFFF] {
            assert_eq!(cpuid_policy(leaf, 0), [0; 4], "leaf {leaf:#x}");
        }
    }

    #[test]
    fn decide_cpuid_resumes_with_policy_and_zero_extends() {
        let regs = GuestRegs { rax: 0xFFFF_FFFF_4000_0000, rcx: 0xDEAD_0000_0000_0000, ..Default::default() };
        let (a, fx) = decide_exit(VmExitReason::Cpuid, 0, &regs, 2);
        assert_eq!(a, ExitAction::Resume { advance: 2 });
        assert_eq!(fx.rax, Some(0x4000_0000));
        assert_eq!(fx.rbx, Some(0x544E_5953));
        assert_eq!(fx.serial_byte, None);
    }

    #[test]
    fn decide_out_to_com1_forwards_al() {
        let regs = GuestRegs { rax: 0x1234_5648, rdx: 0x3F8, ..Default::default() };
        let (a, fx) = decide_exit(VmExitReason::IoInstruction, qual(0, false, false, false, false, 0x3F8) , &regs, 1);
        assert_eq!(a, ExitAction::Resume { advance: 1 });
        assert_eq!(fx.serial_byte, Some(0x48));
        assert_eq!(fx.rax, None);
    }

    #[test]
    fn decide_out_to_other_port_is_swallowed_not_forwarded() {
        let regs = GuestRegs { rax: 0x41, ..Default::default() };
        let (a, fx) = decide_exit(VmExitReason::IoInstruction, qual(0, false, false, false, false, 0x80), &regs, 1);
        assert_eq!(a, ExitAction::Resume { advance: 1 });
        assert_eq!(fx.serial_byte, None);
        // a 2-byte write to the COM1 port is not a serial byte either
        let (_, fx) = decide_exit(VmExitReason::IoInstruction, qual(1, false, false, false, false, 0x3F8), &regs, 2);
        assert_eq!(fx.serial_byte, None);
    }

    #[test]
    fn decide_in_lsr_reports_transmitter_empty_and_merges_by_size() {
        let regs = GuestRegs { rax: 0xAABB_CCDD_1122_3300, ..Default::default() };
        let (_, fx) = decide_exit(VmExitReason::IoInstruction, qual(0, true, false, false, false, 0x3FD), &regs, 1);
        assert_eq!(fx.rax, Some(0xAABB_CCDD_1122_3360));
        let (_, fx) = decide_exit(VmExitReason::IoInstruction, qual(3, true, false, false, false, 0x1234), &regs, 1);
        assert_eq!(fx.rax, Some(0xFFFF_FFFF), "32-bit IN zero-extends to 64");
    }

    #[test]
    fn decide_string_and_rep_io_stop() {
        let regs = GuestRegs::default();
        let (a, _) = decide_exit(VmExitReason::IoInstruction, qual(0, false, true, false, false, 0x3F8), &regs, 2);
        assert_eq!(a, ExitAction::Stop { guest_halted: false });
        let (a, _) = decide_exit(VmExitReason::IoInstruction, qual(0, false, false, true, false, 0x3F8), &regs, 2);
        assert_eq!(a, ExitAction::Stop { guest_halted: false });
        let (a, _) = decide_exit(VmExitReason::IoInstruction, 2, &regs, 1);
        assert_eq!(a, ExitAction::Stop { guest_halted: false }, "undecodable qualification");
    }

    #[test]
    fn decide_hlt_is_a_clean_stop_everything_else_is_not() {
        let regs = GuestRegs::default();
        assert_eq!(decide_exit(VmExitReason::Hlt, 0, &regs, 1).0, ExitAction::Stop { guest_halted: true });
        for r in [VmExitReason::Rdmsr, VmExitReason::Wrmsr, VmExitReason::EptViolation,
                  VmExitReason::TripleFault, VmExitReason::Other(77), VmExitReason::ExceptionOrNmi] {
            assert_eq!(decide_exit(r, 0, &regs, 2).0, ExitAction::Stop { guest_halted: false }, "{r:?}");
        }
        // end-to-end with the raw decoder
        assert_eq!(decide_exit(vmexit_basic_reason(10), 0, &regs, 2).0, ExitAction::Resume { advance: 2 });
        assert_eq!(decide_exit(vmexit_basic_reason(31), 0, &regs, 2).0, ExitAction::Stop { guest_halted: false });
    }

    #[test]
    fn guest_regs_layout_is_what_the_asm_stub_assumes() {
        assert_eq!(core::mem::size_of::<GuestRegs>(), GUEST_REGS_BYTES);
        let r = GuestRegs::default();
        let base = &r as *const _ as usize;
        assert_eq!(&r.rcx as *const _ as usize - base, 8);
        assert_eq!(&r.rdx as *const _ as usize - base, 16);
        assert_eq!(&r.rbx as *const _ as usize - base, 24);
        assert_eq!(&r.rbp as *const _ as usize - base, 32);
        assert_eq!(&r.rsi as *const _ as usize - base, 40);
        assert_eq!(&r.rdi as *const _ as usize - base, 48);
        assert_eq!(&r.r8 as *const _ as usize - base, 56);
        assert_eq!(&r.r15 as *const _ as usize - base, 112);
    }

    fn facts<'a>(out: &'a [u8]) -> RunLoopFacts<'a> {
        RunLoopFacts { entered: true, exits: 15, cpuid: 2, io: 12, halt: 1, unexpected_exit: None, output: out }
    }
    const EXP: RunLoopExpect<'static> = RunLoopExpect { cpuid: 2, io: 12, output: b"GUEST-HELLO\n" };

    #[test]
    fn verdict_ok_only_when_everything_matches() {
        assert_eq!(runloop_verdict(&facts(b"GUEST-HELLO\n"), &EXP), RunLoopVerdict::Ok);
    }

    #[test]
    fn verdict_convicts_each_failure_mode() {
        let mut f = facts(b"GUEST-HELLO\n");
        f.entered = false;
        assert_eq!(runloop_verdict(&f, &EXP), RunLoopVerdict::NeverEntered);
        let mut f = facts(b"GUEST-HELLO\n");
        f.unexpected_exit = Some(31);
        assert_eq!(runloop_verdict(&f, &EXP), RunLoopVerdict::UnexpectedExit(31));
        let mut f = facts(b"GUEST-HELLO\n");
        f.halt = 0;
        assert_eq!(runloop_verdict(&f, &EXP), RunLoopVerdict::NoHalt);
        let mut f = facts(b"GUEST-HELLO\n");
        f.cpuid = 1;
        assert_eq!(runloop_verdict(&f, &EXP), RunLoopVerdict::CountMismatch);
        let mut f = facts(b"GUEST-HELLO\n");
        f.exits = 16;
        assert_eq!(runloop_verdict(&f, &EXP), RunLoopVerdict::CountMismatch);
        assert_eq!(runloop_verdict(&facts(b"GUEST-HELLO"), &EXP), RunLoopVerdict::OutputMismatch);
        assert_eq!(runloop_verdict(&facts(b"GUEST-HELLp\n"), &EXP), RunLoopVerdict::OutputMismatch);
        assert_eq!(runloop_verdict(&facts(b""), &EXP), RunLoopVerdict::OutputMismatch);
    }

    fn caps_all() -> VmxCaps {
        // must-be-1 = 0x16 pattern in low bits for proc controls, everything allowed in high bits.
        let v = (0xFFFF_FFFFu64 << 32) | 0x0401_E172;
        VmxCaps { pinbased: (0xFFFF_FFFFu64 << 32) | 0x16, procbased: v, procbased2: 0xFFFF_FFFFu64 << 32,
                  exit: (0xFFFF_FFFFu64 << 32) | 0x36DFF, entry: (0xFFFF_FFFFu64 << 32) | 0x11FF }
    }
    fn sample_writes(caps: &VmxCaps) -> Vec<(u64, u64)> {
        let g = GuestState::minimal_flat64(0x80000011, 0x1000, 0x20, 0x2000, 0x3000);
        let h = HostState { cr0: 0x80000011, cr3: 0x1000, cr4: 0x20, rip: 0, rsp: 0, cs: 8, ss: 16, ds: 16, es: 16,
                            fs: 16, gs: 16, tr: 24, fs_base: 0, gs_base: 0, tr_base: 0, gdtr_base: 0, idtr_base: 0 };
        build_vmcs_flat(caps, &g, &h).unwrap()
    }

    #[test]
    fn runloop_controls_set_hlt_and_io_exiting_and_keep_mandatory_bits() {
        let caps = caps_all();
        let mut w = sample_writes(&caps);
        let before = w.iter().find(|x| x.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL).unwrap().1 as u32;
        assert_eq!(before & PROC_UNCONDITIONAL_IO_EXITING, 0);
        enable_runloop_controls(&mut w, caps.procbased).unwrap();
        let after = w.iter().find(|x| x.0 == vmcs_field::CPU_BASED_VM_EXEC_CONTROL).unwrap().1 as u32;
        assert_ne!(after & PROC_UNCONDITIONAL_IO_EXITING, 0);
        assert_ne!(after & PROC_HLT_EXITING, 0);
        assert_eq!(after & PROC_USE_IO_BITMAPS, 0);
        assert_eq!(after & caps.procbased as u32, caps.procbased as u32, "must-be-1 bits stay set");
    }

    #[test]
    fn runloop_controls_refuse_when_the_cpu_forbids_io_exiting() {
        let mut caps = caps_all();
        caps.procbased &= !((PROC_UNCONDITIONAL_IO_EXITING as u64) << 32); // allowed-1 bit 24 cleared
        let mut w = sample_writes(&caps);
        assert!(enable_runloop_controls(&mut w, caps.procbased).is_err());
        // a list without the control field is also refused rather than silently passed
        let mut empty: Vec<(u64, u64)> = Vec::new();
        assert!(enable_runloop_controls(&mut empty, caps_all().procbased).is_err());
    }
}
