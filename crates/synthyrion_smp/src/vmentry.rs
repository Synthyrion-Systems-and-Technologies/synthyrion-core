// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ARC-KERN-031: the VM-entry / VM-exit mitigations of the hypervisor (F27a).** A guest is untrusted code that shares the core with the host and with other guests, so on every VM ENTRY the
//! host clears what the previous owner of the core left behind, and on every VM EXIT it stops the guest's training of the predictors from steering the host. Which of these a CPU needs, and
//! which it can do, is decided from the CPUID words and `IA32_ARCH_CAPABILITIES`, never assumed. Written from Intel's published guidance and the SDM (facts, not ported source):
//!
//! * **L1TF** (L1 Terminal Fault): a CPU that does NOT enumerate `RDCL_NO` (ARCH_CAPABILITIES bit 0) can be made to forward L1D data past a terminal page-table fault, so the host's data in the L1D is
//!   readable by a guest. Mitigation on VM entry: write 1 to `IA32_FLUSH_CMD` (MSR 0x10B, CPUID.(7,0):EDX[28]); a CPU without that MSR gets the software L1D sweep of the time-protection plan
//!   (`FlushPlan::l1d_sweep`). A CPU that does not report ARCH_CAPABILITIES at all does not SAY it is unaffected, so it is treated as exposed (the conservative reading, as everywhere in this crate).
//! * **MDS / TAA / MMIO stale data / RFDS**: stale data left in the store, fill and load buffers. A CPU that does not claim all of `MDS_NO`, `TAA_NO`, `FBSDP_NO`, `PSDP_NO`, `SBDR_SSDP_NO`, `RFDS_NO`
//!   is exposed; the mitigation is `VERW` (with a memory operand) as the LAST thing before VM entry, where `MD_CLEAR` is enumerated (CPUID.(7,0):EDX[10]). Exposed with no `MD_CLEAR`: NAMED in
//!   [`VmEntryPlan::uncovered`], never silently skipped.
//! * **Speculation barrier on exit**: after a VM exit the host runs with predictor state the guest trained. `IA32_PRED_CMD` bit 0 (IBPB, MSR 0x49) where CPUID enumerates it, and an `LFENCE` always
//!   (it needs no enumeration), so no speculative path out of the exit handler runs ahead of the exit's own register restore.
//!
//! Pure decision + execution against a machine trait: a host test drives a recorder, the scene (`boot_uefi/src/linux_scene.rs`) drives the real instructions on every VM entry and exit.
//!
//! PLANTS (cargo features, never shipped): `plant_vmentry_skip_l1d_flush` (an exposed CPU's entry skips the L1D flush), `plant_vmentry_skip_verw`, `plant_vmentry_no_exit_barrier`,
//! `plant_vmentry_assume_not_vulnerable` (the decision reads RDCL_NO as set whatever the CPU says), `plant_vmentry_ignore_cpuid` (the decision claims the MSR flush exists whatever CPUID says).
use crate::timeprot::{ArchCap, FlushPlan, FLUSH_CMD_L1D, MSR_IA32_FLUSH_CMD, MSR_IA32_PRED_CMD, PRED_CMD_IBPB};

/// `IA32_SPEC_CTRL` -- MSR 0x48, read/write, present when CPUID.(7,0):EDX[26] (Intel; AMD: CPUID.0x80000008:EBX[14]). Bit 0 = IBRS (restrict indirect-branch speculation). Intel SDM Vol. 4, Table 2-2
/// (IA32_SPEC_CTRL, 48H); Intel's "Indirect Branch Restricted Speculation" and "Enhanced IBRS" guidance. Facts, not ported source.
pub const MSR_IA32_SPEC_CTRL: u32 = 0x48;
/// `IA32_SPEC_CTRL` bit 0: IBRS.
pub const SPEC_CTRL_IBRS: u64 = 1;
/// `IA32_SPEC_CTRL` bit 2: SSBD, speculative store bypass disable (present when CPUID.(7,0):EDX[31]); Intel SDM Vol. 4 Table 2-2 and the "Speculative Store Bypass Disable" guidance. Facts, not ported source.
pub const SPEC_CTRL_SSBD: u64 = 1 << 2;
/// `IA32_SPEC_CTRL` bit 10: BHI_DIS_S, branch history injection disable for supervisor mode (present when CPUID.(7,2):EDX[4], BHI_CTRL); Intel's "Branch History Injection" guidance. Facts, not ported source.
pub const SPEC_CTRL_BHI_DIS_S: u64 = 1 << 10;

/// How the host stops a guest's trained indirect-branch predictions from steering the host (Spectre v2 / branch target injection, N-SPEC2), decided from CPUID and `IA32_ARCH_CAPABILITIES`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMode {
    /// `IA32_SPEC_CTRL` is not enumerated: nothing can be written (it would #GP). Named in `VmEntryPlan::uncovered`.
    Absent,
    /// Enhanced IBRS (`ARCH_CAPABILITIES.IBRS_ALL`): IBRS=1 stays set while the host runs and while the guest runs (one write per CPU, repeated idempotently at each entry); no write at exit.
    Eibrs,
    /// Legacy IBRS (a CPU without IBRS_ALL, e.g. Haswell..Broadwell): IBRS=1 is written FIRST at every VM exit (the guest's training is not usable by the host while it is set) and the guest's value (0:
    /// the guest is never given the MSR) is restored at every entry.
    IbrsInExit,
}

/// What the CPU says it has and is exposed to: the time-protection plan's capability bits and the decoded ARCH_CAPABILITIES.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuFacts {
    pub flush: FlushPlan,
    pub arch: ArchCap,
    /// CPUID enumerates `IA32_SPEC_CTRL` (Intel CPUID.(7,0):EDX[26], AMD CPUID.0x80000008:EBX[14]).
    pub spec_ctrl: bool,
    /// CPUID.(7,0):EDX[31]: SSBD is enumerated (`IA32_SPEC_CTRL` bit 2 exists).
    pub ssbd: bool,
    /// CPUID.(7,2):EDX[4]: BHI_CTRL is enumerated (`IA32_SPEC_CTRL` bit 10, BHI_DIS_S, exists).
    pub bhi_ctrl: bool,
}

/// The mitigations of one CPU. Decided once per CPU, executed on every entry and exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmEntryPlan {
    /// The CPU is exposed to L1TF (no `RDCL_NO`, or no ARCH_CAPABILITIES to say so).
    pub l1tf_exposed: bool,
    /// The CPU is exposed to the buffer-sampling family (MDS, TAA, MMIO stale data, RFDS).
    pub buffers_exposed: bool,
    /// Entry: write `IA32_FLUSH_CMD` bit 0.
    pub l1d_flush_msr: bool,
    /// Entry: the software L1D sweep (an exposed CPU without the MSR).
    pub l1d_sweep: bool,
    /// Entry: `VERW` last before entering the guest.
    pub verw: bool,
    /// Exit: write `IA32_PRED_CMD` bit 0 (IBPB).
    pub exit_ibpb: bool,
    /// Exit: `LFENCE` (always).
    pub exit_lfence: bool,
    /// N-SPEC2: how IBRS is used (see [`SpecMode`]).
    pub spec_mode: SpecMode,
    /// N-SPEC2: fill the return stack buffer with benign entries at every exit (RSB underflow must not fall back to a guest-trained predictor). Always on: it needs no enumeration.
    pub exit_rsb_fill: bool,
    /// Item 4 (SSBD): the host runs with `IA32_SPEC_CTRL.SSBD` set (carried in the same SPEC_CTRL writes as IBRS: no extra write). False when SSBD is not enumerated or there is no SPEC_CTRL.
    pub ssbd: bool,
    /// Item 4 (BHI): an eIBRS part without BHI_NO that enumerates BHI_CTRL runs with `IA32_SPEC_CTRL.BHI_DIS_S` set. False everywhere else (a legacy-IBRS part, a BHI_NO part, a part without BHI_CTRL).
    pub bhi_dis_s: bool,
    /// What an exposed CPU still has no mitigation for, by name.
    pub uncovered: [Option<&'static str>; 5],
}

/// Decide the mitigations for a CPU.
pub const fn vmentry_plan(f: &CpuFacts) -> VmEntryPlan {
    let rdcl_no = f.arch.rdcl_no || cfg!(feature = "plant_vmentry_assume_not_vulnerable");
    let l1tf_exposed = !rdcl_no;
    let buffers_clear = f.arch.mds_no && f.arch.taa_no && f.arch.fbsdp_no && f.arch.psdp_no && f.arch.sbdr_ssdp_no && f.arch.rfds_no;
    let buffers_exposed = !buffers_clear;
    let msr_flush_available = f.flush.l1d_flush || cfg!(feature = "plant_vmentry_ignore_cpuid");
    let l1d_flush_msr = l1tf_exposed && msr_flush_available;
    let l1d_sweep = l1tf_exposed && !msr_flush_available && f.flush.l1d_sweep;
    let verw = buffers_exposed && (f.flush.md_clear || cfg!(feature = "plant_vmentry_ignore_cpuid"));
    let spec_mode = if !f.spec_ctrl && !cfg!(feature = "plant_vmentry_ignore_cpuid") {
        SpecMode::Absent
    } else if f.arch.ibrs_all || cfg!(feature = "plant_spec2_force_eibrs") {
        // PLANT (never shipped) `plant_spec2_force_eibrs`: eIBRS is taken as enumerated whatever IA32_ARCH_CAPABILITIES.IBRS_ALL says; `syscall_spec_lawful` and the plan tests convict it
        SpecMode::Eibrs
    } else {
        SpecMode::IbrsInExit
    };
    let ssbd = f.ssbd && !matches!(spec_mode, SpecMode::Absent); // SSBD is a bit of SPEC_CTRL: no SPEC_CTRL, no SSBD
    let bhi_dis_s = matches!(spec_mode, SpecMode::Eibrs) && !f.arch.bhi_no && f.bhi_ctrl;
    let uncovered = [
        if l1tf_exposed && !l1d_flush_msr && !l1d_sweep { Some("L1TF: exposed, and neither IA32_FLUSH_CMD nor a software L1D sweep is available") } else { None },
        if buffers_exposed && !verw { Some("MDS/TAA/MMIO-stale-data/RFDS: exposed, and MD_CLEAR (VERW) is not enumerated") } else { None },
        match spec_mode {
            SpecMode::Absent => Some("Spectre v2 (branch target injection): exposed, and IA32_SPEC_CTRL (IBRS) is not enumerated"),
            _ => None,
        },
        match spec_mode {
            SpecMode::Eibrs if !f.arch.bhi_no && !bhi_dis_s => Some("BHI (branch history injection): eIBRS part without BHI_NO and without BHI_CTRL (BHI_DIS_S); the software history clear is not built"),
            _ => None,
        },
        if !ssbd { Some("Spectre v4 (speculative store bypass): exposed, and SSBD (IA32_SPEC_CTRL bit 2) is not enumerated or there is no IA32_SPEC_CTRL") } else { None },
    ];
    VmEntryPlan { l1tf_exposed, buffers_exposed, l1d_flush_msr, l1d_sweep, verw, exit_ibpb: f.flush.ibpb || cfg!(feature = "plant_vmentry_ignore_cpuid"), exit_lfence: true, spec_mode, exit_rsb_fill: true, ssbd, bhi_dis_s, uncovered }
}

impl VmEntryPlan {
    /// True when the CPU is exposed to something this plan has no mitigation for.
    pub const fn has_uncovered(&self) -> bool {
        self.uncovered[0].is_some() || self.uncovered[1].is_some() || self.uncovered[2].is_some() || self.uncovered[3].is_some() || self.uncovered[4].is_some()
    }
}

/// The two machine operations of the FIRST thing a VM exit does (the HAL runs them itself, directly, before any indirect call): the IBRS write and the return-stack fill.
pub trait SpecMachine {
    /// `wrmsr(msr, value)`: only ever issued for an MSR the plan says exists.
    fn wrmsr(&mut self, msr: u32, value: u64);
    /// Overwrite the return stack buffer with benign entries (32 `call`s to a capture loop, then drop the stack bytes they pushed). Only direct branches.
    fn rsb_fill(&mut self);
}

/// The machine operations the mitigations need.
pub trait VmMachine: SpecMachine {
    /// `VERW` with a memory operand holding a valid writable data selector.
    fn verw_md_clear(&mut self);
    /// The software L1D sweep.
    fn l1d_sweep(&mut self);
    /// `LFENCE`.
    fn lfence(&mut self);
}

/// What one VM entry's mitigation DID.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct EntryDone {
    pub l1d_flush: bool,
    pub l1d_sweep: bool,
    pub verw: bool,
    /// N-SPEC2: `IA32_SPEC_CTRL` was written (guest value on a legacy-IBRS CPU, IBRS=1 again on an eIBRS CPU).
    pub spec_ctrl: bool,
}

/// What the FIRST step of a VM exit DID.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ExitFirstDone {
    /// `IA32_SPEC_CTRL.IBRS` was set (legacy-IBRS CPUs).
    pub ibrs: bool,
    pub rsb_fill: bool,
}

/// What one VM exit's barrier DID.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ExitDone {
    pub ibpb: bool,
    pub lfence: bool,
}

/// Run on EVERY VM entry, immediately before the guest is entered: the L1D flush (MSR, or the sweep), then `VERW` last, so the buffers are as clean as possible when the guest runs.
pub fn vm_entry_mitigate(plan: &VmEntryPlan, m: &mut impl VmMachine) -> EntryDone {
    let mut done = EntryDone::default();
    if !cfg!(feature = "plant_vmentry_skip_l1d_flush") {
        if plan.l1d_flush_msr {
            m.wrmsr(MSR_IA32_FLUSH_CMD, FLUSH_CMD_L1D);
            done.l1d_flush = true;
        } else if plan.l1d_sweep {
            m.l1d_sweep();
            done.l1d_sweep = true;
        }
    }
    if plan.verw && !cfg!(feature = "plant_vmentry_skip_verw") {
        m.verw_md_clear();
        done.verw = true;
    }
    // N-SPEC2: last, so the host code above and the hook itself ran under IBRS. Legacy IBRS: the guest's value is 0 (the guest is never given the MSR). eIBRS: IBRS stays 1 (idempotent; SPEC_CTRL is per thread).
    if !cfg!(feature = "plant_spec2_skip_restore") {
        match plan.spec_mode {
            SpecMode::IbrsInExit => {
                m.wrmsr(MSR_IA32_SPEC_CTRL, 0);
                done.spec_ctrl = true;
            }
            SpecMode::Eibrs => {
                let mut v = plan.spec_ctrl_host_value();
                // PLANTS (never shipped): the entry write loses SSBD (`plant_spec2_skip_ssbd`) or BHI_DIS_S (`plant_spec2_skip_bhi`); the T2 readback and the plan tests convict them
                if cfg!(feature = "plant_spec2_skip_ssbd") {
                    v &= !SPEC_CTRL_SSBD;
                }
                if cfg!(feature = "plant_spec2_skip_bhi") {
                    v &= !SPEC_CTRL_BHI_DIS_S;
                }
                m.wrmsr(MSR_IA32_SPEC_CTRL, v);
                done.spec_ctrl = true;
            }
            SpecMode::Absent => {}
        }
    }
    done
}

/// **The first thing after every VM exit** (N-SPEC2), run by the HAL itself, directly, BEFORE the registered hook (which is an indirect call and so must run under IBRS): on a legacy-IBRS CPU set
/// `IA32_SPEC_CTRL.IBRS`, then fill the return stack. Only direct branches are reachable from here (the static count `T1`, `90_support/tools/spec2_static_gate.py`).
/// Item 4: with `ssbd` the same write also sets SSBD (no extra write).
/// PLANTS: `plant_spec2_skip_ibrs` (no SPEC_CTRL write), `plant_spec2_skip_rsb` (no fill), `plant_spec2_skip_ssbd` (the write leaves SSBD out), `plant_spec2_ssbd_wrong_bit` (the write sets bit 1, STIBP, a valid but WRONG bit,
/// instead of SSBD: a misconfiguration the register readback must see).
pub fn vm_exit_first(ibrs: bool, ssbd: bool, rsb: bool, m: &mut impl SpecMachine) -> ExitFirstDone {
    let mut done = ExitFirstDone::default();
    if ibrs && !cfg!(feature = "plant_spec2_skip_ibrs") {
        let ssbd_bits = if !ssbd || cfg!(feature = "plant_spec2_skip_ssbd") {
            0
        } else if cfg!(feature = "plant_spec2_ssbd_wrong_bit") {
            2
        } else {
            SPEC_CTRL_SSBD
        };
        m.wrmsr(MSR_IA32_SPEC_CTRL, SPEC_CTRL_IBRS | ssbd_bits);
        done.ibrs = true;
    }
    if rsb && !cfg!(feature = "plant_spec2_skip_rsb") {
        m.rsb_fill();
        done.rsb_fill = true;
    }
    done
}

impl VmEntryPlan {
    /// The three arguments of [`vm_exit_first`] for this plan: (IBRS write needed, RSB fill needed, SSBD carried in that write).
    pub const fn exit_first_args(&self) -> (bool, bool, bool) {
        (matches!(self.spec_mode, SpecMode::IbrsInExit), self.exit_rsb_fill, self.ssbd)
    }
    /// The `IA32_SPEC_CTRL` value the HOST runs with: IBRS, plus SSBD and BHI_DIS_S where this plan uses them; 0 when there is no SPEC_CTRL.
    pub const fn spec_ctrl_host_value(&self) -> u64 {
        match self.spec_mode {
            SpecMode::Absent => 0,
            _ => SPEC_CTRL_IBRS | if self.ssbd { SPEC_CTRL_SSBD } else { 0 } | if self.bhi_dis_s { SPEC_CTRL_BHI_DIS_S } else { 0 },
        }
    }
    /// SPECTRE-SYSCALL-GAP-1 (option C): what the kernel does with `IA32_SPEC_CTRL` around ring-3 code. See [`SyscallSpec`].
    pub const fn syscall_spec(&self) -> SyscallSpec {
        match self.spec_mode {
            SpecMode::Absent => SyscallSpec { boot_value: None, entry_value: None, exit_value: None },
            SpecMode::Eibrs => SyscallSpec { boot_value: Some(self.spec_ctrl_host_value()), entry_value: None, exit_value: None },
            SpecMode::IbrsInExit => SyscallSpec { boot_value: None, entry_value: Some(self.spec_ctrl_host_value()), exit_value: Some(0) },
        }
    }
    /// The `IA32_SPEC_CTRL` value that must read back at the first host instruction after an exit (`None`: not read, the MSR is absent), and the one that must read back just before the guest runs.
    pub const fn spec_ctrl_expected(&self) -> (Option<u64>, Option<u64>) {
        match self.spec_mode {
            SpecMode::Absent => (None, None),
            SpecMode::Eibrs => (Some(self.spec_ctrl_host_value()), Some(self.spec_ctrl_host_value())),
            SpecMode::IbrsInExit => (Some(self.spec_ctrl_host_value()), Some(0)),
        }
    }
}

/// **SPECTRE-SYSCALL-GAP-1 (option C): Spectre v2 on the path from ring 3 into the kernel (the system-call and gate entries).** Ring-3 code trains the indirect-branch predictor; the kernel's
/// handlers run indirect calls. Facts (Intel SDM Vol. 4 Table 2-2, IA32_SPEC_CTRL and IA32_ARCH_CAPABILITIES; Intel's "Indirect Branch Restricted Speculation" guidance; not ported source):
/// * enhanced IBRS (`IA32_ARCH_CAPABILITIES.IBRS_ALL`): IBRS is written to 1 ONCE per logical processor and left on; no write at an entry (`boot_value`);
/// * legacy IBRS (no IBRS_ALL): a 1 already in the register does NOT cover predictions trained in ring 3 after it was written, so IBRS is WRITTEN at every entry from ring 3, before the first
///   indirect branch (`entry_value`), and cleared before every return to ring 3 (`exit_value`);
/// * no `IA32_SPEC_CTRL`: nothing can be written; the plan NAMES the exposure in `uncovered`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyscallSpec {
    /// Written once per logical processor at boot (eIBRS: the always-on host value). `None`: no boot write.
    pub boot_value: Option<u64>,
    /// Written at every entry from ring 3, before any indirect branch (legacy IBRS). `None`: no per-entry write.
    pub entry_value: Option<u64>,
    /// Written before every return to ring 3 (legacy IBRS: 0). `None`: no write.
    pub exit_value: Option<u64>,
}

impl SyscallSpec {
    /// The managed bits of `IA32_SPEC_CTRL` that must read back INSIDE the kernel after an entry from ring 3 (`None`: the MSR is absent, nothing is read).
    pub const fn expected_in_kernel(&self) -> Option<u64> {
        match (self.entry_value, self.boot_value) {
            (Some(v), _) => Some(v),
            (None, Some(v)) => Some(v),
            (None, None) => None,
        }
    }
}

/// **The judge of a [`SyscallSpec`], from the CPU's facts ALONE (it never reads the plan's `spec_mode`).** True when the spec is one the facts permit: no write without the MSR; without IBRS_ALL a
/// per-entry write that sets IBRS and an exit write of 0; with IBRS_ALL a boot write that sets IBRS and no exit write. A decision that skips the per-entry write on a CPU that does not enumerate
/// IBRS_ALL (`plant_spec2_force_eibrs`) is refused here although the register would still read IBRS=1.
pub const fn syscall_spec_lawful(f: &CpuFacts, s: &SyscallSpec) -> bool {
    if !f.spec_ctrl {
        return s.boot_value.is_none() && s.entry_value.is_none() && s.exit_value.is_none();
    }
    if f.arch.ibrs_all {
        return matches!(s.boot_value, Some(v) if v & SPEC_CTRL_IBRS != 0) && s.exit_value.is_none();
    }
    matches!(s.entry_value, Some(v) if v & SPEC_CTRL_IBRS != 0) && matches!(s.exit_value, Some(0))
}

/// Run on EVERY VM exit, first thing in the host after the exit: IBPB where the CPU has it, then `LFENCE`.
pub fn vm_exit_barrier(plan: &VmEntryPlan, m: &mut impl VmMachine) -> ExitDone {
    let mut done = ExitDone::default();
    if cfg!(feature = "plant_vmentry_no_exit_barrier") {
        return done;
    }
    if plan.exit_ibpb {
        m.wrmsr(MSR_IA32_PRED_CMD, PRED_CMD_IBPB);
        done.ibpb = true;
    }
    if plan.exit_lfence {
        m.lfence();
        done.lfence = true;
    }
    done
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// N-SMT (ARC-KERN-031-FINDINGS-1, TIME-PROT-1: "SMT/Hyper-Threading OFF, or sibling threads confined to one domain"). A guest shares its physical core's caches, buffers and ports with the
// core's other hardware thread, so a guest may only run while no sibling thread of its core can run ANOTHER domain. The rule is `check_smt_confinement`; this is the VM-entry decision built on it.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------
use crate::timeprot::{check_smt_confinement, SmtTopology, SmtViolation};

/// The domain a sibling thread is running when the caller cannot say which: it never equals the guest's, so a sibling in this state is a violation.
pub const DOMAIN_UNKNOWN: u64 = u64::MAX;
/// The domain id the VM gate gives the guest it is about to enter.
pub const GUEST_DOMAIN: u64 = u64::MAX - 1;
/// The most sibling threads per core the gate enumerates (an x86 core has 2, rarely 4; a topology that claims more is refused as a violation by `vm_smt_gate`).
pub const MAX_SMT_THREADS: usize = 8;

/// The x2APIC ids of the OTHER logical processors of `this_apic`'s core (`threads_per_core - 1` of them: the ids that share `apic_id >> core_shift`, the SMT bits being the low ones).
/// Returns how many were written. 0 on a core without SMT.
pub fn siblings_of(topo: &SmtTopology, this_apic: u32, out: &mut [u32; MAX_SMT_THREADS]) -> usize {
    if !topo.has_smt() {
        return 0;
    }
    // census R2: no `<<` and no indexing in this function: wrapping shifts and `get_mut`, so MIR carries no overflow or bounds assert
    let low_mask = 1u32.wrapping_shl(topo.core_shift.min(31)).wrapping_sub(1);
    let base = this_apic & !low_mask;
    let mut n = 0;
    for k in 0..topo.threads_per_core.min(MAX_SMT_THREADS as u32) {
        let id = base.saturating_add(k);
        if id != this_apic {
            if let Some(slot) = out.get_mut(n) {
                *slot = id;
                n += 1;
            }
        }
    }
    n
}

/// **The VM-entry SMT gate.** May a guest be entered on logical processor `this_apic`? `others` lists `(x2APIC id, domain)` of every OTHER logical processor of the machine that may run code
/// (a processor that runs nothing is simply not listed). Refused (`Err`) when a listed sibling of this core runs a domain other than the guest's, which includes a sibling whose domain is
/// [`DOMAIN_UNKNOWN`]. A topology that claims more than [`MAX_SMT_THREADS`] threads per core cannot be enumerated and is REFUSED too (it never passes unchecked).
/// PLANT (`plant_vmentry_skip_smt_gate`): the gate accepts everything (the defect the findings named: the rule existed and the VM path never asked it).
pub fn vm_smt_gate(topo: &SmtTopology, this_apic: u32, others: &[(u32, u64)]) -> Result<(), SmtViolation> {
    if cfg!(feature = "plant_vmentry_skip_smt_gate") {
        return Ok(());
    }
    if topo.threads_per_core as usize > MAX_SMT_THREADS {
        return Err(SmtViolation::SiblingsDifferentDomains { first: 0, second: 0 });
    }
    let mut placement = [(0u32, 0u64); MAX_SMT_THREADS * 2 + 1];
    let mut n = 0;
    if let Some(slot) = placement.get_mut(n) {
        *slot = (this_apic, GUEST_DOMAIN);
        n += 1;
    }
    for o in others {
        match placement.get_mut(n) {
            Some(slot) => {
                *slot = *o;
                n += 1;
            }
            None => return Err(SmtViolation::SiblingsDifferentDomains { first: 0, second: n }),
        }
    }
    let Some(used) = placement.get(..n) else { return Err(SmtViolation::SiblingsDifferentDomains { first: 0, second: 0 }) };
    check_smt_confinement(topo, used)
}
