// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Time protection, the flush plan (TIME-PROT-1).** On every domain switch the kernel clears the microarchitectural state the outgoing domain left behind, as far as THIS CPU lets it. x86 has no single "flush
//! everything" instruction, so the mechanism is a set of separate ones, each present only if CPUID says so:
//!
//! * **L1D flush** -- write 1 to `IA32_FLUSH_CMD` (MSR 0x10B); CPUID.(EAX=7,ECX=0):EDX[28].
//! * **IBPB** (indirect branch predictor barrier) -- write 1 to `IA32_PRED_CMD` (MSR 0x49); Intel CPUID.7.0:EDX[26], AMD CPUID.0x80000008:EBX[12].
//! * **MD_CLEAR** -- the `VERW` instruction (with a memory operand) overwrites the fill / store / load-port buffers; CPUID.7.0:EDX[10].
//!
//! This module is the pure decision: from the CPUID words, which of the three exist, and the NAMES of those that do not (reported, never silently skipped). The machine access is `boot_uefi/src/timeprot.rs`.
//!
//! PLANT (`plant_timeprot_ignore_cpuid`): the plan claims every operation is supported whatever CPUID says, so the kernel would `wrmsr` an MSR the CPU does not have; the gating test goes RED.

/// Which flush operations a CPU supports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlushPlan {
    /// `IA32_FLUSH_CMD` bit 0 flushes the L1 data cache.
    pub l1d_flush: bool,
    /// `IA32_PRED_CMD` bit 0 is an indirect branch predictor barrier.
    pub ibpb: bool,
    /// `VERW` clears the microarchitectural buffers.
    pub md_clear: bool,
    /// The CPU has NO `IA32_FLUSH_CMD`, so the L1D is flushed by SOFTWARE instead: a sweep of loads over a buffer of twice the L1D size evicts every line (the L1D is indexed by address bits inside the page
    /// offset, so any contiguous 4 KiB-aligned buffer covers every set). Slower than the MSR (it is a memory sweep) but it closes the same channel; seL4's x86 time protection does the same. Always
    /// available when the MSR is not (an AMD CPU never has the MSR). Measured on a VM whose host hides L1D_FLUSH: the channel is open without it and closed with it (see the hardware scene).
    pub l1d_sweep: bool,
    /// The CPU has a core-private L2 and it is swept on every switch (see [`FlushPlan::with_l2`]).
    pub l2_sweep: bool,
    /// LLC-1 (2026-10-24): invalidate the TLB and the paging-structure caches on every switch (a CR4.PGE toggle: it drops global entries too and needs no PCID). OPTIONAL, default OFF: window F's
    /// shipped configuration did not have it, and the LLC-COLOURED residual (0.93 bit/trial) is a candidate for it (the receiver's page walks), decided by the scene's discriminating scenarios.
    pub tlb_flush: bool,
    /// LLC-1: `WBINVD` on every switch: write back and invalidate EVERY cache level of this core and the shared LLC. Correct for the LLC channel without colouring and costly (milliseconds with a dirty
    /// LLC; it also empties other cores' lines). OPTIONAL, default OFF, never part of the shipped plan: the scene measures its cost as the fallback.
    pub llc_wbinvd: bool,
}

/// The CPUID words the plan needs: `max_leaf` = CPUID.0:EAX, `leaf7_edx` = CPUID.(7,0):EDX, `amd_max_ext` = CPUID.0x80000000:EAX, `amd_ext8_ebx` = CPUID.0x80000008:EBX.
pub const fn plan_from_cpuid(max_leaf: u32, leaf7_edx: u32, amd_max_ext: u32, amd_ext8_ebx: u32) -> FlushPlan {
    if cfg!(feature = "plant_timeprot_ignore_cpuid") {
        return FlushPlan { l1d_flush: true, ibpb: true, md_clear: true, l1d_sweep: false, l2_sweep: false, tlb_flush: false, llc_wbinvd: false };
    }
    let l7 = max_leaf >= 7;
    let l1d_flush = l7 && leaf7_edx >> 28 & 1 != 0;
    FlushPlan {
        l1d_flush,
        l1d_sweep: !l1d_flush,
        l2_sweep: false,
        tlb_flush: false,
        llc_wbinvd: false,
        ibpb: (l7 && leaf7_edx >> 26 & 1 != 0) || (amd_max_ext >= 0x8000_0008 && amd_ext8_ebx >> 12 & 1 != 0),
        md_clear: l7 && leaf7_edx >> 10 & 1 != 0,
    }
}

impl FlushPlan {
    /// The operations this CPU lacks, by name, in a fixed order. Empty when it has all three.
    pub fn missing(&self) -> [Option<&'static str>; 3] {
        [
            if self.l1d_flush { None } else { Some("L1D flush (IA32_FLUSH_CMD, CPUID.7.0:EDX[28])") },
            if self.ibpb { None } else { Some("IBPB (IA32_PRED_CMD, CPUID.7.0:EDX[26] / AMD 0x80000008:EBX[12])") },
            if self.md_clear { None } else { Some("MD_CLEAR / VERW (CPUID.7.0:EDX[10])") },
        ]
    }

    /// Is the L1D covered on a switch, by the MSR or by the software sweep?
    pub fn l1d_covered(&self) -> bool {
        self.l1d_flush || self.l1d_sweep
    }

    /// How many of the three hardware operations this CPU can do (the software sweep is not counted: it is a replacement, reported separately).
    pub fn supported_count(&self) -> usize {
        usize::from(self.l1d_flush) + usize::from(self.ibpb) + usize::from(self.md_clear)
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// The machine contract, the architectural bits, the execution of the plan, and what stays OPEN.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// `IA32_PRED_CMD` -- MSR 0x49, write-only; bit 0 = IBPB. Intel SDM Vol. 4, Table 2-2, pp. 2-6/2-7 (PDF pp. 4628-4629): "Register Address: 49H, 73 IA32_PRED_CMD ... 0 Indirect Branch
/// Prediction Barrier (IBPB), If CPUID.(EAX=07H,ECX=0):EDX[26]=1".
pub const MSR_IA32_PRED_CMD: u32 = 0x49;
/// `IA32_ARCH_CAPABILITIES` -- MSR 0x10A, read-only, present when CPUID.(7,0):EDX[29]=1. Intel SDM Vol. 4, Table 2-2, pp. 2-13..2-15 (PDF pp. 4635-4637).
pub const MSR_IA32_ARCH_CAPABILITIES: u32 = 0x10A;
/// `IA32_FLUSH_CMD` -- MSR 0x10B, write-only; bit 0 = L1D_FLUSH ("Writeback and invalidate the L1 data cache"), present when CPUID.(7,0):EDX[28]=1. Intel SDM Vol. 4, Table 2-2, p. 2-15 (PDF p. 4637).
pub const MSR_IA32_FLUSH_CMD: u32 = 0x10B;
/// The value written to `IA32_PRED_CMD` for an IBPB (bit 0).
pub const PRED_CMD_IBPB: u64 = 1;
/// The value written to `IA32_FLUSH_CMD` for an L1D flush (bit 0).
pub const FLUSH_CMD_L1D: u64 = 1;
/// CPUID.(EAX=7,ECX=0):EDX bit numbers. SDM Vol. 2A, Table 3-8, p. 3-227 (PDF 819: bit 10 MD_CLEAR) and p. 3-228 (PDF 820: bit 26 IBRS/IBPB, bit 28 L1D_FLUSH, bit 29 ARCH_CAPABILITIES).
pub const LEAF7_EDX_MD_CLEAR: u32 = 10;
pub const LEAF7_EDX_IBRS_IBPB: u32 = 26;
pub const LEAF7_EDX_L1D_FLUSH: u32 = 28;
pub const LEAF7_EDX_ARCH_CAPABILITIES: u32 = 29;

/// `IA32_ARCH_CAPABILITIES`, decoded. Each field is the SDM bit (Vol. 4, pp. 2-13..2-15). A field says what the CPU CLAIMS; a `false` in a `*_no` field means "affected or unknown".
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ArchCap {
    /// The MSR existed (CPUID.(7,0):EDX[29]). When false every other field is false: the CPU does not say.
    pub present: bool,
    /// bit 0 RDCL_NO.
    pub rdcl_no: bool,
    /// bit 1 IBRS_ALL (enhanced IBRS: IA32_SPEC_CTRL.IBRS set once protects every privilege level, no per-transition write).
    pub ibrs_all: bool,
    /// bit 19 RRSBA (a RET whose return-stack entry is empty may use the alternate (indirect) predictor).
    pub rrsba: bool,
    /// bit 20 BHI_NO (not susceptible to branch history injection).
    pub bhi_no: bool,
    /// bit 2 RSBA (alternate predictors may be used by RET when the RSB is empty).
    pub rsba: bool,
    /// bit 5 MDS_NO (not susceptible to Microarchitectural Data Sampling).
    pub mds_no: bool,
    /// bit 8 TAA_NO.
    pub taa_no: bool,
    /// bit 13 SBDR_SSDP_NO (shared buffers data read / sideband stale data propagator): when FALSE the CPU may leak through shared buffers that NOTHING here flushes -> OPEN.
    pub sbdr_ssdp_no: bool,
    /// bit 14 FBSDP_NO.
    pub fbsdp_no: bool,
    /// bit 15 PSDP_NO.
    pub psdp_no: bool,
    /// bit 17 FB_CLEAR: VERW also overwrites the fill-buffer values.
    pub fb_clear: bool,
    /// bit 27 RFDS_NO.
    pub rfds_no: bool,
    /// bit 28 RFDS_CLEAR: VERW clears the register files affected by register file data sampling.
    pub rfds_clear: bool,
}

impl ArchCap {
    /// Decode the MSR value. `msr` is `None` when CPUID.(7,0):EDX[29]=0 (the MSR must NOT be read then: it would #GP).
    pub const fn from_msr(msr: Option<u64>) -> ArchCap {
        match msr {
            None => ArchCap {
                present: false,
                rdcl_no: false,
                ibrs_all: false,
                rrsba: false,
                bhi_no: false,
                rsba: false,
                mds_no: false,
                taa_no: false,
                sbdr_ssdp_no: false,
                fbsdp_no: false,
                psdp_no: false,
                fb_clear: false,
                rfds_no: false,
                rfds_clear: false,
            },
            Some(v) => ArchCap {
                present: true,
                rdcl_no: v & 1 != 0,
                ibrs_all: v >> 1 & 1 != 0,
                rrsba: v >> 19 & 1 != 0,
                bhi_no: v >> 20 & 1 != 0,
                rsba: v >> 2 & 1 != 0,
                mds_no: v >> 5 & 1 != 0,
                taa_no: v >> 8 & 1 != 0,
                sbdr_ssdp_no: v >> 13 & 1 != 0,
                fbsdp_no: v >> 14 & 1 != 0,
                psdp_no: v >> 15 & 1 != 0,
                fb_clear: v >> 17 & 1 != 0,
                rfds_no: v >> 27 & 1 != 0,
                rfds_clear: v >> 28 & 1 != 0,
            },
        }
    }
}

/// The machine operations the flush needs. The boot code implements this with `wrmsr` / `verw`; the host test implements it with a recorder. A write the plan did not allow is never issued
/// (an unsupported MSR write would #GP).
pub trait FlushMachine {
    /// `wrmsr(msr, value)`.
    fn wrmsr(&mut self, msr: u32, value: u64);
    /// `verw` with a memory operand holding a valid writable data selector (the MD_CLEAR idiom).
    fn verw_md_clear(&mut self);
    /// Sweep the L1D with loads over a kernel buffer of at least twice the L1D size (the software L1D flush for a CPU without `IA32_FLUSH_CMD`).
    fn l1d_sweep(&mut self);
    /// Sweep the L2 with loads over a physically contiguous kernel buffer of at least twice the L2 size.
    fn l2_sweep(&mut self);
    /// Invalidate the whole TLB and the paging-structure caches, global entries included (LLC-1; `mov cr4` toggling CR4.PGE, SDM Vol. 3A 4.10.4.1).
    fn tlb_flush(&mut self);
    /// `WBINVD` (LLC-1: the costly fallback).
    fn llc_wbinvd(&mut self);
}

/// What one domain-switch flush DID, per operation (true = issued). The caller prints it and counts it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct FlushDone {
    pub l2_sweep: bool,
    pub l1d_sweep: bool,
    pub l1d_flush: bool,
    pub ibpb: bool,
    pub md_clear: bool,
    pub tlb_flush: bool,
    pub llc_wbinvd: bool,
}

/// **The domain-switch flush.** Issue exactly the operations `plan` supports, in the order L1D flush (the MSR, or the software sweep when the CPU has none), L2 sweep, [LLC-1: WBINVD, TLB flush: optional, off by default], IBPB, VERW (VERW last, so the buffers are as clean as possible when the next domain runs).
/// Operations the CPU lacks are NOT issued here and are NAMED by [`FlushPlan::missing`]; they are never silently skipped (the boot report prints them once per CPU).
/// PLANT (`plant_timeprot_noflush`): nothing is issued, so the leakage test shows the channel.
pub fn domain_switch_flush(plan: &FlushPlan, m: &mut impl FlushMachine) -> FlushDone {
    let mut done = FlushDone::default();
    if cfg!(feature = "plant_timeprot_noflush") {
        return done;
    }
    if plan.l1d_flush {
        m.wrmsr(MSR_IA32_FLUSH_CMD, FLUSH_CMD_L1D);
        done.l1d_flush = true;
    } else if plan.l1d_sweep {
        m.l1d_sweep();
        done.l1d_sweep = true;
    }
    if plan.l2_sweep && !cfg!(feature = "plant_timeprot_l2sweep_skipped") {
        m.l2_sweep();
        done.l2_sweep = true;
    }
    if plan.llc_wbinvd {
        m.llc_wbinvd();
        done.llc_wbinvd = true;
    }
    if plan.tlb_flush && !cfg!(feature = "plant_timeprot_tlb_skipped") {
        m.tlb_flush();
        done.tlb_flush = true;
    }
    if plan.ibpb {
        m.wrmsr(MSR_IA32_PRED_CMD, PRED_CMD_IBPB);
        done.ibpb = true;
    }
    if plan.md_clear {
        m.verw_md_clear();
        done.md_clear = true;
    }
    done
}

/// What a domain switch on this CPU still does NOT clear or partition, by name: the OPEN list of TIME-PROT-1. It is printed in the boot report next to the per-CPU plan and is the text the public
/// "time protection" status quotes. Items leave only when a later unit removes them (colouring removes the LLC item, the padded switch removes the switch-latency item).
pub const OPEN_AFTER_FLUSH: &[&str] = &[
    "L2 and last-level cache: no architectural flush-by-domain command exists on x86 (WBINVD flushes everything and is not used); the LLC is partitioned by page colouring, not flushed (unit 2)",
    "TLB and paging-structure caches: not invalidated per domain switch unless the plan's OPTIONAL `tlb_flush` is on (LLC-1; off by default until the test server shows it is needed: a CR3 switch without PCID drops non-global entries; global and PCID-tagged entries survive)",
    "branch history beyond IBPB: BHB and return-stack contents are not cleared by IA32_PRED_CMD on every CPU (BHI_DIS_S / RRSBA behaviour is CPU-specific and not enabled here)",
    "store buffer and shared buffers (SBDR / SSDP): cleared by VERW only where the CPU enumerates MD_CLEAR AND the ARCH_CAPABILITIES bits say the buffer is covered; otherwise open",
    "hardware prefetcher and replacement-policy state, memory-controller / DRAM row-buffer state and interconnect contention: not flushable from software",
    "power, frequency and thermal state shared across domains (energy-based channels): not addressed",
    "simultaneous multithreading: sibling threads share L1/L2 and execution ports CONCURRENTLY, so a flush on a switch cannot stop a concurrent sibling channel; handled by SMT confinement (below)",
];

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// SMT / Hyper-Threading topology and confinement (TIME-PROT-1 extension, L5-ROADMAP-1).
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// The SMT facts of one CPU, decoded from CPUID. Leaf 0BH (Extended Topology Enumeration), SDM Vol. 2A, p. 3-231 (PDF 823): sub-leaf 0 is the Logical Processor (SMT) domain, ECX[15:8] is the
/// level type (1 = SMT, 2 = Core), EAX[4:0] is the number of bits the x2APIC ID is shifted right to address the next higher domain, EBX[15:0] is the logical processors at that level. CPUID.1:EDX[28]
/// is HTT (Vol. 2A, p. 3-223: the package supports more than one logical processor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmtTopology {
    /// Logical processors per physical core (1 = no SMT).
    pub threads_per_core: u32,
    /// x2APIC-ID right-shift that maps a logical processor's ID to its core's ID (siblings share `apic_id >> core_shift`).
    pub core_shift: u32,
    /// True when the numbers came from leaf 0BH; false when only the legacy HTT bit was available (then SMT is ASSUMED, 2 threads per core, when HTT is set: the conservative reading).
    pub from_leaf_0b: bool,
}

/// Decode the topology. `max_leaf` = CPUID.0:EAX; `leaf1_edx` = CPUID.1:EDX; `leaf1_ebx` = CPUID.1:EBX (bits 23:16 = logical processors per package, legacy); `sub0_*` = CPUID.(0BH, 0):EAX/EBX/ECX
/// (pass zeros when `max_leaf < 0xB`).
/// PLANT (`plant_timeprot_smt_blind`): the topology always says one thread per core, so two domains on siblings are accepted and the SMT test goes RED.
pub const fn smt_from_cpuid(max_leaf: u32, leaf1_edx: u32, leaf1_ebx: u32, sub0_eax: u32, sub0_ebx: u32, sub0_ecx: u32) -> SmtTopology {
    if cfg!(feature = "plant_timeprot_smt_blind") {
        return SmtTopology { threads_per_core: 1, core_shift: 0, from_leaf_0b: true };
    }
    if max_leaf >= 0xB {
        let level_type = sub0_ecx >> 8 & 0xff;
        // Sub-leaf 0 is the SMT domain when its level type is 1; level type 2 (Core) at sub-leaf 0 means no SMT; 0 = invalid sub-leaf (fall to the legacy reading).
        if level_type == 1 {
            let n = sub0_ebx & 0xffff;
            return SmtTopology { threads_per_core: if n == 0 { 1 } else { n }, core_shift: sub0_eax & 0x1f, from_leaf_0b: true };
        }
        if level_type == 2 {
            return SmtTopology { threads_per_core: 1, core_shift: 0, from_leaf_0b: true };
        }
    }
    // Legacy: HTT means "more than one logical processor in the package", not "SMT" (it is also set on plain multi-core); we cannot tell them apart here, so assume the worst: two siblings per core.
    let htt = leaf1_edx >> 28 & 1 != 0 && leaf1_ebx >> 16 & 0xff > 1;
    SmtTopology { threads_per_core: if htt { 2 } else { 1 }, core_shift: if htt { 1 } else { 0 }, from_leaf_0b: false }
}

impl SmtTopology {
    /// The size of the ID space that addresses the logical processors of ONE core: `1 << core_shift` when the numbers came from leaf 0BH (sub-leaf 0 `EAX[4:0]`: the bits the x2APIC ID is shifted to reach the
    /// core, reserved even when Hyper-Threading is off), else the threads per core rounded up to a power of two (the conservative legacy reading).
    pub const fn ids_per_core(&self) -> u32 {
        // PLANT (`plant_timeprot_l2_threadcount`): the thread COUNT stands in for the ID space (the bug the first silicon run found), so a no-SMT core that reserves the SMT ID bit looks 'shared'.
        if self.from_leaf_0b && !cfg!(feature = "plant_timeprot_l2_threadcount") {
            1u32 << self.core_shift
        } else {
            if cfg!(feature = "plant_timeprot_l2_threadcount") { self.threads_per_core } else { self.threads_per_core.next_power_of_two() }
        }
    }
    /// Does this CPU have SMT siblings at all?
    pub const fn has_smt(&self) -> bool {
        self.threads_per_core > 1
    }
    /// The physical-core id of the logical processor with this x2APIC ID (siblings return the same value).
    pub const fn core_of(&self, apic_id: u32) -> u32 {
        apic_id >> self.core_shift
    }
}

/// Why a placement of domains on logical processors is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SmtViolation {
    /// Two logical processors of ONE physical core run different domains (the indexes of the two entries of the placement).
    SiblingsDifferentDomains { first: usize, second: usize },
}

/// **The SMT confinement rule.** `placement` lists `(x2APIC id, domain)` for every logical processor that runs tasks (a processor that runs nothing is simply not listed: "sibling not used").
/// Either no two listed logical processors share a physical core, or the ones that do run the SAME domain. Returns the first violation.
pub fn check_smt_confinement(topo: &SmtTopology, placement: &[(u32, u64)]) -> Result<(), SmtViolation> {
    for (i, a) in placement.iter().enumerate() {
        for (j, b) in placement.iter().enumerate().skip(i + 1) {
            if a.0 != b.0 && topo.core_of(a.0) == topo.core_of(b.0) && a.1 != b.1 {
                return Err(SmtViolation::SiblingsDifferentDomains { first: i, second: j });
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------
// L2 (TIME-PROT-1 OPEN 4, item 1) and the prefetcher control (item 4). Decisions TIMEPROT-OPEN4-DEFAULTS: everything on every switch; prefetchers OFF by default where the control is known to
// exist until a measured no-channel result; a missing mitigation is RED.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------

/// A cache level read from CPUID leaf 4 (Deterministic Cache Parameters, Intel SDM Vol. 2A, Table 3-8, p. 3-224): `EAX[7:5]` level, `EAX[25:14]+1` the most logical processors sharing it, and the size
/// `(ways) * (partitions) * (line) * (sets)` from EBX/ECX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CacheGeom {
    pub level: u32,
    pub bytes: u64,
    /// The most logical processors that share this cache.
    pub sharing: u32,
}

/// Decode one leaf-4 sub-leaf. `None` for a null sub-leaf (type 0).
pub const fn cache_from_leaf4(eax: u32, ebx: u32, ecx: u32) -> Option<CacheGeom> {
    if eax & 0x1f == 0 {
        return None;
    }
    let ways = (ebx >> 22) as u64 + 1;
    let parts = (ebx >> 12 & 0x3ff) as u64 + 1;
    let line = (ebx & 0xfff) as u64 + 1;
    let sets = ecx as u64 + 1;
    Some(CacheGeom { level: eax >> 5 & 7, bytes: ways * parts * line * sets, sharing: (eax >> 14 & 0xfff) + 1 })
}

/// Is a cache private to one physical core? `ids_per_core` is the size of the ID space that addresses the logical processors OF ONE CORE ([`SmtTopology::ids_per_core`]).
/// CPUID leaf 4 `EAX[25:14]` is NOT a count of sharers: it is the maximum number of ADDRESSABLE IDs, and the nearest power of two not smaller than `1 + EAX[25:14]` is the number of unique initial APIC IDs
/// reserved for addressing the logical processors that share the cache (Intel SDM Vol. 2A, Table 3-17, CPUID leaf 04H, PDF p. 816, footnote ***). A core with Hyper-Threading disabled still reserves the SMT
/// ID bit: the first silicon run (Xeon E3-1220 v3, no Hyper-Threading) read `sharing = 2` beside `threads_per_core = 1` for a core-private L2. So the test compares ID SPACES, not thread counts: private
/// iff the power-of-two ID space of the sharers fits inside one core's ID space. A cache shared by more IDs than one core has is shared with OTHER cores: sweeping it would flush a neighbour's state, so the
/// sweep is not used there (and the fact is named).
pub const fn cache_is_core_private(c: &CacheGeom, ids_per_core: u32) -> bool {
    c.sharing.next_power_of_two() <= if ids_per_core == 0 { 1 } else { ids_per_core }
}

impl FlushPlan {
    /// Add the L2 decision: sweep it on every switch when the CPU has a core-private L2 (a software sweep of loads over a PHYSICALLY CONTIGUOUS buffer of at least twice its size: `WBINVD` is a whole-cache
    /// `l2` is the leaf-4 level-2 entry (`None` = none found); `ids_per_core` as in [`cache_is_core_private`]. PLANT (`plant_timeprot_nol2sweep`): the decision is never made, so the L2 stays dirty across switches.
    pub fn with_l2(mut self, l2: Option<CacheGeom>, ids_per_core: u32) -> FlushPlan {
        self.l2_sweep = !cfg!(feature = "plant_timeprot_nol2sweep") && matches!(l2, Some(c) if c.level == 2 && cache_is_core_private(&c, ids_per_core));
        self
    }
}

/// `MSR_MISC_FEATURE_CONTROL` (0x1A4), core scope: bit 0 L2 hardware prefetcher disable, 1 L2 adjacent cache line prefetcher disable, 2 DCU hardware prefetcher disable, 3 DCU IP prefetcher disable.
/// Intel SDM Vol. 4, Table 2-20 (Sandy Bridge), PDF p. 4848 / printed 2-226; Haswell 06_3CH, 06_45H, 06_46H support Table 2-20 per the scoping text on PDF p. 4904 / printed 2-282.
pub const MSR_MISC_FEATURE_CONTROL: u32 = 0x1A4;
/// The four prefetcher-disable bits.
pub const PREFETCH_DISABLE_BITS: u64 = 0b1111;

/// DisplayFamily and DisplayModel from CPUID.1:EAX (SDM Vol. 2A, CPUID leaf 01H: family = base + extended when base is 0FH; model = extended model << 4 | model when the base family is 06H or 0FH).
pub const fn family_model(eax1: u32) -> (u32, u32) {
    let base = eax1 >> 8 & 0xf;
    let fam = if base == 0xf { base + (eax1 >> 20 & 0xff) } else { base };
    let model = if base == 0x6 || base == 0xf { (eax1 >> 16 & 0xf) << 4 | (eax1 >> 4 & 0xf) } else { eax1 >> 4 & 0xf };
    (fam, model)
}

/// Is MSR 0x1A4 KNOWN to exist on this CPU? Only models the local SDM scopes to it: Haswell 06_3CH, 06_45H, 06_46H. Anything else is UNKNOWN (not "absent"): the MSR is never read or written there, because a
/// `rdmsr`/`wrmsr` of an MSR the CPU lacks raises #GP and the boot has no handler. Growing this list is a decision made by reading the SDM table for the model, not by trying.
pub const fn prefetch_msr_known(family: u32, model: u32) -> bool {
    family == 6 && (model == 0x3c || model == 0x45 || model == 0x46)
}

/// MSR access for the prefetcher control (the boot code implements it with `rdmsr`/`wrmsr`; the host test with a recorder).
pub trait MsrAccess {
    fn rdmsr(&mut self, msr: u32) -> u64;
    fn wrmsr(&mut self, msr: u32, value: u64);
}

/// The prefetcher policy: `Off` (the default: all four prefetchers disabled where the control is known) or `On` (left as the firmware set them, chosen only after a measured no-channel result).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum PrefetchPolicy {
    #[default]
    Off,
    On,
}

/// What applying the prefetcher policy did. Everything but `Applied` and `LeftOn` is a missing mitigation and is reported RED.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefetchOutcome {
    /// The CPU model is not one the SDM scopes to MSR 0x1A4: nothing was read or written; the prefetchers could not be controlled (RED).
    Unknown,
    /// Disabled: the MSR held `before`, now holds `after` with all four bits set (read back).
    Applied { before: u64, after: u64 },
    /// Written, but the read-back does not show the bits set (RED).
    ReadbackMismatch { wrote: u64, read: u64 },
    /// Policy `On`: the MSR was left alone.
    LeftOn,
}

impl PrefetchOutcome {
    /// Is the prefetcher state as the policy demands?
    pub fn satisfied(&self) -> bool {
        matches!(self, PrefetchOutcome::Applied { .. } | PrefetchOutcome::LeftOn)
    }
}

/// Apply the prefetcher policy on the CPU with this `family` / `model`. `Off` + known model: read-modify-write MSR 0x1A4 setting the four disable bits, then READ BACK and compare. PLANT
/// (`plant_timeprot_prefetch_ignored`): the write is skipped, so the read-back catches it.
pub fn apply_prefetch_policy(family: u32, model: u32, policy: PrefetchPolicy, m: &mut impl MsrAccess) -> PrefetchOutcome {
    if policy == PrefetchPolicy::On {
        return PrefetchOutcome::LeftOn;
    }
    if !prefetch_msr_known(family, model) {
        return PrefetchOutcome::Unknown;
    }
    let before = m.rdmsr(MSR_MISC_FEATURE_CONTROL);
    let want = before | PREFETCH_DISABLE_BITS;
    if !cfg!(feature = "plant_timeprot_prefetch_ignored") {
        m.wrmsr(MSR_MISC_FEATURE_CONTROL, want);
    }
    let after = m.rdmsr(MSR_MISC_FEATURE_CONTROL);
    if after & PREFETCH_DISABLE_BITS == PREFETCH_DISABLE_BITS {
        PrefetchOutcome::Applied { before, after }
    } else {
        PrefetchOutcome::ReadbackMismatch { wrote: want, read: after }
    }
}
