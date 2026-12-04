// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b / B25 -- AMD-V (SVM) with nested paging (NPT) as the second hardware backend behind the VCPU object (owner ruling Q-F: Intel AND AMD).**
//!
//! Pure data layer, like `Ept`/`EptTables`/`build_vmcs_flat_ept` for Intel (`forbid(unsafe_code)`): the VMCB layout, the guest state of a flat 64-bit
//! guest, the checks VMRUN itself makes (so an illegal VMCB is refused HERE, not by a `VMEXIT_INVALID` on silicon), the nested page tables built from
//! the SAME [`Ept`] model the Intel backend uses, and the translation of an SVM exit into the backend-neutral exit the kernel's VCPU object consumes
//! (`reason` = the Intel basic exit-reason number, `qualification` with the EPT-violation access bits, `gpa`). VMRUN / VMLOAD / VMSAVE themselves are
//! `synthyrion_hal` (unsafe, outside this crate).
//!
//! EVERY number below is from AMD64 Architecture Programmer's Manual Volume 2: System Programming, publication 24593, **revision 3.41, June 2023**
//! (`<local>\refs\amd_apm_vol2_24593_rev3.41.pdf`, SHA-512 `21468b8d668d61f7...e932`; a public mirror copy, the AMD URL answered 404 on 2026-10-22).
//! Page numbers are the manual's own page numbers (PDF page = manual page + 61):
//!
//! | what | manual page |
//! |---|---|
//! | VMCB control area, Table B-1 | 730-735 |
//! | VMCB state-save area, Table B-2 | 736-739 |
//! | intercept exit codes, Table C-1 | 745-747 |
//! | EVENTINJ, Figure 15-5, Table 15-11 | 530-531 |
//! | virtual interrupts (V_IRQ, V_INTR_*), 15.21.4 | 533 |
//! | VMRUN and its illegal-state list, 15.5.1 | 500-504 |
//! | nested paging: enable, walk, NPF EXITINFO1, attribute combining, 15.25.3-15.25.7 | 549-552 |
//! | long-mode page-table entry fields (the NPT entry format), 5.4 | 153-154 |
//!
//! Where AMD and Intel differ and it matters to a kernel (the divergences are tests, not comments):
//! * a nested entry is **present = readable**: there is no read-clear / execute-only or write-only entry (Intel EPT can, with a capability bit); a
//!   [`Perms`] that is not readable is refused, so execute-only memory is simply not available on this backend;
//! * every nested access is a **user** access (page 549-552): the entry must have U/S = 1 or the guest gets no access at all;
//! * execute permission is the **inverse NX bit** (bit 63) and only exists when the host's EFER.NXE is set.

use alloc::collections::BTreeMap;

use crate::{Access, BuildError, Ept, FrameAllocator, Perms, PAGE};

// ---------------------------------------------------------------------------------------------------------------------------------------------
// VMCB control area (Table B-1, pages 730-735). Offsets are bytes from the start of the 4 KiB VMCB page.
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// Intercept CR0-15 reads (bits 15:0) and writes (bits 31:16).
pub const C_INTERCEPT_CR: usize = 0x000;
/// Intercept DR0-15 reads (15:0) and writes (31:16).
pub const C_INTERCEPT_DR: usize = 0x004;
/// Intercept exception vectors 0-31 (one bit each).
pub const C_INTERCEPT_EXC: usize = 0x008;
/// Intercept vector 3: INTR, NMI, SMI, INIT, VINTR, ... CPUID, HLT, IOIO_PROT, MSR_PROT, ... shutdown.
pub const C_INTERCEPT_V3: usize = 0x00C;
/// Intercept vector 4: VMRUN, VMMCALL, VMLOAD, VMSAVE, STGI, CLGI, SKINIT, RDTSCP, ICEBP, WBINVD, MONITOR, MWAIT, XSETBV, RDPRU, EFER-write trap, CR-write traps.
pub const C_INTERCEPT_V4: usize = 0x010;
/// Intercept vector 5 (INVLPGB, INVPCID, MCOMMIT, TLBSYNC, bus-lock).
pub const C_INTERCEPT_V5: usize = 0x014;
/// IOPM_BASE_PA (bits 11:0 ignored) and MSRPM_BASE_PA.
pub const C_IOPM_BASE: usize = 0x040;
pub const C_MSRPM_BASE: usize = 0x048;
pub const C_TSC_OFFSET: usize = 0x050;
/// Guest ASID, 32 bits. 0 is the host's: VMRUN with ASID 0 is VMEXIT_INVALID (pages 503, 548).
pub const C_ASID: usize = 0x058;
/// TLB_CONTROL, bits 39:32 of the qword at 058h, i.e. the BYTE at 05Ch: 00h nothing, 01h flush everything, 03h flush this guest, 07h flush this guest's non-global.
pub const C_TLB_CONTROL: usize = 0x05C;
/// V_TPR (7:0), V_IRQ (8), VGIF (9), V_NMI (11), V_NMI_MASK (12), V_INTR_PRIO (19:16), V_IGN_TPR (20), V_INTR_MASKING (24), AMD Virtual GIF enable (25),
/// V_NMI_ENABLE (26), x2AVIC (30), AVIC enable (31), V_INTR_VECTOR (39:32). 64-bit.
pub const C_V_INTR: usize = 0x060;
/// INTERRUPT_SHADOW (bit 0) and GUEST_INTERRUPT_MASK (bit 1, the guest's RFLAGS.IF, written back at #VMEXIT, not used by VMRUN).
pub const C_INTERRUPT_STATE: usize = 0x068;
pub const C_EXITCODE: usize = 0x070;
pub const C_EXITINFO1: usize = 0x078;
pub const C_EXITINFO2: usize = 0x080;
pub const C_EXITINTINFO: usize = 0x088;
/// NP_ENABLE (bit 0), SEV (1), SEV-ES (2), GMET (3), SSSCheckEn (4), VTE (5), read-only guest page tables (6), INVLPGB/TLBSYNC (7).
pub const C_NP_ENABLE: usize = 0x090;
pub const C_AVIC_APIC_BAR: usize = 0x098;
pub const C_GHCB_GPA: usize = 0x0A0;
/// EVENTINJ (Figure 15-5, page 530).
pub const C_EVENTINJ: usize = 0x0A8;
/// N_CR3: the nested page table root (system physical).
pub const C_N_CR3: usize = 0x0B0;
pub const C_LBR_VIRT: usize = 0x0B8;
/// VMCB clean bits (32 bits). 0 = nothing may be assumed clean (the safe value).
pub const C_CLEAN: usize = 0x0C0;
/// nRIP: next sequential instruction pointer (valid on instruction intercepts when CPUID Fn8000_000A EDX[NRIPS] = 1).
pub const C_NRIP: usize = 0x0C8;
/// Number of bytes fetched (8 bits) and the guest instruction bytes (decode assist).
pub const C_INSN_LEN: usize = 0x0D0;
pub const C_INSN_BYTES: usize = 0x0D1;
/// The state-save area starts here when SEV-ES is not enabled (page 735); Table B-2 offsets are relative to it.
pub const STATE_BASE: usize = 0x400;

// -- intercept vector 3 bits (page 730-731); an exit code is 0x60 + bit (Appendix C, "exit codes 0h-8Dh equal the bit position")
pub const V3_INTR: u32 = 1 << 0;
pub const V3_NMI: u32 = 1 << 1;
pub const V3_SMI: u32 = 1 << 2;
pub const V3_INIT: u32 = 1 << 3;
pub const V3_VINTR: u32 = 1 << 4;
/// IRET intercept (intercept vector 3 bit 20; exit code 60h + 20 = 74h). F22c: the AMD stand-in for Intel's NMI-window exit.
pub const V3_IRET: u32 = 1 << 20;
/// Exception intercept bit for #DB (vector 1) in the word at 008h; its exit code is 40h + 1 = 41h.
pub const EXC_DB: u32 = 1 << 1;
pub const V3_CPUID: u32 = 1 << 18;
pub const V3_HLT: u32 = 1 << 24;
pub const V3_INVLPG: u32 = 1 << 25;
pub const V3_IOIO_PROT: u32 = 1 << 27;
pub const V3_MSR_PROT: u32 = 1 << 28;
pub const V3_SHUTDOWN: u32 = 1 << 31;
// -- intercept vector 4 bits (page 732); exit code = 0x80 + bit
pub const V4_VMRUN: u32 = 1 << 0;
pub const V4_VMMCALL: u32 = 1 << 1;
pub const V4_VMLOAD: u32 = 1 << 2;
pub const V4_VMSAVE: u32 = 1 << 3;
pub const V4_STGI: u32 = 1 << 4;
pub const V4_CLGI: u32 = 1 << 5;
pub const V4_SKINIT: u32 = 1 << 6;

// -- V_INTR field (offset 060h) bits, page 733
pub const VI_V_IRQ: u64 = 1 << 8;
pub const VI_INTR_PRIO_SHIFT: u32 = 16;
pub const VI_IGN_TPR: u64 = 1 << 20;
pub const VI_INTR_MASKING: u64 = 1 << 24;
pub const VI_VECTOR_SHIFT: u32 = 32;

/// Guest ASID of the one guest this backend runs today (ASID 0 is the host).
pub const GUEST_ASID: u32 = 1;

// ---------------------------------------------------------------------------------------------------------------------------------------------
// VMCB state-save area (Table B-2, pages 736-739), offsets relative to STATE_BASE.
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// Segment register slots: selector u16 @+0, attrib u16 @+2, limit u32 @+4, base u64 @+8.
pub const S_ES: usize = 0x000;
pub const S_CS: usize = 0x010;
pub const S_SS: usize = 0x020;
pub const S_DS: usize = 0x030;
pub const S_FS: usize = 0x040;
pub const S_GS: usize = 0x050;
pub const S_GDTR: usize = 0x060;
pub const S_LDTR: usize = 0x070;
pub const S_IDTR: usize = 0x080;
pub const S_TR: usize = 0x090;
/// CPL, one byte (a real-mode guest forces 0, a virtual-8086 guest 3).
pub const S_CPL: usize = 0x0CB;
pub const S_EFER: usize = 0x0D0;
pub const S_CR4: usize = 0x148;
pub const S_CR3: usize = 0x150;
pub const S_CR0: usize = 0x158;
pub const S_DR7: usize = 0x160;
pub const S_DR6: usize = 0x168;
pub const S_RFLAGS: usize = 0x170;
pub const S_RIP: usize = 0x178;
pub const S_RSP: usize = 0x1D8;
pub const S_RAX: usize = 0x1F8;
pub const S_STAR: usize = 0x200;
pub const S_LSTAR: usize = 0x208;
pub const S_CSTAR: usize = 0x210;
pub const S_SFMASK: usize = 0x218;
pub const S_KERNEL_GS_BASE: usize = 0x220;
pub const S_SYSENTER_CS: usize = 0x228;
pub const S_SYSENTER_ESP: usize = 0x230;
pub const S_SYSENTER_EIP: usize = 0x238;
pub const S_CR2: usize = 0x240;
/// Guest PAT, only used with nested paging.
pub const S_G_PAT: usize = 0x268;

/// EFER bits that matter here (APM 3.2.1; SVME is checked by VMRUN, page 503).
pub const EFER_LME: u64 = 1 << 8;
pub const EFER_LMA: u64 = 1 << 10;
pub const EFER_NXE: u64 = 1 << 11;
pub const EFER_SVME: u64 = 1 << 12;
/// The MSRs a host sets up before VMRUN (pages 499-585).
pub const MSR_EFER: u32 = 0xC000_0080;
pub const MSR_VM_CR: u32 = 0xC001_0114;
pub const MSR_VM_HSAVE_PA: u32 = 0xC001_0117;

pub const CR0_PE: u64 = 1 << 0;
pub const CR0_NW: u64 = 1 << 29;
pub const CR0_CD: u64 = 1 << 30;
pub const CR0_PG: u64 = 1 << 31;
pub const CR4_PAE: u64 = 1 << 5;
/// Segment attribute word (12 bits): descriptor bits 55:52 and 47:40 concatenated (page 503).
pub const fn seg_attrib(descriptor: u64) -> u16 {
    (((descriptor >> 40) & 0xFF) | (((descriptor >> 52) & 0xF) << 8)) as u16
}
/// Segment attribute of a present 64-bit code segment: type 0xB, S, P, L (descriptor 0x00AF_9B00_0000_FFFF).
pub const ATTR_CODE64: u16 = 0x29B;
/// A present read/write data segment (type 3, S, P).
pub const ATTR_DATA: u16 = 0x093;
/// A busy 64-bit TSS (type 0xB, P): TR must be present.
pub const ATTR_TSS_BUSY: u16 = 0x08B;
/// The power-on PAT value (APM 7.8.1 table, page 226).
pub const PAT_DEFAULT: u64 = 0x0007_0406_0007_0406;

/// One VMCB: a 4 KiB, 4 KiB-aligned page. Unused bytes MUST be zero (page 730), so [`Vmcb::new`] zeroes it.
#[repr(C, align(4096))]
#[derive(Clone)]
pub struct Vmcb(pub [u8; 4096]);

impl Default for Vmcb {
    fn default() -> Self {
        Self::new()
    }
}

impl Vmcb {
    pub const fn new() -> Self {
        Vmcb([0; 4096])
    }
    pub fn get16(&self, off: usize) -> u16 {
        u16::from_le_bytes(self.0[off..off + 2].try_into().unwrap_or([0; 2]))
    }
    pub fn get32(&self, off: usize) -> u32 {
        u32::from_le_bytes(self.0[off..off + 4].try_into().unwrap_or([0; 4]))
    }
    pub fn get64(&self, off: usize) -> u64 {
        u64::from_le_bytes(self.0[off..off + 8].try_into().unwrap_or([0; 8]))
    }
    pub fn put16(&mut self, off: usize, v: u16) {
        self.0[off..off + 2].copy_from_slice(&v.to_le_bytes());
    }
    pub fn put32(&mut self, off: usize, v: u32) {
        self.0[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    pub fn put64(&mut self, off: usize, v: u64) {
        self.0[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }
    /// A state-save field (offset relative to the state-save area).
    pub fn state64(&self, off: usize) -> u64 {
        self.get64(STATE_BASE + off)
    }
    pub fn set_state64(&mut self, off: usize, v: u64) {
        self.put64(STATE_BASE + off, v)
    }
    /// A segment slot: selector, attrib, limit, base.
    pub fn set_segment(&mut self, slot: usize, selector: u16, attrib: u16, limit: u32, base: u64) {
        self.put16(STATE_BASE + slot, selector);
        self.put16(STATE_BASE + slot + 2, attrib);
        self.put32(STATE_BASE + slot + 4, limit);
        self.put64(STATE_BASE + slot + 8, base);
    }
    pub fn segment_attrib(&self, slot: usize) -> u16 {
        self.get16(STATE_BASE + slot + 2)
    }
}

/// What a flat 64-bit guest needs. The guest brings its OWN page tables (`cr3` is a guest-physical address, translated through the nested tables).
#[derive(Clone, Copy, Debug)]
pub struct FlatGuest {
    pub rip: u64,
    pub rsp: u64,
    pub rax: u64,
    /// Guest CR3 (guest-physical).
    pub cr3: u64,
    /// Nested page table root (system physical, from [`NptTables::n_cr3`]); `None` = nested paging off.
    pub n_cr3: Option<u64>,
    pub asid: u32,
    /// Physical address of the I/O permission map (3 pages) and MSR permission map (2 pages), both 4 KiB aligned.
    pub iopm: u64,
    pub msrpm: u64,
}

/// A VMCB for a flat 64-bit guest at CPL 0: long mode with paging, the intercepts a VMM needs to stay in control (VMRUN is mandatory), HLT, CPUID,
/// every I/O port (IOIO_PROT with the IOPM) and the VMM-relevant physical events, nested paging on when `n_cr3` is given.
pub fn build_vmcb_flat64(g: &FlatGuest) -> Vmcb {
    let mut v = Vmcb::new();
    // -- control area
    v.put32(C_INTERCEPT_V3, V3_INTR | V3_NMI | V3_INIT | V3_CPUID | V3_HLT | V3_IOIO_PROT | V3_MSR_PROT | V3_SHUTDOWN);
    v.put32(C_INTERCEPT_V4, V4_VMRUN | V4_VMMCALL | V4_VMLOAD | V4_VMSAVE | V4_STGI | V4_CLGI | V4_SKINIT);
    v.put64(C_IOPM_BASE, g.iopm);
    v.put64(C_MSRPM_BASE, g.msrpm);
    v.put32(C_ASID, g.asid);
    v.put64(C_V_INTR, VI_INTR_MASKING); // the guest's IF controls virtual interrupts only (page 532)
    if let Some(n) = g.n_cr3 {
        v.put64(C_NP_ENABLE, 1);
        v.put64(C_N_CR3, n);
    }
    // -- state-save area: a flat long-mode guest
    v.set_segment(S_CS, 0x08, ATTR_CODE64, 0xFFFF_FFFF, 0);
    for slot in [S_SS, S_DS, S_ES, S_FS, S_GS] {
        v.set_segment(slot, 0x10, ATTR_DATA, 0xFFFF_FFFF, 0);
    }
    v.set_segment(S_TR, 0x18, ATTR_TSS_BUSY, 0x67, 0);
    v.set_segment(S_LDTR, 0, 0, 0, 0);
    v.set_segment(S_GDTR, 0, 0, 0xFFFF, 0);
    v.set_segment(S_IDTR, 0, 0, 0xFFFF, 0);
    v.0[STATE_BASE + S_CPL] = 0;
    v.set_state64(S_EFER, EFER_LME | EFER_LMA | EFER_SVME);
    v.set_state64(S_CR0, CR0_PE | CR0_PG | (1 << 1) | (1 << 4) | (1 << 5));
    v.set_state64(S_CR4, CR4_PAE);
    v.set_state64(S_CR3, g.cr3);
    v.set_state64(S_DR6, 0xFFFF_0FF0);
    v.set_state64(S_DR7, 0x400);
    v.set_state64(S_RFLAGS, 0x2);
    v.set_state64(S_RIP, g.rip);
    v.set_state64(S_RSP, g.rsp);
    v.set_state64(S_RAX, g.rax);
    v.set_state64(S_G_PAT, PAT_DEFAULT);
    v
}

// ---------------------------------------------------------------------------------------------------------------------------------------------
// What VMRUN checks (15.5.1, "Canonicalization and Consistency Checks", pages 503-504)
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// Why a VMCB is illegal: every variant is one line of the manual's list, and VMRUN on such a VMCB exits at once with VMEXIT_INVALID (-1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmcbIllegal {
    /// EFER.SVME is zero.
    EferSvmeClear,
    /// CR0.CD is zero and CR0.NW is set.
    Cr0NwWithoutCd,
    /// CR0[63:32], DR6[63:32] or DR7[63:32] is not zero.
    UpperBitsSet,
    /// EFER.LME and CR0.PG set, CR4.PAE clear.
    LongModeWithoutPae,
    /// EFER.LME and CR0.PG set, CR0.PE clear.
    LongModeWithoutPe,
    /// EFER.LME, CR0.PG, CR4.PAE, CS.L and CS.D all set.
    CsLAndD,
    /// The VMRUN intercept bit is clear.
    VmrunNotIntercepted,
    /// The ASID is zero.
    AsidZero,
    /// The MSR or IO permission map extends to or beyond the maximum physical address.
    PermissionMapBeyondPhysicalLimit,
    /// EVENTINJ holds an illegal event (reserved TYPE, or exception TYPE with a vector that is not an exception).
    IllegalEventInjection,
    /// Nested paging is enabled while the host has paging off (hCR0.PG = 0).
    NestedPagingWithoutHostPaging,
    /// An MBZ bit of nCR3 is set (above the physical-address limit or below bit 12).
    NcR3Mbz,
}

/// Facts about the host VMRUN is executed on.
#[derive(Clone, Copy, Debug)]
pub struct HostFacts {
    /// Number of implemented physical-address bits (CPUID Fn8000_0008 EAX[7:0]), at most 52.
    pub phys_bits: u32,
    /// Host CR0.PG.
    pub host_paging: bool,
}

/// The EVENTINJ validity rule (page 531): TYPE must be 0, 2, 3 or 4; TYPE 3 needs an exception vector (0-31, not 2).
pub fn eventinj_is_legal(e: u64) -> bool {
    if e >> 31 & 1 == 0 {
        return true; // V clear: nothing is injected, the rest is ignored
    }
    let ty = (e >> 8) & 7;
    let vec = (e & 0xFF) as u8;
    match ty {
        0 | 4 => true,
        2 => true, // the vector is ignored for an NMI
        3 => vec <= 31 && vec != 2,
        _ => false,
    }
}

/// The checks VMRUN makes that this layer can state from the manual alone. The implementation-dependent MBZ masks of CR3, CR4 and EFER (an
/// MBZ bit of any of them is also illegal) are NOT modelled -- they depend on the CPU; the hardware run is what exercises them.
pub fn vmrun_checks(v: &Vmcb, host: &HostFacts) -> Result<(), VmcbIllegal> {
    let efer = v.state64(S_EFER);
    let cr0 = v.state64(S_CR0);
    let cr4 = v.state64(S_CR4);
    if efer & EFER_SVME == 0 {
        return Err(VmcbIllegal::EferSvmeClear);
    }
    if cr0 & CR0_CD == 0 && cr0 & CR0_NW != 0 {
        return Err(VmcbIllegal::Cr0NwWithoutCd);
    }
    if cr0 >> 32 != 0 || v.state64(S_DR6) >> 32 != 0 || v.state64(S_DR7) >> 32 != 0 {
        return Err(VmcbIllegal::UpperBitsSet);
    }
    let lme_pg = efer & EFER_LME != 0 && cr0 & CR0_PG != 0;
    if lme_pg && cr4 & CR4_PAE == 0 {
        return Err(VmcbIllegal::LongModeWithoutPae);
    }
    if lme_pg && cr0 & CR0_PE == 0 {
        return Err(VmcbIllegal::LongModeWithoutPe);
    }
    let cs = v.segment_attrib(S_CS);
    let (cs_l, cs_d) = (cs >> 9 & 1 != 0, cs >> 10 & 1 != 0);
    if lme_pg && cr4 & CR4_PAE != 0 && cs_l && cs_d {
        return Err(VmcbIllegal::CsLAndD);
    }
    if v.get32(C_INTERCEPT_V4) & V4_VMRUN == 0 {
        return Err(VmcbIllegal::VmrunNotIntercepted);
    }
    if v.get32(C_ASID) == 0 {
        return Err(VmcbIllegal::AsidZero);
    }
    let limit = 1u64 << host.phys_bits.min(52);
    let iopm_end = (v.get64(C_IOPM_BASE) & !0xFFF).saturating_add(3 * PAGE);
    let msrpm_end = (v.get64(C_MSRPM_BASE) & !0xFFF).saturating_add(2 * PAGE);
    if iopm_end > limit || msrpm_end > limit {
        return Err(VmcbIllegal::PermissionMapBeyondPhysicalLimit);
    }
    if !eventinj_is_legal(v.get64(C_EVENTINJ)) {
        return Err(VmcbIllegal::IllegalEventInjection);
    }
    if v.get64(C_NP_ENABLE) & 1 != 0 {
        if !host.host_paging {
            return Err(VmcbIllegal::NestedPagingWithoutHostPaging);
        }
        let n = v.get64(C_N_CR3);
        // long-mode CR3 format: bits 11:5 are MBZ (PWT/PCD are bits 4:3), and nothing may be set at or above the physical-address limit
        if n & 0xFE0 != 0 || n >= limit {
            return Err(VmcbIllegal::NcR3Mbz);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------------------------------------------
// Nested page tables (15.25, pages 546-552; entry format 5.4, pages 153-154)
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// Nested entry bit 0: present. Present means READABLE: there is no separate read bit.
pub const NPT_P: u64 = 1 << 0;
/// Bit 1: writable.
pub const NPT_RW: u64 = 1 << 1;
/// Bit 2: user. Nested accesses are user accesses (page 549): without this bit the guest has no access at all.
pub const NPT_US: u64 = 1 << 2;
/// Bit 63: no-execute (honoured when the host's EFER.NXE is set, page 551).
pub const NPT_NX: u64 = 1 << 63;
/// Physical address field, bits 51:12.
pub const NPT_ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// Why a nested entry cannot be encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NptEncodeError {
    /// The physical address is not page aligned or does not fit bits 51:12.
    Misaligned,
    /// The permission set is not expressible: present = readable, so a non-readable page (write-only, execute-only, none) cannot be encoded.
    NotReadable,
    /// Write and execute together: refused by W^X, exactly as `Ept::map` and the Intel encoder do.
    WriteExecute,
}

/// Encode a 4 KiB leaf for `host_phys` with `perms`.
pub fn npt_leaf_entry(host_phys: u64, perms: Perms) -> Result<u64, NptEncodeError> {
    if host_phys & !NPT_ADDR_MASK != 0 {
        return Err(NptEncodeError::Misaligned);
    }
    if perms.write && perms.execute {
        return Err(NptEncodeError::WriteExecute);
    }
    // PLANT (`plant_npt_any_perm`): the encoder takes an execute-only page: the one rule "an NPT entry that is present is readable" is gone.
    #[cfg(not(feature = "plant_npt_any_perm"))]
    if !perms.read {
        return Err(NptEncodeError::NotReadable);
    }
    let mut e = host_phys | NPT_P | NPT_US;
    if perms.write {
        e |= NPT_RW;
    }
    if !perms.execute {
        e |= NPT_NX;
    }
    Ok(e)
}

/// The rights a leaf carries.
pub const fn npt_entry_perms(e: u64) -> Perms {
    let present = e & NPT_P != 0 && e & NPT_US != 0;
    Perms { read: present, write: present && e & NPT_RW != 0, execute: present && e & NPT_NX == 0 }
}

/// The assembled nested page tables: root PML4 frame and every table's 512 entries by physical frame.
pub struct NptTables {
    pub pml4: u64,
    pub tables: BTreeMap<u64, [u64; 512]>,
}

/// Why a nested tree could not be assembled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NptBuildError {
    Build(BuildError),
    Encode(NptEncodeError),
}

impl NptTables {
    /// The N_CR3 value for the VMCB: the PML4 frame (PWT/PCD zero).
    pub fn n_cr3(&self) -> u64 {
        self.pml4
    }

    fn descend<A: FrameAllocator>(&mut self, alloc: &mut A, parent: u64, idx: usize) -> Result<u64, NptBuildError> {
        let existing = self.tables.get(&parent).map(|t| t[idx]).unwrap_or(0);
        if existing != 0 {
            return Ok(existing & NPT_ADDR_MASK);
        }
        let child = alloc.alloc_frame().ok_or(NptBuildError::Build(BuildError::OutOfFrames))?;
        self.tables.insert(child, [0u64; 512]);
        if let Some(t) = self.tables.get_mut(&parent) {
            // a directory entry only grants traversal: P | RW | US, executable (NX clear); the leaf restricts
            t[idx] = child | NPT_P | NPT_RW | NPT_US;
        }
        Ok(child)
    }

    fn leaf_slot(&self, gpa: u64) -> Option<(u64, usize)> {
        let mut frame = self.pml4;
        for shift in [39u32, 30, 21] {
            let e = self.tables.get(&frame)?[((gpa >> shift) & 0x1FF) as usize];
            if e & NPT_P == 0 || e & NPT_US == 0 {
                return None;
            }
            frame = e & NPT_ADDR_MASK;
        }
        Some((frame, ((gpa >> 12) & 0x1FF) as usize))
    }

    /// The hardware walk as a model: guest-physical to system-physical, `None` for any level that is not present.
    pub fn translate(&self, gpa: u64) -> Option<u64> {
        let (f, i) = self.leaf_slot(gpa)?;
        let e = self.tables.get(&f)?[i];
        if e & NPT_P == 0 {
            return None;
        }
        Some((e & NPT_ADDR_MASK) + (gpa & (PAGE - 1)))
    }

    /// The rights on the leaf covering `gpa`.
    pub fn leaf_perms(&self, gpa: u64) -> Option<Perms> {
        let (f, i) = self.leaf_slot(gpa)?;
        let e = self.tables.get(&f)?[i];
        if e & NPT_P == 0 {
            return None;
        }
        Some(npt_entry_perms(e))
    }

    /// What the hardware does with a guest access: translate it and check the rights.
    pub fn walk(&self, gpa: u64, access: Access) -> Result<u64, crate::AccessFault> {
        let hpa = self.translate(gpa).ok_or(crate::AccessFault::Unmapped)?;
        match self.leaf_perms(gpa) {
            Some(p) if p.allows(access) => Ok(hpa),
            _ => Err(crate::AccessFault::Protection),
        }
    }

    pub fn frame_count(&self) -> usize {
        self.tables.len()
    }
}

impl Ept {
    /// Assemble 4-level nested page tables for this model's mappings: the SAME model, a different leaf encoder. Every refusal of `Ept::map`
    /// (protected ranges, overlap, W^X) already happened when the model was built, so none of that can appear in a leaf here either.
    pub fn build_npt<A: FrameAllocator>(&self, alloc: &mut A) -> Result<NptTables, NptBuildError> {
        let root = alloc.alloc_frame().ok_or(NptBuildError::Build(BuildError::OutOfFrames))?;
        let mut out = NptTables { pml4: root, tables: BTreeMap::new() };
        out.tables.insert(root, [0u64; 512]);
        for m in &self.maps {
            if m.guest.start & (PAGE - 1) != 0 || m.host.start & (PAGE - 1) != 0 || m.guest.len() & (PAGE - 1) != 0 {
                return Err(NptBuildError::Build(BuildError::Misaligned));
            }
            let mut off = 0u64;
            while off < m.guest.len() {
                let (gpa, hpa) = (m.guest.start + off, m.host.start + off);
                if gpa >> 48 != 0 {
                    return Err(NptBuildError::Build(BuildError::AddressTooLarge));
                }
                let pdpt = out.descend(alloc, root, ((gpa >> 39) & 0x1FF) as usize)?;
                let pd = out.descend(alloc, pdpt, ((gpa >> 30) & 0x1FF) as usize)?;
                let pt = out.descend(alloc, pd, ((gpa >> 21) & 0x1FF) as usize)?;
                let leaf = npt_leaf_entry(hpa, m.perms).map_err(NptBuildError::Encode)?;
                if let Some(t) = out.tables.get_mut(&pt) {
                    t[((gpa >> 12) & 0x1FF) as usize] = leaf;
                }
                off += PAGE;
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------
// Exits (Table C-1, pages 745-747; NPF EXITINFO1, pages 550-551)
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// VMEXIT_* codes the kernel part distinguishes (the rest are `Other(code)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SvmExit {
    Intr,
    Nmi,
    Vintr,
    /// IRET intercept (74h): the guest is about to execute an `iret` (F22c NMI-window).
    Iret,
    /// #DB exception intercept (41h): the single-step trap after the one instruction the kernel stepped (F22c NMI-window).
    DebugTrap,
    Cpuid,
    Hlt,
    Ioio,
    Msr,
    Shutdown,
    Vmmcall,
    /// Nested page fault (400h): EXITINFO1 = error code, EXITINFO2 = the guest-physical address.
    Npf,
    /// VMEXIT_INVALID (-1): invalid guest state in the VMCB (VMRUN did not run the guest).
    Invalid,
    Other(u64),
}

pub const EXIT_INTR: u64 = 0x60;
pub const EXIT_NMI: u64 = 0x61;
pub const EXIT_VINTR: u64 = 0x64;
pub const EXIT_IRET: u64 = 0x74;
pub const EXIT_EXCP_DB: u64 = 0x41;
pub const EXIT_CPUID: u64 = 0x72;
pub const EXIT_HLT: u64 = 0x78;
pub const EXIT_IOIO: u64 = 0x7B;
pub const EXIT_MSR: u64 = 0x7C;
pub const EXIT_SHUTDOWN: u64 = 0x7F;
pub const EXIT_VMMCALL: u64 = 0x81;
pub const EXIT_NPF: u64 = 0x400;
pub const EXIT_INVALID: u64 = u64::MAX;

pub const fn decode_exit(code: u64) -> SvmExit {
    match code {
        EXIT_INTR => SvmExit::Intr,
        EXIT_NMI => SvmExit::Nmi,
        EXIT_VINTR => SvmExit::Vintr,
        EXIT_IRET => SvmExit::Iret,
        EXIT_EXCP_DB => SvmExit::DebugTrap,
        EXIT_CPUID => SvmExit::Cpuid,
        EXIT_HLT => SvmExit::Hlt,
        EXIT_IOIO => SvmExit::Ioio,
        EXIT_MSR => SvmExit::Msr,
        EXIT_SHUTDOWN => SvmExit::Shutdown,
        EXIT_VMMCALL => SvmExit::Vmmcall,
        EXIT_NPF => SvmExit::Npf,
        EXIT_INVALID => SvmExit::Invalid,
        other => SvmExit::Other(other),
    }
}

/// NPF EXITINFO1 (page 550-551): bit 0 P (clear = the nested page was not present), 1 RW (the access was a write), 2 US, 3 RSV, 4 ID (code read), 32 the fault
/// was on the final guest-physical translation, 33 it was during the walk of the guest's own page tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpfInfo {
    pub was_present: bool,
    pub write: bool,
    pub fetch: bool,
    pub reserved_bit_set: bool,
    pub final_translation: bool,
    pub during_guest_walk: bool,
}

pub const fn decode_npf(info1: u64) -> NpfInfo {
    NpfInfo {
        was_present: info1 & 1 != 0,
        write: info1 >> 1 & 1 != 0,
        fetch: info1 >> 4 & 1 != 0,
        reserved_bit_set: info1 >> 3 & 1 != 0,
        final_translation: info1 >> 32 & 1 != 0,
        during_guest_walk: info1 >> 33 & 1 != 0,
    }
}

/// The length of the intercepted instruction when the CPU does NOT save the next RIP (CPUID Fn8000_000A EDX[NRIPS] clear -- QEMU's TCG is such a CPU): the architectural
/// length of the BARE encoding of the instruction (CPUID 0F A2, HLT F4, RDMSR/WRMSR 0F 32 / 0F 30, VMMCALL 0F 01 D9). It is WRONG for a prefixed form, which is why the run
/// loop uses it only when the caller allows the fallback and says so; IOIO has the next RIP in EXITINFO2 and needs none of this. 0 = unknown, do not resume from it.
pub const fn fixed_instruction_length(exitcode: u64) -> u32 {
    match exitcode {
        EXIT_CPUID => 2,
        EXIT_HLT => 1,
        EXIT_MSR => 2,
        EXIT_VMMCALL => 3,
        _ => 0,
    }
}

/// IOIO EXITINFO1 fields (APM Figure 15-2, p. 516): TYPE bit 0 (1 = IN), STR bit 2, REP bit 3, SZ8 / SZ16 / SZ32 = bits 4 / 5 / 6, PORT 31:16.
pub const IOIO_TYPE_IN: u64 = 1;
pub const IOIO_STR_MASK: u64 = 1 << 2;
pub const IOIO_REP_MASK: u64 = 1 << 3;
pub const IOIO_SZ8_SHIFT: u32 = 4;

/// AMD IOIO EXITINFO1 (APM Figure 15-2, p. 516) -> the Intel I/O-instruction exit qualification (SDM Vol. 3C Table 29-5) the VMM already decodes
/// (`runloop::decode_io_qualification`): size-1 in bits 2:0, direction (1 = IN) in bit 3, string bit 4, REP bit 5, operand encoding bit 6 (AMD does not report it: 0),
/// port in 31:16. AMD's bit 0 is the direction, bit 2 STR, bit 3 REP, bits 4/5/6 SZ8/SZ16/SZ32 -- the SAME numbers mean different things, which is why a VMM that read
/// the raw EXITINFO1 as if it were Intel's would treat every OUT as an IN of a different size.
pub const fn ioio_to_vmx_qualification(info1: u64) -> u64 {
    let size_m1: u64 = if info1 >> IOIO_SZ8_SHIFT & 1 != 0 {
        0
    } else if info1 >> (IOIO_SZ8_SHIFT + 1) & 1 != 0 {
        1
    } else if info1 >> (IOIO_SZ8_SHIFT + 2) & 1 != 0 {
        3
    } else {
        7 // no size bit set: an encoding Intel marks "not used", so the VMM's decoder refuses it
    };
    let is_in = info1 & IOIO_TYPE_IN;
    let string = (info1 & IOIO_STR_MASK != 0) as u64;
    let rep = (info1 & IOIO_REP_MASK != 0) as u64;
    (info1 & 0xFFFF_0000) | size_m1 | is_in << 3 | string << 4 | rep << 5
}

/// The backend-neutral exit the kernel's VCPU object takes: `reason` is the Intel basic exit-reason number, `qualification` carries the EPT-violation
/// bits the kernel reads (access read/write/fetch, final translation), `gpa` the faulting guest-physical address. A VMM sees the same message
/// whichever CPU the guest runs on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeutralExit {
    pub reason: u32,
    pub qualification: u64,
    pub gpa: u64,
}

/// Intel basic exit reasons used by the neutral form (SDM Appendix C).
pub const NEUTRAL_EXTERNAL_INTERRUPT: u32 = 1;
pub const NEUTRAL_TRIPLE_FAULT: u32 = 2;
pub const NEUTRAL_INTERRUPT_WINDOW: u32 = 7;
/// Intel basic exit reason 8, NMI window. The kernel's own exit (never a message to the VMM), exactly as the interrupt window is.
pub const NEUTRAL_NMI_WINDOW: u32 = 8;
/// AMD only, F22c: the IRET intercept and the single-step #DB, translated to neutral codes OUTSIDE the Intel basic-reason range (they are the kernel's own, like the windows;
/// the VMM never sees them).
pub const NEUTRAL_SVM_IRET: u32 = 0x7F00_0001;
pub const NEUTRAL_SVM_STEP: u32 = 0x7F00_0002;
pub const NEUTRAL_CPUID: u32 = 10;
pub const NEUTRAL_HLT: u32 = 12;
pub const NEUTRAL_VMCALL: u32 = 18;
pub const NEUTRAL_IO: u32 = 30;
pub const NEUTRAL_MSR_ACCESS: u32 = 31; // RDMSR is 31, WRMSR 32: AMD reports one exit, EXITINFO1 bit 0 says which
pub const NEUTRAL_INVALID_GUEST_STATE: u32 = 33;
pub const NEUTRAL_EPT_VIOLATION: u32 = 48;
/// Reason for an exit the neutral form has no name for (carries the low 16 bits of the SVM code in `qualification`).
pub const NEUTRAL_OTHER: u32 = 0xFFFF;

/// Translate one SVM exit (EXITCODE, EXITINFO1, EXITINFO2) into the neutral form.
pub fn to_neutral(code: u64, info1: u64, info2: u64) -> NeutralExit {
    match decode_exit(code) {
        SvmExit::Npf => {
            let n = decode_npf(info1);
            let access = if n.fetch {
                crate::EPTQ_ACCESS_FETCH
            } else if n.write {
                crate::EPTQ_ACCESS_WRITE
            } else {
                crate::EPTQ_ACCESS_READ
            };
            let fin = if n.final_translation { crate::EPTQ_FINAL_TRANSLATION } else { 0 };
            NeutralExit { reason: NEUTRAL_EPT_VIOLATION, qualification: access | fin, gpa: info2 }
        }
        SvmExit::Intr | SvmExit::Nmi => NeutralExit { reason: NEUTRAL_EXTERNAL_INTERRUPT, qualification: 0, gpa: 0 },
        SvmExit::Vintr => NeutralExit { reason: NEUTRAL_INTERRUPT_WINDOW, qualification: 0, gpa: 0 },
        SvmExit::Iret => NeutralExit { reason: NEUTRAL_SVM_IRET, qualification: 0, gpa: 0 },
        SvmExit::DebugTrap => NeutralExit { reason: NEUTRAL_SVM_STEP, qualification: 0, gpa: 0 },
        SvmExit::Cpuid => NeutralExit { reason: NEUTRAL_CPUID, qualification: 0, gpa: 0 },
        SvmExit::Hlt => NeutralExit { reason: NEUTRAL_HLT, qualification: 0, gpa: 0 },
        SvmExit::Vmmcall => NeutralExit { reason: NEUTRAL_VMCALL, qualification: 0, gpa: 0 },
        SvmExit::Ioio => NeutralExit { reason: NEUTRAL_IO, qualification: ioio_to_vmx_qualification(info1), gpa: 0 },
        SvmExit::Msr => NeutralExit { reason: NEUTRAL_MSR_ACCESS, qualification: info1, gpa: 0 },
        SvmExit::Shutdown => NeutralExit { reason: NEUTRAL_TRIPLE_FAULT, qualification: 0, gpa: 0 },
        SvmExit::Invalid => NeutralExit { reason: NEUTRAL_INVALID_GUEST_STATE, qualification: 0, gpa: 0 },
        SvmExit::Other(c) => NeutralExit { reason: NEUTRAL_OTHER, qualification: c & 0xFFFF, gpa: 0 },
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------
// Injection into the VMCB (15.20, 15.21.4)
// ---------------------------------------------------------------------------------------------------------------------------------------------

/// Write an injection into the VMCB: EVENTINJ for an event the guest takes unconditionally on entry.
pub fn set_event(v: &mut Vmcb, ev: &crate::inject::Event) -> Result<(), crate::inject::InjectError> {
    let e = crate::inject::amd_eventinj(ev)?;
    v.put64(C_EVENTINJ, e);
    Ok(())
}

/// Make a virtual interrupt pending (V_IRQ, V_INTR_PRIO, V_INTR_VECTOR; V_INTR_MASKING stays set so the guest's IF gates it): the hardware takes it
/// when IF = 1, the priority beats V_TPR, GIF is set and there is no interrupt shadow (page 533). Preferred over EVENTINJ for external interrupts,
/// because the hardware applies the masking rules itself.
pub fn set_virtual_irq(v: &mut Vmcb, vector: u8, prio: u8, ignore_tpr: bool) {
    let mut x = v.get64(C_V_INTR);
    x &= !(0xFF << VI_VECTOR_SHIFT | 0xF << VI_INTR_PRIO_SHIFT | VI_IGN_TPR);
    x |= VI_V_IRQ | VI_INTR_MASKING | (vector as u64) << VI_VECTOR_SHIFT | ((prio & 0xF) as u64) << VI_INTR_PRIO_SHIFT;
    if ignore_tpr {
        x |= VI_IGN_TPR;
    }
    v.put64(C_V_INTR, x);
}

/// After #VMEXIT: V_IRQ is written back, so a clear bit means the guest TOOK the virtual interrupt (page 533).
pub fn virtual_irq_pending(v: &Vmcb) -> bool {
    v.get64(C_V_INTR) & VI_V_IRQ != 0
}

/// Ask for a VINTR exit when the guest next becomes interruptible (the AMD interrupt window, 15.21.6).
pub fn request_interrupt_window(v: &mut Vmcb) {
    let x = v.get32(C_INTERCEPT_V3);
    v.put32(C_INTERCEPT_V3, x | V3_VINTR);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccessFault, Perms, Range};

    struct Bump(u64);
    impl FrameAllocator for Bump {
        fn alloc_frame(&mut self) -> Option<u64> {
            let f = self.0;
            self.0 += PAGE;
            Some(f)
        }
    }

    fn guest() -> FlatGuest {
        FlatGuest { rip: 0x1000, rsp: 0x8000, rax: 0, cr3: 0x2000, n_cr3: Some(0x10_0000), asid: GUEST_ASID, iopm: 0x20_0000, msrpm: 0x20_3000 }
    }
    const HOST: HostFacts = HostFacts { phys_bits: 40, host_paging: true };

    // ---- the layout, checked against the manual's tables ----

    #[test]
    fn control_area_offsets_are_table_b_1() {
        let want = [
            (C_INTERCEPT_CR, 0x000), (C_INTERCEPT_DR, 0x004), (C_INTERCEPT_EXC, 0x008), (C_INTERCEPT_V3, 0x00C), (C_INTERCEPT_V4, 0x010),
            (C_INTERCEPT_V5, 0x014), (C_IOPM_BASE, 0x040), (C_MSRPM_BASE, 0x048), (C_TSC_OFFSET, 0x050), (C_ASID, 0x058), (C_TLB_CONTROL, 0x05C),
            (C_V_INTR, 0x060), (C_INTERRUPT_STATE, 0x068), (C_EXITCODE, 0x070), (C_EXITINFO1, 0x078), (C_EXITINFO2, 0x080), (C_EXITINTINFO, 0x088),
            (C_NP_ENABLE, 0x090), (C_AVIC_APIC_BAR, 0x098), (C_GHCB_GPA, 0x0A0), (C_EVENTINJ, 0x0A8), (C_N_CR3, 0x0B0), (C_LBR_VIRT, 0x0B8),
            (C_CLEAN, 0x0C0), (C_NRIP, 0x0C8), (C_INSN_LEN, 0x0D0),
        ];
        for (got, w) in want {
            assert_eq!(got, w);
        }
        assert_eq!(STATE_BASE, 0x400);
    }

    #[test]
    fn state_save_offsets_are_table_b_2() {
        let want = [
            (S_ES, 0x000), (S_CS, 0x010), (S_SS, 0x020), (S_DS, 0x030), (S_FS, 0x040), (S_GS, 0x050), (S_GDTR, 0x060), (S_LDTR, 0x070), (S_IDTR, 0x080),
            (S_TR, 0x090), (S_CPL, 0x0CB), (S_EFER, 0x0D0), (S_CR4, 0x148), (S_CR3, 0x150), (S_CR0, 0x158), (S_DR7, 0x160), (S_DR6, 0x168),
            (S_RFLAGS, 0x170), (S_RIP, 0x178), (S_RSP, 0x1D8), (S_RAX, 0x1F8), (S_STAR, 0x200), (S_LSTAR, 0x208), (S_CSTAR, 0x210), (S_SFMASK, 0x218),
            (S_KERNEL_GS_BASE, 0x220), (S_SYSENTER_CS, 0x228), (S_SYSENTER_ESP, 0x230), (S_SYSENTER_EIP, 0x238), (S_CR2, 0x240), (S_G_PAT, 0x268),
        ];
        for (got, w) in want {
            assert_eq!(got, w);
        }
    }

    #[test]
    fn an_intercept_bit_plus_its_base_is_the_exit_code() {
        // Appendix C: "Intercept exit codes 0h-8Dh equal the bit position of the corresponding flag in the VMCB's intercept vector" (vector 3 starts at 60h, 4 at 80h).
        for (bit, code) in [(V3_INTR, EXIT_INTR), (V3_NMI, EXIT_NMI), (V3_VINTR, EXIT_VINTR), (V3_IRET, EXIT_IRET), (V3_CPUID, EXIT_CPUID), (V3_HLT, EXIT_HLT), (V3_IOIO_PROT, EXIT_IOIO), (V3_MSR_PROT, EXIT_MSR), (V3_SHUTDOWN, EXIT_SHUTDOWN)] {
            assert_eq!(0x60 + bit.trailing_zeros() as u64, code);
        }
        for (bit, code) in [(V4_VMRUN, 0x80u64), (V4_VMMCALL, EXIT_VMMCALL), (V4_VMLOAD, 0x82), (V4_VMSAVE, 0x83), (V4_STGI, 0x84), (V4_CLGI, 0x85), (V4_SKINIT, 0x86)] {
            assert_eq!(0x80 + bit.trailing_zeros() as u64, code);
        }
    }

    #[test]
    fn segment_attribute_packing_matches_the_descriptor_bits() {
        assert_eq!(seg_attrib(0x0020_9B00_0000_0000), ATTR_CODE64, "64-bit code: L (bit 53) set, type 0xB, S, P");
        assert_eq!(seg_attrib(0x00AF_9B00_0000_FFFF), 0xA9B, "with G (bit 55) set as well");
        assert_eq!(seg_attrib(0x0000_9300_0000_FFFF), ATTR_DATA);
        assert_eq!(seg_attrib(0x0000_8B00_0000_0067), ATTR_TSS_BUSY);
        assert_eq!(seg_attrib(0x00CF_9B00_0000_FFFF), 0xC9B, "32-bit code: D and G (bits 54:52 -> 10:8)");
    }

    // ---- the flat guest ----

    #[test]
    fn a_flat_guest_vmcb_is_legal_and_carries_its_fields() {
        let v = build_vmcb_flat64(&guest());
        assert_eq!(vmrun_checks(&v, &HOST), Ok(()));
        assert_eq!(v.state64(S_RIP), 0x1000);
        assert_eq!(v.state64(S_RSP), 0x8000);
        assert_eq!(v.state64(S_CR3), 0x2000);
        assert_eq!(v.get64(C_N_CR3), 0x10_0000);
        assert_eq!(v.get64(C_NP_ENABLE) & 1, 1);
        assert_eq!(v.get32(C_ASID), 1);
        assert_ne!(v.get32(C_INTERCEPT_V4) & V4_VMRUN, 0, "VMRUN is always intercepted");
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_HLT, 0);
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_IOIO_PROT, 0);
        assert_eq!(v.segment_attrib(S_CS), ATTR_CODE64);
        assert_eq!(v.get64(C_V_INTR) & VI_INTR_MASKING, VI_INTR_MASKING);
        // no byte outside what was written is non-zero: the unused bytes of the page must be zero (page 730)
        assert!(v.0[0x0E0..0x400].iter().all(|b| *b == 0), "control-area tail untouched");
        assert!(v.0[STATE_BASE + 0x280..].iter().all(|b| *b == 0), "state-save tail untouched");
    }

    #[test]
    fn nested_paging_off_leaves_np_enable_and_ncr3_zero() {
        let v = build_vmcb_flat64(&FlatGuest { n_cr3: None, ..guest() });
        assert_eq!((v.get64(C_NP_ENABLE), v.get64(C_N_CR3)), (0, 0));
        assert_eq!(vmrun_checks(&v, &HOST), Ok(()));
    }

    // ---- every line of the VMRUN illegal-state list that is modelled, each with its own mutation ----

    fn mutated(f: impl FnOnce(&mut Vmcb)) -> Result<(), VmcbIllegal> {
        let mut v = build_vmcb_flat64(&guest());
        f(&mut v);
        vmrun_checks(&v, &HOST)
    }

    #[test]
    fn vmrun_refuses_each_illegal_state_by_name() {
        assert_eq!(mutated(|v| v.set_state64(S_EFER, EFER_LME | EFER_LMA)), Err(VmcbIllegal::EferSvmeClear));
        assert_eq!(mutated(|v| { let c = v.state64(S_CR0); v.set_state64(S_CR0, c | CR0_NW) }), Err(VmcbIllegal::Cr0NwWithoutCd), "NW without CD");
        assert!(mutated(|v| { let c = v.state64(S_CR0); v.set_state64(S_CR0, c | CR0_NW | CR0_CD) }).is_ok(), "NW with CD is legal");
        assert_eq!(mutated(|v| { let c = v.state64(S_CR0); v.set_state64(S_CR0, c | 1 << 32) }), Err(VmcbIllegal::UpperBitsSet));
        assert_eq!(mutated(|v| v.set_state64(S_DR7, 1 << 40)), Err(VmcbIllegal::UpperBitsSet));
        assert_eq!(mutated(|v| v.set_state64(S_DR6, 1 << 33)), Err(VmcbIllegal::UpperBitsSet));
        assert_eq!(mutated(|v| v.set_state64(S_CR4, 0)), Err(VmcbIllegal::LongModeWithoutPae));
        assert_eq!(mutated(|v| { let c = v.state64(S_CR0); v.set_state64(S_CR0, c & !CR0_PE) }), Err(VmcbIllegal::LongModeWithoutPe));
        assert_eq!(mutated(|v| v.set_segment(S_CS, 8, ATTR_CODE64 | 1 << 10, 0xFFFF_FFFF, 0)), Err(VmcbIllegal::CsLAndD), "CS.L and CS.D both set");
        assert_eq!(mutated(|v| v.put32(C_INTERCEPT_V4, 0)), Err(VmcbIllegal::VmrunNotIntercepted));
        assert_eq!(mutated(|v| v.put32(C_ASID, 0)), Err(VmcbIllegal::AsidZero));
        assert_eq!(mutated(|v| v.put64(C_IOPM_BASE, (1 << 40) - 0x1000)), Err(VmcbIllegal::PermissionMapBeyondPhysicalLimit), "the 3-page IOPM runs past 2^40");
        assert_eq!(mutated(|v| v.put64(C_MSRPM_BASE, (1 << 40) - 0x1000)), Err(VmcbIllegal::PermissionMapBeyondPhysicalLimit));
        assert_eq!(mutated(|v| v.put64(C_EVENTINJ, 1 << 31 | 1 << 8 | 0x20)), Err(VmcbIllegal::IllegalEventInjection), "TYPE 1 is reserved");
        assert_eq!(mutated(|v| v.put64(C_EVENTINJ, 1 << 31 | 3 << 8 | 2)), Err(VmcbIllegal::IllegalEventInjection), "an exception with vector 2 (NMI)");
        assert_eq!(mutated(|v| v.put64(C_EVENTINJ, 1 << 31 | 3 << 8 | 40)), Err(VmcbIllegal::IllegalEventInjection), "an exception with vector 40");
        assert!(mutated(|v| v.put64(C_EVENTINJ, 3 << 8 | 40)).is_ok(), "V clear: nothing injected, not checked");
        assert_eq!(mutated(|v| v.put64(C_N_CR3, 1 << 41)), Err(VmcbIllegal::NcR3Mbz));
        let v = build_vmcb_flat64(&guest());
        assert_eq!(vmrun_checks(&v, &HostFacts { phys_bits: 40, host_paging: false }), Err(VmcbIllegal::NestedPagingWithoutHostPaging));
    }

    // ---- nested page tables ----

    fn ept_model() -> Ept {
        let mut e = Ept::new(vec![crate::Protected(Range::new(0x4000_0000, 0x10_0000))]);
        e.map(Range::new(0x0, 0x2000), Range::new(0x80_0000, 0x2000), Perms::rx()).unwrap();
        e.map(Range::new(0x2000, 0x2000), Range::new(0x81_0000, 0x2000), Perms::rw()).unwrap();
        e.map(Range::new(0x4000, 0x1000), Range::new(0x82_0000, 0x1000), Perms::ro()).unwrap();
        e
    }

    #[test]
    fn leaf_encoding_is_present_user_rw_nx() {
        assert_eq!(npt_leaf_entry(0x5000, Perms::rx()).unwrap(), 0x5000 | NPT_P | NPT_US);
        assert_eq!(npt_leaf_entry(0x5000, Perms::rw()).unwrap(), 0x5000 | NPT_P | NPT_US | NPT_RW | NPT_NX);
        assert_eq!(npt_leaf_entry(0x5000, Perms::ro()).unwrap(), 0x5000 | NPT_P | NPT_US | NPT_NX);
        assert_eq!(npt_leaf_entry(0x5001, Perms::ro()), Err(NptEncodeError::Misaligned));
        assert_eq!(npt_leaf_entry(1 << 52, Perms::ro()), Err(NptEncodeError::Misaligned));
        assert_eq!(npt_leaf_entry(0x5000, Perms { read: true, write: true, execute: true }), Err(NptEncodeError::WriteExecute));
        assert_eq!(npt_leaf_entry(0x5000, Perms::x()), Err(NptEncodeError::NotReadable), "execute-only is not expressible with NPT: present = readable");
        assert_eq!(npt_leaf_entry(0x5000, Perms { read: false, write: true, execute: false }), Err(NptEncodeError::NotReadable), "nor write-only");
        assert_eq!(npt_leaf_entry(0x5000, Perms { read: false, write: false, execute: false }), Err(NptEncodeError::NotReadable));
    }

    #[test]
    fn the_nested_tables_say_exactly_what_the_model_says() {
        let e = ept_model();
        let t = e.build_npt(&mut Bump(0x10_0000)).unwrap();
        assert_eq!(t.n_cr3(), 0x10_0000);
        for (gpa, hpa, perms) in [(0x0u64, 0x80_0000u64, Perms::rx()), (0x1ff8, 0x80_1ff8, Perms::rx()), (0x2000, 0x81_0000, Perms::rw()), (0x4000, 0x82_0000, Perms::ro())] {
            assert_eq!(t.translate(gpa), Some(hpa), "{gpa:#x}");
            assert_eq!(e.translate(gpa), Some(hpa), "model agrees");
            assert_eq!(t.leaf_perms(gpa), Some(perms), "rights of {gpa:#x}");
        }
        for gpa in [0x5000u64, 0x6000, 0x4000_0000, 0xFFFF_F000] {
            assert_eq!(t.translate(gpa), None, "{gpa:#x} unmapped");
        }
    }

    #[test]
    fn hardware_walk_enforces_wx_and_read_only_like_the_model() {
        let e = ept_model();
        let t = e.build_npt(&mut Bump(0x10_0000)).unwrap();
        for (gpa, acc) in [(0x0u64, Access::Read), (0x0, Access::Execute), (0x2000, Access::Write), (0x2000, Access::Read), (0x4000, Access::Read), (0x4000, Access::Write), (0x4000, Access::Execute), (0x2000, Access::Execute), (0x0, Access::Write), (0x9000, Access::Read)] {
            assert_eq!(t.walk(gpa, acc), e.access(gpa, acc), "{gpa:#x} {acc:?}: nested walk == model");
        }
        assert_eq!(t.walk(0x0, Access::Write), Err(AccessFault::Protection), "code page: write denied");
        assert_eq!(t.walk(0x2000, Access::Execute), Err(AccessFault::Protection), "data page: fetch denied");
        assert_eq!(t.walk(0x9000, Access::Read), Err(AccessFault::Unmapped));
    }

    #[test]
    fn a_protected_host_range_never_reaches_a_leaf() {
        let mut e = Ept::new(vec![crate::Protected(Range::new(0x4000_0000, 0x10_0000))]);
        assert!(e.map(Range::new(0x0, 0x1000), Range::new(0x4000_0000, 0x1000), Perms::rw()).is_err());
        let t = e.build_npt(&mut Bump(0x10_0000)).unwrap();
        assert!(t.tables.values().all(|tbl| tbl.iter().all(|x| x & NPT_ADDR_MASK != 0x4000_0000)), "no entry anywhere points into the protected range");
        assert_eq!(t.frame_count(), 1, "only the root: nothing was mapped");
    }

    #[test]
    fn out_of_frames_is_surfaced() {
        struct Limited(u32);
        impl FrameAllocator for Limited {
            fn alloc_frame(&mut self) -> Option<u64> {
                if self.0 == 0 {
                    return None;
                }
                self.0 -= 1;
                Some(0x10_0000 + self.0 as u64 * PAGE)
            }
        }
        assert_eq!(ept_model().build_npt(&mut Limited(2)).err(), Some(NptBuildError::Build(BuildError::OutOfFrames)));
    }

    // ---- exits ----

    #[test]
    fn exit_codes_are_table_c_1() {
        assert_eq!(decode_exit(0x72), SvmExit::Cpuid);
        assert_eq!(decode_exit(0x78), SvmExit::Hlt);
        assert_eq!(decode_exit(0x7B), SvmExit::Ioio);
        assert_eq!(decode_exit(0x400), SvmExit::Npf);
        assert_eq!(decode_exit(u64::MAX), SvmExit::Invalid);
        assert_eq!(decode_exit(0x123), SvmExit::Other(0x123));
    }

    #[test]
    fn an_npf_becomes_the_same_exit_an_ept_violation_is() {
        // write to a read-only page: P=1 (present), RW=1 (a write), US=1, final translation (bit 32)
        let n = to_neutral(EXIT_NPF, 1 | 2 | 4 | 1 << 32, 0x4008);
        assert_eq!(n.reason, NEUTRAL_EPT_VIOLATION);
        assert_eq!(n.gpa, 0x4008);
        assert_eq!(n.qualification, crate::EPTQ_ACCESS_WRITE | crate::EPTQ_FINAL_TRANSLATION);
        // an instruction fetch of a non-executable page: P=1, ID=1
        assert_eq!(to_neutral(EXIT_NPF, 1 | 4 | 1 << 4 | 1 << 32, 0x2000).qualification, crate::EPTQ_ACCESS_FETCH | crate::EPTQ_FINAL_TRANSLATION);
        // a read of a not-present page, during the guest's own table walk (bit 33): no final-translation bit
        let r = to_neutral(EXIT_NPF, 4 | 1 << 33, 0x9000);
        assert_eq!((r.qualification, r.gpa), (crate::EPTQ_ACCESS_READ, 0x9000));
        let f = decode_npf(1 << 3 | 1 << 33);
        assert!(f.reserved_bit_set && f.during_guest_walk && !f.was_present && !f.final_translation);
    }

    #[test]
    fn without_next_rip_save_the_bare_encoding_lengths_are_used_and_unknown_is_zero() {
        assert_eq!((fixed_instruction_length(EXIT_CPUID), fixed_instruction_length(EXIT_HLT), fixed_instruction_length(EXIT_MSR), fixed_instruction_length(EXIT_VMMCALL)), (2, 1, 2, 3));
        assert_eq!(fixed_instruction_length(EXIT_NPF), 0, "a nested page fault re-executes the instruction: no length");
        assert_eq!(fixed_instruction_length(EXIT_IOIO), 0, "IOIO takes its next RIP from EXITINFO2, not from here");
    }

    #[test]
    fn an_io_exit_is_translated_to_the_intel_qualification_the_vmm_decodes() {
        use crate::runloop::decode_io_qualification;
        // OUT dx, al to port 0x3F8: AMD EXITINFO1 = port | A64 (bit 9) | SZ8 (bit 4), TYPE = 0 (OUT)
        let q = ioio_to_vmx_qualification(0x3F8 << 16 | 1 << 9 | 1 << 4);
        let d = decode_io_qualification(q).unwrap();
        assert_eq!((d.port, d.size, d.is_in, d.string, d.rep), (0x3F8, 1, false, false, false), "OUT, 1 byte -- not an IN");
        // IN eax, dx from port 0x60: TYPE = 1, SZ32
        let d = decode_io_qualification(ioio_to_vmx_qualification(0x60 << 16 | 1 | 1 << 6 | 1 << 8)).unwrap();
        assert_eq!((d.port, d.size, d.is_in), (0x60, 4, true));
        // REP OUTSW: STR (bit 2), REP (bit 3), SZ16 (bit 5)
        let d = decode_io_qualification(ioio_to_vmx_qualification(0x1F0 << 16 | 1 << 2 | 1 << 3 | 1 << 5)).unwrap();
        assert_eq!((d.port, d.size, d.is_in, d.string, d.rep), (0x1F0, 2, false, true, true));
        // no size bit: the VMM's decoder refuses it
        assert_eq!(decode_io_qualification(ioio_to_vmx_qualification(0x80 << 16)), None);
        // the raw AMD word is NOT the Intel one: bit 0 (TYPE=IN on AMD) would be size-1 = 1 (a 2-byte access) on Intel
        assert_ne!(ioio_to_vmx_qualification(0x3F8 << 16 | 1 | 1 << 4), 0x3F8 << 16 | 1 | 1 << 4);
    }

    #[test]
    fn the_other_exits_map_to_the_intel_reason_numbers() {
        assert_eq!(to_neutral(EXIT_CPUID, 0, 0).reason, 10);
        assert_eq!(to_neutral(EXIT_HLT, 0, 0).reason, 12);
        assert_eq!(to_neutral(EXIT_VMMCALL, 0, 0).reason, 18);
        assert_eq!(to_neutral(EXIT_IOIO, 0x3F8 << 16 | 1 | 1 << 4, 0).reason, 30);
        assert_eq!(to_neutral(EXIT_IOIO, 0x3F8 << 16 | 1 | 1 << 4, 0).qualification, 0x3F8 << 16 | 8, "an IN of one byte: size-1 = 0, direction bit 3, port in 31:16 -- the Intel layout");
        assert_eq!(to_neutral(EXIT_INTR, 0, 0).reason, 1);
        assert_eq!(to_neutral(EXIT_VINTR, 0, 0).reason, 7);
        assert_eq!(to_neutral(EXIT_SHUTDOWN, 0, 0).reason, 2);
        assert_eq!(to_neutral(EXIT_INVALID, 0, 0).reason, 33, "VMEXIT_INVALID is an entry failure, like Intel's invalid guest state");
        assert_eq!(to_neutral(0x9A, 0, 0), NeutralExit { reason: NEUTRAL_OTHER, qualification: 0x9A, gpa: 0 });
    }

    // ---- injection into the VMCB ----

    #[test]
    fn event_injection_lands_in_eventinj_and_stays_legal() {
        let mut v = build_vmcb_flat64(&guest());
        set_event(&mut v, &crate::inject::Event::exception(14, Some(5))).unwrap();
        assert_eq!(v.get64(C_EVENTINJ), 0x0000_0005_8000_0B0E);
        assert_eq!(vmrun_checks(&v, &HOST), Ok(()));
        assert!(set_event(&mut v, &crate::inject::Event::exception(2, None)).is_err(), "a refused event is not written");
        assert_eq!(v.get64(C_EVENTINJ), 0x0000_0005_8000_0B0E);
    }

    #[test]
    fn a_virtual_interrupt_is_vintr_fields_and_the_guest_takes_it_when_v_irq_clears() {
        let mut v = build_vmcb_flat64(&guest());
        set_virtual_irq(&mut v, 0x41, 4, false);
        let x = v.get64(C_V_INTR);
        assert_eq!(x >> 32 & 0xFF, 0x41, "V_INTR_VECTOR 39:32");
        assert_eq!(x >> 16 & 0xF, 4, "V_INTR_PRIO 19:16");
        assert_eq!(x & VI_V_IRQ, VI_V_IRQ);
        assert_eq!(x & VI_IGN_TPR, 0);
        assert_eq!(x & VI_INTR_MASKING, VI_INTR_MASKING);
        assert!(virtual_irq_pending(&v));
        // the hardware wrote V_IRQ back as 0: taken
        let cleared = x & !VI_V_IRQ;
        v.put64(C_V_INTR, cleared);
        assert!(!virtual_irq_pending(&v));
        set_virtual_irq(&mut v, 0x30, 15, true);
        assert_eq!(v.get64(C_V_INTR) >> 32 & 0xFF, 0x30, "the previous vector was replaced, not or-ed");
        assert_eq!(v.get64(C_V_INTR) & VI_IGN_TPR, VI_IGN_TPR);
        request_interrupt_window(&mut v);
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_VINTR, 0);
    }
}
