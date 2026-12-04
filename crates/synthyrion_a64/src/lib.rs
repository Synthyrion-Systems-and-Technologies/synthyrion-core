// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- aarch64 architecture encodings (`synthyrion_a64`).
//!
//! Pure value-level encode/decode of the AArch64 facts the boot root needs, so they can be tested on any
//! host and shared by every ARM port. Facts from the Arm Architecture Reference Manual (ARM DDI 0487) and
//! the Arm PSCI specification (DEN 0022); nothing is ported from another kernel. No `unsafe`, no `alloc`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

pub mod abort;
pub mod gic;
pub mod user;

// ───────────────────────────── ESR_ELx ─────────────────────────────

/// Exception class (ESR_ELx bits 31:26). Only the classes SYNTHYRION handles are named; the rest are `Other(code)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExceptionClass {
    Unknown,
    WfiWfe,
    Svc64,
    Hvc64,
    Smc64,
    TrappedSysReg,
    InstructionAbortLowerEl,
    InstructionAbortSameEl,
    PcAlignment,
    DataAbortLowerEl,
    DataAbortSameEl,
    SpAlignment,
    SError,
    Brk64,
    Other(u8),
}

/// Decode the exception class from a raw ESR value.
pub const fn exception_class(esr: u64) -> ExceptionClass {
    match ((esr >> 26) & 0x3f) as u8 {
        0x00 => ExceptionClass::Unknown,
        0x01 => ExceptionClass::WfiWfe,
        0x15 => ExceptionClass::Svc64,
        0x16 => ExceptionClass::Hvc64,
        0x17 => ExceptionClass::Smc64,
        0x18 => ExceptionClass::TrappedSysReg,
        0x20 => ExceptionClass::InstructionAbortLowerEl,
        0x21 => ExceptionClass::InstructionAbortSameEl,
        0x22 => ExceptionClass::PcAlignment,
        0x24 => ExceptionClass::DataAbortLowerEl,
        0x25 => ExceptionClass::DataAbortSameEl,
        0x26 => ExceptionClass::SpAlignment,
        0x2f => ExceptionClass::SError,
        0x3c => ExceptionClass::Brk64,
        c => ExceptionClass::Other(c),
    }
}

/// IL bit (ESR bit 25): true = 32-bit instruction.
pub const fn esr_il_32bit(esr: u64) -> bool {
    esr & (1 << 25) != 0
}
/// ISS field (ESR bits 24:0).
pub const fn esr_iss(esr: u64) -> u32 {
    (esr & 0x1ff_ffff) as u32
}
/// Data-abort status code DFSC (ISS bits 5:0).
pub const fn dabt_dfsc(esr: u64) -> u8 {
    (esr & 0x3f) as u8
}
/// Data abort caused by a write (ISS bit 6, WnR).
pub const fn dabt_is_write(esr: u64) -> bool {
    esr & (1 << 6) != 0
}

// ───────────────────────────── translation tables (4 KiB granule, stage 1) ─────────────────────────────

/// Memory attribute index into MAIR_ELx used by the SYNTHYRION tables.
pub const ATTR_DEVICE: u64 = 0;
/// Index of the Normal write-back cacheable attribute.
pub const ATTR_NORMAL: u64 = 1;
/// MAIR value: Attr0 = Device-nGnRnE (0x00), Attr1 = Normal inner/outer write-back RW-allocate (0xFF).
pub const MAIR_VALUE: u64 = 0x0000_0000_0000_ff00;

/// Access permissions AP[2:1] (descriptor bits 7:6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ap {
    /// EL1 read/write, EL0 none.
    El1Rw = 0b00,
    /// EL1 and EL0 read/write.
    AllRw = 0b01,
    /// EL1 read-only, EL0 none.
    El1Ro = 0b10,
    /// EL1 and EL0 read-only.
    AllRo = 0b11,
}

/// Shareability SH[1:0] (descriptor bits 9:8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sh {
    NonShareable = 0b00,
    Outer = 0b10,
    Inner = 0b11,
}

/// Page/block attributes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs {
    pub attr_index: u64,
    pub ap: Ap,
    pub sh: Sh,
    /// Privileged execute-never.
    pub pxn: bool,
    /// Unprivileged execute-never.
    pub uxn: bool,
}

impl Attrs {
    /// Device memory: never executable.
    pub const DEVICE: Attrs = Attrs { attr_index: ATTR_DEVICE, ap: Ap::El1Rw, sh: Sh::NonShareable, pxn: true, uxn: true };
    /// Normal RAM, executable at EL1 (kernel image and heap in the bring-up identity map).
    pub const NORMAL_RWX: Attrs = Attrs { attr_index: ATTR_NORMAL, ap: Ap::El1Rw, sh: Sh::Inner, pxn: false, uxn: true };
    /// Device memory in the EL2 translation regime. That regime has ONE execute-never bit (descriptor bit 54,
    /// "XN"; bit 53 is not used) and AP[1] (bit 6) is RES1, so the EL1/EL0 spelling above is wrong there:
    /// measured on QEMU, bit 54 set made the kernel's own code a permission fault (ESR 0x21, DFSC 0x0d).
    pub const DEVICE_EL2: Attrs = Attrs { attr_index: ATTR_DEVICE, ap: Ap::AllRw, sh: Sh::NonShareable, pxn: false, uxn: true };
    /// Normal RAM, executable, in the EL2 translation regime (XN = bit 54 clear).
    pub const NORMAL_RWX_EL2: Attrs = Attrs { attr_index: ATTR_NORMAL, ap: Ap::AllRw, sh: Sh::Inner, pxn: false, uxn: false };
}

const AF: u64 = 1 << 10;
const ADDR_MASK_47_12: u64 = 0x0000_ffff_ffff_f000;

/// Why a descriptor could not be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescError {
    /// Output address not aligned to the block/page size.
    Misaligned,
    /// Output address above 48 bits.
    OutOfRange,
    /// Attribute index above 7.
    BadAttrIndex,
}

fn attr_bits(a: Attrs) -> Result<u64, DescError> {
    if a.attr_index > 7 {
        return Err(DescError::BadAttrIndex);
    }
    Ok((a.attr_index << 2) | ((a.ap as u64) << 6) | ((a.sh as u64) << 8) | AF | ((a.pxn as u64) << 53) | ((a.uxn as u64) << 54))
}

fn check_addr(pa: u64, align: u64) -> Result<(), DescError> {
    if pa >> 48 != 0 {
        return Err(DescError::OutOfRange);
    }
    if pa & (align - 1) != 0 {
        return Err(DescError::Misaligned);
    }
    Ok(())
}

/// Table descriptor (levels 0-2): bits 1:0 = 0b11, next-level table address in bits 47:12.
pub fn table_desc(next_table_pa: u64) -> Result<u64, DescError> {
    check_addr(next_table_pa, 4096)?;
    Ok((next_table_pa & ADDR_MASK_47_12) | 0b11)
}

/// Block descriptor at level 1 (1 GiB): bits 1:0 = 0b01.
pub fn block_desc_l1(pa: u64, a: Attrs) -> Result<u64, DescError> {
    check_addr(pa, 1 << 30)?;
    Ok((pa & ADDR_MASK_47_12) | attr_bits(a)? | 0b01)
}

/// Block descriptor at level 2 (2 MiB): bits 1:0 = 0b01.
pub fn block_desc_l2(pa: u64, a: Attrs) -> Result<u64, DescError> {
    check_addr(pa, 1 << 21)?;
    Ok((pa & ADDR_MASK_47_12) | attr_bits(a)? | 0b01)
}

/// Page descriptor at level 3 (4 KiB): bits 1:0 = 0b11.
pub fn page_desc_l3(pa: u64, a: Attrs) -> Result<u64, DescError> {
    check_addr(pa, 4096)?;
    Ok((pa & ADDR_MASK_47_12) | attr_bits(a)? | 0b11)
}

/// Is the descriptor valid (bit 0)?
pub const fn desc_valid(d: u64) -> bool {
    d & 1 != 0
}
/// Output / next-table address held by a descriptor (bits 47:12).
pub const fn desc_addr(d: u64) -> u64 {
    d & ADDR_MASK_47_12
}

/// Translation-table indices of a 48-bit VA with the 4 KiB granule: [L0, L1, L2, L3].
pub const fn va_indices(va: u64) -> [usize; 4] {
    [((va >> 39) & 0x1ff) as usize, ((va >> 30) & 0x1ff) as usize, ((va >> 21) & 0x1ff) as usize, ((va >> 12) & 0x1ff) as usize]
}

// ───────────────────────────── TCR / SCTLR ─────────────────────────────

/// TCR_EL1 for a 48-bit TTBR0 space, 4 KiB granule, inner-shareable write-back walks.
/// T0SZ=16 (bits 5:0), IRGN0=01 (9:8), ORGN0=01 (11:10), SH0=11 (13:12), TG0=00 (15:14),
/// EPD1=1 (bit 23, TTBR1 walks disabled), IPS (bits 34:32) = `ips`.
pub const fn tcr_el1(ips: u64) -> u64 {
    16 | (0b01 << 8) | (0b01 << 10) | (0b11 << 12) | (1 << 23) | ((ips & 7) << 32)
}

/// TCR_EL2 (single-range, non-VHE layout): T0SZ=16, IRGN0/ORGN0 write-back, SH0 inner, TG0 4 KiB,
/// PS (bits 18:16) = `ps`, RES1 bits 23 and 31 set.
pub const fn tcr_el2(ps: u64) -> u64 {
    16 | (0b01 << 8) | (0b01 << 10) | (0b11 << 12) | ((ps & 7) << 16) | (1 << 23) | (1 << 31)
}

/// SCTLR bits set when turning the MMU on: M (bit 0), C (data cache, bit 2), I (instruction cache, bit 12).
pub const SCTLR_M: u64 = 1 << 0;
pub const SCTLR_C: u64 = 1 << 2;
pub const SCTLR_I: u64 = 1 << 12;

/// PARange (ID_AA64MMFR0_EL1 bits 3:0) to the IPS/PS field value: same encoding, capped at 48 bits
/// because the tables above only cover 48-bit physical addresses.
pub const fn ips_from_parange(id_aa64mmfr0: u64) -> u64 {
    let r = id_aa64mmfr0 & 0xf;
    if r > 5 {
        5
    } else {
        r
    }
}

// ───────────────────────────── SPSR / PSCI ─────────────────────────────

/// SPSR_ELx.M[3:0] values for AArch64 exception levels.
pub const SPSR_EL0T: u64 = 0b0000;
pub const SPSR_EL1T: u64 = 0b0100;
pub const SPSR_EL1H: u64 = 0b0101;
pub const SPSR_EL2T: u64 = 0b1000;
pub const SPSR_EL2H: u64 = 0b1001;
/// DAIF mask bits within SPSR (bits 9:6): D, A, I, F.
pub const SPSR_DAIF_ALL: u64 = 0b1111 << 6;

/// Arm PSCI function ids (DEN 0022).
pub const PSCI_VERSION: u32 = 0x8400_0000;
pub const PSCI_CPU_OFF: u32 = 0x8400_0002;
pub const PSCI_CPU_ON_64: u32 = 0xC400_0003;
pub const PSCI_SYSTEM_OFF: u32 = 0x8400_0008;
pub const PSCI_SYSTEM_RESET: u32 = 0x8400_0009;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn esr_classes() {
        // BRK #7: EC 0x3c, IL=1, ISS=7
        let esr = (0x3cu64 << 26) | (1 << 25) | 7;
        assert_eq!(exception_class(esr), ExceptionClass::Brk64);
        assert!(esr_il_32bit(esr));
        assert_eq!(esr_iss(esr), 7);
        assert_eq!(exception_class(0x15 << 26), ExceptionClass::Svc64);
        assert_eq!(exception_class(0x16 << 26), ExceptionClass::Hvc64);
        assert_eq!(exception_class(0x25 << 26), ExceptionClass::DataAbortSameEl);
        assert_eq!(exception_class(0x24 << 26), ExceptionClass::DataAbortLowerEl);
        assert_eq!(exception_class(0x2f << 26), ExceptionClass::SError);
        assert_eq!(exception_class(0x0e << 26), ExceptionClass::Other(0x0e));
        // EC must ignore bits at and above 32
        assert_eq!(exception_class((0xffffu64 << 32) | (0x3c << 26)), ExceptionClass::Brk64);
    }

    #[test]
    fn data_abort_fields() {
        let esr = (0x25u64 << 26) | (1 << 6) | 0b000101; // write, translation fault level 1
        assert!(dabt_is_write(esr));
        assert_eq!(dabt_dfsc(esr), 0b000101);
        assert!(!dabt_is_write(0x25 << 26));
    }

    #[test]
    fn descriptors_match_the_manual_layout() {
        let d = table_desc(0x4008_1000).unwrap();
        assert_eq!(d & 3, 3);
        assert_eq!(desc_addr(d), 0x4008_1000);
        assert!(desc_valid(d));
        let b = block_desc_l1(0x4000_0000, Attrs::NORMAL_RWX).unwrap();
        assert_eq!(b & 3, 0b01); // block
        assert_eq!((b >> 2) & 7, ATTR_NORMAL);
        assert_eq!((b >> 6) & 3, 0); // AP EL1 RW
        assert_eq!((b >> 8) & 3, 0b11); // inner shareable
        assert_ne!(b & (1 << 10), 0); // AF
        assert_eq!(b & (1 << 53), 0); // PXN clear (kernel executes here)
        assert_ne!(b & (1 << 54), 0); // UXN set
        assert_eq!(desc_addr(b), 0x4000_0000);
        let dev = block_desc_l1(0, Attrs::DEVICE).unwrap();
        assert_eq!((dev >> 2) & 7, ATTR_DEVICE);
        assert_ne!(dev & (1 << 53), 0);
        assert_ne!(dev & (1 << 54), 0);
        let p = page_desc_l3(0x4020_3000, Attrs::NORMAL_RWX).unwrap();
        assert_eq!(p & 3, 3);
        let l2 = block_desc_l2(0x4020_0000, Attrs::NORMAL_RWX).unwrap();
        assert_eq!(l2 & 3, 1);
        // EL2 regime: the kernel's RAM must NOT carry XN (bit 54) and AP[1] (bit 6) is 1.
        let e2 = block_desc_l1(0x4000_0000, Attrs::NORMAL_RWX_EL2).unwrap();
        assert_eq!(e2 & (1 << 54), 0);
        assert_ne!(e2 & (1 << 6), 0);
        let d2 = block_desc_l1(0, Attrs::DEVICE_EL2).unwrap();
        assert_ne!(d2 & (1 << 54), 0); // device is never executable
    }

    #[test]
    fn descriptor_refusals() {
        assert_eq!(table_desc(0x1001), Err(DescError::Misaligned));
        assert_eq!(block_desc_l1(0x2000_0000, Attrs::DEVICE), Err(DescError::Misaligned));
        assert_eq!(block_desc_l2(0x10_0000, Attrs::DEVICE), Err(DescError::Misaligned));
        assert_eq!(page_desc_l3(1 << 48, Attrs::DEVICE), Err(DescError::OutOfRange));
        let bad = Attrs { attr_index: 8, ..Attrs::DEVICE };
        assert_eq!(page_desc_l3(0, bad), Err(DescError::BadAttrIndex));
    }

    #[test]
    fn va_index_math() {
        assert_eq!(va_indices(0), [0, 0, 0, 0]);
        assert_eq!(va_indices(0x4008_0000), [0, 1, 0, 0x80]);
        assert_eq!(va_indices(1 << 39), [1, 0, 0, 0]);
        assert_eq!(va_indices(0xffff_ffff_ffff_ffff)[0], 0x1ff);
    }

    #[test]
    fn tcr_and_mair_values() {
        assert_eq!(tcr_el1(0b101) & 0x3f, 16);
        assert_eq!((tcr_el1(0b101) >> 32) & 7, 0b101);
        assert_eq!((tcr_el1(0) >> 14) & 3, 0); // 4 KiB granule
        assert_ne!(tcr_el1(0) & (1 << 23), 0); // EPD1
        assert_eq!((tcr_el2(5) >> 16) & 7, 5);
        assert_ne!(tcr_el2(0) & (1 << 31), 0); // RES1
        assert_eq!((MAIR_VALUE >> (8 * ATTR_NORMAL)) & 0xff, 0xff);
        assert_eq!((MAIR_VALUE >> (8 * ATTR_DEVICE)) & 0xff, 0x00);
    }

    #[test]
    fn parange_is_capped_at_48_bits() {
        assert_eq!(ips_from_parange(0b0010), 2);
        assert_eq!(ips_from_parange(0b0101), 5);
        assert_eq!(ips_from_parange(0b0110), 5);
    }

    #[test]
    fn psci_and_spsr_constants() {
        assert_eq!(PSCI_SYSTEM_OFF, 0x8400_0008);
        assert_eq!(PSCI_CPU_ON_64, 0xC400_0003);
        assert_eq!(SPSR_EL1H, 5);
        assert_eq!(SPSR_EL2H, 9);
        assert_eq!(SPSR_DAIF_ALL, 0x3c0);
    }
}
