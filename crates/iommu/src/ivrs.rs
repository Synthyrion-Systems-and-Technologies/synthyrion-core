// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The ACPI IVRS walk (AMD-Vi) -- the rules, in a crate that cannot dereference an address.**
//!
//! The AMD twin of [`crate::dmar`]. Firmware describes the AMD IOMMUs of a machine in the I/O Virtualization Reporting Structure (IVRS); this module decodes
//! what `boot_uefi` needs from it (where each unit's registers are, and which memory the firmware wants mapped for which devices) under the same two bounds
//! the DMAR walk uses: [`AcpiBytes::u8_at`] refuses past [`ACPI_TABLE_READ_MAX`], and nothing is read that the table's own declared length does not cover.
//! A structure that claims to run past the table, or to be shorter than its own header, STOPS the walk and is named in `refusal`; a table bigger than the
//! ceiling is `truncated_by_ceiling`, so the counts are floors and say so.
//!
//! Facts: AMD 48882 **Rev 2.62** chapter 5 (checked), and Rev 3.10 for the fields that could have moved (they did not): header Table 75/76 p.246-247
//! (48-byte header: Signature @0, Length @4, Revision @8, ... IVinfo @36, reserved @40), IVHD blocks Table 79-85 p.248-253 (Type @0, Flags @1, Length @2,
//! DeviceID @4, Capability offset @6, IOMMU base address @8, PCI segment @16; device entries from @24 for type 10h, from @40 for types 11h/40h), IVMD blocks
//! Table 101-103 p.261-263 (Type 20h/21h/22h @0, Flags @1, Length @2 = 32, DeviceID @4, Aux @6, start address @16, length @24).
//!
//! What is NOT decoded: the IVHD device entries (which DeviceIDs a unit serves, alias ranges, special devices, ACPI-HID devices). A boot path that confines
//! one device needs the unit's register base and nothing from those entries; a path that must know the whole bus topology has to add that decoder.

use crate::dmar::{AcpiBytes, ACPI_TABLE_READ_MAX, SDT_LENGTH_OFF};

/// Bytes of the IVRS header: the 36-byte SDT header, IVinfo u32 @36, reserved u64 @40. IVDBs begin here [Table 75, p.246].
pub const IVRS_FIXED_LEN: usize = 48;
/// Offset of the IVRS `Revision` byte [Table 76, p.246]: 01h allows types 10h and 11h, 02h also 40h [p.247].
pub const IVRS_REVISION_OFF: usize = 8;
/// Offset of the IVRS `IVinfo` dword [Table 76, p.247]; bit 0 = EFRSup [Table 78].
pub const IVRS_IVINFO_OFF: usize = 36;
/// IVHD block types [Table 79 p.248, Table 80 p.250, Table 85 p.253]. Types 11h and 40h carry an EFR image.
pub const IVHD_TYPE_10: u8 = 0x10;
/// IVHD type 11h.
pub const IVHD_TYPE_11: u8 = 0x11;
/// IVHD type 40h (adds ACPI-HID device entries).
pub const IVHD_TYPE_40: u8 = 0x40;
/// IVMD block types [Table 102, p.262]: 20h all peripherals, 21h one peripheral, 22h a DeviceID range.
pub const IVMD_TYPE_ALL: u8 = 0x20;
/// IVMD type 21h.
pub const IVMD_TYPE_ONE: u8 = 0x21;
/// IVMD type 22h.
pub const IVMD_TYPE_RANGE: u8 = 0x22;
/// Bytes an IVDB needs before its own length is readable: Type u8 @0, Flags u8 @1, Length u16 @2 (the same four bytes in IVHD and IVMD) [Table 81, 102].
pub const IVDB_HEADER_LEN: usize = 4;
/// Bytes an IVHD needs before its register base exists: header to offset 16 (DeviceID @4, Capability offset @6, IOMMU base @8, 8 bytes) [Table 81, p.250].
pub const IVHD_MIN_LEN: usize = 16;
/// Byte offset of the IOMMU base address in an IVHD [Table 81, p.250].
pub const IVHD_BASE_OFF: usize = 8;
/// Bytes of an IVMD block [Table 102 "Length ... 32", p.262].
pub const IVMD_LEN: usize = 32;
/// How many IVHD units and IVMD blocks the walk records (counts beyond are still counted).
pub const MAX_RECORDED: usize = 4;

/// One IOMMU, from its IVHD block.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IvhdUnit {
    /// Block type (10h, 11h or 40h).
    pub kind: u8,
    /// The IVHD flags byte [Table 82, p.251].
    pub flags: u8,
    /// The block's own length in bytes, device entries included.
    pub length: u16,
    /// DeviceID (bus << 8 | devfn) of the IOMMU function itself.
    pub device_id: u16,
    /// Offset of the IOMMU capability block in that function's config space.
    pub capability_offset: u16,
    /// Base address of the unit's MMIO registers [Table 81]: what a driver programs.
    pub base: u64,
    /// PCI segment group (0 when the block is too short to carry it).
    pub segment: u16,
}

/// One IVMD memory block: a range the firmware wants addressable by some devices [Table 102].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IvmdBlock {
    /// 20h, 21h or 22h.
    pub kind: u8,
    /// Flags [Table 103]: Unity bit 0, IR bit 1, IW bit 2, ExclusionRange bit 3.
    pub flags: u8,
    /// DeviceID for type 21h, the first DeviceID for 22h, reserved for 20h.
    pub device_id: u16,
    /// Last DeviceID (inclusive) for type 22h, reserved otherwise.
    pub aux: u16,
    /// Start of the memory block.
    pub start: u64,
    /// Length of the memory block in bytes.
    pub len: u64,
}

impl IvmdBlock {
    /// The Unity flag: virtual addresses must equal physical addresses [Table 103].
    pub fn unity(&self) -> bool {
        self.flags & 1 != 0
    }
    /// Read permission requested.
    pub fn read(&self) -> bool {
        self.flags & 2 != 0
    }
    /// Write permission requested.
    pub fn write(&self) -> bool {
        self.flags & 4 != 0
    }
}

/// An IVRS the walk refused outright.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IvrsFault {
    /// The `Length` field itself could not be read inside [`ACPI_TABLE_READ_MAX`].
    LengthUnreadable,
    /// The declared length cannot hold the IVRS's own 48-byte header.
    LengthBelowFixedPart {
        /// What the table declared.
        declared: usize,
    },
}

/// A block the walk stopped on, and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IvdbRefusal {
    /// The block's own `Length` is smaller than the header that carries it, so the walk cannot step over it.
    LengthBelowHeader {
        /// Offset of the block in the table.
        at: usize,
        /// The length it declared.
        declared: u16,
    },
    /// The block claims to extend past the table's declared end.
    RunsPastTable {
        /// Offset of the block.
        at: usize,
        /// Where it claims to end.
        ends_at: usize,
        /// Where the table ends.
        table_len: usize,
    },
    /// A byte the declared length covers was refused by the implementation.
    BeyondReadCeiling {
        /// Offset of the block.
        at: usize,
    },
    /// An IVHD too short to carry its register base: counted, not recorded.
    IvhdTooShortForBase {
        /// Offset of the block.
        at: usize,
        /// Its declared length.
        declared: u16,
    },
    /// An IVMD whose length is not 32 [Table 102].
    IvmdWrongLength {
        /// Offset of the block.
        at: usize,
        /// Its declared length.
        declared: u16,
    },
}

/// What an IVRS walk found, with the denominators that separate "nothing" from "we stopped looking".
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IvrsWalk {
    /// The table's declared length.
    pub declared_len: usize,
    /// `min(declared_len, ACPI_TABLE_READ_MAX)`.
    pub walked_len: usize,
    /// The IVRS format revision byte (0 if unreadable).
    pub revision: u8,
    /// The IVinfo dword (0 if unreadable).
    pub ivinfo: u32,
    /// IVHD blocks seen (every type), including ones past [`MAX_RECORDED`] and ones too short to record.
    pub ivhd_count: u32,
    /// IVMD blocks seen.
    pub ivmd_count: u32,
    /// The first [`MAX_RECORDED`] units with a readable base.
    pub units: [IvhdUnit; MAX_RECORDED],
    /// How many of `units` are filled.
    pub units_recorded: usize,
    /// The first [`MAX_RECORDED`] memory blocks.
    pub ivmds: [IvmdBlock; MAX_RECORDED],
    /// How many of `ivmds` are filled.
    pub ivmds_recorded: usize,
    /// The first structure-level refusal (also where the walk stopped, if it stopped).
    pub refusal: Option<IvdbRefusal>,
    /// The declared length exceeds the ceiling, so the counts are floors.
    pub truncated_by_ceiling: bool,
}

impl IvrsWalk {
    /// Whether every block the declared length covers was decoded.
    pub fn complete(&self) -> bool {
        self.refusal.is_none() && !self.truncated_by_ceiling
    }

    /// The first recorded unit, if any.
    pub fn first_unit(&self) -> Option<&IvhdUnit> {
        self.units.get(..self.units_recorded).and_then(|u| u.first())
    }
}

/// Walk an IVRS's definition blocks, reading nothing the declared length does not cover and nothing past [`ACPI_TABLE_READ_MAX`]. The caller has
/// established that the table's signature is `IVRS`.
pub fn walk_ivrs<T: AcpiBytes + ?Sized>(t: &T) -> Result<IvrsWalk, IvrsFault> {
    let declared = t.u32_at(SDT_LENGTH_OFF).ok_or(IvrsFault::LengthUnreadable)? as usize;
    if declared < IVRS_FIXED_LEN {
        return Err(IvrsFault::LengthBelowFixedPart { declared });
    }
    let walked = if declared > ACPI_TABLE_READ_MAX { ACPI_TABLE_READ_MAX } else { declared };
    let mut out = IvrsWalk {
        declared_len: declared,
        walked_len: walked,
        revision: t.u8_at(IVRS_REVISION_OFF).unwrap_or(0),
        ivinfo: t.u32_at(IVRS_IVINFO_OFF).unwrap_or(0),
        truncated_by_ceiling: declared > ACPI_TABLE_READ_MAX,
        ..IvrsWalk::default()
    };

    let mut off = IVRS_FIXED_LEN;
    while off.saturating_add(IVDB_HEADER_LEN) <= walked {
        let (Some(ty), Some(flags), Some(len_raw)) = (t.u8_at(off), t.u8_at(off.saturating_add(1)), t.u16_at(off.saturating_add(2))) else {
            out.refusal = Some(IvdbRefusal::BeyondReadCeiling { at: off });
            break;
        };
        let len = len_raw as usize;
        if len < IVDB_HEADER_LEN {
            out.refusal = Some(IvdbRefusal::LengthBelowHeader { at: off, declared: len_raw });
            break;
        }
        let Some(ends_at) = off.checked_add(len) else {
            out.refusal = Some(IvdbRefusal::RunsPastTable { at: off, ends_at: usize::MAX, table_len: declared });
            break;
        };
        if ends_at > declared {
            out.refusal = Some(IvdbRefusal::RunsPastTable { at: off, ends_at, table_len: declared });
            break;
        }
        if ends_at > walked {
            out.truncated_by_ceiling = true;
            break;
        }
        match ty {
            IVHD_TYPE_10 | IVHD_TYPE_11 | IVHD_TYPE_40 => {
                out.ivhd_count = out.ivhd_count.saturating_add(1);
                if len < IVHD_MIN_LEN {
                    if out.refusal.is_none() {
                        out.refusal = Some(IvdbRefusal::IvhdTooShortForBase { at: off, declared: len_raw });
                    }
                } else if out.units_recorded < MAX_RECORDED {
                    // Legal: `len >= IVHD_MIN_LEN` and `ends_at <= walked`, so every byte read below is inside the declared length.
                    let rd = |o: usize| t.u16_at(off.saturating_add(o));
                    match (rd(4), rd(6), t.u64_at(off.saturating_add(IVHD_BASE_OFF))) {
                        (Some(device_id), Some(capability_offset), Some(base)) => {
                            let segment = if len >= 18 { rd(16).unwrap_or(0) } else { 0 };
                            if let Some(slot) = out.units.get_mut(out.units_recorded) {
                                *slot = IvhdUnit { kind: ty, flags, length: len_raw, device_id, capability_offset, base, segment };
                                out.units_recorded += 1;
                            }
                        }
                        _ => {
                            out.refusal = Some(IvdbRefusal::BeyondReadCeiling { at: off });
                            break;
                        }
                    }
                }
            }
            IVMD_TYPE_ALL | IVMD_TYPE_ONE | IVMD_TYPE_RANGE => {
                out.ivmd_count = out.ivmd_count.saturating_add(1);
                if len != IVMD_LEN {
                    if out.refusal.is_none() {
                        out.refusal = Some(IvdbRefusal::IvmdWrongLength { at: off, declared: len_raw });
                    }
                } else if out.ivmds_recorded < MAX_RECORDED {
                    match (t.u16_at(off.saturating_add(4)), t.u16_at(off.saturating_add(6)), t.u64_at(off.saturating_add(16)), t.u64_at(off.saturating_add(24))) {
                        (Some(device_id), Some(aux), Some(start), Some(blen)) => {
                            if let Some(slot) = out.ivmds.get_mut(out.ivmds_recorded) {
                                *slot = IvmdBlock { kind: ty, flags, device_id, aux, start, len: blen };
                                out.ivmds_recorded += 1;
                            }
                        }
                        _ => {
                            out.refusal = Some(IvdbRefusal::BeyondReadCeiling { at: off });
                            break;
                        }
                    }
                }
            }
            _ => {} // an unknown block type is stepped over by its own length
        }
        off = ends_at;
    }
    Ok(out)
}
