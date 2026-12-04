// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The ACPI DMAR walk — the rules, in a crate that cannot dereference an address.**
//!
//! # Why this module exists
//!
//! `boot_uefi::probe_dmar` answers the one question that decides whether a DMA arena can ever be
//! hardware-bounded on the device side: *does DMA remapping hardware exist on this machine at all?*
//! The answer is a firmware table, and the firmware supplies every number in it — including the
//! numbers that choose which addresses the walk reads.
//!
//! The walk as it stood read the first remapping unit's register base like this:
//!
//! ```text
//! let dlen = read_u32(t + 4) as usize;            // the table's OWN declared length
//! let mut off = 48;
//! while off + 4 <= dlen && off < 0x1000 {
//!     let ty   = read_u16(t + off);
//!     let slen = read_u16(t + off + 2) as usize;
//!     if slen < 4 { break; }
//!     if ty == 0 && slen >= 16 {
//!         drhd_base = read_u64(t + off + 8);      // ← EIGHT BYTES AT off+8..off+16
//!     }
//!     off += slen;
//! }
//! ```
//!
//! The loop guard is `off + 4 <= dlen`. The read is at `off + 8 .. off + 16`. **Nothing anywhere
//! related the two.** A DMAR whose last remapping structure is truncated — `dlen` ends four bytes
//! after `off` — puts the register-base read TWELVE BYTES PAST THE END OF THE TABLE, and the
//! second guard (`slen >= 16`) is the untrusted source restated: `slen` came out of the same table
//! and asserts only what the structure *claims* to be, never that the table it sits in is long
//! enough to hold it. `off + slen <= dlen` is the comparison that was missing, and it is the only
//! one that makes the base read legal.
//!
//! `dlen` itself was banded by nothing. The XSDT's length two dozen lines above it gets
//! `len < 36 || len > 0x10000 -> give up`; the DMAR's own length got no band at all, so a firmware
//! reporting `0xFFFF_FFFF` walked to the `off < 0x1000` cap — up to four kilobytes past a table
//! that may be eighty-eight bytes long. This runs BEFORE `ExitBootServices`, so a read off the end
//! of the ACPI reclaim region is an exception taken by FIRMWARE's IDT: on a `panic = "abort"` image
//! whose whole point is to survive to the kernel, that is a machine that does not boot, chosen by a
//! table.
//!
//! # Why the rules live HERE and not there
//!
//! `boot_uefi` is a `no_std` UEFI binary with its own `[workspace]` root: **no host `cargo test`
//! ever compiles that file**, so a decoding rule written there is a rule no fixture can drive. The
//! same move `synthyrion_pci::caps` made for the virtio capability walk and `synthyrion_hal::pe_section_in`
//! made for the PE section table, for the same reason — the machine can only ever show you the
//! good path. QEMU's emulated VT-d publishes an honest DMAR; a truncated one has to be *built*.
//!
//! `iommu` is the crate that already exists for DMA remapping, it is already `#![forbid(unsafe_code)]`,
//! and `boot_uefi` already depends on it. A new crate for one decoder would be the duplication the
//! owner ruled against.
//!
//! # The two bounds, and why there must be two
//!
//! [`AcpiBytes::u8_at`] is the ONE place that dereferences, and it refuses at and past a ceiling the
//! TABLE DID NOT CHOOSE ([`ACPI_TABLE_READ_MAX`]). [`walk_dmar`] then refuses everything the table's
//! own DECLARED length does not cover. Neither is redundant: the declared length is read *through*
//! the first bound, so the outer ceiling is what makes reading the length itself legal, and the
//! declared length is what stops the walk wandering inside a ceiling that is deliberately generous.
//!
//! # What is NOT claimed
//!
//! That the bytes inside the ceiling are mapped. Nothing in an ACPI walk can establish that — the
//! XSDT hands over a bare physical address and the extent of the region behind it is not published
//! anywhere. The ceiling bounds how far a lying table can push the walk; it does not turn an
//! address the firmware invented into a readable one. That obligation stays with the caller who
//! implements [`AcpiBytes`], and it is stated there rather than assumed here.

/// The furthest byte offset any ACPI table read may reach, counted from the table's own start.
///
/// Chosen as the walk's PREVIOUS effective ceiling (`off < 0x1000`) rather than as a new number, so
/// this module widens nothing: what changes is that the ceiling now bounds *every* read including
/// the header ones, and that overrunning it is reported by name instead of silently truncating the
/// count. Real DMAR tables are a few hundred bytes — QEMU's is 88 with one unit — so a table that
/// needs more than four kilobytes is a fact worth printing either way.
pub const ACPI_TABLE_READ_MAX: usize = 0x1000;

/// Bytes of the fixed ACPI System Description Table header: `Signature[4]`, `Length` u32 @4,
/// `Revision`, `Checksum`, `OEMID[6]`, `OEM Table ID[8]`, `OEM Revision` u32, `Creator ID` u32,
/// `Creator Revision` u32. ACPI 6.x, §21.2.
pub const SDT_HEADER_LEN: usize = 36;

/// Byte offset of the SDT header's `Length` field.
pub const SDT_LENGTH_OFF: usize = 4;

/// Bytes of the DMAR table's own fixed part: the SDT header plus `HostAddressWidth` u8 @36,
/// `Flags` u8 @37 and `Reserved[10]` @38. Remapping structures begin at this offset.
pub const DMAR_FIXED_LEN: usize = 48;

/// Bytes of a remapping structure's own header: `Type` u16 @0, `Length` u16 @2. A structure shorter
/// than this cannot describe its own length, so it cannot be stepped over.
pub const REMAP_HEADER_LEN: usize = 4;

/// `Type` value of a DMA Remapping Hardware Unit Definition structure.
pub const REMAP_TYPE_DRHD: u16 = 0;

/// Bytes a DRHD needs before its `Register Base Address` exists: the remapping header, then
/// `Flags` u8 @4, `Size` u8 @5, `Segment Number` u16 @6, `Register Base Address` u64 @8.
pub const DRHD_MIN_LEN: usize = 16;

/// Byte offset of a DRHD's `Register Base Address`, from the start of the DRHD structure.
pub const DRHD_BASE_OFF: usize = 8;

/// The bytes of one ACPI table, addressable one byte at a time.
///
/// # The obligation, and it is the implementor's
///
/// [`u8_at`](AcpiBytes::u8_at) is the ONE place a real implementation dereferences, so it is the one
/// place that must refuse. An implementation over a raw firmware pointer owes exactly two things:
///
///  1. **A ceiling the table did not choose.** Return `None` at and past [`ACPI_TABLE_READ_MAX`],
///     whatever arithmetic upstream produced. This module reads only offsets it has already bounded
///     by the declared length, but the declared length is itself read through this trait, so the
///     ceiling is what makes that first read legal.
///  2. **Readability inside the ceiling.** Nothing here can establish it; see the module header.
///
/// Nothing else is owed. Alignment in particular is NOT owed: every multi-byte accessor below is
/// composed from single bytes precisely so an ACPI table — which is packed, and whose `u64` fields
/// sit at offsets no alignment rule protects — needs no unaligned load to decode.
pub trait AcpiBytes {
    /// The byte at `off` from the start of the table, or `None` if this implementation refuses it.
    fn u8_at(&self, off: usize) -> Option<u8>;

    /// Little-endian `u16` at `off`. `None` unless BOTH bytes are admitted.
    fn u16_at(&self, off: usize) -> Option<u16> {
        let lo = self.u8_at(off)? as u16;
        let hi = self.u8_at(off.checked_add(1)?)? as u16;
        Some(lo | (hi << 8))
    }

    /// Little-endian `u32` at `off`. `None` unless ALL FOUR bytes are admitted.
    fn u32_at(&self, off: usize) -> Option<u32> {
        // KERNEL-MATH-6: the four bytes spelled out (no iterator-driven counter, no variable shift), so the checker sees every
        // step. Same bytes, same order, same refusal: `kmath_equivalence` pins it to the loop it replaces.
        let b0 = self.u8_at(off)? as u32;
        let b1 = self.u8_at(off.checked_add(1)?)? as u32;
        let b2 = self.u8_at(off.checked_add(2)?)? as u32;
        let b3 = self.u8_at(off.checked_add(3)?)? as u32;
        Some(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24))
    }

    /// Little-endian `u64` at `off`. `None` unless ALL EIGHT bytes are admitted.
    fn u64_at(&self, off: usize) -> Option<u64> {
        // KERNEL-MATH-6: the eight bytes spelled out; see `u32_at`.
        let b0 = self.u8_at(off)? as u64;
        let b1 = self.u8_at(off.checked_add(1)?)? as u64;
        let b2 = self.u8_at(off.checked_add(2)?)? as u64;
        let b3 = self.u8_at(off.checked_add(3)?)? as u64;
        let b4 = self.u8_at(off.checked_add(4)?)? as u64;
        let b5 = self.u8_at(off.checked_add(5)?)? as u64;
        let b6 = self.u8_at(off.checked_add(6)?)? as u64;
        let b7 = self.u8_at(off.checked_add(7)?)? as u64;
        Some(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) | (b4 << 32) | (b5 << 40) | (b6 << 48) | (b7 << 56))
    }
}

/// A DMAR the walk refused outright, named rather than folded into "absent".
///
/// A refusal and an absence are different incidents: no DMAR means this machine has no remapping
/// hardware, while a refused DMAR means it may well have some and the table describing it cannot be
/// trusted to say where. A single `Option` would have merged them, which is the same mistake
/// `DmarProbe::tables_seen` exists to avoid one level up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DmarFault {
    /// The `Length` field itself could not be read inside [`ACPI_TABLE_READ_MAX`].
    LengthUnreadable,
    /// The declared length cannot hold the DMAR's own fixed part. `DMAR_FIXED_LEN` is the floor
    /// because a table shorter than that has no remapping structures at all *and* has lied, which
    /// is worth telling apart from a table that legitimately declares zero units.
    LengthBelowFixedPart {
        /// What the table declared.
        declared: usize,
    },
}

/// A remapping structure the walk stepped over without decoding, and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemapRefusal {
    /// The structure's own `Length` is smaller than the header that carries it, so the walk cannot
    /// advance past it. Stepping by anything else would be inventing a length; the walk stops.
    LengthBelowHeader {
        /// Offset of the structure inside the table.
        at: usize,
        /// The length it declared.
        declared: u16,
    },
    /// The structure claims to extend past the table's own declared end. **This is the refusal the
    /// pre-2026-09-10 walk did not have**, and the one that kept a DRHD's register base from being
    /// read out of bytes the table never claimed.
    RunsPastTable {
        /// Offset of the structure inside the table.
        at: usize,
        /// Where the structure claims to end.
        ends_at: usize,
        /// Where the table says it ends.
        table_len: usize,
    },
    /// The structure could not be read inside [`ACPI_TABLE_READ_MAX`] even though the declared
    /// length covers it — the table declares more than the implementation will hand over.
    BeyondReadCeiling {
        /// Offset of the structure inside the table.
        at: usize,
    },
    /// A DRHD too short to carry a `Register Base Address`. Counted, not decoded: a remapping unit
    /// whose base cannot be read is still a remapping unit the firmware listed.
    DrhdTooShortForBase {
        /// Offset of the structure inside the table.
        at: usize,
        /// The length it declared.
        declared: u16,
    },
}

/// What a DMAR walk found, with the denominators that separate "there is nothing" from "we stopped
/// looking".
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct DmarWalk {
    /// The table's own declared `Length`.
    pub declared_len: usize,
    /// How far the walk was actually willing to read: `min(declared_len, ACPI_TABLE_READ_MAX)`.
    /// Smaller than `declared_len` means the table is bigger than this module will look at, and
    /// every count below is a FLOOR.
    pub walked_len: usize,
    /// Remapping structures decoded, of every type.
    pub structures: u32,
    /// DRHD structures seen — including any counted through [`RemapRefusal::DrhdTooShortForBase`].
    pub drhd_count: u32,
    /// The first DRHD's `Register Base Address`, read from bytes the declared length covers.
    pub first_drhd_base: Option<u64>,
    /// The first structure-level refusal, which is also where the walk stopped if it stopped early.
    pub refusal: Option<RemapRefusal>,
    /// The declared length exceeds [`ACPI_TABLE_READ_MAX`], so `structures` and `drhd_count` are
    /// floors rather than totals. Reported rather than silently applied: the previous walk capped
    /// at the same place and said nothing.
    pub truncated_by_ceiling: bool,
}

impl DmarWalk {
    /// Whether every remapping structure the declared length covers was decoded — i.e. the counts
    /// are totals rather than floors. The thing a caller must consult before printing a count as if
    /// it were the machine's whole complement of remapping hardware.
    pub fn complete(&self) -> bool {
        self.refusal.is_none() && !self.truncated_by_ceiling
    }
}

/// Walk a DMAR's remapping structures, reading nothing the table's own declared length does not
/// cover and nothing past [`ACPI_TABLE_READ_MAX`].
///
/// The caller has already established that this table's signature is `DMAR`; this function decodes
/// what follows. It never reports a `first_drhd_base` it could not read entirely inside the
/// declared length — which is the whole difference from the walk it replaces.
pub fn walk_dmar<T: AcpiBytes + ?Sized>(t: &T) -> Result<DmarWalk, DmarFault> {
    let declared = t.u32_at(SDT_LENGTH_OFF).ok_or(DmarFault::LengthUnreadable)? as usize;
    if declared < DMAR_FIXED_LEN {
        return Err(DmarFault::LengthBelowFixedPart { declared });
    }
    let walked = if declared > ACPI_TABLE_READ_MAX { ACPI_TABLE_READ_MAX } else { declared };
    let mut out = DmarWalk {
        declared_len: declared,
        walked_len: walked,
        truncated_by_ceiling: declared > ACPI_TABLE_READ_MAX,
        ..DmarWalk::default()
    };

    let mut off = DMAR_FIXED_LEN;
    while off.saturating_add(REMAP_HEADER_LEN) <= walked {
        // Both header fields are inside `walked` by the loop condition, so a `None` here means the
        // implementation refuses a byte the declared length covers — a different fact from the
        // table lying, and named as one.
        let (Some(ty), Some(slen_raw)) = (t.u16_at(off), t.u16_at(off.saturating_add(2))) else {
            out.refusal = Some(RemapRefusal::BeyondReadCeiling { at: off });
            break;
        };
        let slen = slen_raw as usize;
        if slen < REMAP_HEADER_LEN {
            out.refusal = Some(RemapRefusal::LengthBelowHeader { at: off, declared: slen_raw });
            break;
        }
        // THE COMPARISON THAT WAS MISSING. `off + slen` is the structure's own claimed end; until it
        // is checked against the TABLE's length, `slen >= DRHD_MIN_LEN` says only that the structure
        // claims to be big enough — never that the table is. `off` and `slen` are both bounded well
        // below `usize::MAX` here (`off < walked <= ACPI_TABLE_READ_MAX`, `slen <= u16::MAX`), so the
        // add cannot wrap; it is written with `checked_add` anyway because a bound that relies on
        // the range of a field read out of the thing being bounded is the defect this module exists
        // to remove.
        let Some(ends_at) = off.checked_add(slen) else {
            out.refusal =
                Some(RemapRefusal::RunsPastTable { at: off, ends_at: usize::MAX, table_len: declared });
            break;
        };
        if ends_at > declared {
            out.refusal =
                Some(RemapRefusal::RunsPastTable { at: off, ends_at, table_len: declared });
            break;
        }
        if ends_at > walked {
            // Inside the table's declared extent but past this module's ceiling. The count is a
            // floor and says so.
            out.truncated_by_ceiling = true;
            break;
        }

        out.structures = out.structures.saturating_add(1);
        if ty == REMAP_TYPE_DRHD {
            out.drhd_count = out.drhd_count.saturating_add(1);
            if slen < DRHD_MIN_LEN {
                if out.refusal.is_none() {
                    out.refusal =
                        Some(RemapRefusal::DrhdTooShortForBase { at: off, declared: slen_raw });
                }
            } else if out.first_drhd_base.is_none() {
                // Legal because `ends_at <= walked` and `slen >= DRHD_MIN_LEN`, so
                // `off + DRHD_BASE_OFF + 8 == off + DRHD_MIN_LEN <= ends_at <= walked <= declared`.
                // Every one of those eight bytes is inside the length the table declared for itself.
                match t.u64_at(off.saturating_add(DRHD_BASE_OFF)) {
                    Some(base) => out.first_drhd_base = Some(base),
                    None => {
                        out.refusal = Some(RemapRefusal::BeyondReadCeiling { at: off });
                        break;
                    }
                }
            }
        }
        off = ends_at;
    }
    Ok(out)
}

/// An [`AcpiBytes`] over a byte slice — the shape a test drives, and the shape a caller that has
/// already copied a table out of firmware memory can use.
///
/// It is NOT the shape `boot_uefi` uses: building a slice would mean asserting a length over
/// firmware memory before the length has been checked, which is the assertion this module exists to
/// stop making.
pub struct AcpiSlice<'a>(pub &'a [u8]);

impl AcpiBytes for AcpiSlice<'_> {
    fn u8_at(&self, off: usize) -> Option<u8> {
        if off >= ACPI_TABLE_READ_MAX {
            return None;
        }
        self.0.get(off).copied()
    }
}
