// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Which partitions of a GPT disk are SYNTHYRION's** -- the read-only half of "SYNTHYRION must never write to the Windows partitions" (DOM-STORAGE, 2026-10-20, owner UEFI-FIRST-1).
//!
//! `partition.rs` is MBR-only and says so: a GPT disk carries a protective MBR and no `0xDA` entry. The laptop's SATA SSD is GPT (Windows <drive>:/D:, then the SYNTHYRION partitions
//! `SYNTHYRIONBOOT` p6 and `SYNTHYRIONOS` p7). The storage driver domain is given exactly the sector ranges this module returns -- the kernel reads the table through the driver's
//! metadata window, asks THIS module, and writes the answer into the driver's policy page; everything else on the disk is refused by name at the driver.
//!
//! The rules are deliberately narrow, and every one is a refusal a host test drives:
//!
//! * the primary header must carry `EFI PART`, a sane size, a header CRC32 that verifies with the CRC field zeroed, and 128-byte entries (the only size in use);
//! * the entry array must verify against the header's CRC32 -- a table that does not is not read at all;
//! * a partition is SYNTHYRION's only if its NAME is exactly `SYNTHYRIONBOOT` or `SYNTHYRIONOS` (UTF-16LE, NUL-terminated or full width) -- the names the installer gave them. A
//!   Windows partition cannot be named that by accident, and a planted one is caught by the next rules;
//! * exactly ONE of each. Two `SYNTHYRIONOS` is `Ambiguous`, not "the first one";
//! * each lies inside the header's usable range and inside the disk, is non-empty, and overlaps NO other used entry (an SYNTHYRION partition that overlapped a Windows one
//!   would make "writable" mean "Windows data");
//! * 512-byte sectors only (the caller passes the disk's sector count in them).
//!
//! What this does NOT do, stated: it does not verify the BACKUP table, and it does not look inside either partition (that is `synthyrion_fs::mount::locate_region`'s job).

use crate::partition::Region;

pub const SECTOR: usize = 512;
/// Entries are 128 bytes on every GPT in use; anything else is refused rather than guessed at.
pub const ENTRY_SIZE: usize = 128;
/// Most entries read: 256 x 128 B = 64 sectors. A header that declares more is refused.
pub const MAX_ENTRIES: u32 = 256;
pub const NAME_BOOT: &str = "SYNTHYRIONBOOT";
pub const NAME_OS: &str = "SYNTHYRIONOS";

/// Why a table was refused. The label is what the serial line carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GptErr {
    NoSignature,
    BadHeaderSize,
    BadHeaderCrc,
    BadEntrySize,
    TooManyEntries,
    BadEntriesCrc,
    ShortBuffer,
    BadGeometry,
    /// No partition named `SYNTHYRIONBOOT`.
    NoSynthyrionBoot,
    /// No partition named `SYNTHYRIONOS`.
    NoSynthyrionOs,
    /// More than one partition carries one of the names.
    Ambiguous,
    /// An SYNTHYRION partition overlaps another used entry.
    Overlap,
    /// An SYNTHYRION partition lies outside the usable range or the disk, or is empty.
    OutOfRange,
}

impl GptErr {
    pub fn label(self) -> &'static str {
        match self {
            GptErr::NoSignature => "gpt-no-signature",
            GptErr::BadHeaderSize => "gpt-bad-header-size",
            GptErr::BadHeaderCrc => "gpt-bad-header-crc",
            GptErr::BadEntrySize => "gpt-bad-entry-size",
            GptErr::TooManyEntries => "gpt-too-many-entries",
            GptErr::BadEntriesCrc => "gpt-bad-entries-crc",
            GptErr::ShortBuffer => "gpt-short-buffer",
            GptErr::BadGeometry => "gpt-bad-geometry",
            GptErr::NoSynthyrionBoot => "gpt-no-syntboot",
            GptErr::NoSynthyrionOs => "gpt-no-syntos",
            GptErr::Ambiguous => "gpt-ambiguous-synt-partition",
            GptErr::Overlap => "gpt-synt-partition-overlaps-another",
            GptErr::OutOfRange => "gpt-synt-partition-out-of-range",
        }
    }
}

/// CRC-32 (IEEE 802.3, reflected, init and final xor 0xFFFFFFFF): the checksum GPT uses.
pub fn crc32(data: &[u8]) -> u32 {
    let mut c = 0xFFFF_FFFFu32;
    for &b in data {
        c ^= u32::from(b);
        for _ in 0..8 {
            c = if c & 1 != 0 { (c >> 1) ^ 0xEDB8_8320 } else { c >> 1 };
        }
    }
    !c
}

/// The fields of the primary header this module uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub first_usable: u64,
    pub last_usable: u64,
    pub entries_lba: u64,
    pub num_entries: u32,
    pub entries_crc: u32,
}

impl Header {
    /// Bytes of entry array to read (a whole number of sectors).
    pub fn entries_bytes(&self) -> usize {
        (self.num_entries as usize * ENTRY_SIZE).div_ceil(SECTOR) * SECTOR
    }
}

fn u32le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u64le(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

/// Parse LBA 1. `disk_sectors` bounds the usable range.
pub fn parse_header(sector1: &[u8], disk_sectors: u64) -> Result<Header, GptErr> {
    if sector1.len() < SECTOR {
        return Err(GptErr::ShortBuffer);
    }
    if &sector1[0..8] != b"EFI PART" {
        return Err(GptErr::NoSignature);
    }
    let hsize = u32le(sector1, 12) as usize;
    if !(92..=SECTOR).contains(&hsize) {
        return Err(GptErr::BadHeaderSize);
    }
    let stored = u32le(sector1, 16);
    let mut h = [0u8; SECTOR];
    h[..hsize].copy_from_slice(&sector1[..hsize]);
    h[16..20].fill(0);
    if crc32(&h[..hsize]) != stored {
        return Err(GptErr::BadHeaderCrc);
    }
    let hdr = Header {
        first_usable: u64le(sector1, 40),
        last_usable: u64le(sector1, 48),
        entries_lba: u64le(sector1, 72),
        num_entries: u32le(sector1, 80),
        entries_crc: u32le(sector1, 88),
    };
    if u32le(sector1, 84) as usize != ENTRY_SIZE {
        return Err(GptErr::BadEntrySize);
    }
    if hdr.num_entries == 0 || hdr.num_entries > MAX_ENTRIES {
        return Err(GptErr::TooManyEntries);
    }
    if hdr.first_usable > hdr.last_usable || hdr.last_usable >= disk_sectors || hdr.entries_lba < 2 || hdr.entries_lba + (hdr.entries_bytes() / SECTOR) as u64 > hdr.first_usable {
        return Err(GptErr::BadGeometry);
    }
    Ok(hdr)
}

/// One used entry: its type GUID is non-zero; `[start, end]` inclusive; the name as UTF-16 code units.
struct Entry {
    start: u64,
    end: u64,
    name: [u16; 36],
}

fn entry_at(arr: &[u8], i: usize) -> Option<Entry> {
    let e = &arr[i * ENTRY_SIZE..(i + 1) * ENTRY_SIZE];
    if e[..16].iter().all(|&b| b == 0) {
        return None;
    }
    let mut name = [0u16; 36];
    for (k, n) in name.iter_mut().enumerate() {
        *n = u16::from_le_bytes([e[56 + 2 * k], e[57 + 2 * k]]);
    }
    Some(Entry { start: u64le(e, 32), end: u64le(e, 40), name })
}

fn name_is(e: &Entry, want: &str) -> bool {
    let n = e.name.iter().position(|&u| u == 0).unwrap_or(36);
    let mut it = want.encode_utf16();
    e.name[..n].iter().all(|&u| it.next() == Some(u)) && it.next().is_none()
}

/// The two SYNTHYRION partitions of a verified table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthyrionParts {
    /// `SYNTHYRIONBOOT` (FAT32, holds the loader).
    pub boot: Region,
    /// `SYNTHYRIONOS` (raw, SYNTHYRIONFS lives here).
    pub os: Region,
}

/// Verify the entry array against the header and return the SYNTHYRION partitions, or the name of the refusal.
pub fn find_synthyrion(h: &Header, entries: &[u8], disk_sectors: u64) -> Result<SynthyrionParts, GptErr> {
    let n = h.num_entries as usize;
    if entries.len() < n * ENTRY_SIZE {
        return Err(GptErr::ShortBuffer);
    }
    if crc32(&entries[..n * ENTRY_SIZE]) != h.entries_crc {
        return Err(GptErr::BadEntriesCrc);
    }
    let mut boot: Option<usize> = None;
    let mut os: Option<usize> = None;
    for i in 0..n {
        let Some(e) = entry_at(entries, i) else { continue };
        if name_is(&e, NAME_BOOT)
            && boot.replace(i).is_some() {
                return Err(GptErr::Ambiguous);
            }
        if name_is(&e, NAME_OS)
            && os.replace(i).is_some() {
                return Err(GptErr::Ambiguous);
            }
    }
    let (bi, oi) = (boot.ok_or(GptErr::NoSynthyrionBoot)?, os.ok_or(GptErr::NoSynthyrionOs)?);
    let region = |i: usize| -> Result<Region, GptErr> {
        let e = entry_at(entries, i).ok_or(GptErr::OutOfRange)?;
        if e.end < e.start || e.start < h.first_usable || e.end > h.last_usable || e.end >= disk_sectors {
            return Err(GptErr::OutOfRange);
        }
        Ok(Region { start: e.start, count: e.end - e.start + 1 })
    };
    let (rb, ro) = (region(bi)?, region(oi)?);
    // an SYNTHYRION partition must overlap NO other used entry (including the other SYNTHYRION one)
    for mine in [bi, oi] {
        let m = entry_at(entries, mine).ok_or(GptErr::OutOfRange)?;
        for j in 0..n {
            if j == mine {
                continue;
            }
            let Some(o) = entry_at(entries, j) else { continue };
            if o.start <= m.end && m.start <= o.end {
                return Err(GptErr::Overlap);
            }
        }
    }
    Ok(SynthyrionParts { boot: rb, os: ro })
}

/// Is `[lba, lba+count)` wholly inside one of `regions`? (The policy question, on the host so it can be driven both ways.)
pub fn inside_any(regions: &[Region], lba: u64, count: u64) -> bool {
    count != 0 && regions.iter().any(|r| lba >= r.start && lba.checked_add(count).is_some_and(|e| e <= r.start.saturating_add(r.count)))
}
