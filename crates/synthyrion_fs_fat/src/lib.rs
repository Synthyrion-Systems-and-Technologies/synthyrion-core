// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — FAT32 parser (`synthyrion_fs_fat`).
//!
//! A READ-ONLY FAT32 parser: given `&[u8]` slices (a boot sector, a slice of the FAT region, a 32-byte
//! directory record) it decodes the on-disk structures so a filesystem driver can navigate the volume.
//! It performs pure, safe, little-endian byte-parsing only — every multi-byte read is bounds-checked and
//! decoded with `u16::from_le_bytes` / `u32::from_le_bytes`. There is NO disk I/O here (that belongs to
//! `drv_blk` / `synthyrion_blockio`) and NO writing; nothing here touches bytes it did not receive as a slice.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::vec::Vec;

pub mod fat16_root;

/// A parsed FAT32 firmware parameter block — the geometry fields the driver needs to locate the FAT and
/// the data region. Extracted from the 512-byte boot sector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bpb {
    /// Bytes per logical sector (`@0x0B`, u16).
    pub bytes_per_sector: u16,
    /// Sectors per allocation cluster (`@0x0D`, u8).
    pub sectors_per_cluster: u8,
    /// Number of reserved sectors before the first FAT (`@0x0E`, u16).
    pub reserved_sector_count: u16,
    /// Number of FAT copies (`@0x10`, u8).
    pub num_fats: u8,
    /// Total sectors in the volume, 32-bit field (`@0x20`, u32).
    pub total_sectors_32: u32,
    /// Sectors occupied by one FAT (`@0x24`, u32).
    pub fat_size_32: u32,
    /// First cluster of the root directory (`@0x2C`, u32; usually 2).
    pub root_cluster: u32,
}

impl Bpb {
    /// Parse a FAT32 BPB from a boot sector.
    ///
    /// Returns `None` if the slice is shorter than 512 bytes, or if either `bytes_per_sector` or
    /// `sectors_per_cluster` is zero — both make the derived geometry meaningless.
    ///
    /// **`sectors_per_cluster == 0` was accepted here and rejected by `synthyrion_storage::read_file`**, so
    /// the two readers disagreed about the same bytes, which is the one thing "two readers, one truth"
    /// says cannot happen. With a zero cluster size, [`first_sector_of_cluster`](Self::first_sector_of_cluster)
    /// multiplies the cluster index by zero and every cluster collapses onto
    /// [`first_data_sector`](Self::first_data_sector): a chain of any length reads the same sector over
    /// and over. Refusing at the parser is what makes the two readers agree, and it is the right layer
    /// — a geometry this degenerate has no correct interpretation to pass downstream.
    pub fn parse(sector: &[u8]) -> Option<Bpb> {
        if sector.len() < 512 {
            return None;
        }
        let bytes_per_sector = read_u16(sector, 0x0B)?;
        if bytes_per_sector == 0 {
            return None;
        }
        if sector[0x0D] == 0 {
            return None;
        }
        Some(Bpb {
            bytes_per_sector,
            sectors_per_cluster: sector[0x0D],
            reserved_sector_count: read_u16(sector, 0x0E)?,
            num_fats: sector[0x10],
            total_sectors_32: read_u32(sector, 0x20)?,
            fat_size_32: read_u32(sector, 0x24)?,
            root_cluster: read_u32(sector, 0x2C)?,
        })
    }

    /// First sector of the data region: `reserved_sector_count + num_fats * fat_size_32`. Saturating so a
    /// malformed BPB (huge `num_fats`/`fat_size_32`) yields an out-of-range sector the bounded read then
    /// rejects, rather than overflowing and panicking — a garbage disk must fail closed, never crash.
    pub fn first_data_sector(&self) -> u32 {
        (self.reserved_sector_count as u32)
            .saturating_add((self.num_fats as u32).saturating_mul(self.fat_size_32))
    }

    /// The sector at which cluster `n`'s data begins. Clusters number from 2, so cluster 2 maps to
    /// [`first_data_sector`](Self::first_data_sector). Saturating for the same fail-closed reason.
    pub fn first_sector_of_cluster(&self, n: u32) -> u32 {
        self.first_data_sector()
            .saturating_add(n.saturating_sub(2).saturating_mul(self.sectors_per_cluster as u32))
    }

    /// The sector at which the first FAT begins (`reserved_sector_count`).
    pub fn fat_start_sector(&self) -> u32 {
        self.reserved_sector_count as u32
    }
}

/// A decoded FAT32 table entry — where the cluster chain goes next, or why it stops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FatEntry {
    /// Chain continues at this cluster number.
    Next(u32),
    /// End-of-chain marker (masked value `>= 0x0FFF_FFF8`).
    EndOfChain,
    /// Free cluster (value 0).
    Free,
    /// Bad cluster marker (`0x0FFF_FFF7`).
    Bad,
    /// **A reserved table slot that is not a cluster number** — masked value `1`.
    ///
    /// Without this variant it decoded as `Next(1)`: a chain continuing at a cluster that does not
    /// exist, because FAT32 data clusters are numbered from 2 and cluster 1 is not addressable at all.
    /// A walker following `Next(1)` reads whatever the geometry maps there. Naming the slot is what
    /// lets a caller refuse it.
    Reserved,
}

/// Read the FAT32 entry for `cluster` from a slice covering the FAT region.
///
/// The entry is the little-endian `u32` at byte offset `cluster * 4`, masked to its low 28 bits
/// (`& 0x0FFF_FFFF`) since the top four bits are reserved. Returns `None` if that offset lies past the
/// end of `fat`.
pub fn next_cluster(fat: &[u8], cluster: u32) -> Option<FatEntry> {
    let off = (cluster as usize).checked_mul(4)?;
    let raw = read_u32(fat, off)?;
    let value = raw & 0x0FFF_FFFF;
    Some(if value == 0 {
        FatEntry::Free
    } else if value == 0x0FFF_FFF7 {
        FatEntry::Bad
    } else if value >= 0x0FFF_FFF8 {
        FatEntry::EndOfChain
    } else if value == 1 {
        // Not a cluster number. FAT32 data clusters are numbered from 2, so entry 1 addresses nothing;
        // it previously fell through to `Next(1)` — a chain continuing at a cluster that does not
        // exist, which a walker would follow into whatever the geometry maps there.
        FatEntry::Reserved
    } else {
        FatEntry::Next(value)
    })
}

/// Attribute bit: read-only.
pub const ATTR_READ_ONLY: u8 = 0x01;
/// Attribute bit: hidden.
pub const ATTR_HIDDEN: u8 = 0x02;
/// Attribute bit: system.
pub const ATTR_SYSTEM: u8 = 0x04;
/// Attribute bit: volume id.
pub const ATTR_VOLUME_ID: u8 = 0x08;
/// Attribute bit: subdirectory.
pub const ATTR_DIRECTORY: u8 = 0x10;
/// Attribute bit: archive.
pub const ATTR_ARCHIVE: u8 = 0x20;
/// A long-file-name entry has the low four attribute bits all set.
pub const ATTR_LFN: u8 = ATTR_READ_ONLY | ATTR_HIDDEN | ATTR_SYSTEM | ATTR_VOLUME_ID;

/// A parsed 32-byte FAT directory entry (short-name / "8.3" form).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirEntry {
    /// The 11-byte packed 8.3 name (8 name bytes + 3 extension bytes, space-padded).
    pub name: [u8; 11],
    /// Attribute byte (`@0x0B`).
    pub attr: u8,
    /// Starting cluster: high word `@0x14`, low word `@0x1A`.
    pub first_cluster: u32,
    /// File size in bytes (`@0x1C`, u32).
    pub size: u32,
}

impl DirEntry {
    /// Parse a directory entry from a 32-byte record. Returns `None` if the slice is shorter than 32.
    pub fn parse(entry: &[u8]) -> Option<DirEntry> {
        if entry.len() < 32 {
            return None;
        }
        let mut name = [0u8; 11];
        name.copy_from_slice(&entry[0..11]);
        let high = read_u16(entry, 0x14)? as u32;
        let low = read_u16(entry, 0x1A)? as u32;
        Some(DirEntry {
            name,
            attr: entry[0x0B],
            first_cluster: (high << 16) | low,
            size: read_u32(entry, 0x1C)?,
        })
    }

    /// True when this entry describes a subdirectory (`ATTR_DIRECTORY`).
    pub fn is_dir(&self) -> bool {
        self.attr & ATTR_DIRECTORY != 0
    }

    /// True when this entry is part of a long-file-name set (low four attr bits all set).
    pub fn is_lfn(&self) -> bool {
        self.attr & 0x0F == ATTR_LFN
    }

    /// True when this slot is free: never used (`name[0] == 0x00`) or deleted (`name[0] == 0xE5`).
    pub fn is_free(&self) -> bool {
        self.name[0] == 0x00 || self.name[0] == 0xE5
    }
}

/// The byte range of cluster `n`'s data within the whole `image`, bounds-checked.
fn cluster_slice<'a>(image: &'a [u8], bpb: &Bpb, n: u32) -> Option<&'a [u8]> {
    let bps = bpb.bytes_per_sector as usize;
    let start = (bpb.first_sector_of_cluster(n) as usize).checked_mul(bps)?;
    let len = (bpb.sectors_per_cluster as usize).checked_mul(bps)?;
    image.get(start..start.checked_add(len)?)
}

/// The FAT region as a slice (for [`next_cluster`]), bounds-checked.
fn fat_slice<'a>(image: &'a [u8], bpb: &Bpb) -> Option<&'a [u8]> {
    let bps = bpb.bytes_per_sector as usize;
    let start = (bpb.fat_start_sector() as usize).checked_mul(bps)?;
    let len = (bpb.fat_size_32 as usize).checked_mul(bps)?;
    image.get(start..start.checked_add(len)?)
}

/// Find a short-name (8.3) entry by its packed 11-byte `name` in the root directory, walking the root's
/// cluster chain. Returns `None` at end-of-directory (`0x00` slot) or if the chain ends without a match.
fn find_in_root(image: &[u8], bpb: &Bpb, fat: &[u8], name: &[u8; 11]) -> Option<DirEntry> {
    let mut cluster = bpb.root_cluster;
    // The same cycle bound `read_file` carries, for the same reason and derived the same way — from
    // the FAT slice that exists, not from the declared size. A cyclic ROOT chain is the quieter of the
    // two hangs: this loop allocates nothing, so it does not show up as memory pressure the way a
    // cyclic file chain does. It simply never returns, and `read_file` consults the directory before
    // it ever looks at the file, so this is reached first.
    let mut steps = (fat.len() / 4) as u64;
    loop {
        steps = steps.checked_sub(1)?;
        let dir = cluster_slice(image, bpb, cluster)?;
        for rec in dir.chunks_exact(32) {
            if rec[0] == 0x00 {
                return None; // end of directory — the name is not present
            }
            let de = match DirEntry::parse(rec) {
                Some(d) => d,
                None => continue,
            };
            if de.is_free() || de.is_lfn() {
                continue;
            }
            if &de.name == name {
                return Some(de);
            }
        }
        match next_cluster(fat, cluster)? {
            FatEntry::Next(n) => cluster = n,
            _ => return None,
        }
    }
}

/// Read a whole file from the FAT32 **root directory** by its packed 8.3 `name_8_3` (e.g. `b"HELLO   TXT"`):
/// locate its directory entry, follow the cluster chain gathering data, and truncate to the recorded size.
/// Returns the file's bytes, or `None` if the image is malformed or no such root file exists. Read-only.
pub fn read_file(image: &[u8], name_8_3: &[u8; 11]) -> Option<Vec<u8>> {
    let bpb = Bpb::parse(image.get(0..512)?)?;
    let fat = fat_slice(image, &bpb)?;
    let entry = find_in_root(image, &bpb, fat, name_8_3)?;
    let mut out = Vec::new();
    let mut cluster = entry.first_cluster;
    if cluster < 2 {
        return Some(out); // zero-length file: no data cluster allocated
    }
    // A CYCLE BOUND. A chain can visit at most as many clusters as the FAT has entries; anything
    // longer has revisited one, which means the table is cyclic and this walk would never terminate.
    // Without this, a cyclic chain grew `out` until the allocator gave up — `synthyrion_storage::read_file`
    // has carried the same bound all along, so the pair disagreed about whether such an image is
    // readable at all, and one half of the pair could not even answer.
    // Derived from the FAT slice actually present, not from the declared `fat_size_32`: a malformed
    // image can declare an enormous FAT, and a bound taken from the claim rather than the bytes is a
    // bound an attacker chooses. `fat.len() / 4` is the number of entries that exist, which is the
    // most clusters any chain can visit without repeating one.
    // AN OUTPUT BOUND, BESIDE THE STEP BOUND. The cycle bound below stops the WALK; it does not stop
    // the ALLOCATION, and those are two different claims. A cyclic chain is refused correctly and
    // spends the whole step budget growing `out` first: measured on this crate at HEAD, a 33,280-byte
    // image drove 12,582,912 bytes of peak allocation (378x), a 57,856-byte image drove 50,331,648
    // (870x), and a 156,160-byte image drove 201,326,592 (1,289x) — superlinear, because the cost is
    // (FAT entries x cluster bytes) while the image need only carry the FAT. Every one of those bytes
    // was spent on a file whose directory entry declared 64. On bare metal that is a dead machine
    // from a mounted USB stick, and `read_file` returned the correct `None` each time.
    //
    // The bound is the two facts already in hand: a file cannot hold more than the size its directory
    // entry declares — `out.truncate(entry.size)` below discards the rest anyway — and it cannot hold
    // more bytes than the whole volume. `truncate` keeps the PREFIX, so for every image whose declared
    // size fits in the volume the returned bytes are bit-for-bit what they were. The only path whose
    // answer changes is a directory entry claiming a file larger than the entire volume, where the old
    // code returned bytes it had manufactured by re-reading the same clusters.
    //
    // `synthyrion_storage::read_file` carries the identical bound, derived the same way, because "two
    // readers, one truth" is the property that pair exists to hold.
    let cap = (entry.size as usize).min(image.len());
    let mut steps = (fat.len() / 4) as u64;
    loop {
        steps = steps.checked_sub(1)?;
        // The cluster is still VALIDATED every step — this is a bound on what is kept, never on what
        // is checked. Dropping the read would turn a corrupt-volume `None` into a silent success.
        let chunk = cluster_slice(image, &bpb, cluster)?;
        if out.len() < cap {
            out.extend_from_slice(chunk);
        }
        match next_cluster(fat, cluster)? {
            FatEntry::Next(n) => cluster = n,
            // ONLY the end-of-chain marker is a successful end. `Free`, `Bad` and `Reserved` mean the
            // chain runs into a cluster that is not part of this file, which is a CORRUPT volume, not a
            // finished read — so the bytes gathered so far are a truncated file being returned as a
            // whole one.
            //
            // These three used to `break` alongside `EndOfChain`, returning `Some(partial)`. That made
            // this reader disagree with `synthyrion_storage::read_file`, which returns `FatError::BadChain`
            // for exactly the same image — and "two readers, one truth" is the property the pair exists
            // to hold. Refuted by `synthyrion_storage`'s S1 differential proof, counterexample a chain of
            // entries pointing at cluster 0.
            FatEntry::EndOfChain => break,
            FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return None,
        }
    }
    out.truncate(entry.size as usize);
    Some(out)
}

/// Read a little-endian `u16` at `off`, bounds-checked; `None` if it would run past the slice.
fn read_u16(bytes: &[u8], off: usize) -> Option<u16> {
    let end = off.checked_add(2)?;
    let s = bytes.get(off..end)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

/// Read a little-endian `u32` at `off`, bounds-checked; `None` if it would run past the slice.
fn read_u32(bytes: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    let s = bytes.get(off..end)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a 512-byte boot sector with the requested BPB fields set.
    fn make_bpb_sector() -> [u8; 512] {
        let mut s = [0u8; 512];
        s[0x0B..0x0D].copy_from_slice(&512u16.to_le_bytes()); // bytes_per_sector
        s[0x0D] = 8; // sectors_per_cluster
        s[0x0E..0x10].copy_from_slice(&32u16.to_le_bytes()); // reserved_sector_count
        s[0x10] = 2; // num_fats
        s[0x20..0x24].copy_from_slice(&100_000u32.to_le_bytes()); // total_sectors_32
        s[0x24..0x28].copy_from_slice(&1000u32.to_le_bytes()); // fat_size_32
        s[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes()); // root_cluster
        s
    }

    /// Build a tiny but VALID 4-sector FAT32 image: sector0=BPB, sector1=FAT, sector2=root dir (cluster 2),
    /// sector3=file data (cluster 3). One root file `HELLO   TXT` -> cluster 3 holding `content`.
    fn make_tiny_image(name: &[u8; 11], content: &[u8]) -> Vec<u8> {
        let mut img = alloc::vec![0u8; 512 * 4];
        // BPB: 512 B/sector, 1 sector/cluster, 1 reserved, 1 FAT of 1 sector, root at cluster 2.
        img[0x0B..0x0D].copy_from_slice(&512u16.to_le_bytes());
        img[0x0D] = 1;
        img[0x0E..0x10].copy_from_slice(&1u16.to_le_bytes());
        img[0x10] = 1;
        img[0x20..0x24].copy_from_slice(&4u32.to_le_bytes());
        img[0x24..0x28].copy_from_slice(&1u32.to_le_bytes());
        img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());
        // first_data_sector = reserved(1) + fats(1)*fat_size(1) = 2, so cluster2->sector2, cluster3->sector3.
        // FAT (sector 1 @ 512): cluster 2 (root) and cluster 3 (file) both end-of-chain.
        let fat = 512;
        img[fat + 8..fat + 12].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes()); // entry 2
        img[fat + 12..fat + 16].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes()); // entry 3
        // Root dir (sector 2 @ 1024): one 8.3 entry naming the file, first cluster 3, size = content.len().
        let root = 1024;
        img[root..root + 11].copy_from_slice(name);
        img[root + 0x0B] = ATTR_ARCHIVE;
        img[root + 0x14..root + 0x16].copy_from_slice(&0u16.to_le_bytes()); // cluster high
        img[root + 0x1A..root + 0x1C].copy_from_slice(&3u16.to_le_bytes()); // cluster low
        img[root + 0x1C..root + 0x20].copy_from_slice(&(content.len() as u32).to_le_bytes());
        // File data (sector 3 @ 1536).
        img[1536..1536 + content.len()].copy_from_slice(content);
        img
    }

    #[test]
    fn read_file_end_to_end() {
        let content = b"hello from a real FAT32 volume";
        let img = make_tiny_image(b"HELLO   TXT", content);
        // the file reads back byte-for-byte, truncated to its recorded size
        assert_eq!(read_file(&img, b"HELLO   TXT").unwrap(), content);
        // a name not in the root directory is None
        assert_eq!(read_file(&img, b"NOPE    TXT"), None);
    }

    #[test]
    fn bpb_parses_and_derives_geometry() {
        let sector = make_bpb_sector();
        let bpb = Bpb::parse(&sector).expect("valid BPB must parse");
        assert_eq!(bpb.bytes_per_sector, 512);
        assert_eq!(bpb.sectors_per_cluster, 8);
        assert_eq!(bpb.reserved_sector_count, 32);
        assert_eq!(bpb.num_fats, 2);
        assert_eq!(bpb.total_sectors_32, 100_000);
        assert_eq!(bpb.fat_size_32, 1000);
        assert_eq!(bpb.root_cluster, 2);

        // first_data_sector = 32 + 2 * 1000 = 2032
        assert_eq!(bpb.first_data_sector(), 2032);
        assert_eq!(bpb.first_sector_of_cluster(2), 2032);
        assert_eq!(bpb.first_sector_of_cluster(3), 2040);
        assert_eq!(bpb.fat_start_sector(), 32);
    }

    #[test]
    fn bpb_short_slice_is_none() {
        let short = [0u8; 511];
        assert_eq!(Bpb::parse(&short), None);
    }

    #[test]
    fn bpb_zero_bytes_per_sector_is_none() {
        let mut sector = make_bpb_sector();
        sector[0x0B..0x0D].copy_from_slice(&0u16.to_le_bytes());
        assert_eq!(Bpb::parse(&sector), None);
    }

    #[test]
    fn fat_entries_decode_with_masking() {
        // Cluster 0 -> Next(5); 1 -> EndOfChain (top nibble set, still >= 0x0FFFFFF8 after mask);
        // 2 -> Free; 3 -> Bad.
        let mut fat = [0u8; 16];
        fat[0..4].copy_from_slice(&0x0000_0005u32.to_le_bytes()); // Next(5)
        fat[4..8].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes()); // masks to 0x0FFFFFFF -> EndOfChain
        fat[8..12].copy_from_slice(&0x0000_0000u32.to_le_bytes()); // Free
        // High nibble is reserved and must be masked off: 0xF000_0005 -> 0x0000_0005 == Next(5).
        fat[12..16].copy_from_slice(&0xF000_0005u32.to_le_bytes());

        assert_eq!(next_cluster(&fat, 3), Some(FatEntry::Next(5)));
        assert_eq!(next_cluster(&fat, 0), Some(FatEntry::Next(5)));
        assert_eq!(next_cluster(&fat, 1), Some(FatEntry::EndOfChain));
        assert_eq!(next_cluster(&fat, 2), Some(FatEntry::Free));
    }

    #[test]
    fn fat_end_of_chain_and_bad_exact_values() {
        let mut fat = [0u8; 8];
        fat[0..4].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes()); // EndOfChain
        fat[4..8].copy_from_slice(&0x0FFF_FFF7u32.to_le_bytes()); // Bad
        assert_eq!(next_cluster(&fat, 0), Some(FatEntry::EndOfChain));
        assert_eq!(next_cluster(&fat, 1), Some(FatEntry::Bad));
    }

    #[test]
    fn fat_offset_past_end_is_none() {
        let fat = [0u8; 8]; // holds clusters 0 and 1 only
        assert_eq!(next_cluster(&fat, 2), None); // offset 8..12 out of bounds
    }

    /// Build a 32-byte short-name directory entry.
    fn make_dir_entry(name0: u8, attr: u8, first_cluster: u32, size: u32) -> [u8; 32] {
        let mut e = [0u8; 32];
        e[0] = name0;
        for b in e.iter_mut().take(11).skip(1) {
            *b = b' ';
        }
        e[0x0B] = attr;
        let high = (first_cluster >> 16) as u16;
        let low = (first_cluster & 0xFFFF) as u16;
        e[0x14..0x16].copy_from_slice(&high.to_le_bytes());
        e[0x1A..0x1C].copy_from_slice(&low.to_le_bytes());
        e[0x1C..0x20].copy_from_slice(&size.to_le_bytes());
        e
    }

    #[test]
    fn dir_entry_archive_file_parses() {
        // first_cluster split across high(0x14)=0x0001 and low(0x1A)=0x2345 -> 0x0001_2345.
        let e = make_dir_entry(b'A', ATTR_ARCHIVE, 0x0001_2345, 4096);
        let d = DirEntry::parse(&e).expect("32-byte entry must parse");
        assert_eq!(d.attr, ATTR_ARCHIVE);
        assert_eq!(d.first_cluster, 0x0001_2345);
        assert_eq!(d.size, 4096);
        assert_eq!(d.name[0], b'A');
        assert!(!d.is_dir());
        assert!(!d.is_lfn());
        assert!(!d.is_free());
    }

    #[test]
    fn dir_entry_directory_flag() {
        let e = make_dir_entry(b'D', ATTR_DIRECTORY, 7, 0);
        let d = DirEntry::parse(&e).unwrap();
        assert!(d.is_dir());
        assert_eq!(d.first_cluster, 7);
    }

    #[test]
    fn dir_entry_deleted_is_free() {
        let e = make_dir_entry(0xE5, ATTR_ARCHIVE, 3, 10);
        let d = DirEntry::parse(&e).unwrap();
        assert!(d.is_free());
    }

    #[test]
    fn dir_entry_lfn_detected() {
        let e = make_dir_entry(b'X', ATTR_LFN, 0, 0);
        let d = DirEntry::parse(&e).unwrap();
        assert!(d.is_lfn());
    }

    #[test]
    fn dir_entry_short_slice_is_none() {
        let short = [0u8; 31];
        assert_eq!(DirEntry::parse(&short), None);
    }
}
