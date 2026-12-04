// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A volume's sealed history: every name it has committed, kept where the root directory is not.**
//!
//! # The defect this closes, measured 2026-09-13 (lane KERNEL5)
//!
//! `tests/torn_sector.rs` zeroed the one sector T42's commit rewrites -- the root directory's -- at every cut
//! of the kernel's write path. The entry vanished, [`crate::read_file`] answered [`FatError::NotFound`], and
//! the kernel's decision table reads `NotFound` as a volume that never held the file:
//!
//! * T42 / T43 restart the boot count at 1 (4 of 32 settled media: a SILENTLY WRONG record);
//! * T37 enrols a NEW node identity, discarding the one every peer knows;
//! * T29 FORMATS the volume, destroying both of the above.
//!
//! "Never written" and "written, now gone" were the same answer. A damaged volume was read as a fresh one.
//!
//! # The design, and why this one
//!
//! A record of the NAMES the volume has ever committed -- not their clusters, not their content -- sealed with
//! [`crate::record`] (SHA-512 over a domain-separated frame, domain [`DOMAIN`]), one whole sector, in TWO
//! copies: the last two reserved sectors of the volume. Reserved sectors are not the root directory, not the
//! FAT and not file data, so no write this crate makes to a file lands on them.
//!
//! * **Names only, and monotonic.** A name is added once and never removed (this crate has no delete). The
//!   history therefore never has to follow a commit, so T42's per-boot replace writes it ZERO times in the
//!   steady state and its one-sector atomic commit stays one sector.
//! * **Written AFTER the create it records is durable** (the create's own flush has returned). A power cut
//!   in between leaves the file present and the name unrecorded; the next create or replace through this
//!   module adopts every live name. The other order would record a name whose entry never landed, and every
//!   later boot would refuse a volume that was merely interrupted.
//! * **Two copies, written in sequence with a flush between.** A cut or a torn/zeroed/unreadable write hits
//!   at most the copy in flight; the other still holds every name recorded before it.
//!
//! Rejected, and why:
//!
//! * **A sealed second copy of the directory entry (the commit information).** It changes on every commit, so
//!   the commit becomes two sector writes. After a cut between them the copies disagree, and the reader must
//!   either refuse (a routine power cut ends persistence) or trust one copy (and the protection is gone).
//! * **Inferring history from the FAT** (clusters in use that no entry reaches). A cut before a FIRST create
//!   leaves exactly that shape on a volume that never held the file, so a legitimate first boot would refuse.
//! * **One "initialised" flag.** On T42's volume T29 and T37 have written their files before T42 ever runs,
//!   so the flag is set on the boot where BOOTLOG.BIN legitimately does not exist yet. It cannot tell "not
//!   yet created" from "vanished".
//!
//! # Reading it
//!
//! Each copy is ABSENT (the sector is all zero), VALID (it opens under [`DOMAIN`], its payload is well formed
//! and everything after the frame is zero), or DAMAGED (anything else, or the sector did not read).
//!
//! | copies | history | why |
//! |---|---|---|
//! | both absent | none -- `NotFound` means never written, as before | nothing was ever recorded |
//! | one or two valid | the UNION of the valid copies' names | every recorded name was committed first |
//! | absent + damaged | none, marked stale | one fault: the FIRST history write was in flight (the copies are written in order, so a copy that was ever written sits beside a valid one) |
//! | damaged + damaged | [`FatError::HistoryUnreadable`] -- REFUSED | evidence of prior state that cannot be read |
//!
//! # The decision this module makes, and the kernel acts on
//!
//! [`read_file`] turns `NotFound` into [`FatError::RecordMissing`] when the history names ANY file the root
//! directory no longer has -- the zeroed root sector loses every entry in it, so the damage shows on whichever
//! file a caller asks for. [`write_file`], [`replace_file`] and [`reclaim_orphans`] refuse such a volume
//! before their first write: a create into a directory that lost entries, or a reclaim that would free the
//! clusters of files the directory forgot, turns detected damage into destroyed evidence. The history-blind
//! functions in the crate root refuse [`FatError::HistoryUnverified`] on any volume that carries a history,
//! because they cannot verify it and so cannot know.
//!
//! # Limits, stated
//!
//! * **Integrity, not authenticity** -- the digest is unkeyed, exactly as [`crate::record`] says. Anyone who
//!   can write the disk can write a history.
//! * **Two faults defeat it.** The root sector lost AND both history copies zeroed reads `NotFound`, as before.
//! * **Detection, not recovery.** A volume that lost its root sector is REFUSED on every boot. This crate
//!   does not rebuild a directory; what to do with such a disk is an operator decision.
//! * **Legacy volumes** (written before this module) carry no history until their first create or replace
//!   through this module, and until then behave exactly as before.
//! * **Layout.** A volume whose reserved region cannot hold both copies clear of the boot sector, FSInfo and
//!   the backup boot sectors, or whose sector is not 512 bytes, is [`FatError::HistoryUnsupported`]. Every
//!   volume this tree formats ([`crate::fat32_blank_image`]: 32 reserved sectors) holds it.

use alloc::vec;
use alloc::vec::Vec;

use synthyrion_fs_fat::Bpb;

use crate::record::{self, Sha512};
use crate::{read_run, BlockDevice, FatError, ReclaimError, ReclaimReport, ReplaceReport};

/// The history record's domain. Not stored; a record sealed for anything else does not open as a history.
pub const DOMAIN: &[u8] = b"synt-storage-history/v1";

/// The only sector size a history sector is defined for.
const SECTOR: usize = 512;

/// Most names one history holds: a count (2 bytes) and 11 bytes per name inside one sealed sector.
pub const MAX_NAMES: usize = (SECTOR - record::OVERHEAD - 2) / 11;

/// Fewest reserved sectors a volume must declare for the two copies to sit clear of sectors 0..8, where FAT32
/// puts its boot sector, FSInfo and backup boot sectors by convention.
pub const MIN_RESERVED: u16 = 16;

/// Where the two copies live: the last two reserved sectors, if the volume can hold them there without
/// touching the boot sector, the FSInfo sector the BPB names, or the three backup boot sectors it names.
fn volume_lbas(dev: &dyn BlockDevice, bpb: &Bpb, boot: &[u8]) -> Option<[u64; 2]> {
    if dev.sector_size() != SECTOR || bpb.bytes_per_sector as usize != SECTOR || bpb.reserved_sector_count < MIN_RESERVED {
        return None;
    }
    let r = bpb.reserved_sector_count as u64;
    let (a, b) = (r - 2, r - 1);
    if b >= dev.sector_count() {
        return None;
    }
    let fsinfo = u16::from_le_bytes([*boot.get(0x30)?, *boot.get(0x31)?]) as u64;
    let bk = u16::from_le_bytes([*boot.get(0x32)?, *boot.get(0x33)?]) as u64;
    if fsinfo == a || fsinfo == b || (bk != 0 && bk <= b && bk.saturating_add(2) >= a) {
        return None;
    }
    Some([a, b])
}

/// `true` if `dev`'s volume carries (or may carry) a history: a history sector is not all zero, or does not
/// read. The history-blind functions in the crate root refuse such a volume. No digest is needed to ask.
pub fn carried(dev: &dyn BlockDevice) -> bool {
    let Some(boot) = read_run(dev, 0, 1) else { return false };
    let Some(bpb) = Bpb::parse(&boot) else { return false };
    let Some(lbas) = volume_lbas(dev, &bpb, &boot) else { return false };
    lbas.iter().any(|&l| match read_run(dev, l, 1) {
        Some(s) => s.iter().any(|&x| x != 0),
        None => true,
    })
}

enum CopyState {
    Absent,
    Valid(Vec<[u8; 11]>),
    Damaged,
}

fn decode(sector: &[u8], sha: Sha512) -> CopyState {
    if sector.iter().all(|&b| b == 0) {
        return CopyState::Absent;
    }
    let Some(len) = sector.get(8..12) else { return CopyState::Damaged };
    let n = u32::from_le_bytes([len[0], len[1], len[2], len[3]]) as usize;
    let Some(end) = record::OVERHEAD.checked_add(n).filter(|&e| e <= sector.len()) else {
        return CopyState::Damaged;
    };
    if sector[end..].iter().any(|&b| b != 0) {
        return CopyState::Damaged;
    }
    let Ok(opened) = record::open(DOMAIN, &sector[..end], sha) else { return CopyState::Damaged };
    let p = opened.payload;
    let Some(count) = p.get(..2).map(|c| u16::from_le_bytes([c[0], c[1]]) as usize) else {
        return CopyState::Damaged;
    };
    if count > MAX_NAMES || p.len() != 2 + 11 * count {
        return CopyState::Damaged;
    }
    let mut names = Vec::with_capacity(count);
    for chunk in p[2..].chunks_exact(11) {
        let mut name = [0u8; 11];
        name.copy_from_slice(chunk);
        if name[0] == 0x00 || name[0] == 0xE5 || names.contains(&name) {
            return CopyState::Damaged; // no writer records a free slot's name, or one name twice
        }
        names.push(name);
    }
    CopyState::Valid(names)
}

/// What a volume's history holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct History {
    /// Every name recorded: the union of the valid copies.
    pub names: Vec<[u8; 11]>,
    /// No copy has ever been validly written: this volume has no history yet.
    pub absent: bool,
    /// The two copies are not both valid and identical (or not both absent). The next create or replace
    /// through this module rewrites both.
    pub stale: bool,
}

fn load_at(dev: &dyn BlockDevice, lbas: [u64; 2], sha: Sha512) -> Result<History, FatError> {
    let states = lbas.map(|l| match read_run(dev, l, 1) {
        Some(s) => decode(&s, sha),
        None => CopyState::Damaged,
    });
    let mut names: Vec<[u8; 11]> = Vec::new();
    let (mut valid, mut absent) = (0, 0);
    for st in &states {
        match st {
            CopyState::Valid(v) => {
                valid += 1;
                for n in v {
                    if !names.contains(n) {
                        names.push(*n);
                    }
                }
            }
            CopyState::Absent => absent += 1,
            CopyState::Damaged => {}
        }
    }
    if valid == 0 && absent == 0 {
        return Err(FatError::HistoryUnreadable);
    }
    let agree = match &states {
        [CopyState::Valid(a), CopyState::Valid(b)] => same_set(a, b),
        [CopyState::Absent, CopyState::Absent] => true,
        _ => false,
    };
    Ok(History { names, absent: valid == 0, stale: !agree })
}

fn same_set(a: &[[u8; 11]], b: &[[u8; 11]]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// Read `dev`'s history. [`FatError::HistoryUnsupported`] if the volume has no place for one.
pub fn load(dev: &dyn BlockDevice, sha: Sha512) -> Result<History, FatError> {
    let boot = read_run(dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    let lbas = volume_lbas(dev, &bpb, &boot).ok_or(FatError::HistoryUnsupported)?;
    load_at(dev, lbas, sha)
}

/// Seal `names` (sorted, so both copies and every rewrite are byte-identical for one set) and write copy A,
/// flush, copy B, flush.
fn store(dev: &mut dyn BlockDevice, lbas: [u64; 2], names: &[[u8; 11]], sha: Sha512) -> Result<(), FatError> {
    if names.len() > MAX_NAMES {
        return Err(FatError::HistoryFull);
    }
    let mut sorted = names.to_vec();
    sorted.sort_unstable();
    let mut payload = Vec::with_capacity(2 + 11 * sorted.len());
    payload.extend_from_slice(&(sorted.len() as u16).to_le_bytes());
    for n in &sorted {
        payload.extend_from_slice(n);
    }
    let rec = record::seal(DOMAIN, &payload, sha).map_err(|_| FatError::HistoryFull)?;
    let mut sector = vec![0u8; SECTOR];
    sector.get_mut(..rec.len()).ok_or(FatError::HistoryFull)?.copy_from_slice(&rec);
    for lba in lbas {
        if !dev.write_sector(lba, &sector) || !dev.flush() {
            return Err(FatError::DeviceRead);
        }
    }
    Ok(())
}

/// A volume this module may act on: its BPB, where its history lives, and the history -- which names no
/// file the directory has lost.
struct Checked {
    bpb: Bpb,
    lbas: [u64; 2],
    history: History,
}

fn check(dev: &dyn BlockDevice, sha: Sha512) -> Result<Checked, FatError> {
    let boot = read_run(dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    if bpb.sectors_per_cluster == 0 {
        return Err(FatError::BadBpb);
    }
    let lbas = volume_lbas(dev, &bpb, &boot).ok_or(FatError::HistoryUnsupported)?;
    let history = load_at(dev, lbas, sha)?;
    for name in &history.names {
        match crate::find_in_root(dev, &bpb, name) {
            Ok(_) => {}
            Err(FatError::NotFound) => return Err(FatError::RecordMissing),
            Err(e) => return Err(e),
        }
    }
    Ok(Checked { bpb, lbas, history })
}

/// The history's names together with every live root entry's (the adoption a legacy volume, or a create
/// whose history write was cut, needs).
fn with_live_names(dev: &dyn BlockDevice, recorded: &[[u8; 11]]) -> Result<Vec<[u8; 11]>, FatError> {
    let mut names = recorded.to_vec();
    for de in crate::list_dir(dev)? {
        if !names.contains(&de.name) {
            names.push(de.name);
        }
    }
    Ok(names)
}

/// [`crate::read_file`], with the module doc's decision: `NotFound` is returned only when the history names
/// no file the directory has lost; otherwise [`FatError::RecordMissing`].
pub fn read_file(dev: &dyn BlockDevice, name_8_3: &[u8; 11], sha: Sha512) -> Result<Vec<u8>, FatError> {
    match crate::read_file_unguarded(dev, name_8_3) {
        Err(FatError::NotFound) => {
            check(dev, sha)?;
            Err(FatError::NotFound)
        }
        other => other,
    }
}

/// [`crate::write_file`] on a volume whose history is intact, then record `name_8_3` (and every other live
/// name) in the history. Refused, before any write, on a damaged volume or a full history.
///
/// An `Err` after the create committed (the history write failed) is [`FatError::DeviceRead`]: the file is
/// on the disk, and the next create or replace through this module records it.
pub fn write_file(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8], sha: Sha512) -> Result<(), FatError> {
    let c = check(&*dev, sha)?;
    let mut names = with_live_names(&*dev, &c.history.names)?;
    if !names.contains(name_8_3) {
        names.push(*name_8_3);
    }
    if names.len() > MAX_NAMES {
        return Err(FatError::HistoryFull);
    }
    crate::write_file_unguarded(dev, name_8_3, content)?;
    store(dev, c.lbas, &names, sha)
}

/// [`crate::replace_file`] on a volume whose history is intact. If the history does not already record every
/// live name in two agreeing copies, it is rewritten FIRST -- before the replace's own writes -- so a legacy
/// volume is protected from its first replace on. In the steady state this writes nothing extra.
pub fn replace_file(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8], sha: Sha512) -> Result<ReplaceReport, FatError> {
    let c = check(&*dev, sha)?;
    crate::find_in_root(&*dev, &c.bpb, name_8_3)?; // a NotFound here has written nothing
    let names = with_live_names(&*dev, &c.history.names)?;
    if names.len() > MAX_NAMES {
        return Err(FatError::HistoryFull);
    }
    if c.history.absent || c.history.stale || !same_set(&names, &c.history.names) {
        store(dev, c.lbas, &names, sha)?;
    }
    crate::replace_file_unguarded(dev, name_8_3, content)
}

/// [`crate::reclaim_orphans`] on a volume whose history is intact. On a volume that lost directory entries,
/// "unreachable" includes the forgotten files' clusters, so freeing them would destroy what is left.
pub fn reclaim_orphans(dev: &mut dyn BlockDevice, sha: Sha512) -> Result<ReclaimReport, ReclaimError> {
    check(&*dev, sha)?;
    crate::reclaim_orphans_unguarded(dev)
}

/// Why [`format_blank`] wrote nothing, or stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FormatError {
    /// The image is empty or not a whole number of device sectors.
    BadImage,
    /// The device has fewer sectors than the image.
    TooSmall,
    /// A sector the format would overwrite did not read. Refused: its contents are unknown.
    Unreadable,
    /// A sector the format would overwrite is not zero. Refused: there is something there to destroy.
    NotBlank,
    /// A write failed part-way.
    Write,
    /// The final flush failed.
    Flush,
    /// Sector 0 did not read back as a parseable FAT32 boot sector.
    Readback,
}

impl FormatError {
    /// A stable kebab-case name for logs and serial markers.
    pub fn name(self) -> &'static str {
        match self {
            FormatError::BadImage => "bad-image",
            FormatError::TooSmall => "disk-too-small",
            FormatError::Unreadable => "format-region-unreadable",
            FormatError::NotBlank => "not-blank",
            FormatError::Write => "format-write",
            FormatError::Flush => "format-flush",
            FormatError::Readback => "format-readback",
        }
    }
}

/// **Format only a region with nothing in it.** Write `image` from sector 0 only if EVERY sector it will
/// overwrite reads back as zero; then flush, and re-read sector 0 as a FAT32 boot sector.
///
/// Why: the kernel formatted on "no FAT reader can parse sector 0" (T29, T37) or "sector 0 is all zero" (T43).
/// A volume whose boot sector alone was lost answers both of those exactly like a new disk, and the format
/// then destroyed the FAT, the directory, the history and every file. The sectors the format would overwrite
/// are the whole of what it could destroy, so they are what is checked.
///
/// **THE EXACT SET, and it has no exceptions:** every sector in `[0, image.len() / sector_size)` -- the boot
/// sector, EVERY reserved sector (FSInfo, backup boot, the two history copies and the unused ones between),
/// every FAT copy, the root directory and every data cluster. One non-zero byte anywhere in it is
/// [`FormatError::NotBlank`]; one sector that does not read is [`FormatError::Unreadable`]. Past the end of the
/// image nothing is read and nothing is written.
///
/// ⚠ NOT RELAXED, 2026-09-13 (lane KERNEL5), and why. Its first QEMU run refused a FRESH scratch disk: the
/// kernel's own T27 write probe had written a test pattern to LBA 1 -- a reserved sector -- before T29 ran.
/// Skipping reserved sectors would have made that disk format, and would equally format over whatever a
/// stranger left in them. The coupling was fixed where it lived instead: T27 now restores the sector it
/// wrote and verifies the restore, so "blank" does not depend on which scene ran first.
pub fn format_blank(dev: &mut dyn BlockDevice, image: &[u8]) -> Result<(), FormatError> {
    let bps = dev.sector_size();
    if bps == 0 || image.is_empty() || !image.len().is_multiple_of(bps) {
        return Err(FormatError::BadImage);
    }
    let sectors = (image.len() / bps) as u64;
    if sectors > dev.sector_count() {
        return Err(FormatError::TooSmall);
    }
    let mut buf = vec![0u8; bps];
    for lba in 0..sectors {
        if !dev.read_sector(lba, &mut buf) {
            return Err(FormatError::Unreadable);
        }
        if buf.iter().any(|&b| b != 0) {
            return Err(FormatError::NotBlank);
        }
    }
    for (i, chunk) in image.chunks_exact(bps).enumerate() {
        if !dev.write_sector(i as u64, chunk) {
            return Err(FormatError::Write);
        }
    }
    if !dev.flush() {
        return Err(FormatError::Flush);
    }
    if !dev.read_sector(0, &mut buf) || Bpb::parse(&buf).is_none() {
        return Err(FormatError::Readback);
    }
    Ok(())
}
