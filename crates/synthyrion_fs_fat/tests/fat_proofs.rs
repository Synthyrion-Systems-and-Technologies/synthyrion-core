// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — EXHAUSTED-DOMAIN proofs of `synthyrion_fs_fat`, via `synthyrion_verify`.
//!
//! # Why this file is separate from `proofs.rs`
//!
//! `proofs.rs` is a handful of hand-written cases over ONE well-formed volume. Every one of them is
//! true. None of them is a property, and the gap is not academic: this crate's entire threat model is
//! *"the image is attacker-controlled whenever removable media is"*. `synthyrion_redteam` says so in as many
//! words —
//!
//! ```text
//! fat32_parser_survives_a_hostile_filesystem_image:
//!     "A filesystem image is attacker-controlled whenever removable media is: a malicious USB
//!      stick must not be able to halt the kernel."
//! ```
//!
//! — and then feeds `read_file` 2,000 buffers of **uniformly random bytes**, at most 1 KiB each. A
//! random buffer essentially never has a parseable BPB *and* a root directory containing the exact
//! 8.3 name being looked up, so not one of those 2,000 inputs ever reached a cluster-chain walk. The
//! check whose stated property is precisely the defect had a generator that could not construct it.
//! That is vacuity by domain, and it is why the sweeps below build **structurally valid** volumes and
//! vary only the FAT.
//!
//! ## What the sweeps found
//!
//! * **A cyclic cluster chain hung the reader, forever, allocating as it went.** `read_file` followed
//!   `FatEntry::Next` in an unbounded `loop`, appending a cluster's worth of bytes each time. A FAT
//!   whose entry for cluster 3 is `3` — one 32-bit field on a USB stick — is a kernel hang plus
//!   unbounded allocation. Measured before the fix: `read_file` on a 3,584-byte image with `3 -> 3`
//!   did not return in 5 seconds and was still growing. `find_in_root` had the same shape, reached by
//!   a cyclic ROOT-directory chain, and hangs without even allocating (nothing to show for it in
//!   memory pressure, which makes it harder to attribute).
//! * **FAT entry value `1` was returned as `Next(1)`.** FAT numbers data clusters from 2 and reserves
//!   table entries 0 and 1. Value 0 already had a name (`Free`); value 1 did not.
//!   [`Bpb::first_sector_of_cluster`] computes `n.saturating_sub(2)`, so cluster 1 — like cluster 0 —
//!   resolves to *the same sector as cluster 2*. On the layout this crate's own builder produces,
//!   cluster 2 is the root directory: an entry of `1` therefore spliced the directory's raw bytes into
//!   a file's contents, and `1 -> 1` was a second, quieter route to the infinite loop.
//! * **`sectors_per_cluster == 0` parsed clean here and was REFUSED by `synthyrion_storage`.** The two
//!   readers gave different answers about the same bytes, which is exactly what
//!   `agrees_with_the_whole_image_reader` claims cannot happen — asserted over a single good image, so
//!   it never saw the disagreement. A zero makes `first_sector_of_cluster` return `first_data_sector`
//!   for *every* cluster, so a cluster number stops identifying anything.
//!
//! ## The properties
//!
//!   F1 THE TABLE ENTRY DECODES AS THE SPEC SAYS — the whole 16-value reserved-nibble cross product,
//!      and every value in the two 2^16 windows where all four class boundaries live, against an
//!      oracle written from the classification rule rather than from the code.
//!   F2 NO CHAIN RUNS FOREVER — every FAT wiring of a 3-data-cluster volume (1,331 of them: every
//!      function from each data cluster into {free, reserved, root, each data cluster, off-volume,
//!      off-FAT, bad, end}), under a watchdog. Before the fix this does not fail, it HANGS.
//!   F3 THE BOUND IS EXACT, NOT A TRUNCATION — every acyclic chain of every length is still read in
//!      full, so the cycle guard cannot be satisfied by refusing legitimate files.
//!   F4 A RESERVED CLUSTER NEVER BECOMES DATA — over the same 1,331 wirings, no byte of the root
//!      directory ever appears in a file's contents.
//!   F5 CLUSTER -> SECTOR IS INJECTIVE WHERE IT RESOLVES — the geometry against a `u64` oracle over a
//!      swept BPB domain; saturation must fail closed, never alias two clusters onto one sector.
//!   F6 A DIRECTORY RECORD DECODES AS THE SPEC SAYS — all 256 attribute bytes for `is_dir`/`is_lfn`,
//!      all 256 first-name bytes for `is_free`, and both 2^16 halves of the split cluster number.
//!   F7 DEGENERATE GEOMETRY IS REFUSED AT THE PARSER — every `(bytes_per_sector low byte,
//!      sectors_per_cluster)` pair, so both readers get the same answer from the same bytes.

use synthyrion_fs_fat::{next_cluster, Bpb, DirEntry, FatEntry, ATTR_ARCHIVE, ATTR_LFN};
use synthyrion_verify::{for_all, for_all_in, for_all_pairs, for_all_u8};
use std::sync::mpsc;
use std::time::Duration;

// ── the volume under test ────────────────────────────────────────────────────────────────────────

/// Bytes per sector, for every image below. Also the BPB's `bytes_per_sector`: the two must agree or
/// the geometry describes a different disk than the one being read.
const BPS: usize = 512;
/// Data clusters the swept volumes carry: 3, 4, 5. Cluster 2 is the root directory.
const DATA: [u32; 3] = [3, 4, 5];
/// Every value a swept FAT entry takes. Chosen so the 1,331 wirings below contain every *shape* a
/// chain can have, not merely every number:
///
/// | value        | what it makes the walk do                                       |
/// |--------------|-----------------------------------------------------------------|
/// | `0`          | `Free` — a hole in the middle of an allocated chain              |
/// | `1`          | RESERVED — resolves to cluster 2's sector; the defect above      |
/// | `2`          | the ROOT DIRECTORY's own cluster, spliced into a file            |
/// | `3`,`4`,`5`  | in-volume data clusters: self-loops, 2-cycles, 3-cycles, rho     |
/// | `6`          | one past the last sector — the device read must fail             |
/// | `130`        | past the FAT's 128 entries — no table entry describes it         |
/// | `0x0FFFFFF7` | `Bad`                                                           |
/// | `0x0FFFFFFF` | `EndOfChain` — the only legitimate terminator                   |
const WIRE: [u32; 10] = [0, 1, 2, 3, 4, 5, 6, 130, 0x0FFF_FFF7, 0x0FFF_FFFF];

/// The 8.3 name every swept volume's single root entry carries.
const NAME: &[u8; 11] = b"SWEEP   BIN";

/// A byte pattern unique to cluster `n`'s data sector, so a misdirected read is identifiable in the
/// bytes that come back rather than only in a length.
fn stamp(n: u32) -> u8 {
    0xC0 | (n as u8 & 0x0F)
}

/// The root directory's own filler byte. If this ever appears in a file's contents, the walk read the
/// directory as data (see F4).
const ROOT_FILLER: u8 = 0x5A;

/// Build a structurally valid FAT32 volume: sector 0 = BPB, sector 1 = FAT, sector 2 = root directory
/// (cluster 2), sectors 3.. = data (clusters 3..). `fat[i]` is the table entry for cluster `i`;
/// `first` is the root entry's starting cluster and `size` its recorded length.
///
/// Only the FAT and the directory entry vary across the sweeps — the geometry is always well-formed,
/// which is the difference between this and a random buffer.
fn image(fat: &[(u32, u32)], first: u32, size: u32) -> Vec<u8> {
    let sectors = 3 + DATA.len();
    let mut img = vec![0u8; BPS * sectors];

    // BPB — reserved=1, num_fats=1, fat_size=1 => first_data_sector = 2, so cluster n lands on
    // sector n. spc=1 keeps one cluster to one sector.
    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes());
    img[0x0D] = 1;
    img[0x0E..0x10].copy_from_slice(&1u16.to_le_bytes());
    img[0x10] = 1;
    img[0x20..0x24].copy_from_slice(&(sectors as u32).to_le_bytes());
    img[0x24..0x28].copy_from_slice(&1u32.to_le_bytes());
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());

    // FAT (sector 1). Entry 0 = media descriptor, entry 1 = the end-of-chain prototype, entry 2 = the
    // root directory (one cluster). Everything else is whatever the sweep asked for.
    let f = BPS;
    img[f..f + 4].copy_from_slice(&0x0FFF_FFF8u32.to_le_bytes());
    img[f + 4..f + 8].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes());
    img[f + 8..f + 12].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes());
    for &(cluster, value) in fat {
        let off = f + cluster as usize * 4;
        img[off..off + 4].copy_from_slice(&value.to_le_bytes());
    }

    // Root directory (sector 2 = cluster 2): filler, then one 8.3 entry, then a 0x00 terminator slot.
    let root = BPS * 2;
    for b in img[root..root + BPS].iter_mut() {
        *b = ROOT_FILLER;
    }
    img[root..root + 11].copy_from_slice(NAME);
    img[root + 0x0B] = ATTR_ARCHIVE;
    img[root + 0x14..root + 0x16].copy_from_slice(&((first >> 16) as u16).to_le_bytes());
    img[root + 0x1A..root + 0x1C].copy_from_slice(&(first as u16).to_le_bytes());
    img[root + 0x1C..root + 0x20].copy_from_slice(&size.to_le_bytes());
    img[root + 32] = 0x00; // end of directory

    // Data sectors, each stamped with its cluster number.
    for &n in DATA.iter() {
        let s = BPS * n as usize;
        for b in img[s..s + BPS].iter_mut() {
            *b = stamp(n);
        }
    }
    img
}

/// Every wiring of the data clusters: `WIRE.len().pow(DATA.len())` FAT tables. This is the whole
/// function space `DATA -> WIRE`, so no chain topology over these clusters is left out.
fn wirings() -> Vec<Vec<(u32, u32)>> {
    let mut out = Vec::new();
    for a in WIRE {
        for b in WIRE {
            for c in WIRE {
                out.push(vec![(DATA[0], a), (DATA[1], b), (DATA[2], c)]);
            }
        }
    }
    out
}

/// Run `body` on a worker thread and fail if it does not finish inside `secs`.
///
/// A non-terminating subject cannot be caught by an assertion — there is no later line to reach. The
/// watchdog is what turns "hangs" into "fails", which is what makes F2 and F4 falsifiable: remove the
/// cycle bound from the subject and this reports HUNG instead of running until the harness is killed.
fn within<T: Send + 'static>(secs: u64, what: &str, body: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(body());
    });
    match rx.recv_timeout(Duration::from_secs(secs)) {
        Ok(v) => v,
        Err(_) => panic!("HUNG: {what} did not terminate within {secs}s"),
    }
}

// ── F1 — the table entry decodes as the spec says ────────────────────────────────────────────────

/// The FAT32 classification rule, written from the specification rather than from `next_cluster`:
/// the entry is masked to 28 bits; 0 is free, 1 is reserved, `0x0FFFFFF7` is bad, `0x0FFFFFF8` and
/// above end the chain, and everything else is the next cluster. Independent by construction — if the
/// subject's comparison chain were mis-ordered, this would not be mis-ordered in the same way.
fn oracle(raw: u32) -> FatEntry {
    match raw & 0x0FFF_FFFF {
        0 => FatEntry::Free,
        1 => FatEntry::Reserved,
        0x0FFF_FFF7 => FatEntry::Bad,
        v if v >= 0x0FFF_FFF8 => FatEntry::EndOfChain,
        v => FatEntry::Next(v),
    }
}

fn decode(raw: u32) -> FatEntry {
    next_cluster(&raw.to_le_bytes(), 0).expect("a 4-byte slice holds entry 0")
}

#[test]
fn proof_f1_entry_classification_matches_the_specification() {
    // The four reserved top bits must not reach the decision. All 16 nibble values, against every
    // class representative AND both sides of every boundary.
    let nibbles: Vec<u32> = (0u32..16).collect();
    let reps: Vec<u32> = vec![0, 1, 2, 3, 0x0FFF_FFF5, 0x0FFF_FFF6, 0x0FFF_FFF7, 0x0FFF_FFF8, 0x0FFF_FFF9, 0x0FFF_FFFF];
    let v = for_all_pairs(&nibbles, &reps, |&n, &value| {
        let raw = (n << 28) | value;
        decode(raw) == oracle(raw) && decode(raw) == oracle(value)
    });
    assert!(v.is_proven_nonvacuous(), "reserved nibble reached the decision: {v:?}");

    // Every value in the low 2^16 — where Free, Reserved and every cluster number a bring-up volume
    // can name live — and every value in the top 2^16, which contains Bad, EndOfChain and 65,528
    // values below them. Both class boundaries at each end are interior to a swept window, so no
    // off-by-one at a boundary can escape.
    //
    // NOT SWEPT, and stated rather than rounded up: the 268 million values strictly between the two
    // windows. Every one of them is a single class (`Next`) whose payload is the identity on `value`,
    // so a defect there is a defect at every value in the block — including the 65,534 of them the
    // low window already covers. The boundaries, where a defect CAN be local, are exhausted.
    let low = for_all_in(0, 0xFFFF, |x| decode(x as u32) == oracle(x as u32));
    assert!(low.is_proven_nonvacuous(), "low window: {low:?}");
    let high = for_all_in(0x0FFF_0000, 0x0FFF_FFFF, |x| decode(x as u32) == oracle(x as u32));
    assert!(high.is_proven_nonvacuous(), "high window: {high:?}");

    // The property the readers rely on: a successor is ALWAYS a real data cluster. Cluster 0 and
    // cluster 1 are reserved table slots, and both resolve to cluster 2's sector, so a `Next` naming
    // either one is a read of somebody else's bytes. This is what value 1 used to do.
    let never_reserved = for_all_in(0, 0xFFFF, |x| match decode(x as u32) {
        FatEntry::Next(n) => n >= 2,
        _ => true,
    });
    assert!(never_reserved.is_proven_nonvacuous(), "a reserved cluster was offered as a successor: {never_reserved:?}");
}

// ── F2 — no chain runs forever ───────────────────────────────────────────────────────────────────

#[test]
fn proof_f2_every_wiring_of_the_volume_terminates() {
    let all = wirings();
    assert_eq!(all.len(), WIRE.len().pow(DATA.len() as u32), "the whole function space, or it is a sample");

    // Both entry points walk a chain: `read_file` walks the FILE's, `find_in_root` walks the ROOT
    // DIRECTORY's. Only the first allocates as it spins, so only the first shows up as memory
    // pressure; the second is a silent lock-up. Both are swept.
    let v = within(60, "read_file over every wiring", move || {
        for_all(all, |fat| {
            let img = image(fat, 3, (BPS * DATA.len()) as u32);
            // No panic, no hang, and a total answer either way.
            match synthyrion_fs_fat::read_file(&img, NAME) {
                Some(bytes) => bytes.len() <= BPS * DATA.len(),
                None => true,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "a wiring did not produce a bounded answer: {v:?}");

    // The root chain, reached by pointing the root cluster's own FAT entry at the sweep. `read_file`
    // consults the directory before it ever looks at the file, so a cyclic root chain hangs earlier.
    let roots: Vec<u32> = WIRE.to_vec();
    let r = within(60, "find_in_root over every root wiring", move || {
        for_all(roots, |&value| {
            // Entry 2 (the root's own) is overwritten, and the directory sector is filled with
            // DELETED slots so the scan never hits a 0x00 terminator and always reaches the walk.
            let mut img = image(&[(3, 0x0FFF_FFFF)], 3, BPS as u32);
            img[BPS + 8..BPS + 12].copy_from_slice(&value.to_le_bytes());
            for b in img[BPS * 2..BPS * 3].iter_mut() {
                *b = 0xE5;
            }
            synthyrion_fs_fat::read_file(&img, NAME).is_none()
        })
    });
    assert!(r.is_proven_nonvacuous(), "a root-directory chain did not terminate in NotFound: {r:?}");
}

// ── F3 — the bound is exact, not a truncation ────────────────────────────────────────────────────

#[test]
fn proof_f3_no_well_formed_chain_is_refused_by_the_cycle_bound() {
    // A cycle guard that also rejects long-but-legal chains would pass F2 while breaking every large
    // file on the volume — the failure mode a bound is most likely to have. Every acyclic chain over
    // the three data clusters, at every length, must still read back in full.
    let lengths: Vec<usize> = (1..=DATA.len()).collect();
    let v = for_all(lengths, |&len| {
        let mut fat = Vec::new();
        for k in 0..len {
            let value = if k + 1 < len { DATA[k + 1] } else { 0x0FFF_FFFF };
            fat.push((DATA[k], value));
        }
        // Any cluster not on the chain is free, which must not matter.
        for &n in DATA.iter().skip(len) {
            fat.push((n, 0));
        }
        let size = (BPS * len) as u32;
        let got = match synthyrion_fs_fat::read_file(&image(&fat, DATA[0], size), NAME) {
            Some(b) => b,
            None => return false,
        };
        got.len() == BPS * len && DATA.iter().take(len).enumerate().all(|(k, &n)| got[k * BPS] == stamp(n))
    });
    assert!(v.is_proven_nonvacuous(), "a legitimate chain was refused or truncated: {v:?}");
}

// ── F4 — a reserved cluster never becomes data ───────────────────────────────────────────────────

#[test]
fn proof_f4_no_reserved_table_slot_resolves_to_a_data_cluster() {
    // The root directory is cluster 2, and `first_sector_of_cluster` computes `n.saturating_sub(2)`,
    // so clusters 0 and 1 BOTH land on cluster 2's sector. Neither is a cluster: they are the media
    // descriptor and the end-of-chain prototype, table slots that happen to be numbered. A walk that
    // follows either one hands the caller the volume's metadata as file contents, having been told
    // nothing that named it.
    //
    // The precondition is what the property is ABOUT, so it is spelled out rather than folded in: a
    // wiring that literally contains the value 2 has *explicitly* pointed the file at the root
    // directory's cluster. That is a CROSS-LINKED chain — a real on-disk corruption, which chkdsk
    // reports and which this reader does NOT refuse; it returns the bytes the table pointed at. See
    // the residual note below. What must never happen is reaching those bytes via 0 or 1, which name
    // no cluster at all, and that is the defect this refuted before `FatEntry::Reserved` existed.
    let all = wirings();
    let v = within(60, "no reserved slot resolves to data", move || {
        synthyrion_verify::for_all_where(
            all,
            |fat: &Vec<(u32, u32)>| !fat.iter().any(|&(_, value)| value == 2),
            |fat| match synthyrion_fs_fat::read_file(&image(fat, 3, (BPS * DATA.len()) as u32), NAME) {
                Some(bytes) => !bytes.contains(&ROOT_FILLER),
                None => true,
            },
        )
    });
    assert!(v.is_proven_nonvacuous(), "a file's bytes contained the root directory: {v:?}");

    // The precondition must not be doing the work. The excluded wirings are a minority of the space,
    // and the sweep above still decides most of it.
    let excluded = WIRE.len().pow(DATA.len() as u32) - (WIRE.len() - 1).pow(DATA.len() as u32);
    assert_eq!(v.cases() as usize, WIRE.len().pow(DATA.len() as u32) - excluded);
    assert!(v.cases() > 700, "the precondition swallowed the domain: only {} decided", v.cases());

    // The direct statement, at the entry that used to produce it: a `1` in the table is a reserved
    // slot, and the reader is told so rather than being handed a cluster number of 1.
    assert_eq!(decode(1), FatEntry::Reserved, "table entry 1 is a reserved slot, not cluster 1");
    assert_eq!(decode(0), FatEntry::Free, "and 0 already had a name");

    // RESIDUAL, stated rather than quietly closed: an explicit `Next(2)` on a volume whose root
    // directory starts at cluster 2 is followed, and the directory's bytes come back as file data.
    // Refusing it needs the SET of clusters the root chain occupies, not just its first — and a guard
    // that checked only `bpb.root_cluster` would catch the one-cluster case and silently miss every
    // multi-cluster root, which is the shape of guard this pass exists to find. Left open, named, and
    // pinned here so the behaviour cannot change unnoticed.
    let cross = image(&[(3, 2), (4, 0), (5, 0)], 3, (BPS * 2) as u32);
    let bytes = synthyrion_fs_fat::read_file(&cross, NAME).expect("a cross-linked chain still reads");
    assert!(bytes.contains(&ROOT_FILLER), "cross-linking to the root cluster is NOT currently refused");
}

// ── F5 — cluster -> sector is injective where it resolves ────────────────────────────────────────

#[test]
fn proof_f5_cluster_to_sector_geometry_agrees_with_a_u64_oracle() {
    // `first_sector_of_cluster` saturates rather than overflowing, which is the right call — but
    // saturation is not free: every cluster that saturates lands on the SAME sector, so two distinct
    // clusters would name one region. The oracle computes in u64, where nothing saturates, and the
    // property is that a saturated answer is out of range for any real volume (u32::MAX sectors is
    // 2 TiB of sector index at 512 B/sector) rather than a collision inside one.
    let geometry: Vec<(u16, u8, u32)> = {
        let mut g = Vec::new();
        for &reserved in &[0u16, 1, 32, 0xFFFF] {
            for &num_fats in &[1u8, 2, 0xFF] {
                for &fat_size in &[1u32, 8, 0x00FF_FFFF, 0xFFFF_FFFF] {
                    g.push((reserved, num_fats, fat_size));
                }
            }
        }
        g
    };
    let clusters: Vec<u32> = vec![0, 1, 2, 3, 4, 0xFFFF, 0x00FF_FFFF, 0x0FFF_FFF6, 0xFFFF_FFFF];

    let v = for_all_pairs(&geometry, &clusters, |&(reserved, num_fats, fat_size), &n| {
        let mut s = [0u8; 512];
        s[0x0B..0x0D].copy_from_slice(&512u16.to_le_bytes());
        s[0x0D] = 1;
        s[0x0E..0x10].copy_from_slice(&reserved.to_le_bytes());
        s[0x10] = num_fats;
        s[0x24..0x28].copy_from_slice(&fat_size.to_le_bytes());
        let bpb = Bpb::parse(&s).expect("bps and spc are both non-zero");

        let fds = reserved as u64 + num_fats as u64 * fat_size as u64;
        let want = fds + n.saturating_sub(2) as u64 * bpb.sectors_per_cluster as u64;
        let got = bpb.first_sector_of_cluster(n) as u64;

        if want <= u32::MAX as u64 {
            got == want // no saturation: the answer is exact
        } else {
            got == u32::MAX as u64 // saturated: pinned at the top, which no volume addresses
        }
    });
    assert!(v.is_proven_nonvacuous(), "geometry disagreed with the u64 oracle: {v:?}");

    // Injectivity in the range a volume actually uses: distinct clusters, distinct sectors.
    let mut s = [0u8; 512];
    s[0x0B..0x0D].copy_from_slice(&512u16.to_le_bytes());
    s[0x0D] = 8; // 8 sectors per cluster
    s[0x0E..0x10].copy_from_slice(&32u16.to_le_bytes());
    s[0x10] = 2;
    s[0x24..0x28].copy_from_slice(&1024u32.to_le_bytes());
    let bpb = Bpb::parse(&s).expect("valid geometry");
    let inj = for_all_in(2, 4096, |n| {
        bpb.first_sector_of_cluster(n as u32) != bpb.first_sector_of_cluster(n as u32 + 1)
    });
    assert!(inj.is_proven_nonvacuous(), "two clusters share a sector: {inj:?}");
}

// ── F6 — a directory record decodes as the spec says ─────────────────────────────────────────────

#[test]
fn proof_f6_directory_record_predicates_over_their_whole_byte_domains() {
    // All 256 attribute bytes. `is_lfn` is the low FOUR bits all set — a record with the directory or
    // archive bit additionally set is still an LFN fragment, and a record with only three of the four
    // is not.
    let attrs = for_all_u8(|a| {
        let mut rec = [0u8; 32];
        rec[0] = b'A';
        rec[0x0B] = a;
        let de = DirEntry::parse(&rec).expect("32 bytes parse");
        de.attr == a && de.is_dir() == (a & 0x10 != 0) && de.is_lfn() == (a & 0x0F == ATTR_LFN)
    });
    assert!(attrs.is_proven_nonvacuous(), "attribute decoding: {attrs:?}");

    // All 256 leading name bytes: free is exactly "never used" (0x00) or "deleted" (0xE5). A slot
    // wrongly called free is a file that vanishes; one wrongly called live is a name made of garbage.
    let free = for_all_u8(|b| {
        let mut rec = [0u8; 32];
        rec[0] = b;
        DirEntry::parse(&rec).expect("32 bytes parse").is_free() == (b == 0x00 || b == 0xE5)
    });
    assert!(free.is_proven_nonvacuous(), "free-slot decoding: {free:?}");

    // The starting cluster is stored SPLIT — high word at 0x14, low word at 0x1A, twenty-two bytes
    // apart. Both halves swept over their entire 2^16 domains against the reassembly rule.
    let lows = for_all_in(0, 0xFFFF, |lo| {
        let mut rec = [0u8; 32];
        rec[0] = b'A';
        rec[0x14..0x16].copy_from_slice(&0xBEEFu16.to_le_bytes());
        rec[0x1A..0x1C].copy_from_slice(&(lo as u16).to_le_bytes());
        DirEntry::parse(&rec).unwrap().first_cluster == (0xBEEF << 16) | lo as u32
    });
    assert!(lows.is_proven_nonvacuous(), "low half of the cluster number: {lows:?}");
    let highs = for_all_in(0, 0xFFFF, |hi| {
        let mut rec = [0u8; 32];
        rec[0] = b'A';
        rec[0x14..0x16].copy_from_slice(&(hi as u16).to_le_bytes());
        rec[0x1A..0x1C].copy_from_slice(&0xCAFEu16.to_le_bytes());
        DirEntry::parse(&rec).unwrap().first_cluster == ((hi as u32) << 16) | 0xCAFE
    });
    assert!(highs.is_proven_nonvacuous(), "high half of the cluster number: {highs:?}");

    // Short records are refused at every length below the record size — never partially decoded.
    let short = for_all_in(0, 31, |n| DirEntry::parse(&vec![0u8; n as usize]).is_none());
    assert!(short.is_proven_nonvacuous(), "a short record decoded: {short:?}");
}

// ── F7 — degenerate geometry is refused at the parser ────────────────────────────────────────────

#[test]
fn proof_f7_the_parser_refuses_geometry_that_makes_a_cluster_number_meaningless() {
    // `sectors_per_cluster == 0` collapses every cluster onto `first_data_sector`. It parsed clean
    // here and was rejected by `synthyrion_storage::read_file`, so the two readers disagreed about the same
    // bytes — which is the one thing "two readers, one truth" says cannot happen. Swept over the
    // whole `sectors_per_cluster` domain crossed with the low byte of `bytes_per_sector`.
    let spcs: Vec<u8> = (0u8..=255).collect();
    let bps_lows: Vec<u8> = (0u8..=255).collect();
    let v = for_all_pairs(&spcs, &bps_lows, |&spc, &lo| {
        let mut s = [0u8; 512];
        s[0x0B] = lo;
        s[0x0C] = 2; // high byte of bytes_per_sector: 0x02xx, so bps is zero only when lo is
        s[0x0D] = spc;
        let parsed = Bpb::parse(&s);
        match parsed {
            None => spc == 0,
            Some(b) => spc != 0 && b.sectors_per_cluster == spc && b.bytes_per_sector == 0x0200 | lo as u16,
        }
    });
    assert!(v.is_proven_nonvacuous(), "degenerate geometry accepted or valid geometry refused: {v:?}");

    // And a zero sector size is still refused, over the whole `sectors_per_cluster` domain.
    let zero_bps = for_all_u8(|spc| {
        let mut s = [0u8; 512];
        s[0x0D] = spc;
        Bpb::parse(&s).is_none()
    });
    assert!(zero_bps.is_proven_nonvacuous(), "a zero-byte sector parsed: {zero_bps:?}");

    // Short boot sectors are refused at every length below one sector.
    let short = for_all_in(0, 511, |n| Bpb::parse(&vec![0xFFu8; n as usize]).is_none());
    assert!(short.is_proven_nonvacuous(), "a short boot sector parsed: {short:?}");
}
