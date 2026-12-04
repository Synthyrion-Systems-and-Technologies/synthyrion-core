// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — EXHAUSTED-DOMAIN proofs of `synthyrion_storage`'s sector-on-demand FAT reader, via `synthyrion_verify`.
//!
//! # The claim this file is about
//!
//! `synthyrion_storage` exists so a real driver can read the *specific* sectors a lookup touches instead of
//! having the whole volume in RAM. That makes it a **second implementation** of the same read, and the
//! crate's own test says so:
//!
//! ```text
//! agrees_with_the_whole_image_reader:
//!     "The block-device, sector-on-demand read must yield EXACTLY what synthyrion_fs_fat's whole-image
//!      reader does from the same bytes — same file, two independent code paths, identical result."
//! ```
//!
//! It then asserts that over **one** image, which both readers handle correctly. Two implementations
//! agreeing on the happy path is the weakest evidence differential testing can produce: the whole
//! value of a second implementation is that it disagrees where one of them is wrong, and a single
//! well-formed volume is precisely where they cannot.
//!
//! Swept over every FAT wiring of a small volume, they disagreed three ways — and in each case it was
//! the *block-backed* reader, the one a real driver will use, that was wrong.
//!
//! * **A cluster number past the end of the FAT was FOLLOWED.** `fat_next` turned a cluster into a FAT
//!   sector by arithmetic alone — `fat_start + cluster * 4 / bytes_per_sector` — with no check that
//!   the entry lies inside the FAT region. On the swept geometry (one FAT sector, 128 entries),
//!   cluster 130 reads *sector 2* — the root directory — and decodes four of its bytes as the next
//!   link. A hostile image controls the directory, so it controls where the walk goes next. The
//!   whole-image reader is handed a bounded FAT slice and returns `None`, which is how the divergence
//!   is visible at all.
//! * **A cyclic chain never terminated.** Same defect as the whole-image reader, one layer up, and
//!   worse here: every iteration re-submits requests through the block scheduler, so it is a spinning
//!   allocation loop *and* an unbounded I/O storm.
//! * **`sectors_per_cluster == 0` was refused here and accepted there.** Fixed in the parser
//!   (`synthyrion_fs_fat::Bpb::parse`), which is the only place both readers share.
//!
//! # The proofs
//!
//!   S1 THE TWO READERS AGREE ON EVERY WIRING — 1,000 volumes, differential, both directions of
//!      success and failure. This is the property the single-image case was standing in for.
//!   S2 THE ELEVATOR MAY REORDER, THE BYTES MAY NOT — every `(start, count)` run over the device,
//!      each sector stamped, checked against its LBA rather than against a total length.
//!   S3 A CLUSTER OUTSIDE THE FAT IS REFUSED, NOT FOLLOWED — every cluster number from inside the
//!      table to past its end, at the boundary.
//!   S4 NOTHING SPINS — every wiring under a watchdog, at both entry points.
//!   S5 THE DEVICE REFUSES WHAT IT CANNOT ADDRESS — every LBA up to past the end, every buffer length
//!      up to a sector, for read and write, on a device whose sector size is itself swept.

use synthyrion_storage::{read_file, BlockDevice, FatError, RamDisk};
use synthyrion_verify::{for_all, for_all_in, for_all_pairs};
use std::sync::mpsc;
use std::time::Duration;

const BPS: usize = 512;
const DATA: [u32; 3] = [3, 4, 5];
const NAME: &[u8; 11] = b"SWEEP   BIN";

/// Every value a swept FAT entry takes — free, reserved, the root's cluster, each data cluster, one
/// past the last sector, one past the FAT's last ENTRY, bad, and end-of-chain.
const WIRE: [u32; 10] = [0, 1, 2, 3, 4, 5, 6, 130, 0x0FFF_FFF7, 0x0FFF_FFFF];

fn stamp(n: u32) -> u8 {
    0xC0 | (n as u8 & 0x0F)
}
const ROOT_FILLER: u8 = 0x5A;

/// The same builder as `synthyrion_fs_fat`'s sweep, deliberately duplicated rather than shared: if the two
/// files drew their volumes from one helper, a defect in that helper would move both readers the same
/// way and the differential below would agree while both were wrong.
fn image(fat: &[(u32, u32)], first: u32, size: u32) -> Vec<u8> {
    image_of(3 + DATA.len(), fat, first, size)
}

/// The same volume, over `sectors` sectors rather than the minimum. The FAT is still ONE sector — 128
/// entries — so a larger device has clusters that the device can address and the table cannot
/// describe. That gap is where `fat_next`'s missing bound lives, and on the minimal volume it is
/// unreachable: every cluster past the table is also past the last sector, so the DATA read fails
/// first and the walk stops for the wrong reason. A sweep on the minimal volume would have reported
/// the bound proven without ever exercising it.
fn image_of(sectors: usize, fat: &[(u32, u32)], first: u32, size: u32) -> Vec<u8> {
    let mut img = vec![0u8; BPS * sectors];
    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes());
    img[0x0D] = 1;
    img[0x0E..0x10].copy_from_slice(&1u16.to_le_bytes());
    img[0x10] = 1;
    img[0x20..0x24].copy_from_slice(&(sectors as u32).to_le_bytes());
    img[0x24..0x28].copy_from_slice(&1u32.to_le_bytes());
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());

    let f = BPS;
    img[f..f + 4].copy_from_slice(&0x0FFF_FFF8u32.to_le_bytes());
    img[f + 4..f + 8].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes());
    img[f + 8..f + 12].copy_from_slice(&0x0FFF_FFFFu32.to_le_bytes());
    for &(cluster, value) in fat {
        let off = f + cluster as usize * 4;
        img[off..off + 4].copy_from_slice(&value.to_le_bytes());
    }

    let root = BPS * 2;
    for b in img[root..root + BPS].iter_mut() {
        *b = ROOT_FILLER;
    }
    img[root..root + 11].copy_from_slice(NAME);
    img[root + 0x0B] = synthyrion_fs_fat::ATTR_ARCHIVE;
    img[root + 0x14..root + 0x16].copy_from_slice(&((first >> 16) as u16).to_le_bytes());
    img[root + 0x1A..root + 0x1C].copy_from_slice(&(first as u16).to_le_bytes());
    img[root + 0x1C..root + 0x20].copy_from_slice(&size.to_le_bytes());
    img[root + 32] = 0x00;

    for &n in DATA.iter() {
        let s = BPS * n as usize;
        for b in img[s..s + BPS].iter_mut() {
            *b = stamp(n);
        }
    }
    img
}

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

/// A general FAT32 volume: `spc` sectors per cluster, `fat_sectors` sectors of FAT, `clusters` data
/// clusters chained 3 -> 4 -> ... -> end. Every data SECTOR is stamped with a function of its own LBA
/// (not of its cluster), so a sector landing in the wrong slot inside a multi-sector cluster is
/// visible in the bytes rather than only in the length.
///
/// The one-sector-FAT, one-sector-cluster volume above is the degenerate case of this, and it is
/// degenerate in exactly the two ways that hide defects: `read_run` is only ever called with
/// `count == 1`, so the slot arithmetic `req.buf + k` is indistinguishable from `k`; and every
/// cluster's FAT entry is in the FIRST FAT sector, so the in-sector index `(byte_off % bps) / 4` is
/// indistinguishable from `byte_off / 4`.
struct Geo {
    spc: usize,
    fat_sectors: usize,
    clusters: usize,
}

fn lba_stamp(lba: usize) -> u8 {
    (lba as u8).wrapping_mul(37).wrapping_add(11)
}

fn build(g: &Geo, size: u32) -> Vec<u8> {
    let first_data = 1 + g.fat_sectors;
    let sectors = first_data + (1 + g.clusters) * g.spc; // root cluster + data clusters
    let mut img = vec![0u8; BPS * sectors];

    img[0x0B..0x0D].copy_from_slice(&(BPS as u16).to_le_bytes());
    img[0x0D] = u8::try_from(g.spc).expect("spc fits a byte");
    img[0x0E..0x10].copy_from_slice(&1u16.to_le_bytes());
    img[0x10] = 1;
    img[0x20..0x24].copy_from_slice(&(sectors as u32).to_le_bytes());
    img[0x24..0x28].copy_from_slice(&(g.fat_sectors as u32).to_le_bytes());
    img[0x2C..0x30].copy_from_slice(&2u32.to_le_bytes());

    let f = BPS;
    let put = |img: &mut Vec<u8>, entry: usize, value: u32| {
        let off = f + entry * 4;
        img[off..off + 4].copy_from_slice(&value.to_le_bytes());
    };
    put(&mut img, 0, 0x0FFF_FFF8);
    put(&mut img, 1, 0x0FFF_FFFF);
    put(&mut img, 2, 0x0FFF_FFFF); // root: one cluster
    for k in 0..g.clusters {
        let c = 3 + k;
        put(&mut img, c, if k + 1 < g.clusters { (c + 1) as u32 } else { 0x0FFF_FFFF });
    }

    let root = BPS * first_data;
    img[root..root + 11].copy_from_slice(NAME);
    img[root + 0x0B] = synthyrion_fs_fat::ATTR_ARCHIVE;
    img[root + 0x1A..root + 0x1C].copy_from_slice(&3u16.to_le_bytes());
    img[root + 0x1C..root + 0x20].copy_from_slice(&size.to_le_bytes());
    img[root + 32] = 0x00;

    for lba in (first_data + g.spc)..sectors {
        for b in img[BPS * lba..BPS * (lba + 1)].iter_mut() {
            *b = lba_stamp(lba);
        }
    }
    img
}

/// What `build`'s volume must read back as: the file's clusters, in order, sector by sector, taken
/// straight from the geometry rather than from anything the subject computed.
fn expected(g: &Geo, size: u32) -> Vec<u8> {
    let first_data = 1 + g.fat_sectors;
    let mut out = Vec::new();
    for k in 0..g.clusters {
        let first_lba = first_data + (1 + k) * g.spc;
        for s in 0..g.spc {
            out.extend(std::iter::repeat_n(lba_stamp(first_lba + s), BPS));
        }
    }
    out.truncate(size as usize);
    out
}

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

// ── S1 — the two readers agree on every wiring ───────────────────────────────────────────────────

#[test]
fn proof_s1_two_readers_one_truth_over_every_wiring() {
    let all = wirings();
    let n = all.len();
    let v = within(120, "the differential over every wiring", move || {
        for_all(all, |fat| {
            let img = image(fat, 3, (BPS * DATA.len()) as u32);
            let whole = synthyrion_fs_fat::read_file(&img, NAME);
            let ondemand = read_file(&RamDisk::new(img.clone(), BPS), NAME);
            match (whole, ondemand) {
                // Agreement on success must be on the BYTES, not merely on succeeding.
                (Some(a), Ok(b)) => a == b,
                // Agreement on failure is agreement that the volume is unreadable. The two report
                // through different types (`None` vs a `FatError`), so the shared statement is that
                // neither produced bytes — which is what a caller acts on.
                (None, Err(_)) => true,
                _ => false,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "the two readers disagreed: {v:?}");
    assert_eq!(v.cases() as usize, n, "every wiring decided, or the sweep is a sample");
}

// ── S2 — the elevator may reorder, the bytes may not ─────────────────────────────────────────────

#[test]
fn proof_s2_every_run_lands_in_lba_order_whatever_the_elevator_did() {
    // `read_run` is private, so it is driven the only way a caller can drive it: through `read_file`,
    // which calls it once per cluster with `count == sectors_per_cluster`. THAT is why the sweep
    // varies `spc` — the existing case, and the wiring sweeps above, all use `spc == 1`, and with one
    // sector per run the scheduler has nothing to reorder and nothing to merge. The slot arithmetic
    // `req.buf + k` is then indistinguishable from `k`, and the merged-width loop `0..req.count` is
    // indistinguishable from `0..1`. Both were, in fact, indistinguishable: replacing either with its
    // degenerate form left every spc-1 sweep green.
    //
    // The stamps are per-SECTOR, keyed on the LBA, so a sector that lands in the wrong slot *within*
    // a cluster is visible — a per-cluster stamp would make the four sectors of a cluster identical
    // and hide exactly the reordering this is about.
    let spcs: Vec<usize> = vec![1, 2, 3, 4, 8, 16];
    let cluster_counts: Vec<usize> = vec![1, 2, 3, 5];
    let v = for_all_pairs(&spcs, &cluster_counts, |&spc, &clusters| {
        let g = Geo { spc, fat_sectors: 1, clusters };
        let size = (BPS * spc * clusters) as u32;
        let img = build(&g, size);
        let got = match read_file(&RamDisk::new(img.clone(), BPS), NAME) {
            Ok(b) => b,
            Err(_) => return false,
        };
        // Against the geometry, not against a second call to the subject.
        got == expected(&g, size)
            // and the whole-image reader, which does not go through the scheduler at all.
            && synthyrion_fs_fat::read_file(&img, NAME).as_deref() == Some(got.as_slice())
    });
    assert!(v.is_proven_nonvacuous(), "a run came back out of LBA order: {v:?}");

    // Partial trailing clusters: the recorded size is what truncates, and it must truncate the
    // CONCATENATION rather than drop whole sectors.
    let sizes: Vec<u32> = vec![1, 511, 512, 513, 1023, 1024, 2047, 2048];
    let t = for_all(sizes, |&size| {
        let g = Geo { spc: 4, fat_sectors: 1, clusters: 2 };
        let got = read_file(&RamDisk::new(build(&g, size), BPS), NAME).expect("reads");
        got == expected(&g, size) && got.len() == size as usize
    });
    assert!(t.is_proven_nonvacuous(), "a partial trailing cluster was mis-truncated: {t:?}");
}

// ── S6 — a FAT wider than one sector ─────────────────────────────────────────────────────────────

#[test]
fn proof_s6_an_entry_in_a_later_fat_sector_is_read_from_that_sector() {
    // `fat_next` fetches ONE FAT sector and then indexes into it with `(byte_off % bps) / 4`. On a
    // one-sector FAT no cluster's byte offset ever reaches `bps`, so the modulo does nothing and the
    // in-sector index is the same number as the global index — every sweep above passes with the
    // modulo deleted. A FAT of one sector describes 128 clusters; every volume larger than 64 KiB has
    // more than that, so this is the ordinary case, not an edge one.
    //
    // Swept over FAT widths and over chains long enough to cross from the first FAT sector into the
    // second and third.
    let widths: Vec<usize> = vec![1, 2, 3, 4];
    let chains: Vec<usize> = vec![1, 2, 4, 8, 16];
    let v = for_all_pairs(&widths, &chains, |&fat_sectors, &clusters| {
        let g = Geo { spc: 1, fat_sectors, clusters };
        let size = (BPS * clusters) as u32;
        let img = build(&g, size);
        match read_file(&RamDisk::new(img.clone(), BPS), NAME) {
            Ok(got) => got == expected(&g, size) && synthyrion_fs_fat::read_file(&img, NAME).as_deref() == Some(got.as_slice()),
            Err(_) => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "a multi-sector FAT was read from the wrong sector: {v:?}");

    // And a chain that genuinely crosses a FAT-sector boundary — cluster 128's entry is the first
    // four bytes of the SECOND FAT sector, so a walk reaching it must fetch that sector.
    let entries_per_sector = BPS / 4;
    let g = Geo { spc: 1, fat_sectors: 3, clusters: entries_per_sector + 8 };
    assert!(3 + g.clusters > entries_per_sector, "the chain must cross into the second FAT sector");
    let size = (BPS * g.clusters) as u32;
    let img = build(&g, size);
    let got = read_file(&RamDisk::new(img.clone(), BPS), NAME).expect("a chain across FAT sectors reads");
    assert_eq!(got, expected(&g, size));
    assert_eq!(synthyrion_fs_fat::read_file(&img, NAME), Some(got));
}

// ── S3 — a cluster outside the FAT is refused, not followed ──────────────────────────────────────

#[test]
fn proof_s3_a_cluster_past_the_fat_is_refused_rather_than_read_from_the_data_region() {
    // 160 sectors of device, ONE sector of FAT: entries 0..=127 describe clusters 0..=127, and
    // clusters 128..=159 are addressable sectors that no table entry describes. `fat_next` turned a
    // cluster into a FAT sector by arithmetic alone, so cluster 128 read sector `1 + 128*4/512` = 2 —
    // the ROOT DIRECTORY — and decoded four of its bytes as the next link.
    const SECTORS: usize = 160;
    let entries = (BPS / 4) as u64; // 128

    let v = for_all_in(2, 300, |cluster| {
        let img = image_of(SECTORS, &[(3, cluster as u32), (4, 0x0FFF_FFFF), (5, 0x0FFF_FFFF)], 3, (BPS * 2) as u32);
        let ondemand = read_file(&RamDisk::new(img.clone(), BPS), NAME);
        if cluster >= entries {
            // No entry describes this cluster, so the chain cannot continue — and it must say so as
            // a malformed CHAIN, not as a device error, because the device is perfectly healthy.
            matches!(ondemand, Err(FatError::BadChain))
        } else {
            // Inside the table: whatever the answer is, it must be the SAME answer the whole-image
            // reader gives, which is the only independent statement available here.
            match (synthyrion_fs_fat::read_file(&img, NAME), ondemand) {
                (Some(a), Ok(b)) => a == b,
                (None, Err(_)) => true,
                _ => false,
            }
        }
    });
    assert!(v.is_proven_nonvacuous(), "a cluster outside the FAT was followed: {v:?}");

    // The domain must actually STRADDLE the boundary — a sweep that stopped at the device's edge
    // would report this proven while never reaching an addressable-but-undescribed cluster.
    assert!(entries < SECTORS as u64, "the swept volume must have clusters the FAT cannot describe");

    // And the concrete steer, pinned. Cluster 144 is addressable by the device (sector 144 of 160)
    // and undescribed by the table (entry 144 of 128). `fat_next` used to compute its "entry" as
    // sector `1 + 144*4/512` = 2, offset `(144*4) % 512` = 64 — inside the ROOT DIRECTORY, which is
    // attacker-controlled on removable media. Those four bytes are set to a real in-range cluster, 4,
    // which no FAT entry ever names, so without the bound the walk appends sector 144's contents and
    // then jumps wherever the directory said.
    const STEER_CLUSTER: usize = 144;
    let steer = BPS * 2 + (STEER_CLUSTER * 4) % BPS;
    assert_eq!(steer / BPS, 2, "the fabricated entry is read out of the root directory sector");
    assert!(steer % BPS >= 64, "and past the 32-byte directory record, so it does not clobber the name");
    assert!((STEER_CLUSTER as u64) >= entries && STEER_CLUSTER < SECTORS, "addressable, undescribed");

    let mut img = image_of(SECTORS, &[(3, STEER_CLUSTER as u32), (4, 0x0FFF_FFFF), (5, 0x0FFF_FFFF)], 3, (BPS * 2) as u32);
    img[steer..steer + 4].copy_from_slice(&4u32.to_le_bytes());
    for b in img[BPS * STEER_CLUSTER..BPS * (STEER_CLUSTER + 1)].iter_mut() {
        *b = 0x77; // whatever else is on the volume at that sector
    }
    match read_file(&RamDisk::new(img, BPS), NAME) {
        Err(FatError::BadChain) => {}
        Ok(bytes) => panic!(
            "the walk followed a pointer fabricated in the root directory and returned {} bytes of it",
            bytes.iter().filter(|&&b| b == 0x77).count()
        ),
        other => panic!("expected BadChain, got {other:?}"),
    }

    // The ROOT DIRECTORY's chain is walked by the same rule and needs the same guard — a separate
    // call site, so a separate demonstration. On the minimal volume this is invisible: an undescribed
    // cluster is also an unaddressable one, so the walk stops with `DeviceRead` and any assertion that
    // merely says "it failed" is satisfied by the wrong reason. Here the device is large enough that
    // the two are different clusters, and the error must name the CHAIN.
    let root_v = for_all_in(2, 300, |cluster| {
        let mut img = image_of(SECTORS, &[(3, 0x0FFF_FFFF)], 3, BPS as u32);
        img[BPS + 8..BPS + 12].copy_from_slice(&(cluster as u32).to_le_bytes()); // the root's own entry
        for b in img[BPS * 2..BPS * 3].iter_mut() {
            *b = 0xE5; // every slot deleted, so the scan always reaches the chain walk
        }
        let got = read_file(&RamDisk::new(img, BPS), NAME);
        if cluster >= entries {
            matches!(got, Err(FatError::BadChain))
        } else {
            // Inside the table the directory simply does not contain the name.
            matches!(got, Err(FatError::NotFound) | Err(FatError::BadChain))
        }
    });
    assert!(root_v.is_proven_nonvacuous(), "the root chain followed an undescribed cluster: {root_v:?}");
}

// ── S4 — nothing spins ───────────────────────────────────────────────────────────────────────────

#[test]
fn proof_s4_no_wiring_makes_the_block_backed_reader_spin() {
    let all = wirings();

    // THE `Ok` COUNT IS THE DENOMINATOR, AND IT IS NOW PUBLISHED. `Err(_) => true` is the RIGHT
    // assertion for a termination property — any answer that arrives is proof the reader did not
    // spin, and demanding a named error here would be asserting something this test is not about.
    // What was missing is how many of the 1,000 wirings ever reach the `Ok` arm, i.e. how many
    // actually produce a READ whose length the bound is checked against. Without that number,
    // `is_proven_nonvacuous` over 1,000 cases is satisfied identically by a `read_file` that refuses
    // every single wiring — the sweep would report "no wiring produced an unbounded read" having
    // measured no reads at all. Measured 2026-08-17:
    //
    //   1,000 wirings  ->  244 Ok  |  634 BadChain  |  122 DeviceRead
    //
    // 24.4% of the domain exercises the bound. That is a healthy number and it is worth pinning,
    // because the direction it can silently move in is toward zero.
    let mut oks = 0usize;
    let mut refusals = 0usize;
    for fat in wirings() {
        let disk = RamDisk::new(image(&fat, 3, (BPS * DATA.len()) as u32), BPS);
        match read_file(&disk, NAME) {
            Ok(_) => oks += 1,
            Err(_) => refusals += 1,
        }
    }
    assert_eq!(oks + refusals, all.len(), "the partition must cover every wiring");
    assert_eq!(
        oks, 244,
        "{oks} of {} wirings produced a READ; the sweep below checks its length bound only on those,          so this count IS the sweep's real denominator. It was 244. If it has fallen, the sweep is          measuring fewer reads than it claims; if it has risen, more wirings now resolve to a file          and the reader's acceptance has widened. Either way: re-read, do not re-baseline.",
        all.len()
    );

    let v = within(120, "read_file over every wiring", move || {
        for_all(all, |fat| {
            let disk = RamDisk::new(image(fat, 3, (BPS * DATA.len()) as u32), BPS);
            match read_file(&disk, NAME) {
                Ok(bytes) => bytes.len() <= BPS * DATA.len(),
                Err(_) => true,
            }
        })
    });
    assert!(v.is_proven_nonvacuous(), "a wiring produced an unbounded read: {v:?}");

    // The ROOT chain, which `read_file` walks before it ever looks at the file. A cyclic root
    // directory hangs without allocating anything, so it leaves no trace in memory pressure.
    let roots: Vec<u32> = WIRE.to_vec();
    let r = within(120, "find_in_root over every root wiring", move || {
        for_all(roots, |&value| {
            let mut img = image(&[(3, 0x0FFF_FFFF)], 3, BPS as u32);
            img[BPS + 8..BPS + 12].copy_from_slice(&value.to_le_bytes());
            for b in img[BPS * 2..BPS * 3].iter_mut() {
                *b = 0xE5; // all slots deleted: the scan never hits a 0x00 terminator
            }
            read_file(&RamDisk::new(img, BPS), NAME).is_err()
        })
    });
    assert!(r.is_proven_nonvacuous(), "a root chain did not terminate: {r:?}");
}

// ── S5 — the device refuses what it cannot address ───────────────────────────────────────────────

#[test]
fn proof_s5_the_block_device_addresses_exactly_what_it_holds() {
    // Sector size is swept too: `RamDisk` is documented as "kept dynamic for 4Kn devices", and a
    // 512-only sweep would leave the one thing that phrase promises unchecked. A trailing partial
    // sector must be unaddressable rather than short-read.
    let sizes: Vec<usize> = vec![1, 4, 64, 512, 4096];
    let images: Vec<usize> = vec![0, 1, 63, 512, 1023, 4096, 8191];
    let v = for_all_pairs(&sizes, &images, |&ss, &len| {
        let disk = RamDisk::new(vec![0xAB; len], ss);
        let want_sectors = (len / ss) as u64;
        if disk.sector_count() != want_sectors {
            return false;
        }
        let mut buf = vec![0u8; ss];
        // Every addressable LBA reads; the first unaddressable one, and one past it, refuse.
        (0..want_sectors).all(|lba| disk.read_sector(lba, &mut buf))
            && !disk.read_sector(want_sectors, &mut buf)
            && !disk.read_sector(want_sectors + 1, &mut buf)
            && !disk.read_sector(u64::MAX, &mut buf)
    });
    assert!(v.is_proven_nonvacuous(), "the device addressed something it does not hold: {v:?}");

    // A buffer shorter than one sector must be refused, never partially filled — over every length
    // below the sector size. A short read that reports success is stale data presented as fresh.
    let disk = RamDisk::new(vec![0xAB; BPS * 4], BPS);
    let short = for_all_in(0, BPS as u64 - 1, |n| {
        let mut buf = vec![0u8; n as usize];
        !disk.read_sector(0, &mut buf) && buf.iter().all(|&b| b == 0)
    });
    assert!(short.is_proven_nonvacuous(), "a short buffer was accepted or partially written: {short:?}");

    // Writes: the default trait implementation is a READ-ONLY device, and a writable one must
    // round-trip exactly the sectors it addresses and refuse the rest.
    let pattern = vec![0x5Cu8; BPS];
    let wr = for_all_in(0, 7, |lba| {
        let mut d = RamDisk::new(vec![0u8; BPS * 4], BPS);
        // Accepted exactly for the sectors the device holds, and a refused write must leave the
        // image untouched — a partial write is worse than no write.
        let ok = d.write_sector(lba, &pattern);
        ok == (lba < 4) && (ok || d.image().iter().all(|&b| b == 0))
    });
    assert!(wr.is_proven_nonvacuous(), "an out-of-range write was accepted: {wr:?}");

    // A SHORT source buffer must be refused, at every length below a sector. The read path had this
    // swept and the write path did not — and a write that takes what it is given and pads the rest
    // with whatever was already there is a silent corruption of the sector's tail.
    let short_w = for_all_in(0, BPS as u64 - 1, |n| {
        let mut d = RamDisk::new(vec![0x11u8; BPS * 2], BPS);
        !d.write_sector(0, &vec![0xEEu8; n as usize]) && d.image().iter().all(|&b| b == 0x11)
    });
    assert!(short_w.is_proven_nonvacuous(), "a short write was accepted or partially applied: {short_w:?}");

    // A buffer LONGER than a sector writes exactly one sector and never spills into the next.
    let long_w = for_all_in(BPS as u64, BPS as u64 * 2, |n| {
        let mut d = RamDisk::new(vec![0x11u8; BPS * 2], BPS);
        d.write_sector(0, &vec![0xEEu8; n as usize])
            && d.image()[..BPS].iter().all(|&b| b == 0xEE)
            && d.image()[BPS..].iter().all(|&b| b == 0x11)
    });
    assert!(long_w.is_proven_nonvacuous(), "a long write spilled past its sector: {long_w:?}");

    // Every addressable sector, written and then read back through a RECONSTRUCTED device — a
    // "reboot" against the same storage, which is the property persistence actually means.
    let persisted = for_all_in(0, 3, |lba| {
        let mut d = RamDisk::new(vec![0u8; BPS * 4], BPS);
        if !d.write_sector(lba, &pattern) || !d.flush() {
            return false;
        }
        let rebooted = RamDisk::new(d.image().to_vec(), BPS);
        let mut b = vec![0u8; BPS];
        rebooted.read_sector(lba, &mut b) && b == pattern
            // and no other sector was disturbed
            && (0..4).filter(|&o| o != lba).all(|o| {
                let mut c = vec![0u8; BPS];
                rebooted.read_sector(o, &mut c) && c.iter().all(|&x| x == 0)
            })
    });
    assert!(persisted.is_proven_nonvacuous(), "a write did not survive the remount: {persisted:?}");

    struct Rom(Vec<u8>);
    impl BlockDevice for Rom {
        fn sector_size(&self) -> usize {
            BPS
        }
        fn sector_count(&self) -> u64 {
            (self.0.len() / BPS) as u64
        }
        fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
            match self.0.get(lba as usize * BPS..(lba as usize + 1) * BPS) {
                Some(s) if buf.len() >= BPS => {
                    buf[..BPS].copy_from_slice(s);
                    true
                }
                _ => false,
            }
        }
    }
    let ro = for_all_in(0, 7, |lba| {
        let mut rom = Rom(vec![0u8; BPS * 4]);
        !rom.write_sector(lba, &pattern) && rom.0.iter().all(|&b| b == 0) && rom.flush()
    });
    assert!(ro.is_proven_nonvacuous(), "the read-only default accepted a write: {ro:?}");
}

// ── S5 — the ROOT directory's own chain is bounded too ───────────────────────────────────────────

/// S4 asserts that nothing spins. It could not have caught this, and the reason is worth keeping.
///
/// `wirings()` varies the FAT entries of the FILE's clusters — `DATA` is `[3, 4, 5]` — and never
/// writes entry **2**, which is the ROOT directory's own link. So the one chain in this reader that
/// carried no bound was the one chain S4's domain could not make cycle: 27 wirings swept, "nothing
/// spins" reported, and the only thing that spins structurally out of reach. That is vacuity by
/// domain, occurring inside the proof whose entire subject is termination.
///
/// What it hid: `find_in_root` initialised `steps = fat_entry_count(bpb)` and then never decremented
/// or read it, while the doc comment directly above claimed *"A chain longer than `fat_entry_count`
/// links has provably cycled and is refused."* It was not refused. The variable was dead, and the
/// compiler reported the whole defect as an unused-variable warning — which is what a kernel-side
/// infinite loop on attacker-supplied removable media looks like from the outside.
#[test]
fn proof_s5_a_cyclic_root_directory_chain_is_refused() {
    const SECTORS: usize = 8;

    // Both hops are DESCRIBABLE (entry < 128, the table is one sector) and ADDRESSABLE (sector < 8).
    // That is the point: neither `describable` nor a failing device read can stop this walk, so the
    // step bound is the only thing that can. On a minimal volume the two are indistinguishable.
    let cyclic = vec![(2u32, 3u32), (3u32, 2u32)];
    let mut img = image_of(SECTORS, &cyclic, 3, BPS as u32);

    // Delete every slot in both root clusters so the scan never matches the name and never meets the
    // 0x00 end-of-directory marker — every pass therefore reaches the chain step.
    for b in img[BPS * 2..BPS * 4].iter_mut() {
        *b = 0xE5;
    }

    let got = within(20, "find_in_root over a cyclic root chain", move || {
        read_file(&RamDisk::new(img, BPS), NAME)
    });

    assert!(
        matches!(got, Err(FatError::BadChain)),
        "a root chain cycling among valid, describable, addressable clusters must be refused by the \
         step bound, and the error must name the CHAIN rather than the device. got {got:?}"
    );
}
