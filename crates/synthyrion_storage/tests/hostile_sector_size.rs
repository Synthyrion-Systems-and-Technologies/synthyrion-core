// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! **A stranger's disk must be refused, never a panic** — `write_file` on a BPB that declares a sector
//! smaller than one 32-byte directory record.
//!
//! # Found 2026-09-11, lane H3-SATA, by reading the divisor rather than the happy path
//!
//! `synthyrion_fs_fat::Bpb::parse` refuses `bytes_per_sector == 0` and nothing else. `find_free_slot_in_root`
//! then computed `entries_per_sector = bytes_per_sector / 32` and divided a record index by it — so a
//! volume declaring 16-byte sectors made that quotient ZERO and the division trap. In the kernel that is
//! not an error return: it is a panic in the storage path, delivered by whatever disk is plugged in.
//! The fix computes the slot from the record's byte offset in the run the DEVICE returned, divided by
//! the device's own sector size — which `read_run` has already proven non-zero by returning at all.

use std::panic::{catch_unwind, AssertUnwindSafe};

use synthyrion_storage::{fat32_blank_image, write_file, RamDisk};

fn name(base: &str, ext: &str) -> [u8; 11] {
    let mut n = [b' '; 11];
    n[..base.len()].copy_from_slice(base.as_bytes());
    n[8..8 + ext.len()].copy_from_slice(ext.as_bytes());
    n
}

/// ⚠ THE FIRST VERSION OF THIS TEST COULD NOT FAIL, and passed against the unfixed code. It wrote a
/// 7-byte payload, and a payload needs a cluster: on these geometries the allocation refuses first and
/// `write_file` returns before it ever reaches the slot search that divides. An EMPTY file allocates
/// nothing and goes straight to the slot search -- that is the input that reaches the divisor, so it is
/// the one this test is built around. Both are kept: the non-empty case pins that the earlier refusal
/// stays a refusal.
#[test]
fn a_bpb_declaring_sectors_smaller_than_a_directory_record_does_not_panic() {
    for claimed in [1u16, 16, 31] {
        for payload in [&b""[..], &b"payload"[..]] {
            let mut img = fat32_blank_image(2, 8);
            img[0x0B..0x0D].copy_from_slice(&claimed.to_le_bytes());
            let mut disk = RamDisk::new(img, 512);
            let verdict = catch_unwind(AssertUnwindSafe(|| write_file(&mut disk, &name("X", "TXT"), payload)));
            assert!(
                verdict.is_ok(),
                "write_file PANICKED on a volume whose BPB claims {claimed}-byte sectors ({}-byte payload) -- \
                 a hostile disk must be refused or written, never able to crash the storage path",
                payload.len()
            );
        }
    }
}
