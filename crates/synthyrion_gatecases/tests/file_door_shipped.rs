// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **FILE-BACKING-SHIPPED-NONE-1: the SHIPPED file map is unchanged.** This crate builds `microkernel` WITHOUT `file-host` (host-emu and vault-host only), exactly the door-less configuration the shipped images have.
//! A file map (`MapMemory` mode FILE) there answers what it always answered in a shipped image with no backing attached: `Invalid` (there is nowhere to send it). (With object creation sealed the first answer is `Denied`, kept ahead of `Invalid` in the shipped `map_file`.) No page cache exists.
//! The host tests that DO attach a backing (`microkernel/tests/file_door.rs`, `file_grants_in_frame.rs`, `file_mappings.rs`) run with the door on and are unchanged.
#![forbid(unsafe_code)]

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, MAP_MODE_FILE};

const PAGE: u64 = 4096;

fn fmap(k: &mut Kernel, id: u64, virt: u64, file: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, PAGE, MAP_MODE_FILE, file] })
}

#[test]
fn a_file_map_without_the_file_door_is_invalid_and_nothing_is_mapped() {
    let mut k = Kernel::with_secret(*b"synt.gatecases.filedoor.shipped.synt.gatecases.filedoor.shipped.");
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    let task = k.spawn_authorized(&auth, false, 1).expect("an unconfined task");
    // no file backing exists in this build: the answer is Invalid, for any file, and nothing is mapped
    let before = k.translate(task, 0x4000).0;
    assert_eq!(fmap(&mut k, task, 0x4000, 1), SysResult::Invalid, "a file map has nowhere to go");
    assert_eq!(fmap(&mut k, task, 0x5000, 99), SysResult::Invalid, "for any file");
    assert_eq!(k.translate(task, 0x4000).0, before, "nothing was mapped");
}
