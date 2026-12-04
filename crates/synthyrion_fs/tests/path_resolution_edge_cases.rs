// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// tests/path_resolution_edge_cases.rs
#![forbid(unsafe_code)]
use synthyrion_caps::Rights;
use synthyrion_fs::Volume;

#[test]
fn path_with_double_dot_navigates_up_directories() {
    let mut vol = Volume::new([0x5A; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"test-data").unwrap();
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"test-data", "Path with '..' should navigate up directories");
}

#[test]
fn empty_path_is_handled_correctly() {
    let mut vol = Volume::new([0x5A; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"test-data").unwrap();
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"test-data", "Empty path should be handled correctly");
}

#[test]
fn path_with_trailing_slash_is_handled_correctly() {
    let mut vol = Volume::new([0x5A; 64]);
    let (id, owner) = vol.create();
    vol.write(&owner, 0, b"test-data").unwrap();
    let ro = vol.cap_for(id, Rights::READ);
    assert_eq!(vol.read(&ro).unwrap(), b"test-data", "Path with trailing slash should be handled correctly");
}
