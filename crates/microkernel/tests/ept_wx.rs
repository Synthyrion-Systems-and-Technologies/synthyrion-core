// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **GUEST-WX-1 (owner ruling 2026-10-30): write+execute mappings exist ONLY in a guest's own EPT leaves, by a NAMED RIGHT on that VM's EPT capability, never by default.** Every SYNTHYRION and host
//! mapping stays strictly W^X (KERNEL-EXEC-MAP-1 unchanged for them). The right is `EPT_GUEST_WX` (the EXECUTE bit of the EPT object capability): `ept_create` does not give it,
//! `ept_create_guest` (hypervisor authority WRITE **and** GRANT) does, attenuation can drop it and nothing can add it. The three plants the ruling names, as tests:
//!   1. a HOST mapping that requests W+X is refused  (`a_host_mapping_requesting_write_plus_execute_is_refused`)
//!   2. a guest EPT WITHOUT the right requesting W+X is refused  (`a_guest_ept_without_the_right_cannot_map_write_plus_execute`)
//!   3. a guest EPT WITH the right is allowed  (`a_guest_ept_with_the_right_maps_write_plus_execute_at_4kib_and_2mib`)
//! Fail-first plants:  cargo test -p microkernel --test ept_wx --features plant_hv_wx_noright   (any EPT capability may map W+X: 2 goes RED)
//!                     cargo test -p microkernel --test ept_wx --features plant_hv_wx_noauth    (the creation authority needs only WRITE: `creating_a_guest_ept_needs_write_and_grant` goes RED)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::Rights;
use hypervisor::{Access, Perms};
use microkernel::{HvError, Kernel, RetypeKind, EPT_GUEST_WX};

const M2: u64 = 2 << 20;

fn weak(k: &Kernel) -> synthyrion_capauth::SealedCap {
    k.sealed_hv_cap(Rights::WRITE)
}
fn strong(k: &Kernel) -> synthyrion_capauth::SealedCap {
    k.sealed_hv_cap(Rights::WRITE.union(Rights::GRANT))
}

/// **Plant 1: a HOST mapping that requests W+X is refused.** The host's own address spaces (the VSpace / `MapMemory` path, not an EPT) have no such right at all: W^X is unconditional.
#[test]
fn a_host_mapping_requesting_write_plus_execute_is_refused() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.wx.host.001synt.microkernel.ept.wx.host.001");
    let root = k.create_root_untyped(2048).expect("region");
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, 0xA000_0000), Ok(true));
    let exec = k.sealed_exec_map_cap(Rights::MAP.union(Rights::EXECUTE));
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let small = k.retype(&root, RetypeKind::Frame, 1).expect("a frame")[0];
    // even with the executable-map authority in hand, writable + executable is `WriteXorExecute`: there is no right that lifts it for a host mapping
    assert_eq!(k.map_frame(t, &big, 0x4000_0000, true, true, Some(&exec)), Err(microkernel::MapError::WriteXorExecute));
    assert_eq!(k.map_frame(t, &small, 0x1000, true, true, Some(&exec)), Err(microkernel::MapError::WriteXorExecute));
}

/// **Plant 2: a guest EPT WITHOUT the right requesting W+X is refused**, 4 KiB and 2 MiB; the ordinary `ept_create` capability does not carry the right, and a guest-RAM capability that was
/// ATTENUATED to drop it is refused too (the right lives in the capability, not in the space).
#[test]
fn a_guest_ept_without_the_right_cannot_map_write_plus_execute() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.wx.guest.01synt.microkernel.ept.wx.guest.01");
    let plain = k.ept_create(&weak(&k)).expect("an ordinary EPT");
    assert!(!plain.allows(EPT_GUEST_WX), "ept_create does not give the right");
    let ut = k.create_root_untyped(1100).unwrap();
    let f = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).unwrap().remove(0);
    assert_eq!(k.ept_map(&plain, 0x1000, &f, Perms::rwx()), Err(HvError::WriteExecute));
    assert_eq!(k.ept_map(&plain, 0x4000_0000, &big, Perms::rwx()), Err(HvError::WriteExecute));
    // a capability that HAD the right and was attenuated without it
    let guest = k.ept_create_guest(&strong(&k)).expect("a guest EPT");
    assert!(guest.allows(EPT_GUEST_WX));
    let no_right = guest.attenuate(Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT));
    assert!(!no_right.allows(EPT_GUEST_WX));
    assert_eq!(k.ept_map(&no_right, 0x1000, &f, Perms::rwx()), Err(HvError::WriteExecute), "dropping the right from the capability drops the permission");
    // every mapping that is NOT write+execute still works through the plain capability (the rule is only about W+X)
    assert_eq!(k.ept_map(&plain, 0x2000, &f, Perms::rw()), Ok(()));
}

/// **Plant 3: a guest EPT WITH the right is allowed** -- 4 KiB and 2 MiB -- and the guest may write, read AND execute them. The right is on that capability only: another EPT stays W^X.
#[test]
fn a_guest_ept_with_the_right_maps_write_plus_execute_at_4kib_and_2mib() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.wx.guest.02synt.microkernel.ept.wx.guest.02");
    let guest = k.ept_create_guest(&strong(&k)).expect("a guest EPT");
    let other = k.ept_create(&weak(&k)).expect("another EPT");
    let ut = k.create_root_untyped(1100).unwrap();
    let f = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    let g = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).unwrap().remove(0);
    assert_eq!(k.ept_map(&guest, 0x1000, &f, Perms::rwx()), Ok(()));
    assert_eq!(k.ept_map(&guest, 0x4000_0000, &big, Perms::rwx()), Ok(()));
    for gpa in [0x1000u64, 0x4000_0000, 0x4000_0000 + M2 - 8] {
        for a in [Access::Read, Access::Write, Access::Execute] {
            assert!(k.ept_access(&guest, gpa, a).is_ok(), "{gpa:#x} {a:?}");
        }
    }
    assert_eq!(k.ept_map(&other, 0x1000, &g, Perms::rwx()), Err(HvError::WriteExecute), "the right is on one capability, not a global flag");
}

/// **Creating a guest EPT needs WRITE and GRANT on the hypervisor authority** (stronger than `ept_create`'s WRITE); a read-only authority needs nothing less than refusal.
#[test]
fn creating_a_guest_ept_needs_write_and_grant() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.wx.auth.001synt.microkernel.ept.wx.auth.001");
    assert_eq!(k.ept_create_guest(&weak(&k)).err(), Some(HvError::Denied), "WRITE alone is not enough");
    assert_eq!(k.ept_create_guest(&k.sealed_hv_cap(Rights::READ)).err(), Some(HvError::Denied));
    assert!(k.ept_create_guest(&strong(&k)).is_ok());
}
