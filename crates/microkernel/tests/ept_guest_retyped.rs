// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F6-SCENES: the guest-RAM EPT on the REAL-MEMORY path** (`retype_ept_guest_on`). The Linux scene's guest maps its RAM write+execute (a guest decompresses and runs code in its own memory), which
//! GUEST-WX-1 allows only through the NAMED RIGHT `EPT_GUEST_WX` on that space's capability. `ept_create_guest` gives it but is a legacy creator (refused once object creation is sealed); the retyped
//! `retype_ept_on` space has no such right. `retype_ept_guest_on` is the retyped space WITH the right, gated like `ept_create_guest` (hypervisor authority WRITE **and** GRANT).
//! Fail-first plant:  cargo test -p microkernel --test ept_guest_retyped --features plant_hv_wx_noauth   (the creation authority needs only WRITE: `needs_write_and_grant` goes RED)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::Rights;
use hypervisor::{Access, Perms};
use microkernel::{Backend, HvError, Kernel, ObjError, RetypeKind, EPT_GUEST_WX};

const M2: u64 = 2 << 20;

fn weak(k: &Kernel) -> synthyrion_capauth::SealedCap {
    k.sealed_hv_cap(Rights::WRITE)
}
fn strong(k: &Kernel) -> synthyrion_capauth::SealedCap {
    k.sealed_hv_cap(Rights::WRITE.union(Rights::GRANT))
}

#[test]
fn needs_write_and_grant() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.gretype.001synt.microkernel.ept.gretype.001");
    let ut = k.create_root_untyped(1100).unwrap();
    assert_eq!(k.retype_ept_guest_on(&ut, &weak(&k), Backend::Vmx).err(), Some(ObjError::Denied), "WRITE alone is not enough");
    assert_eq!(k.retype_ept_guest_on(&ut, &k.sealed_hv_cap(Rights::READ), Backend::Vmx).err(), Some(ObjError::Denied));
    assert!(k.retype_ept_guest_on(&ut, &strong(&k), Backend::Vmx).is_ok());
}

#[test]
fn the_retyped_guest_space_maps_write_plus_execute_and_the_plain_retyped_space_does_not() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.gretype.002synt.microkernel.ept.gretype.002");
    let ut = k.create_root_untyped(1100).unwrap();
    let guest = k.retype_ept_guest_on(&ut, &strong(&k), Backend::Vmx).expect("a retyped guest space");
    assert!(guest.allows(EPT_GUEST_WX));
    let plain = k.retype_ept_on(&ut, &strong(&k), Backend::Vmx).expect("a plain retyped space");
    assert!(!plain.allows(EPT_GUEST_WX), "retype_ept_on does not give the right");
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).unwrap().remove(0);
    let f = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    k.ept_provision(&guest, &ut, 0x4000_0000, true).expect("tables for a 2 MiB leaf");
    assert_eq!(k.ept_map(&guest, 0x4000_0000, &big, Perms::rwx()), Ok(()));
    for a in [Access::Read, Access::Write, Access::Execute] {
        assert!(k.ept_access(&guest, 0x4000_0000 + M2 - 8, a).is_ok(), "{a:?}");
    }
    k.ept_provision(&plain, &ut, 0x1000, false).expect("tables for a 4 KiB leaf");
    assert_eq!(k.ept_map(&plain, 0x1000, &f, Perms::rwx()), Err(HvError::WriteExecute));
}

/// Works AFTER object creation is sealed (a retyped object is the gated path), where `ept_create_guest` is refused.
#[test]
fn it_works_after_the_seal_where_the_legacy_creator_is_refused() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.gretype.003synt.microkernel.ept.gretype.003");
    let ut = k.create_root_untyped(1100).unwrap();
    assert!(k.seal_object_creation(&k.sealed_spawn_cap(Rights::WRITE)).is_ok());
    assert_eq!(k.ept_create_guest(&strong(&k)).err(), Some(HvError::Denied), "the legacy creator is closed");
    assert!(k.retype_ept_guest_on(&ut, &strong(&k), Backend::Vmx).is_ok(), "the retyped one is not");
}

/// `frame_real_base` answers for a 2 MiB frame (where `frame_real_phys` does not) and agrees with `frame_real_phys` for a 4 KiB one; on the default arena the real address is the model address.
#[test]
fn the_real_base_of_a_frame_of_any_size() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ept.gretype.004synt.microkernel.ept.gretype.004");
    let ut = k.create_root_untyped(1100).unwrap();
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).unwrap().remove(0);
    let small = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    assert_eq!(k.frame_real_phys(&big), None, "a big frame has no 4 KiB physical address");
    assert_eq!(k.frame_real_base(&big), k.frame_base(&big));
    assert_eq!(k.frame_real_base(&small), k.frame_real_phys(&small));
    assert!(k.frame_real_base(&big).is_some_and(|b| b % M2 == 0), "retyped 2 MiB frames start 2 MiB-aligned");
}
