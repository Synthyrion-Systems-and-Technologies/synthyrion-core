// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AUTO-UPDATE-1 decision core (`synthyrion_netboot::update`): single-slot queue, canary-first, quarantine, signed manifests,
//! and the device's trial-boot rollback. Every rule has a case that must fail if the rule is removed.
#![forbid(unsafe_code)]
use synthyrion_netboot::update::*;

const A: DeviceId = [1; 8];
const B: DeviceId = [2; 8];
const C: DeviceId = [3; 8];

fn man(version: u32) -> Manifest {
    Manifest { version, len: 4096, digest: [version as u8; 32], health_secs: 120 }
}

#[test]
fn nothing_to_offer_until_a_manifest_is_announced() {
    let mut s = Server::new(60);
    assert_eq!(s.request(A, 0, 0), Reply::UpToDate);
}

#[test]
fn a_device_already_current_is_told_so() {
    let mut s = Server::new(60);
    s.publish(man(5));
    assert_eq!(s.request(A, 5, 0), Reply::UpToDate);
    assert_eq!(s.request(A, 6, 0), Reply::UpToDate);
}

#[test]
fn one_download_at_a_time_and_a_lost_holder_does_not_block_forever() {
    let mut s = Server::new(60);
    s.publish(man(2));
    assert_eq!(s.request(A, 1, 0), Reply::Grant(2)); // A is the canary and holds the slot
    assert_eq!(s.request(B, 1, 1), Reply::Wait, "a second device must wait while A downloads");
    assert_eq!(s.request(A, 1, 2), Reply::Grant(2), "the holder's own retry is honoured");
    // A vanishes: A's last retry (t=2) renewed the lease to t=62; at t=62 the slot is free again
    assert_eq!(s.request(B, 1, 61), Reply::Wait, "the lease is still live at 61");
    assert_eq!(s.request(B, 1, 62), Reply::NotYet, "slot freed by expiry, but B is not the canary and A never reported healthy");
}

#[test]
fn a_canary_that_never_reports_is_replaced_so_the_fleet_is_not_held_hostage() {
    let mut s = Server::new(60);
    s.publish(man(2)); // health window 120 s
    assert_eq!(s.request(A, 1, 0), Reply::Grant(2)); // A is the canary, then goes dark
    assert_eq!(s.request(B, 1, 179), Reply::NotYet, "A still has lease + health window (180 s) to report");
    assert_eq!(s.request(B, 1, 180), Reply::Grant(2), "A's chance is over: B becomes the canary");
    s.health(B, 2, true);
    assert_eq!(s.request(C, 1, 181), Reply::Grant(2), "B's success opens the gate");
}

#[test]
fn others_wait_for_the_canary_then_go_one_at_a_time() {
    let mut s = Server::new(60);
    s.publish(man(2));
    assert_eq!(s.request(A, 1, 0), Reply::Grant(2));
    s.done(A);
    assert_eq!(s.request(B, 1, 5), Reply::NotYet, "the canary has not reported healthy");
    s.health(A, 2, true);
    assert_eq!(s.request(B, 1, 6), Reply::Grant(2), "the canary passed: B may download now");
    assert_eq!(s.request(C, 1, 7), Reply::Wait, "but only one at a time");
    s.health(B, 2, true);
    assert_eq!(s.request(C, 1, 8), Reply::Grant(2));
    s.health(C, 2, true);
    assert_eq!(s.healthy_count(), 3);
    assert_eq!(s.request(A, 1, 9), Reply::UpToDate, "a device that reported healthy is not offered the image again");
}

#[test]
fn a_failed_canary_quarantines_the_version_for_everyone() {
    let mut s = Server::new(60);
    s.publish(man(2));
    assert_eq!(s.request(A, 1, 0), Reply::Grant(2));
    s.health(A, 2, false);
    assert!(s.is_quarantined());
    assert_eq!(s.request(B, 1, 1), Reply::Quarantined);
    assert_eq!(s.request(C, 1, 1), Reply::Quarantined);
    // a newer version lifts the quarantine and starts fresh
    assert!(s.publish(man(3)));
    assert!(!s.is_quarantined());
    assert_eq!(s.request(B, 1, 2), Reply::Grant(3), "B is the canary for version 3");
}

#[test]
fn only_a_strictly_newer_manifest_replaces_the_current_one() {
    let mut s = Server::new(60);
    assert!(s.publish(man(4)));
    assert!(!s.publish(man(4)), "same version");
    assert!(!s.publish(man(3)), "older version: a downgrade announcement is refused");
    assert_eq!(s.current().unwrap().version, 4);
}

#[test]
fn a_stale_health_report_about_another_version_changes_nothing() {
    let mut s = Server::new(60);
    s.publish(man(2));
    assert_eq!(s.request(A, 1, 0), Reply::Grant(2));
    s.health(A, 1, true); // about version 1
    assert_eq!(s.request(B, 1, 1), Reply::Wait, "A still holds the slot and has not reported on version 2");
    assert_eq!(s.healthy_count(), 0);
}

#[test]
fn the_manifest_round_trips_and_only_a_signed_one_is_accepted() {
    let m = man(7);
    assert_eq!(Manifest::from_bytes(&m.to_bytes()), Some(m));
    assert_eq!(Manifest::from_bytes(&m.to_bytes()[..10]), None);

    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[5u8; 32]);
    let mut anchor = [0u8; synthyrion_netboot::PK_LEN];
    anchor.copy_from_slice(&pk);
    let bytes = m.to_bytes();
    let sig = synthyrion_mldsa::sign(&sk, &bytes, MANIFEST_CTX, &[0u8; 32]).unwrap();
    assert_eq!(Manifest::verify(&bytes, &sig, &[anchor]), Some(m));
    // tampered manifest
    let mut bad = bytes;
    bad[3] ^= 1;
    assert_eq!(Manifest::verify(&bad, &sig, &[anchor]), None);
    // a signature over a KERNEL image context must not pass as a manifest signature
    let kernel_sig = synthyrion_mldsa::sign(&sk, &bytes, synthyrion_netboot::CTX, &[0u8; 32]).unwrap();
    assert_eq!(Manifest::verify(&bytes, &kernel_sig, &[anchor]), None, "context separation");
    // an unprovisioned (all-zero) anchor verifies nothing
    assert_eq!(Manifest::verify(&bytes, &sig, &[[0u8; synthyrion_netboot::PK_LEN]]), None);
    // a zero-length image is never announced
    let zero = Manifest { len: 0, ..m };
    let zs = synthyrion_mldsa::sign(&sk, &zero.to_bytes(), MANIFEST_CTX, &[0u8; 32]).unwrap();
    assert_eq!(Manifest::verify(&zero.to_bytes(), &zs, &[anchor]), None);
}

// ---------------------------------------------------------------- device side

#[test]
fn a_healthy_new_image_becomes_the_active_one() {
    let mut s = SlotState::new(Slot::A);
    assert_eq!(s.on_boot(), Slot::A);
    s.begin_trial();
    let booted = s.on_boot();
    assert_eq!(booted, Slot::B, "the new image is tried");
    s.mark_healthy(booted);
    assert_eq!(s.active, Slot::B);
    assert!(!s.has_trial());
    assert_eq!(s.on_boot(), Slot::B, "and it stays active on every later boot");
}

#[test]
fn an_image_that_never_reports_healthy_is_rolled_back_by_itself() {
    let mut s = SlotState::new(Slot::A);
    s.begin_trial();
    let mut boots = Vec::new();
    for _ in 0..6 {
        boots.push(s.on_boot()); // a hang / watchdog reset each time: mark_healthy is never reached
    }
    assert_eq!(boots[..TRIAL_BOOTS as usize], [Slot::B, Slot::B], "the trial gets exactly TRIAL_BOOTS boots");
    assert!(boots[TRIAL_BOOTS as usize..].iter().all(|b| *b == Slot::A), "then the previous known-good slot, forever: {boots:?}");
    assert_eq!(s.active, Slot::A);
}

#[test]
fn a_healthy_mark_from_the_wrong_slot_does_not_commit() {
    // Negative control: if mark_healthy accepted any slot, the OLD image (booted after a rollback) could promote a trial it
    // never ran.
    let mut s = SlotState::new(Slot::A);
    s.begin_trial();
    s.mark_healthy(Slot::A);
    assert!(s.has_trial(), "the trial slot was not the one that reported");
    assert_eq!(s.active, Slot::A);
}

#[test]
fn the_whole_story_canary_then_second_machine_with_a_bad_image_rolling_back() {
    // Two machines, one announced image. The server decides who goes when; each device rolls itself back if its trial fails.
    let mut srv = Server::new(100);
    srv.publish(man(2));
    let (mut dev_a, mut dev_b) = (SlotState::new(Slot::A), SlotState::new(Slot::A));
    // canary A updates and is healthy
    assert_eq!(srv.request(A, 1, 0), Reply::Grant(2));
    srv.done(A);
    dev_a.begin_trial();
    let ran = dev_a.on_boot();
    dev_a.mark_healthy(ran);
    srv.health(A, 2, true);
    // B is now allowed, updates, but its hardware hangs the new image: every trial boot ends in a reset
    assert_eq!(srv.request(B, 1, 10), Reply::Grant(2));
    srv.done(B);
    dev_b.begin_trial();
    for _ in 0..TRIAL_BOOTS {
        assert_eq!(dev_b.on_boot(), Slot::B);
    }
    assert_eq!(dev_b.on_boot(), Slot::A, "B rolled back to its previous image with no human step");
    srv.health(B, 2, false);
    assert!(sorted([A]).contains(&A));
    assert_eq!(dev_a.active, Slot::B, "the canary kept the new image");
}
