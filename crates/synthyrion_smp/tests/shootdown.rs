// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F23 unit 2: the shootdown decisions, one by one. Each names the plant (`--features plant_shoot_*`) that turns it RED. The interleaving proof is `synthyrion_kmath::smptlb`.
use synthyrion_smp::shootdown::*;

#[test]
fn the_unmap_runs_change_flush_post_wait_release_free_in_that_order() {
    use UnmapStep::*;
    // red under plant_shoot_no_post, _no_local_flush, _release_before_acks, _free_before_acks
    assert_eq!(unmap_steps(), &[Acquire, ChangePt, FlushLocal, Post, WaitAcks, Release, FreeFrame]);
}

#[test]
fn a_target_flushes_before_it_acknowledges() {
    // red under plant_shoot_ack_before_flush
    assert_eq!(handler_steps(), &[HandlerStep::Flush, HandlerStep::Ack]);
}

#[test]
fn the_initiator_is_never_its_own_target_and_every_other_active_core_is() {
    // red under plant_shoot_targets_empty
    assert_eq!(targets(0b1111, 2), 0b1011);
    assert_eq!(targets(0b0001, 0), 0);
}

#[test]
fn a_core_that_enters_is_recorded_and_one_that_leaves_unflushed_stays() {
    // red under plant_shoot_mask_enter_forgotten / plant_shoot_mask_leave_unflushed
    assert_eq!(mask_enter(0b0100, 1), 0b0110);
    assert_eq!(mask_leave(0b0110, 1, true), 0b0100, "flushed: gone from the mask");
    assert_eq!(mask_leave(0b0110, 1, false), 0b0110, "kept (tagged TLB): its entries are live, it stays");
}

#[test]
fn the_wait_ends_only_when_every_target_has_acknowledged() {
    // red under plant_shoot_complete_early
    let p = 0b1010;
    assert!(!complete(p));
    let p = ack(p, 1);
    assert!(!complete(p), "one acknowledgement of two is not enough");
    assert!(complete(ack(p, 3)));
}

#[test]
fn a_core_spinning_for_the_lock_takes_the_shootdown_interrupt() {
    // red under plant_shoot_spin_irq_off
    assert!(spin_services_ipis());
}
