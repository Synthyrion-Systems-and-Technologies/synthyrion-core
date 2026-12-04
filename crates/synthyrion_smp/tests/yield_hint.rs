// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F23 item 4 -- the waiter's yield hint** (`synthyrion_smp::lock::{wait_action, wait_poll, lock_offering}`, `synthyrion_smp::pvyield`). The hint adds a call on the "not yet" path and nothing else: these tests pin
//! WHEN it is made, that it leaves the lock exactly as it was, and that a platform is only taken for a cooperating one on KVM's own signature and feature bit.
//! Each test names the planted fault that turns it RED:
//!   cargo test -p synthyrion_smp --test yield_hint --features plant_wait_yield_always    (every poll offers the CPU)
//!   cargo test -p synthyrion_smp --test yield_hint --features plant_wait_yield_never     (the offer is never made)
//!   cargo test -p synthyrion_smp --test yield_hint --features plant_wait_hint_bumps_serving (the offer path writes `serving`)
//!   cargo test -p synthyrion_smp --test yield_hint --features plant_pv_detect_any_hypervisor (TCG / Hyper-V are taken for KVM)
#![forbid(unsafe_code)]

use synthyrion_smp::lock::{wait_action, TicketLock, WaitAction, YIELD_AFTER_POLLS};
use synthyrion_smp::pvyield::{detect, kvm_yield_args, PvYield, KVM_FEATURE_PV_SCHED_YIELD, KVM_HC_SCHED_YIELD, KVM_SIGNATURE};

/// **The offer is made exactly every YIELD_AFTER_POLLS polls, never on the first, never otherwise.**
#[test]
fn the_offer_comes_every_n_polls_and_only_then() {
    assert_eq!(wait_action(0), WaitAction::Pause, "poll 0 is not a poll that said no");
    assert_eq!(wait_action(1), WaitAction::Pause, "the first poll that says no only pauses");
    for k in 1..=5u32 {
        let at = k * YIELD_AFTER_POLLS;
        assert_eq!(wait_action(at), WaitAction::Yield, "poll {at}");
        assert_eq!(wait_action(at - 1), WaitAction::Pause, "poll {}", at - 1);
        assert_eq!(wait_action(at + 1), WaitAction::Pause, "poll {}", at + 1);
    }
    let yields = (1..=10 * YIELD_AFTER_POLLS).filter(|&p| wait_action(p) == WaitAction::Yield).count();
    assert_eq!(yields, 10, "ten yields in ten periods");
}

/// **A poll with the hint leaves the lock exactly as `ready` left it, whatever the hint does.** A held lock, a waiter polling `3 * YIELD_AFTER_POLLS` times: the offer is called three times, `next` and
/// `serving` never change, the answer is "not yet" each time, and once the holder releases the waiter is admitted on its own ticket.
#[test]
fn a_poll_with_the_hint_leaves_the_lock_unchanged_and_admits_in_order() {
    let l = TicketLock::new();
    let holder = l.lock();
    assert_eq!(holder, 0);
    let t = l.take();
    assert_eq!(t, 1, "the waiter's ticket");
    let before = l.snapshot();
    let (mut polls, mut offers) = (0u32, 0u32);
    for _ in 0..3 * YIELD_AFTER_POLLS {
        assert!(!l.wait_poll(t, &mut polls, &mut || offers += 1), "the holder still has the lock");
        assert_eq!(l.snapshot(), before, "a poll (hint or not) writes no lock state");
    }
    assert_eq!(offers, 3, "three offers in three periods");
    l.unlock();
    assert!(l.wait_poll(t, &mut polls, &mut || offers += 1), "released: this ticket is served");
    assert_eq!(offers, 3, "a served poll offers nothing");
    l.unlock();
    assert_eq!(l.snapshot(), (2, 2), "both tickets were served and released");
}

/// **`lock_offering` is `lock` plus the offer: with the lock free it takes its ticket and offers nothing; the ticket it returns is the lock's order.**
#[test]
fn lock_offering_on_a_free_lock_offers_nothing_and_returns_the_ticket() {
    let l = TicketLock::new();
    let mut offers = 0u32;
    assert_eq!(l.lock_offering(&mut || offers += 1), 0);
    assert_eq!(offers, 0);
    l.unlock();
    assert_eq!(l.lock_offering(&mut || offers += 1), 1);
    assert_eq!(offers, 0);
    l.unlock();
    assert_eq!(l.lock(), 2, "`lock` is the same call with a hint that does nothing");
}

/// **Only KVM's own signature plus its feature bit is a cooperating platform.** TCG, Hyper-V, an empty signature, KVM without the feature bit and no hypervisor at all offer nothing.
#[test]
fn only_kvm_with_the_yield_feature_is_taken_for_a_cooperating_platform() {
    assert_eq!(detect(true, KVM_SIGNATURE, KVM_FEATURE_PV_SCHED_YIELD), PvYield::KvmSchedYield);
    assert_eq!(detect(true, KVM_SIGNATURE, KVM_FEATURE_PV_SCHED_YIELD | 0xFF), PvYield::KvmSchedYield, "other feature bits do not matter");
    assert_eq!(detect(true, *b"TCGTCGTCGTCG", KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "QEMU TCG");
    assert_eq!(detect(true, *b"Microsoft Hv", KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "Hyper-V");
    assert_eq!(detect(true, [0; 12], KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "no signature");
    assert_eq!(detect(true, KVM_SIGNATURE, 0), PvYield::None, "KVM without KVM_FEATURE_PV_SCHED_YIELD");
    assert_eq!(detect(true, KVM_SIGNATURE, !KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "every other feature bit but that one");
    assert_eq!(detect(false, KVM_SIGNATURE, KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "the hypervisor bit is clear");
    let mut near = KVM_SIGNATURE;
    near[11] = b'X';
    assert_eq!(detect(true, near, KVM_FEATURE_PV_SCHED_YIELD), PvYield::None, "a signature one byte off");
}

/// **The directed-yield call is KVM's: rax 11, rbx the destination APIC id.**
#[test]
fn the_kvm_yield_call_names_its_number_and_the_destination() {
    assert_eq!(kvm_yield_args(7), (KVM_HC_SCHED_YIELD, 7));
    assert_eq!(kvm_yield_args(0x101), (11, 0x101), "an APIC id above 255 is carried whole");
}
