// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Row (multikernel memory ordering): the Release / Acquire orderings `mk.rs` uses are sufficient (the ring and the hand-off hold in every execution of the stated domain); weakening the `tail` publish, the reader's `tail`
//! load, or the slot-before-publish order each breaks a check; and the compare-and-set's own ordering is measured to be slack.
use super::*;

fn holds(o: MemOutcome) -> usize {
    match o {
        MemOutcome::Holds { states } => states,
        MemOutcome::Violated { what } => panic!("{what}"),
    }
}

fn violated(o: MemOutcome, bug: MemBug) -> String {
    match o {
        MemOutcome::Violated { what } => what,
        MemOutcome::Holds { states } => panic!("PLANT {bug:?} was NOT convicted over {states} states: the enumeration cannot fail on this property"),
    }
}

#[test]
fn the_ring_is_correct_under_release_acquire() {
    let n = holds(check_ring(MemBug::None));
    eprintln!("ring: {n} states, no stale or torn slot read, ids 1..=5 in order");
    assert!(n > 100, "{n} states");
}

#[test]
fn the_handoff_is_visible_to_the_joiner_under_release_acquire() {
    let n = holds(check_handoff(MemBug::None));
    eprintln!("hand-off: {n} states, B's join check succeeds and the scrubbed page is seen in every execution");
    assert!(n >= 9, "{n} states");
}

#[test]
fn two_competing_commits_have_exactly_one_winner() {
    let n = holds(check_competing_commits());
    eprintln!("competing commits: {n} states");
}

#[test]
fn a_relaxed_tail_publish_breaks_the_ring_and_the_handoff() {
    for (name, o) in [("ring", check_ring(MemBug::TailStoreRelaxed)), ("hand-off", check_handoff(MemBug::TailStoreRelaxed))] {
        let w = violated(o, MemBug::TailStoreRelaxed);
        eprintln!("TailStoreRelaxed / {name}: {w}");
    }
}

#[test]
fn a_relaxed_tail_load_breaks_the_ring_and_the_handoff() {
    for (name, o) in [("ring", check_ring(MemBug::TailLoadRelaxed)), ("hand-off", check_handoff(MemBug::TailLoadRelaxed))] {
        let w = violated(o, MemBug::TailLoadRelaxed);
        eprintln!("TailLoadRelaxed / {name}: {w}");
    }
}

#[test]
fn writing_the_slot_after_publishing_the_tail_breaks_the_ring() {
    let w = violated(check_ring(MemBug::SlotAfterTail), MemBug::SlotAfterTail);
    eprintln!("SlotAfterTail: {w}");
}

/// A measured finding: the hand-off's visibility does not rest on the compare-and-set's own ordering. With the CAS Relaxed every check still holds, because the ring's Release / Acquire carries the CAS and the scrub.
#[test]
fn the_compare_and_sets_own_ordering_is_not_what_the_handoff_rests_on() {
    holds(check_handoff(MemBug::CasRelaxed));
}

/// The claim is about THIS code: the orderings the model uses are the ones in `mk.rs`. An edit to any of them stales the claim.
#[test]
#[ignore = "reads the boot loader's multikernel source file, which this export packages in another place"]
fn mk_rs_uses_the_modelled_orderings() {
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../boot_uefi/src/mk.rs")).expect("mk.rs");
    for pinned in [
        "ring.tail.store(t + 1, Release)",
        "ring.head.load(Acquire)",
        "ring.tail.load(Acquire)",
        "ring.head.store(h + 1, Release)",
        "OWN[r].compare_exchange(expect, new, SeqCst, SeqCst)",
        // the slot's seqlock: invalidate (Relaxed), fence (Release), fields, publish (Release); load (Acquire), fields, fence (Acquire), RE-READ (Relaxed), both must agree
        "self.seq.store(SEQ_INVALID, Relaxed);
        fence(Release);",
        "self.seq.store(s.seq, Release)",
        "let s1 = self.seq.load(Acquire)",
        "fence(Acquire);
        let s2 = self.seq.load(Relaxed);",
        "if s1 == s2 && s1 != SEQ_INVALID",
    ] {
        assert!(src.contains(pinned), "mk.rs no longer contains `{pinned}`: the memory-ordering claim of synthyrion_kmath::mkmem is stale");
    }
    // the slot is written BEFORE the tail is published
    let w = src.find("ring.slots[ring_index(t, DEPTH)].write(").expect("slot write");
    let p = src.find("ring.tail.store(t + 1, Release)").expect("publish");
    assert!(w < p, "the slot must be written before the tail is published");
}

// ---- the reader's `head` Release (the load-buffering case) and the SEQLOCK on the slot ----

/// Under the real orderings a slot is never torn or overwritten when read, so the seqlock never refuses anything.
#[test]
fn with_the_real_orderings_the_seqlock_never_refuses_a_slot() {
    let d = ring_detail(MemBug::None);
    assert!(!d.detected_loss_reachable && d.silent.is_none(), "{d:?}");
}

/// Relax the reader's `head` publish and the reader's slot loads may be reordered after it: the sender, seeing the new head, reuses the slot first. Such executions EXIST (a message is lost) -- and with the seqlock (invalidate `seq`,
/// payload, publish `seq`; the reader loads `seq`, the payload, then `seq` again) EVERY one is DETECTED: zero silent deliveries, torn reads included. (MEASURED before the re-read existed: a single `seq` check let a torn read -- the old
/// `seq` with a newer id -- through.) The Release on `head` stays what keeps messages from being LOST; the seqlock is what stops a wrong one being delivered.
#[test]
fn under_a_relaxed_head_publish_every_torn_or_overwritten_slot_is_detected() {
    let d = ring_detail(MemBug::HeadStoreRelaxed);
    eprintln!("HeadStoreRelaxed with the seqlock: {} states, loss reachable {}, silent {:?}", d.states, d.detected_loss_reachable, d.silent);
    assert!(d.detected_loss_reachable, "the load-buffering execution must exist, or the Release on head would be unnecessary");
    assert!(d.silent.is_none(), "a torn or overwritten slot was delivered silently: {:?}", d.silent);
    // the ring check, which requires NO loss at all, is still convicted: the Release on head is not optional
    violated(check_ring(MemBug::HeadStoreRelaxed), MemBug::HeadStoreRelaxed);
}

/// Drop the RE-READ and nothing breaks under the correct orderings (STILL GREEN: it is redundant there); drop it with a Relaxed head and the torn case is silent again (RED): the first `seq` load alone cannot see a rewrite that
/// began after it.
#[test]
fn without_the_reread_the_torn_case_is_silent_again() {
    let alone = ring_detail(MemBug::NoReread);
    assert!(!alone.detected_loss_reachable && alone.silent.is_none(), "dropping the re-read alone must stay green: {alone:?}");
    holds(check_ring(MemBug::NoReread));
    let both = ring_detail(MemBug::HeadRelaxedNoReread);
    eprintln!("HeadRelaxedNoReread: {} states, silent {:?}", both.states, both.silent);
    assert!(both.silent.as_deref().is_some_and(|w| w.contains("delivered")), "without the re-read a torn slot must be delivered silently: {:?}", both.silent);
}
