// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_mkproto::*;

#[test]
fn the_record_and_belief_words_round_trip() {
    for (o, e) in [(0u32, 0u32), (3, 7), (FREE, 2), (2, u32::MAX)] {
        let w = pack(o, e);
        assert_eq!((rec_owner(w), rec_epoch(w)), (o, e));
    }
    for (s, e, t) in [(B_NONE, 0u32, 0usize), (B_OWNED, 5, 0), (B_OFFERED, 9, 3)] {
        let b = belief(s, e, t);
        assert_eq!((b_state(b), b_epoch(b), b_to(b)), (s, e, t));
    }
}

#[test]
fn the_ring_refuses_when_full_and_resyncs_after_an_overwrite() {
    assert!(ring_may_push(1, 0, 2, false) && !ring_may_push(2, 0, 2, false));
    assert!(ring_may_push(2, 0, 2, true), "the plant writes over");
    assert_eq!(ring_index(5, 2), 1);
    assert_eq!(ring_resync(3, 3), (3, 0));
    assert_eq!(ring_resync(0, 2), (2, 2), "two messages were overwritten");
}

#[test]
fn every_message_decision_follows_the_protocol() {
    assert_eq!(offer_reply(B_NONE), K_ACCEPT);
    assert_eq!(offer_reply(belief(B_OWNED, 0, 0)), K_REFUSE);
    let off = belief(B_OFFERED, 1, 2);
    assert!(accept_answers_offer(off, 2, 1, false));
    assert!(!accept_answers_offer(off, 1, 1, false) && !accept_answers_offer(off, 2, 0, false) && !accept_answers_offer(B_NONE, 2, 1, false));
    assert!(accept_answers_offer(B_NONE, 9, 9, true));
    assert_eq!(commit_words(0, 2, 1), Some((pack(0, 1), pack(2, 2))));
    assert_eq!(commit_words(0, 2, u32::MAX), None, "an epoch at its maximum cannot advance: the commit is refused, not wrapped");
    assert_eq!(ring_index(7, 0), 0, "a ring of no slots has no index, and no division by zero");
    assert!(!ring_may_push(0, 5, 2, false), "a head ahead of the tail is corrupt: read as full");
    assert!(refuse_applies(off, 2, 1) && !refuse_applies(off, 2, 2) && !refuse_applies(belief(B_OWNED, 1, 0), 2, 1));
    assert!(join_current(pack(1, 4), 1, 4, false) && !join_current(pack(1, 4), 1, 3, false) && !join_current(pack(2, 4), 1, 4, false));
    assert!(join_current(pack(2, 4), 1, 3, true));
    assert!(may_offer(belief(B_OWNED, 0, 0), false) && !may_offer(off, false) && may_offer(off, true) && !may_offer(B_NONE, true));
}
