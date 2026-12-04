// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE INBOX'S INCOMING COUNT IS SEALED STATE, NOT A SCAN** (IPC-INFRAME2, ruling 1a). A framed inbox keeps, in its sealed control record, a map of the ring slots that hold an INCOMING delivery
//! (anything but a bounce), changed in the same commit as every push and pop; `inbox_has_room` reads its population count. These tests hold the count to the queue it describes:
//! - a heap row and a frame row, given the SAME 4,000 random pushes, pops and retains, report the same incoming count, the same length, and a count equal to the incoming deliveries they hold;
//! - a damaged (unreadable) incoming slot is STILL counted, so a full inbox stays full (the scan it replaces skipped the slot and admitted one delivery past `INBOX_CAP`: RED-first);
//! - popping a damaged slot leaves the count exact: the map, not the slot, says whether it was incoming.
//! Planted fault (feature `plant_inboxring_incoming_unmarked`): a push does not mark its slot -> the differential and the full-inbox test go RED.
use super::*;
use crate::inboxring::{CTL_BLOCK_WORDS, SLOT_BLOCK_WORDS};
use crate::taskframe::OFF_RING;
use crate::objhdr::HdrMem;

fn framed_target() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.inboxcount.0001synt.microkernel.inboxcount.0001");
    let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 2, 2).expect("a region for one task object");
    let caps = k.retype(&ut, RetypeKind::Task, 1).expect("a task retyped");
    let id = k.retyped_task_id(&caps[0]).expect("a task id");
    assert!(k.tasks.get(&id).expect("row").is_framed(), "the retyped task's row lives in its frames");
    (k, id)
}

/// Make ring slot `s` of task `id` unreadable: three of its words flipped (one parity word repairs one word, not three).
fn damage_slot(k: &mut Kernel, id: u64, s: usize) {
    let pa = k.tasks.get(&id).and_then(|t| t.frame_pa()).expect("a framed row");
    for w in 0..3usize {
        let at = pa + 8 * (OFF_RING + 2 * CTL_BLOCK_WORDS + s * SLOT_BLOCK_WORDS + w) as u64;
        let v = k.spaces.obj_ram.rd(at).expect("the slot word reads");
        assert!(k.spaces.obj_ram.wr(at, v ^ 0x5A5A_0F0F_3C3C_A5A5), "the slot word is written");
    }
}

fn incoming_of(k: &Kernel, id: u64) -> usize {
    k.tasks.get(&id).expect("row").inbox_incoming(&k.spaces.obj_ram)
}

/// **A DAMAGED INCOMING SLOT IS STILL COUNTED: A FULL INBOX STAYS FULL.** `INBOX_CAP` word messages fill the target's incoming allowance; one of their slots is then made unreadable. The next word
/// message must be REFUSED (counted `Limit::Inbox`): the count comes from the sealed map, which still names the damaged slot. RED-first: the slot scan this replaces skipped the unreadable slot,
/// counted `INBOX_CAP - 1` and queued one incoming delivery past the cap.
#[test]
fn a_damaged_incoming_slot_is_still_counted_so_a_full_inbox_admits_nothing_more() {
    let (mut k, id) = framed_target();
    for n in 0..crate::INBOX_CAP as u64 {
        assert!(k.deliver(id, Delivery::Msg { from: 0x77, msg: n }), "message {n} fits");
    }
    assert_eq!(incoming_of(&k, id), crate::INBOX_CAP);
    damage_slot(&mut k, id, 5);
    assert_eq!(k.tasks.get(&id).expect("row").inbox_get(&k.spaces.obj_ram, 5), None, "the damaged slot no longer reads");
    assert_eq!(incoming_of(&k, id), crate::INBOX_CAP, "the damaged slot is still counted");
    let before = k.limit_refusals(Limit::Inbox);
    assert!(!k.deliver(id, Delivery::Msg { from: 0x77, msg: 999 }), "a full inbox admits nothing more, damaged slot or not");
    assert_eq!(k.limit_refusals(Limit::Inbox), before + 1, "the refusal is counted");
    assert_eq!(k.tasks.get(&id).expect("row").inbox_len(&k.spaces.obj_ram), crate::INBOX_CAP, "nothing was queued");
    // a bounce still rides in its reserved slots
    assert!(k.deliver(id, Delivery::Bounce { msg: 1 }), "a bounce is not counted against the cap");
    assert_eq!(incoming_of(&k, id), crate::INBOX_CAP);
}

/// **POPPING A DAMAGED SLOT LEAVES THE COUNT EXACT.** Queue: bounce, msg, msg, bounce, msg. Slot 1 (a msg) and slot 3 (a bounce) are made unreadable. Each pop clears its slot's bit in the same
/// commit, so after every pop the count is the number of incoming deliveries still queued, whether the popped slot could be read or not.
#[test]
fn popping_a_damaged_slot_leaves_the_incoming_count_exact() {
    let (mut k, id) = framed_target();
    let q = [Delivery::Bounce { msg: 10 }, Delivery::Msg { from: 0x77, msg: 11 }, Delivery::Msg { from: 0x77, msg: 12 }, Delivery::Bounce { msg: 13 }, Delivery::Msg { from: 0x77, msg: 14 }];
    for d in q {
        assert!(k.deliver(id, d));
    }
    assert_eq!(incoming_of(&k, id), 3);
    damage_slot(&mut k, id, 1);
    damage_slot(&mut k, id, 3);
    assert_eq!(incoming_of(&k, id), 3, "damage does not change the sealed count");
    let pop = |k: &mut Kernel| k.tasks.get_mut(&id).expect("row").inbox_pop_front(&mut k.spaces.obj_ram);
    // pop 1: the bounce (slot 0)
    assert_eq!(pop(&mut k), Some(Delivery::Bounce { msg: 10 }));
    assert_eq!(incoming_of(&k, id), 3);
    // pop 2: slot 1 is CONSUMED as damaged (an incoming one, by the map), then slot 2 is read
    assert_eq!(pop(&mut k), Some(Delivery::Msg { from: 0x77, msg: 12 }));
    assert_eq!(incoming_of(&k, id), 1, "the damaged incoming slot left the count with its pop");
    // pop 3: slot 3 (a damaged BOUNCE, by the map) is consumed, then slot 4
    assert_eq!(pop(&mut k), Some(Delivery::Msg { from: 0x77, msg: 14 }));
    assert_eq!(incoming_of(&k, id), 0, "the damaged bounce did not take an incoming delivery's count with it");
    assert_eq!(pop(&mut k), None);
    assert_eq!(k.tasks.get(&id).expect("row").inbox_len(&k.spaces.obj_ram), 0);
}

/// **A MODEL QUEUE AND A FRAME ROW AGREE ON THE COUNT AFTER EVERY ONE OF 4,000 RANDOM OPERATIONS** (push a word message or a bounce, pop, retain the even messages). After every operation the model and the row
/// report the same length and the same incoming count, and that count equals the incoming deliveries the row holds (`inbox_to_vec`). HEAPROW-INBOX unit 6: this test was
/// `a_heap_row_and_a_frame_row_report_the_same_incoming_count_after_every_one_of_4000_random_operations`; its ORACLE was the heap row's `VecDeque`, which no longer exists (a task's queue is its ring in its
/// frames), so the oracle is now a plain `VecDeque` model local to the test: the same operations, the same 4,000 steps, the same assertions.
#[test]
fn a_model_queue_and_a_frame_row_report_the_same_incoming_count_after_every_one_of_4000_random_operations() {
    let (mut k, fid) = framed_target();
    let mut model: std::collections::VecDeque<Delivery> = std::collections::VecDeque::new();
    let mut r = 0x2545_F491_4F6C_DD1Du64;
    let mut next = move || {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        r
    };
    for step in 0..4000u32 {
        let (a, b) = (next(), next());
        let len = model.len();
        match a % 8 {
            0..=3 if len < crate::INBOX_SLOTS => {
                let d = if b % 3 == 0 { Delivery::Bounce { msg: b } } else { Delivery::Msg { from: 0x77, msg: b } };
                model.push_back(d);
                assert!(k.tasks.get_mut(&fid).expect("row").inbox_push_back(&mut k.spaces.obj_ram, d), "step {step}: frame push");
            }
            0..=5 => {
                let h = model.pop_front();
                let f = k.tasks.get_mut(&fid).expect("row").inbox_pop_front(&mut k.spaces.obj_ram);
                assert_eq!(h, f, "step {step}: the same delivery pops");
            }
            _ => {
                let mut keep = |d: &Delivery| match d {
                    Delivery::Msg { msg, .. } | Delivery::Bounce { msg } => msg % 2 == 0,
                    Delivery::Rich(_) => true,
                };
                model.retain(|d| keep(d));
                k.tasks.get_mut(&fid).expect("row").inbox_retain(&mut k.spaces.obj_ram, &mut keep);
            }
        }
        let t = k.tasks.get(&fid).expect("row");
        let held = t.inbox_to_vec(&k.spaces.obj_ram).iter().filter(|d| crate::inboxring::is_incoming(d)).count();
        assert_eq!(model.len(), t.inbox_len(&k.spaces.obj_ram), "step {step}: lengths");
        assert_eq!(model.iter().filter(|d| crate::inboxring::is_incoming(d)).count(), t.inbox_incoming(&k.spaces.obj_ram), "step {step}: incoming counts");
        assert_eq!(t.inbox_incoming(&k.spaces.obj_ram), held, "step {step}: the frame count is the incoming deliveries it holds");
    }
}

// ─────────────────────────── IPC-INFRAME3: retain and drain-all pop ONE ring slot per pass ───────────────────────────
//
// `inbox_retain` and `inbox_drain_all` used to pop through `inbox_pop_front`, which itself walks up to INBOX_SLOTS ring pops past damaged slots: INBOX_SLOTS x INBOX_SLOTS pops per call
// (the analyser's 132,915,182 per `inbox_pop_front`). They now pop ONE slot per pass (a damaged slot is consumed and counted, as before). The behaviour is pinned here; the cost by a source test.

fn queue_msgs(k: &mut Kernel, id: u64, n: u64) {
    for m in 0..n {
        assert!(k.deliver(id, Delivery::Msg { from: 0x77, msg: m }), "message {m} fits");
    }
}

fn msg_of(d: &Delivery) -> u64 {
    match d {
        Delivery::Msg { msg, .. } => *msg,
        other => panic!("a word message was expected, got {other:?}"),
    }
}

/// **RETAIN KEEPS WHAT `keep` SAYS, IN ORDER; A DAMAGED SLOT IS CONSUMED AND COUNTED, NEVER KEPT, NEVER LOOPED ON.** Eight word messages, `keep` = the even ones. Control (undamaged): exactly 0, 2, 4, 6 stay, in order,
/// no fault counted. Then slot 2 is made unreadable: the survivors are 0, 4, 6 (message 2 was unreadable, so it is consumed), at least one fault is counted, the incoming count stays equal to the length.
#[test]
fn retain_keeps_the_chosen_in_order_and_consumes_a_damaged_slot_counted() {
    let (mut k, id) = framed_target();
    queue_msgs(&mut k, id, 8);
    let f0 = k.object_memory_faults();
    let mut keep = |d: &Delivery| msg_of(d) % 2 == 0;
    k.tasks.get_mut(&id).expect("row").inbox_retain(&mut k.spaces.obj_ram, &mut keep);
    let kept: Vec<u64> = (0..8).filter_map(|s| k.tasks.get(&id).expect("row").inbox_get(&k.spaces.obj_ram, s)).map(|d| msg_of(&d)).collect();
    assert_eq!(kept, vec![0, 2, 4, 6], "control: the even ones stay, in order");
    assert_eq!(k.object_memory_faults(), f0, "control: nothing damaged, nothing counted");
    assert_eq!(incoming_of(&k, id), 4);

    let (mut k, id) = framed_target();
    queue_msgs(&mut k, id, 8);
    damage_slot(&mut k, id, 2);
    let f0 = k.object_memory_faults();
    let mut keep = |d: &Delivery| msg_of(d) % 2 == 0;
    k.tasks.get_mut(&id).expect("row").inbox_retain(&mut k.spaces.obj_ram, &mut keep);
    let kept: Vec<u64> = (0..8).filter_map(|s| k.tasks.get(&id).expect("row").inbox_get(&k.spaces.obj_ram, s)).map(|d| msg_of(&d)).collect();
    assert_eq!(kept, vec![0, 4, 6], "the unreadable message is consumed, the rest keep their order");
    assert!(k.object_memory_faults() > f0, "the damaged slot is counted");
    let len = k.tasks.get(&id).expect("row").inbox_len(&k.spaces.obj_ram);
    assert_eq!(len, 3);
    assert_eq!(incoming_of(&k, id), len, "the count follows the queue after the pass");
}

/// **DRAIN-ALL TAKES EVERYTHING READABLE, OLDEST FIRST, AND LEAVES AN EMPTY RING; A DAMAGED SLOT IS CONSUMED AND COUNTED.** Eight word messages, slots 3 damaged: the drain returns 0,1,2,4,5,6,7, the ring is empty
/// and its incoming count 0, a fault is counted. Control: a full undamaged ring drains in order with no fault, and a second drain returns nothing.
#[test]
fn drain_all_takes_every_readable_delivery_oldest_first_and_counts_a_damaged_slot() {
    let (mut k, id) = framed_target();
    queue_msgs(&mut k, id, crate::INBOX_CAP as u64);
    let f0 = k.object_memory_faults();
    let all = k.tasks.get_mut(&id).expect("row").inbox_drain_all(&mut k.spaces.obj_ram);
    assert_eq!(all.iter().map(msg_of).collect::<Vec<_>>(), (0..crate::INBOX_CAP as u64).collect::<Vec<_>>(), "control: oldest first");
    assert_eq!(k.object_memory_faults(), f0, "control: nothing counted");
    assert!(k.tasks.get_mut(&id).expect("row").inbox_drain_all(&mut k.spaces.obj_ram).is_empty(), "a second drain finds nothing");

    let (mut k, id) = framed_target();
    queue_msgs(&mut k, id, 8);
    damage_slot(&mut k, id, 3);
    let f0 = k.object_memory_faults();
    let all = k.tasks.get_mut(&id).expect("row").inbox_drain_all(&mut k.spaces.obj_ram);
    assert_eq!(all.iter().map(msg_of).collect::<Vec<_>>(), vec![0, 1, 2, 4, 5, 6, 7], "the damaged one is consumed, the rest come out in order");
    assert!(k.object_memory_faults() > f0, "the damaged slot is counted");
    assert_eq!(k.tasks.get(&id).expect("row").inbox_len(&k.spaces.obj_ram), 0);
    assert_eq!(incoming_of(&k, id), 0);
}

/// The text of `fn <sig>` through its closing brace.
fn fn_body(source: &str, sig: &str) -> String {
    let start = source.find(sig).unwrap_or_else(|| panic!("{sig} exists"));
    let rest = &source[start..];
    let (mut depth, mut end, mut opened) = (0i32, rest.len(), false);
    for (i, c) in rest.char_indices() {
        match c {
            '{' => {
                depth += 1;
                opened = true;
            }
            '}' => {
                depth -= 1;
                if opened && depth == 0 {
                    end = i + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    rest[..end].to_string()
}

/// The framed branch pops through the ring directly, once per pass: no call to `inbox_pop_front` (whose own walk multiplies the pass count by INBOX_SLOTS).
fn framed_branch_pops_once_per_pass(b: &str) -> bool {
    b.contains("ring_pop()") && !b.contains("inbox_pop_front(")
}

/// **THE PASS COUNT STAYS ONE RING POP PER SLOT (the cost fix, pinned at the source).** Both functions call `ring_pop()` and never `inbox_pop_front(`; the checker itself is convicted on the old shape.
#[test]
fn retain_and_drain_all_pop_the_ring_once_per_pass_never_through_pop_front() {
    let src = include_str!("tasktable.rs");
    let retain = fn_body(src, "pub(crate) fn inbox_retain(");
    let drain = fn_body(src, "pub(crate) fn inbox_drain_all(");
    assert!(framed_branch_pops_once_per_pass(&retain), "inbox_retain must pop one ring slot per pass");
    assert!(framed_branch_pops_once_per_pass(&drain), "inbox_drain_all must pop one ring slot per pass");
    // the old shape (a pass through inbox_pop_front) is convicted
    let old = retain.replace("fr.ring_pop()", "self.inbox_pop_front(_ram)");
    assert!(!framed_branch_pops_once_per_pass(&old), "the checker convicts the pass that walks through inbox_pop_front");
    let old_drain = drain.replace("fr.ring_pop()", "self.inbox_pop_front(_ram)");
    assert!(!framed_branch_pops_once_per_pass(&old_drain));
}

/// **U1 (F29-HEAL 2b-iii part B): the production inbox passes are counted and inline.** `inbox_drain_next` and `inbox_remove_reply` pop the ring once per pass; `bounce_inbox_of` is ONE counted pass over `INBOX_SLOTS`
/// (no Vec, no closure, no collect, no drain-all); `drop_reply_slot` removes through the inline form, not a `dyn FnMut`.
fn bounce_is_one_counted_pass(b: &str) -> bool {
    b.contains("for _ in 0..INBOX_SLOTS") && b.contains("inbox_drain_next(") && !b.contains("Vec<") && !b.contains(".collect") && !b.contains("inbox_drain_all(") && !b.contains("|d|")
}

#[test]
fn the_production_inbox_passes_are_counted_and_inline() {
    let tt = include_str!("tasktable.rs");
    let next = fn_body(tt, "pub(crate) fn inbox_drain_next(");
    let rem = fn_body(tt, "pub(crate) fn inbox_remove_reply(");
    assert!(framed_branch_pops_once_per_pass(&next), "inbox_drain_next must pop one ring slot per call");
    assert!(framed_branch_pops_once_per_pass(&rem), "inbox_remove_reply must pop one ring slot per pass");
    assert!(rem.contains("INBOX_SLOTS") && !rem.contains("dyn "), "inbox_remove_reply is bounded by INBOX_SLOTS and takes no dyn closure");
    let bounce = fn_body(include_str!("lib.rs"), "pub(crate) fn bounce_inbox_of(");
    assert!(bounce_is_one_counted_pass(&bounce), "bounce_inbox_of must be one counted pass");
    // the old shape (collect everything, then loop) is convicted
    let old = bounce.replace("for _ in 0..INBOX_SLOTS", "for _ in 0..1").replace("inbox_drain_next(", "inbox_drain_all(");
    assert!(!bounce_is_one_counted_pass(&old));
    let old2 = bounce.replace("inbox_drain_next(", "inbox_drain_next(").replace("let (from, msg)", "let v: Vec<u8> = Vec::new(); let (from, msg)");
    assert!(!bounce_is_one_counted_pass(&old2), "a Vec in the pass is convicted");
    let drop_slot = fn_body(include_str!("ipcx.rs"), "fn drop_reply_slot(");
    assert!(drop_slot.contains("inbox_remove_reply(") && !drop_slot.contains("inbox_retain("), "drop_reply_slot removes through the inline form");
}
