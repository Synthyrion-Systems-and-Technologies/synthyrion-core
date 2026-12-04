// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 (capability transfer over IPC, seL4 `extraCaps`): a message carries capabilities named by pointer in the SENDER'S CSpace; they are installed, as copies that are CHILDREN of the sender's
//! capabilities, in the slots the RECEIVER names when it receives. Each test names the plant (a cargo feature, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_xfer --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, Kernel, RetypeKind, UserMem};

struct Mem {
    base: u64,
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const REC: u64 = 0x1000; // the receive record (7 words)
const LIST: u64 = 0x1100; // a cptr list
const D: u64 = 3; // every CNode here has 8 slots

fn mem_with_list(cptrs: &[u64]) -> Mem {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    for (i, c) in cptrs.iter().enumerate() {
        let off = (LIST - 0x1000) as usize + i * 8;
        m.bytes[off..off + 8].copy_from_slice(&c.to_le_bytes());
    }
    m
}

fn rights(bits: &[Rights]) -> Rights {
    bits.iter().fold(Rights::EMPTY, |a, b| a.union(*b))
}

/// Sender `t`'s CSpace (8 slots):  1 endpoint of `srv` R|W|GRANT   2 endpoint of `srv` R|W (no GRANT)   3 notification WRITE badge 5   4 endpoint of `other` WRITE   5 notification READ|WRITE badge 6.
/// Receiver `srv`'s CSpace:        1 its own endpoint READ         2 Memory capability for ITS OWN CNode (R|W), the receive CNode   4.. free.   6 an ENDPOINT capability (not a Memory capability).
struct World {
    k: Kernel,
    t: u64,
    srv: u64,
    other: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.xfer.00001synt.microkernel.gate.xfer.00001");
    #[allow(deprecated)]
    let (t, srv, other) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t root").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let rw = rights(&[Rights::READ, Rights::WRITE]);
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Endpoint, srv, rights(&[Rights::READ, Rights::WRITE, Rights::GRANT]), 0).expect("grant ep");
    k.cnode_install_initial(&auth, &root, 2, ObjKind::Endpoint, srv, rw, 0).expect("no-grant ep");
    k.cnode_install_initial(&auth, &root, 3, ObjKind::Notification, n, Rights::WRITE, 5).expect("carried notification");
    k.cnode_install_initial(&auth, &root, 4, ObjKind::Endpoint, other, Rights::WRITE, 0).expect("carried endpoint");
    k.cnode_install_initial(&auth, &root, 5, ObjKind::Notification, n, rw, 6).expect("second notification");
    k.cnode_install_initial(&auth, &root, 6, ObjKind::Memory, root.object(), rw, 0).expect("t receive CNode for replies");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    let ut2 = k.create_root_untyped(8).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("srv root").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv endpoint");
    k.cnode_install_initial(&auth, &root2, 2, ObjKind::Memory, root2.object(), rw, 0).expect("receive CNode");
    k.cnode_install_initial(&auth, &root2, 6, ObjKind::Endpoint, other, Rights::WRITE, 0).expect("an endpoint, not a CNode");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv, other }
}

fn gate(w: &mut World, who: u64, m: &mut Mem, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64, After) {
    let r = w.k.kernel_gate(who, GateCall { selector: sel, cptr, depth: D, args }, m);
    (r.status, r.value, r.after)
}

/// send_caps (36): `msg`, the list at LIST of `n` cptrs, through the endpoint at `slot`.
fn send_caps(w: &mut World, slot: u64, msg: u64, list: &[u64]) -> u64 {
    let mut m = mem_with_list(list);
    gate(w, w.t, &mut m, 36, slot, [msg, LIST, list.len() as u64, 0]).0
}

/// receive (37) by `srv` through its slot 1, installing into the CNode at `recv_cptr` from `first`: (status, kind, [kind, from, msg, badge, installed, task, sent]).
fn receive(w: &mut World, recv_cptr: u64, first: u64) -> (u64, u64, [u64; 7]) {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let srv = w.srv;
    let (s, v, _) = gate(w, srv, &mut m, 37, 1, [REC, recv_cptr, first, 0]);
    let mut rec = [0u64; 7];
    for (i, x) in rec.iter_mut().enumerate() {
        let off = (REC - 0x1000) as usize + i * 8;
        *x = u64::from_le_bytes(m.bytes[off..off + 8].try_into().unwrap());
    }
    (s, v, rec)
}

/// The slot record cnode_lookup (67) gives `who` for `slot`: (empty, kind, object, rights, badge).
fn lookup(w: &mut World, who: u64, slot: u64) -> [u64; 5] {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let (s, _, _) = gate(w, who, &mut m, 67, slot, [REC, 0, 0, 0]);
    assert_eq!(s, st::OK, "lookup of slot {slot}");
    let mut rec = [0u64; 5];
    for (i, x) in rec.iter_mut().enumerate() {
        let off = (REC - 0x1000) as usize + i * 8;
        *x = u64::from_le_bytes(m.bytes[off..off + 8].try_into().unwrap());
    }
    rec
}

fn lookup_srv(w: &mut World, slot: u64) -> [u64; 5] {
    let srv = w.srv;
    lookup(w, srv, slot)
}

const KIND_NOTIF: u64 = 6;
const KIND_EP: u64 = 2;

/// **Capabilities arrive in the slots the receiver named, with the rights and badge the sender held.** `t` sends two (a notification WRITE badge 5, an endpoint WRITE) through the GRANT endpoint;
/// `srv` receives into slots 4 and 5 of its own CNode: both installed, both records say 2/2, and each slot shows the same kind, object, rights and badge as the sender's.
#[test]
fn carried_capabilities_are_installed_where_the_receiver_names_them() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[2], rec[4], rec[6]), (st::OK, 1, 0xAA, 2, 2), "kind 1 (Msg), the word, 2 installed, 2 sent: {rec:?}");
    let (t, srv) = (w.t, w.srv);
    let (a, b) = (lookup(&mut w, srv, 4), lookup(&mut w, srv, 5));
    let (ta, tb) = (lookup(&mut w, t, 3), lookup(&mut w, t, 4));
    assert_eq!((a[0], a[1], a[3], a[4]), (0, KIND_NOTIF, u64::from(Rights::WRITE.bits()), 5), "the notification, WRITE only, badge 5: {a:?}");
    assert_eq!((b[0], b[1], b[3]), (0, KIND_EP, u64::from(Rights::WRITE.bits())), "the endpoint, WRITE only: {b:?}");
    assert_eq!((a[2], b[2]), (ta[2], tb[2]), "the same objects as the sender's capabilities");
    assert_eq!(b[2], w.other, "and the carried endpoint is the `other` task's endpoint, not srv's own");
    assert_eq!(lookup(&mut w, t, 3)[0], 0, "and the sender still holds its own");
}

/// **GRANT is needed to carry anything.** Through the endpoint WITHOUT GRANT the send is DENIED and NOTHING is queued: the receiver's next receive finds an empty queue. Planted fault
/// `plant_xfer_no_grant_check` (the check is dropped) -> RED.
#[test]
fn carrying_needs_grant_on_the_endpoint() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 2, 0xAA, &[3]), st::DENIED, "no GRANT: refused");
    let (s, kind, _) = receive(&mut w, 2, 4);
    assert_eq!((s, kind), (st::OK, 0), "nothing was queued: kind 0 (Empty)");
    assert_eq!(lookup_srv(&mut w, 4)[0], 1, "and nothing was installed");
    // a plain send (no capabilities) through the same endpoint still works
    assert_eq!(send_caps(&mut w, 2, 0xBB, &[]), st::OK);
    assert_eq!(receive(&mut w, 2, 4).1, 1);
}

/// **A call carries capabilities too**, and its reply capability is parked as before: `t` calls with one capability, `srv` receives a CALL (kind 2) with it installed, replies, and `t` resumes with the answer.
#[test]
fn a_call_carries_capabilities() {
    let mut w = world();
    let mut m = mem_with_list(&[3]);
    let t = w.t;
    let (s, _, after) = gate(&mut w, t, &mut m, 34, 1, [0x77, LIST, 1, 0]);
    assert_eq!((s, after), (st::OK, After::Block));
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[2], rec[4], rec[6]), (st::OK, 2, 0x77, 1, 1), "a CALL with one capability: {rec:?}");
    assert_eq!(lookup_srv(&mut w, 4)[1], KIND_NOTIF);
    let srv = w.srv;
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    assert_eq!(gate(&mut w, srv, &mut m, 35, 0, [0x88, 0, 0, 0]).0, st::OK);
    assert_eq!({ let t2 = w.t; w.k.gate_resume_value(t2) }, (st::OK, 0x88));
}

/// **An occupied receive slot is NOT overwritten**: the message arrives, that capability does not (seL4 drops the capability, not the message); the next capability goes to its own slot. Planted fault
/// `plant_xfer_overwrite` (the slot is cleared and reused) -> RED.
#[test]
fn an_occupied_receive_slot_is_not_overwritten() {
    let mut w = world();
    // slot 4 of srv already holds its own endpoint WRITE capability (a marker)
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let srv = w.srv;
    assert_eq!(gate(&mut w, srv, &mut m, 61, 4, [1, 0b10, 0, 0]).0, st::OK, "marker copy of srv's slot 1 into slot 4 (mask WRITE leaves nothing of READ)");
    let before = lookup(&mut w, srv, 4);
    assert_eq!(before[0], 0);
    assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[4], rec[6]), (st::OK, 1, 1, 2), "message delivered; 1 of 2 installed (slot 4 was occupied): {rec:?}");
    assert_eq!(lookup(&mut w, srv, 4), before, "the occupied slot is exactly as it was");
    assert_eq!(lookup(&mut w, srv, 5)[1], KIND_EP, "the second capability went to slot 5");
}

/// **Slots past the CNode, no receive CNode named, a receive CNode that is not a Memory capability, and a receive CNode without WRITE all deliver the MESSAGE and install nothing / only what fits.**
#[test]
fn unusable_receive_slots_drop_the_capabilities_not_the_message() {
    let mut w = world();
    // slots 7 and 8: only 7 exists (8 slots, indices 0..=7)
    assert_eq!(send_caps(&mut w, 1, 1, &[3, 4]), st::OK);
    let (s, kind, rec) = receive(&mut w, 2, 7);
    assert_eq!((s, kind, rec[4], rec[6]), (st::OK, 1, 1, 2), "past the end: 1 installed of 2: {rec:?}");
    // no receive CNode named (0)
    assert_eq!(send_caps(&mut w, 1, 2, &[3, 4]), st::OK);
    let (s, kind, rec) = receive(&mut w, 0, 0);
    assert_eq!((s, kind, rec[2], rec[4], rec[6]), (st::OK, 1, 2, 0, 2), "no receive CNode: message yes, 0 installed, 2 sent: {rec:?}");
    // the receive 'CNode' capability is an ENDPOINT capability (slot 6), not a Memory capability
    assert_eq!(send_caps(&mut w, 1, 3, &[3]), st::OK);
    let (s, kind, rec) = receive(&mut w, 6, 0);
    assert_eq!((s, kind, rec[2], rec[4], rec[6]), (st::OK, 1, 3, 0, 1), "an endpoint is not a CNode: {rec:?}");
    // an EMPTY slot named as the receive CNode
    assert_eq!(send_caps(&mut w, 1, 4, &[3]), st::OK);
    let (s, kind, rec) = receive(&mut w, 5, 0);
    assert_eq!((s, kind, rec[4], rec[6]), (st::OK, 1, 0, 1), "an empty slot is not a CNode: {rec:?}");
    assert_eq!(lookup_srv(&mut w, 0)[0], 1, "slot 0 untouched");
}

/// **The sender's capability is gone by the time of the receive: the copy is not made.** `t` queues a message carrying slots 3 and 4, then deletes slot 3; the receiver gets the message and only slot 4's capability, in slot first+1.
#[test]
fn a_source_deleted_before_the_receive_delivers_nothing() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    assert_eq!(gate(&mut w, t, &mut m, 65, 3, [0; 4]).0, st::OK, "t deletes slot 3");
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[4], rec[6]), (st::OK, 1, 1, 2), "1 of 2 installed: {rec:?}");
    assert_eq!(lookup_srv(&mut w, 4)[0], 1, "slot first+0 stays empty: capability i goes into slot first+i, the list is not compacted");
    assert_eq!(lookup_srv(&mut w, 5)[1], KIND_EP, "the endpoint capability (the one still held) is in slot first+1");
}

/// **Rights are what the sender held when it SENT, and a carried capability cannot be amplified.** Slot 5 is a notification READ|WRITE: it arrives READ|WRITE; slot 3 is WRITE only: it arrives WRITE only.
#[test]
fn rights_arrive_as_the_sender_held_them() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 1, &[5, 3]), st::OK);
    let (_, _, rec) = receive(&mut w, 2, 4);
    assert_eq!(rec[4], 2);
    let srv = w.srv;
    let rw = u64::from(rights(&[Rights::READ, Rights::WRITE]).bits());
    assert_eq!((lookup(&mut w, srv, 4)[3], lookup(&mut w, srv, 4)[4]), (rw, 6), "READ|WRITE, badge 6");
    assert_eq!(lookup(&mut w, srv, 5)[3], u64::from(Rights::WRITE.bits()), "WRITE only");
}

/// **The copy is a CHILD of the sender's capability: revoking the sender's capability revokes it.** `t` revokes slot 3 (cnode_revoke_step): the receiver's slot 4 is empty again, the other copy (slot 5, from slot 4)
/// is untouched. Planted fault `plant_xfer_not_child` (the copy is detached from the derivation tree) -> RED.
#[test]
fn revoking_the_senders_capability_revokes_the_copy() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 1, &[3, 4]), st::OK);
    let (_, _, rec) = receive(&mut w, 2, 4);
    assert_eq!(rec[4], 2);
    let srv = w.srv;
    assert_eq!(lookup(&mut w, srv, 4)[0], 0);
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    for _ in 0..8 {
        let (s, left, _) = gate(&mut w, t, &mut m, 66, 3, [10, 0, 0, 0]);
        assert_eq!(s, st::OK);
        if left == 0 {
            break;
        }
    }
    assert_eq!(lookup(&mut w, srv, 4)[0], 1, "the copy of slot 3 is gone");
    assert_eq!(lookup(&mut w, srv, 5)[0], 0, "the copy of slot 4 is untouched");
    assert_eq!(lookup(&mut w, t, 3)[0], 0, "and the sender still holds slot 3 itself (revoke removes descendants, not the capability)");
}

/// **List shape refusals queue NOTHING.** Four entries (past MAX_XFER_CAPS) is INVALID; a list pointer the caller cannot read is INVALID; a carried cptr that names an empty slot is LOOKUP and a depth of 0 is INVALID.
/// After each, the receiver's queue is still empty.
#[test]
fn malformed_capability_lists_queue_nothing() {
    let mut w = world();
    let mut m = mem_with_list(&[3, 4, 5, 3]);
    let t = w.t;
    assert_eq!(gate(&mut w, t, &mut m, 36, 1, [1, LIST, 4, 0]).0, st::INVALID, "four entries");
    let mut m = mem_with_list(&[3]);
    assert_eq!(gate(&mut w, t, &mut m, 36, 1, [1, 0x10, 1, 0]).0, st::INVALID, "an unreadable list pointer");
    assert_eq!(send_caps(&mut w, 1, 1, &[0]), st::LOOKUP, "slot 0 of t is empty");
    assert_eq!(send_caps(&mut w, 1, 1, &[3, 7]), st::LOOKUP, "the second entry names an empty slot: nothing is queued");
    let mut m = mem_with_list(&[3]);
    let r = w.k.kernel_gate(t, GateCall { selector: 36, cptr: 1, depth: 0, args: [1, LIST, 1, 0] }, &mut m);
    assert_eq!(r.status, st::INVALID, "depth 0");
    assert_eq!(receive(&mut w, 2, 4).1, 0, "no message was queued by any of them");
    // and an entry that names an ENDPOINT slot the sender may not use as the destination: a plain refusal of the endpoint
    assert_eq!(send_caps(&mut w, 3, 1, &[4]), st::DENIED, "slot 3 is a notification, not an endpoint");
}

/// Start a call by `t` through its slot 1 (GRANT) or 2 (no GRANT) naming `recv` = (receive CNode cptr, first slot) for the reply's capabilities, then `srv` receives it.
fn call_naming(w: &mut World, slot: u64, recv: (u64, u64)) {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    let (s, _, after) = gate(w, t, &mut m, 34, slot, [0x70, 0, 0, (recv.0 << 16) | recv.1]);
    assert_eq!((s, after), (st::OK, After::Block));
    let (s, kind, _) = receive(w, 2, 4);
    assert_eq!((s, kind), (st::OK, 2));
}

/// `srv` replies `msg` through the gate carrying the cptrs `list` of ITS OWN CSpace: the reply's status.
fn reply_caps(w: &mut World, msg: u64, list: &[u64]) -> u64 {
    let mut m = mem_with_list(list);
    let srv = w.srv;
    gate(w, srv, &mut m, 35, 0, [msg, LIST, list.len() as u64, 0]).0
}

/// **A reply carries capabilities back**: `t` calls naming its own CNode (slot 6) from slot 7 as the landing place; `srv` replies carrying its endpoint capability (slot 6, WRITE). When `t` resumes the
/// answer is intact and slot 7 of `t` holds the endpoint capability with the rights `srv` held. Planted fault `plant_xfer_reply_drops` -> RED.
#[test]
fn a_reply_carries_capabilities_back_to_the_caller() {
    let mut w = world();
    call_naming(&mut w, 1, (6, 7));
    assert_eq!(reply_caps(&mut w, 0x99, &[6]), st::OK);
    let t = w.t;
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 0x99));
    let slot = lookup(&mut w, t, 7);
    assert_eq!((slot[0], slot[1], slot[3]), (0, KIND_EP, u64::from(Rights::WRITE.bits())), "slot 7 of t: {slot:?}");
}

/// **A reply without GRANT cannot carry**: the call went through the no-GRANT endpoint, so the reply capability has no GRANT; the reply is DENIED, nothing is consumed (the caller stays blocked, the
/// replier retries with no capabilities and succeeds) and nothing lands. Planted fault `plant_xfer_reply_no_grant` -> RED.
#[test]
fn a_reply_without_grant_cannot_carry_and_consumes_nothing() {
    let mut w = world();
    call_naming(&mut w, 2, (6, 7));
    assert_eq!(reply_caps(&mut w, 0x99, &[6]), st::DENIED);
    assert_eq!(reply_caps(&mut w, 0x99, &[]), st::OK, "the refusal kept the reply slot");
    let t = w.t;
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 0x99));
    assert_eq!(lookup(&mut w, t, 7)[0], 1, "slot 7 is still empty");
}

/// **No landing place named: the answer still arrives, the capability does not.**
#[test]
fn a_reply_to_a_caller_that_named_no_slots_drops_the_capabilities_not_the_answer() {
    let mut w = world();
    call_naming(&mut w, 1, (0, 0));
    assert_eq!(reply_caps(&mut w, 0x55, &[6]), st::OK);
    let t = w.t;
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 0x55));
    assert_eq!(lookup(&mut w, t, 7)[0], 1);
}

/// **A malformed or unresolvable list consumes nothing**: a pointer to an empty slot is a lookup error and the reply slot is kept.
#[test]
fn a_reply_with_an_empty_slot_named_is_refused_and_keeps_the_reply_slot() {
    let mut w = world();
    call_naming(&mut w, 1, (6, 7));
    assert_ne!(reply_caps(&mut w, 0x99, &[5 + 2]), st::OK, "slot 7 of srv is empty");
    assert_eq!(reply_caps(&mut w, 0x99, &[6]), st::OK);
}

/// **A capability MOVED while its message is in flight delivers nothing, even when its old place is filled again** (review of sched_2b2d, finding 9). `t` queues a message carrying slots 3 and 4,
/// then moves slot 3 to slot 7 and slot 4 into the now empty slot 3: the ids the list names are the OLD ids (a move gives a capability a NEW id), so the list's source for slot 3 is stale and the
/// new occupant of that place is NOT it. The receiver gets the message and no capability; the moved capabilities are still held by `t`.
/// Planted fault (feature `plant_heap1_resolve_by_location`): a reference is resolved by place only, so the old id of slot 3 names the new occupant and it is delivered -> RED.
#[test]
fn a_source_moved_while_its_message_is_in_flight_delivers_nothing_even_when_its_place_is_refilled() {
    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    assert_eq!(gate(&mut w, t, &mut m, 63, 7, [3, 0, 0, 0]).0, st::OK, "t moves slot 3 to slot 7");
    assert_eq!(gate(&mut w, t, &mut m, 63, 3, [4, 0, 0, 0]).0, st::OK, "t moves slot 4 into the place slot 3 had");
    assert_eq!(lookup(&mut w, t, 7)[1], KIND_NOTIF, "the moved notification is still held, at slot 7");
    assert_eq!(lookup(&mut w, t, 3)[1], KIND_EP, "and slot 3 now holds the other endpoint");
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[4], rec[6]), (st::OK, 1, 0, 2), "0 of 2 installed: {rec:?}");
    assert_eq!(lookup_srv(&mut w, 4)[0], 1, "slot first+0 stays empty");
    assert_eq!(lookup_srv(&mut w, 5)[0], 1, "slot first+1 stays empty");
}
