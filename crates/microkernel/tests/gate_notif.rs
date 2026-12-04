// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 (notifications from ring 3): `wait` (39), `bind_notification` (40) and `unbind_notification` (41) through the gate, every capability named by a pointer in the CALLER'S OWN CSpace.
//! Each test names the plant (a cargo feature, never shipped) that turns it RED: `cargo test -p microkernel --test gate_notif --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, Kernel, RetypeKind, UserMem};

struct Mem {
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const REC: u64 = 0x1000;
const D: u64 = 3; // every CNode here has 8 slots

fn rights(bits: &[Rights]) -> Rights {
    bits.iter().fold(Rights::EMPTY, |a, b| a.union(*b))
}

/// `t`'s CSpace (8 slots):  1 Task capability for `t` R|W   2 notification READ|WRITE   3 notification WRITE badge 5   4 notification WRITE only, badge 9 (no READ)   5 Task capability for `t` READ only
///                          6 an ENDPOINT capability (wrong kind for a wait)   7 `t`'s own endpoint READ.   `s`'s CSpace: 3 the same notification, WRITE badge 5 (what `s` signals through).
struct World {
    k: Kernel,
    t: u64,
    s: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.notif.0001synt.microkernel.gate.notif.0001");
    #[allow(deprecated)]
    let (t, s) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t root").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let rw = rights(&[Rights::READ, Rights::WRITE]);
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Task, t, rw, 0).expect("task cap");
    k.cnode_install_initial(&auth, &root, 2, ObjKind::Notification, n, rw, 0).expect("notification R|W");
    k.cnode_install_initial(&auth, &root, 3, ObjKind::Notification, n, Rights::WRITE, 5).expect("notification W badge 5");
    k.cnode_install_initial(&auth, &root, 4, ObjKind::Notification, n, Rights::WRITE, 9).expect("notification W only");
    k.cnode_install_initial(&auth, &root, 5, ObjKind::Task, t, Rights::READ, 0).expect("task cap READ only");
    k.cnode_install_initial(&auth, &root, 6, ObjKind::Endpoint, s, Rights::WRITE, 0).expect("endpoint");
    k.cnode_install_initial(&auth, &root, 7, ObjKind::Endpoint, t, Rights::READ, 0).expect("own endpoint");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    let ut2 = k.create_root_untyped(8).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("s root").remove(0);
    k.cnode_install_initial(&auth, &root2, 3, ObjKind::Notification, n, Rights::WRITE, 5).expect("s signal cap");
    assert_eq!(k.set_task_cspace(&auth, s, &root2), Ok(()));
    World { k, t, s }
}

fn gate(w: &mut World, who: u64, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64, After) {
    let mut m = Mem { bytes: vec![0; 4096] };
    let r = w.k.kernel_gate(who, GateCall { selector: sel, cptr, depth: D, args }, &mut m);
    (r.status, r.value, r.after)
}

fn wait(w: &mut World, slot: u64) -> (u64, u64, After) {
    let t = w.t;
    gate(w, t, 39, slot, [0; 4])
}

fn signal_by_s(w: &mut World) -> u64 {
    let s = w.s;
    gate(w, s, 38, 3, [0; 4]).0
}

/// receive (37) by `t` on its own endpoint (slot 7): (status, kind).
fn receive_t(w: &mut World) -> (u64, u64) {
    let t = w.t;
    let (s, v, _) = gate(w, t, 37, 7, [REC, 0, 0, 0]);
    (s, v)
}

/// **A pending word is the value and clears.** `s` signals badge 5; `t`'s wait returns it at once (status OK, value 5, the caller keeps running); the next wait finds nothing and BLOCKS.
#[test]
fn a_pending_word_is_returned_at_once_and_clears() {
    let mut w = world();
    assert_eq!(signal_by_s(&mut w), st::OK);
    assert_eq!(wait(&mut w, 2), (st::OK, 5, After::Return));
    assert_eq!(wait(&mut w, 2), (st::OK, 0, After::Block), "nothing pending any more: the caller blocks");
}

/// **A blocked wait resumes with the word the signal handed it.** `t` blocks; `s` signals badge 5; the resume value is `(OK, 5)` and the word is gone (a later wait blocks again).
/// Planted fault `plant_notif_wait_lost_word` (the handoff loses the word) -> RED.
#[test]
fn a_blocked_wait_resumes_with_the_word_the_signal_handed_it() {
    let mut w = world();
    assert_eq!(wait(&mut w, 2), (st::OK, 0, After::Block));
    let t = w.t;
    assert!(w.k.is_waiting_notification(t), "blocked in the wait");
    assert_eq!(signal_by_s(&mut w), st::OK);
    assert!(!w.k.is_waiting_notification(t), "the signal woke it");
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 5), "the resume carries the badge word");
    assert_eq!(wait(&mut w, 2), (st::OK, 0, After::Block), "the word was handed over, not left behind");
}

/// **A wait needs READ.** Slot 4 is a notification capability with WRITE only: DENIED, and the caller does NOT block. A wrong-kind capability is DENIED and an empty slot is LOOKUP (18).
/// Planted fault `plant_notif_wait_no_read_check` (READ not checked) -> RED.
#[test]
fn a_wait_needs_read_and_a_notification() {
    let mut w = world();
    let t = w.t;
    assert_eq!(wait(&mut w, 4), (st::DENIED, 0, After::Return));
    assert!(!w.k.is_waiting_notification(t), "a refused wait blocks nobody");
    // the kernel entry itself (behind the gate's own pre-check) refuses too: the right is checked where the capability is USED, not only at the door
    assert_eq!(w.k.cs_wait(t, 4, D as u8), synthyrion_abi::SysResult::Denied);
    assert!(!w.k.is_waiting_notification(t));
    assert_eq!(wait(&mut w, 6).0, st::DENIED, "an endpoint capability is not a notification");
    assert_eq!(wait(&mut w, 0).0, st::LOOKUP, "an empty slot");
}

/// **Bind and unbind.** `t` binds the notification (slot 2) to itself through its Task capability (slot 1): OK; a second bind is INVALID (one each way). `s` signals, and `t`'s receive on its own endpoint
/// returns that word first (kind 4). Unbind: OK, then INVALID; and the receive is empty again.
#[test]
fn bind_unbind_and_the_bound_notification_reaches_receive() {
    let mut w = world();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 40, 1, [2, 0, 0, 0]).0, st::OK);
    assert_eq!(gate(&mut w, t, 40, 1, [2, 0, 0, 0]).0, st::INVALID, "one binding each way");
    assert_eq!(signal_by_s(&mut w), st::OK);
    assert_eq!(receive_t(&mut w), (st::OK, 4), "a bound task's receive returns the notification's word first (kind 4 = Signal)");
    assert_eq!(gate(&mut w, t, 41, 1, [0; 4]).0, st::OK);
    assert_eq!(gate(&mut w, t, 41, 1, [0; 4]).0, st::INVALID, "nothing bound any more");
    assert_eq!(signal_by_s(&mut w), st::OK);
    assert_eq!(receive_t(&mut w), (st::OK, 0), "unbound: the word is no longer delivered through receive (kind 0 = Empty)");
}

/// **Bind needs WRITE on the task and READ on the notification.** Slot 5 is a Task capability with READ only: DENIED. Slot 4 is a notification without READ: DENIED. Nothing is bound by a refusal
/// (a good bind afterwards still succeeds). Planted fault `plant_notif_bind_no_write_check` -> RED.
#[test]
fn bind_needs_the_rights() {
    let mut w = world();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 40, 5, [2, 0, 0, 0]).0, st::DENIED, "a READ-only task capability");
    assert_eq!(w.k.cs_bind_notification(t, 5, 2, D as u8), synthyrion_abi::SysResult::Denied, "the kernel entry itself checks WRITE on the task capability");
    assert_eq!(gate(&mut w, t, 40, 1, [4, 0, 0, 0]).0, st::DENIED, "a notification capability without READ");
    assert_eq!(gate(&mut w, t, 40, 1, [6, 0, 0, 0]).0, st::DENIED, "an endpoint is not a notification");
    assert_eq!(gate(&mut w, t, 40, 1, [0, 0, 0, 0]).0, st::DENIED, "an empty slot names nothing");
    assert_eq!(gate(&mut w, t, 40, 1, [2, 0, 0, 0]).0, st::OK, "the refusals bound nothing");
}

/// **A signal never loses a wake-up, whether or not the waiter has a `gate_wait` entry.** (F29: `raise` hands the word to a gate waiter by overwriting its entry IN PLACE, only when the entry exists.)
/// (a) the waiter has NO entry (it blocked through the in-kernel `wait`, not the gate): the signal wakes it and the word STAYS in the notification for it to collect, never dropped;
/// (b) the waiter has an entry (it blocked through the gate): the entry is overwritten with the word, the notification word is taken, and the resume carries it. The entry for (b) exists by
/// construction: `cs_wait` records it before the task is queued, in the same call that blocks it.
/// Planted fault `plant_f29_gate_wait_unrecorded` (the gate `wait` does not record the entry) -> (b) goes RED: the word is neither handed over nor delivered at the resume.
#[test]
fn a_signal_wakes_a_waiter_with_or_without_a_gate_wait_entry_and_the_word_is_never_lost() {
    // (a) no entry: the in-kernel wait
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.notif.0002synt.microkernel.gate.notif.0002");
    #[allow(deprecated)]
    let (t, src) = (k.spawn(), k.spawn());
    let n = k.create_notification();
    let (wc, sig) = (k.sealed_wait_cap(n), k.sealed_signal_cap(n, 1).expect("signal cap"));
    assert_eq!(k.wait(t, &wc), synthyrion_abi::SysResult::WouldBlock);
    assert_eq!(k.signal(src, &sig), synthyrion_abi::SysResult::Ok(0));
    assert!(!k.is_waiting_notification(t), "(a) the signal woke the waiter that has no gate_wait entry");
    assert_eq!(k.notification_word(n), Some(1), "(a) and the word stayed in the notification, not dropped");
    assert_eq!(k.wait(t, &wc), synthyrion_abi::SysResult::Ok(1), "(a) the woken waiter collects it");

    // (b) an entry: the gate wait
    let mut w = world();
    assert_eq!(wait(&mut w, 2), (st::OK, 0, After::Block));
    let t = w.t;
    assert_eq!(signal_by_s(&mut w), st::OK);
    assert!(!w.k.is_waiting_notification(t), "(b) woken");
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 5), "(b) the resume carries the word handed over through the gate_wait entry");
}
