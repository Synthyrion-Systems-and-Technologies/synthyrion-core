// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27A-NEXT unit A: **the gate's receive is ATOMIC.** When the record cannot be written (the caller's buffer was unmapped between the writability probe and the final write) the call answers
//! `INVALID` AND leaves every observable thing where it was: the message is still queued, the capabilities it carried are not installed, no reply is owed, the sender's in-flight slot is
//! back, the notification word is still pending, the fault report is still unread.
//!
//! The method: two identical worlds A and B (built the same way, same secret). In A the receive is made to fail once, then A and B are OBSERVED the same way (a successful receive, a
//! second receive, the receiver's slots, the reply table, the invariants, and how many words the sender can still send). Every observation must be equal. Before the fix the retry in A finds
//! an empty queue, so the test fails by name. Each undo step has a PLANT (a cargo feature, never shipped) that skips it; the plant is convicted by the test named in its comment:
//! `cargo test -p microkernel --test gate_receive_atomic --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem};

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

/// The caller's buffer is unmapped by another thread right after the writability probe: the first write lands, every later write fails.
struct UnmapAfterProbe {
    inner: Mem,
    writes: usize,
}

impl UserMem for UnmapAfterProbe {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        self.inner.read(addr, out)
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        self.writes += 1;
        self.writes == 1 && self.inner.write(addr, data)
    }
}

const REC: u64 = 0x1000;
const LIST: u64 = 0x1100;
const D: u64 = 3;

fn mem() -> Mem {
    Mem { base: 0x1000, bytes: vec![0; 4096] }
}

fn mem_with_list(cptrs: &[u64]) -> Mem {
    let mut m = mem();
    for (i, c) in cptrs.iter().enumerate() {
        let off = (LIST - 0x1000) as usize + i * 8;
        m.bytes[off..off + 8].copy_from_slice(&c.to_le_bytes());
    }
    m
}

fn rights(bits: &[Rights]) -> Rights {
    bits.iter().fold(Rights::EMPTY, |a, b| a.union(*b))
}

/// `t`'s CSpace (8 slots): 0 endpoint of `srv` WRITE|GRANT badge 9, 1 endpoint of `srv` R|W|GRANT, 2 of `srv` R|W, 3 notification WRITE badge 5, 4 endpoint of `other` WRITE, 5 notification R|W badge 6,
/// 6 Memory (its own CNode, the receive CNode), 7 its OWN endpoint READ.   `srv`'s: 1 its own endpoint READ, 2 Memory (its own CNode), 6 an endpoint, not a CNode.
struct World {
    k: Kernel,
    t: u64,
    srv: u64,
    other: u64,
    n: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.atomic.001synt.microkernel.gate.atomic.001");
    #[allow(deprecated)]
    let (t, srv, other) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t root").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let rw = rights(&[Rights::READ, Rights::WRITE]);
    let rwg = rights(&[Rights::READ, Rights::WRITE, Rights::GRANT]);
    k.cnode_install_initial(&auth, &root, 0, ObjKind::Endpoint, srv, rights(&[Rights::WRITE, Rights::GRANT]), 9).expect("badged ep");
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Endpoint, srv, rwg, 0).expect("grant ep");
    k.cnode_install_initial(&auth, &root, 2, ObjKind::Endpoint, srv, rw, 0).expect("no-grant ep");
    k.cnode_install_initial(&auth, &root, 3, ObjKind::Notification, n, Rights::WRITE, 5).expect("carried notification");
    k.cnode_install_initial(&auth, &root, 4, ObjKind::Endpoint, other, Rights::WRITE, 0).expect("carried endpoint");
    k.cnode_install_initial(&auth, &root, 5, ObjKind::Notification, n, rw, 6).expect("second notification");
    k.cnode_install_initial(&auth, &root, 6, ObjKind::Memory, root.object(), rw, 0).expect("t receive CNode");
    k.cnode_install_initial(&auth, &root, 7, ObjKind::Endpoint, t, Rights::READ, 0).expect("t own endpoint");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    let ut2 = k.create_root_untyped(8).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("srv root").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv endpoint");
    k.cnode_install_initial(&auth, &root2, 2, ObjKind::Memory, root2.object(), rw, 0).expect("receive CNode");
    k.cnode_install_initial(&auth, &root2, 6, ObjKind::Endpoint, other, Rights::WRITE, 0).expect("an endpoint, not a CNode");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv, other, n }
}

fn gate(w: &mut World, who: u64, m: &mut dyn UserMem, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(who, GateCall { selector: sel, cptr, depth: D, args }, m);
    (r.status, r.value)
}

fn send_caps(w: &mut World, slot: u64, msg: u64, list: &[u64]) -> u64 {
    let mut m = mem_with_list(list);
    let t = w.t;
    gate(w, t, &mut m, 36, slot, [msg, LIST, list.len() as u64, 0]).0
}

/// Who receives, through which slot of its own CSpace, into which CNode slot (its Memory capability).
#[derive(Clone, Copy)]
struct Recv {
    who: u64,
    slot: u64,
    cn: u64,
}

fn srv_recv(w: &World) -> Recv {
    Recv { who: w.srv, slot: 1, cn: 2 }
}

/// Queue one message of the named kind; the returned `Recv` is the task that will receive it.
fn setup(kind: &str) -> (World, Recv) {
    let mut w = world();
    let (t, srv, other) = (w.t, w.srv, w.other);
    let r = srv_recv(&w);
    match kind {
        "msg" => assert_eq!(send_caps(&mut w, 1, 0xAA, &[]), st::OK),
        "msg_caps" => assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK),
        "call" => assert_eq!(gate(&mut w, t, &mut mem(), 34, 1, [0xC1, LIST, 0, 0]).0, st::OK),
        "call_caps" => {
            let mut m = mem_with_list(&[3, 4]);
            assert_eq!(gate(&mut w, t, &mut m, 34, 1, [0xC2, LIST, 2, 0]).0, st::OK);
        }
        "bounce" => {
            assert_eq!(gate(&mut w, t, &mut mem(), 1, 4, [0xB0, 0, 0, 0]).0, st::OK, "t sends to `other`");
            assert_eq!(gate(&mut w, other, &mut mem(), 6, 0, [0, 0, 0, 0]).0, st::OK, "`other` exits: the unread word bounces back to t");
            return (w, Recv { who: t, slot: 7, cn: 6 });
        }
        "signal" => {
            let (tc, wc) = (w.k.sealed_task_cap(srv, Rights::WRITE), w.k.sealed_wait_cap(w.n));
            assert_eq!(w.k.bind_notification(&tc, &wc), synthyrion_abi::SysResult::Ok(0));
            assert_eq!(gate(&mut w, t, &mut mem(), 38, 3, [0, 0, 0, 0]).0, st::OK);
        }
        "badged_msg" => assert_eq!(gate(&mut w, t, &mut mem(), 1, 0, [0xB1, 0, 0, 0]).0, st::OK),
        "badged_call" => assert_eq!(gate(&mut w, t, &mut mem(), 34, 0, [0xB2, LIST, 0, 0]).0, st::OK),
        "fault" => {
            let handler = w.k.sealed_endpoint_cap(srv, Rights::WRITE);
            assert_eq!(w.k.set_fault_handler(&w.k.sealed_task_cap(other, Rights::WRITE), &handler), synthyrion_abi::SysResult::Ok(0));
            let _ = w.k.raise_fault(other, microkernel::Fault { kind: microkernel::FaultKind::PageRead, addr: 0x1000, ip: 0x2000 });
        }
        other_kind => panic!("unknown kind {other_kind}"),
    }
    (w, r)
}

fn rec_of(m: &Mem) -> [u64; 7] {
    let mut rec = [0u64; 7];
    for (i, x) in rec.iter_mut().enumerate() {
        *x = u64::from_le_bytes(m.bytes[i * 8..i * 8 + 8].try_into().unwrap());
    }
    rec
}

fn lookup(w: &mut World, who: u64, slot: u64) -> [u64; 5] {
    let mut m = mem();
    let (s, _) = gate(w, who, &mut m, 67, slot, [REC, 0, 0, 0]);
    assert_eq!(s, st::OK, "lookup of slot {slot}");
    let mut rec = [0u64; 5];
    for (i, x) in rec.iter_mut().enumerate() {
        *x = u64::from_le_bytes(m.bytes[i * 8..i * 8 + 8].try_into().unwrap());
    }
    rec
}

fn receive(w: &mut World, r: Recv) -> (u64, u64, [u64; 7]) {
    let mut m = mem();
    let (s, v) = gate(w, r.who, &mut m, 37, r.slot, [REC, r.cn, 4, 0]);
    (s, v, rec_of(&m))
}

/// Everything observable about the world, in one value.
fn observe(w: &mut World, r: Recv) -> String {
    // FIRST, before any receive washes it out: how many words the SENDER can still send (its in-flight counter and the receiver's inbox). A sender slot the undo did not give back shows
    // here and ONLY here: once the message is received successfully the counter is released either way (PLANT `plant_unreceive_skips_sent`).
    let before = {
        let t = w.t;
        // Two probes, in this order, both from the sender `t`. To `other` (slot 4): its inbox is empty and not part of the scene, so the limit that binds is the SENDER's in-flight counter alone
        // (32), not the receiver's inbox (also 32 for `srv`); it convicts the word-message kinds. To `srv` (slot 2) afterwards: it convicts the bounce kind, whose `other` is dead (probe 1 = 0).
        let mut counts = [0u64; 2];
        for (i, slot) in [4u64, 2u64].into_iter().enumerate() {
            while counts[i] < 80 && gate(w, t, &mut mem(), 1, slot, [counts[i], 0, 0, 0]).0 == st::OK {
                counts[i] += 1;
            }
        }
        counts
    };
    let first = receive(w, r);
    let second = receive_fresh_owed(w, r);
    let mut slots = Vec::new();
    for (who, n) in [(w.srv, 3u64), (w.t, 3u64)] {
        for s in 0..8 {
            slots.push(lookup(w, who, s));
        }
        let _ = n;
    }
    let reply = gate(w, r.who, &mut mem(), 35, 0, [9, 0, 0, 0]);
    let inv = w.k.ipc_invariants();
    let calls = w.k.open_calls();
    // how many words can the SENDER still send before the kernel refuses (its in-flight slots and the receiver's inbox): a lost slot or a duplicated one shows here
    let t = w.t;
    let mut can_send = 0;
    while can_send < 80 && gate(w, t, &mut mem(), 1, 2, [can_send, 0, 0, 0]).0 == st::OK {
        can_send += 1;
    }
    format!("before={before:?} first={first:?} second={second:?} slots={slots:?} reply={reply:?} inv={inv:?} calls={calls} can_send={can_send}")
}

/// A second receive while a reply is owed answers INVALID by design: report whatever it answers (it must answer the same in both worlds).
fn receive_fresh_owed(w: &mut World, r: Recv) -> (u64, u64, [u64; 7]) {
    receive(w, r)
}

fn failing_receive(w: &mut World, r: Recv) -> (u64, u64, usize) {
    let mut m = UnmapAfterProbe { inner: mem(), writes: 0 };
    let res = w.k.kernel_gate(r.who, GateCall { selector: 37, cptr: r.slot, depth: D, args: [REC, r.cn, 4, 0] }, &mut m);
    (res.status, res.value, m.writes)
}

fn atomic_for(kind: &str) {
    let (mut a, ra) = setup(kind);
    let (mut b, rb) = setup(kind);
    let (status, value, writes) = failing_receive(&mut a, ra);
    assert_eq!((status, value, writes), (st::INVALID, 0, 2), "{kind}: the record write fails: INVALID, an undo that is whole answers value 0 (the probe and the record write were both attempted)");
    let (oa, ob) = (observe(&mut a, ra), observe(&mut b, rb));
    assert_eq!(oa, ob, "{kind}: after a failed receive the world is as if it never happened (A = failed then observed, B = observed only)");
}

// One test per kind of record (kind words 1..=7 plus the empty queue) and per message that carries capabilities. A skipped undo step is convicted by the test that names it.

/// kind 1 (a word message). PLANTS `plant_unreceive_skips_inbox` (the message is lost) and `plant_unreceive_skips_sent` (the sender's in-flight slot stays taken: it can send one word fewer).
#[test]
fn atomic_receive_msg() {
    atomic_for("msg");
}

/// kind 1 carrying two capabilities. PLANT `plant_unreceive_skips_uninstall` (the copies stay installed in the receiver's CNode: its slots differ and the retry cannot install).
#[test]
fn atomic_receive_msg_carrying_capabilities() {
    atomic_for("msg_caps");
}

/// kind 2 (a call). PLANT `plant_unreceive_skips_reply` (the reply capability stays parked: a reply answers where the control answers INVALID, and the next receive is refused).
#[test]
fn atomic_receive_call() {
    atomic_for("call");
}

/// kind 2 carrying capabilities: the call, the reply slot and the two copies all go back.
#[test]
fn atomic_receive_call_carrying_capabilities() {
    atomic_for("call_caps");
}

/// kind 3 (the sender's own word bounced back). PLANT `plant_unreceive_skips_inbox`.
#[test]
fn atomic_receive_bounced() {
    atomic_for("bounce");
}

/// kind 4 (a notification word). PLANT `plant_unreceive_skips_signal` (the badge word is lost).
#[test]
fn atomic_receive_signal() {
    atomic_for("signal");
}

/// kind 5 (a message over a badged capability).
#[test]
fn atomic_receive_badged_msg() {
    atomic_for("badged_msg");
}

/// kind 6 (a call over a badged capability).
#[test]
fn atomic_receive_badged_call() {
    atomic_for("badged_call");
}

/// kind 7 (a fault report). PLANT `plant_unreceive_skips_fault` (the report stays marked as read: the handler never sees it again).
#[test]
fn atomic_receive_fault() {
    atomic_for("fault");
}

/// kind 0 (nothing queued): nothing to put back, and the call is still refused.
#[test]
fn atomic_receive_empty() {
    let (mut a, ra) = world_empty();
    let (mut b, rb) = world_empty();
    assert_eq!(failing_receive(&mut a, ra), (st::INVALID, 0, 2));
    assert_eq!(observe(&mut a, ra), observe(&mut b, rb));
}

fn world_empty() -> (World, Recv) {
    let w = world();
    let r = srv_recv(&w);
    (w, r)
}

/// **The transfer list an EARLIER receive left uninstalled survives a failed receive.** `srv` takes a message with two capabilities through the non-gate `receive` (they wait to be installed), then
/// a second message is received through the gate and its record write fails; the list must still be there for the install. PLANT `plant_unreceive_skips_xfer`.
#[test]
fn atomic_receive_restores_the_earlier_transfer_list() {
    let prep = || {
        let mut w = world();
        assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
        let ep = w.k.sealed_endpoint_cap(w.srv, Rights::READ);
        assert!(matches!(w.k.receive(w.srv, &ep), Ok(microkernel::Received::Msg { msg: 0xAA, .. })), "the first message, with its capabilities, is taken");
        assert_eq!(send_caps(&mut w, 1, 0xBB, &[]), st::OK);
        w
    };
    let (mut a, mut b) = (prep(), prep());
    let r = srv_recv(&a);
    assert_eq!(failing_receive(&mut a, r), (st::INVALID, 0, 2));
    let srv = a.srv;
    let (ia, ib) = (a.k.gate_install_received(srv, 2, 3, 4), b.k.gate_install_received(srv, 2, 3, 4));
    assert_eq!(ib, (2, 2), "control: the earlier list installs");
    assert_eq!(ia, ib, "after the failed receive the earlier list is still there");
}

/// **An undo that cannot complete says so.** PLANT `plant_uninstall_refused` (the delete of one installed copy is refused): the answer is INVALID with a value that is NOT 0 (`UNDO_INCOMPLETE`),
/// never the plain refusal that claims nothing changed. Without the plant (the real undo) the value is 0 (the other tests); with it this test is the one that sees the marker.
#[cfg(feature = "plant_uninstall_refused")]
#[test]
fn an_undo_that_cannot_complete_is_reported_not_silent() {
    let (mut a, ra) = setup("msg_caps");
    let (status, value, _) = failing_receive(&mut a, ra);
    assert_eq!((status, value), (st::INVALID, microkernel::UNDO_INCOMPLETE));
}
