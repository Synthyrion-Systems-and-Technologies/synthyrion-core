// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 U2a (capability-node identity): the node id is `[stamp 42 | cn_idx 14 | slot 8]`, minted by one global counter; at the top of the stamp the kernel PURGES (epoch + 1, stamp restarts at 1) instead of
//! wrapping. Every test sets the top LOW (`node_stamp_limit_for_test`) so the purge happens in a few installs. Each names the plant (a cargo feature, never shipped) that turns it RED:
//! `cargo test -p microkernel --test node_ids --features <plant>`.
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
    #[allow(dead_code)]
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

/// copy srv's slot 1 (its endpoint) to `dest`: mints one capability record (one stamp).
fn mint(w: &mut World, dest: u64) {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let srv = w.srv;
    assert_eq!(gate(w, srv, &mut m, 61, dest, [1, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK, "mint into {dest}");
}

/// Everything a field system could observe of one run of the workload: statuses, kinds, installed counts and the slot records.
fn workload(w: &mut World) -> Vec<u64> {
    let mut out = Vec::new();
    for round in 0..4u64 {
        out.push(send_caps(w, 1, 0x10 + round, &[3, 4]));
        let (s, kind, rec) = receive(w, 2, 4);
        out.extend([s, kind, rec[2], rec[4], rec[6]]);
        let srv = w.srv;
        for slot in [4u64, 5] {
            out.extend(lookup(w, srv, slot));
        }
        // empty the two slots again by deleting them (cnode_delete = 65), so the next round installs afresh
        for slot in [4u64, 5] {
            let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
            out.push(gate(w, srv, &mut m, 65, slot, [0; 4]).0);
        }
    }
    out
}

/// **A purge changes nothing a user can see.** The same workload (four rounds of send, receive, inspect, delete) with the stamp top at its real value and with it at 3 (so several purges happen mid-run)
/// gives byte-identical observables. Planted faults: `plant_f29_cn_idx_zero` (every CNode reads as table index 0, the U2a state: a restarted stamp equals a live id in another CNode and a transfer
/// installs the wrong capability), `plant_f29_stamp_wraps_unpurged` (the stamp stays at the top and is handed out again) -> RED.
#[test]
fn a_purge_is_invisible_to_the_user() {
    let mut hi = world();
    let a = workload(&mut hi);
    let mut purged = 0;
    for every in 1..=9u64 {
        // a purge after every `every` installs: every phase of the workload meets a purge somewhere in the sweep
        let mut lo = world();
        assert!(lo.k.node_stamp_limit_for_test(every));
        let b = workload(&mut lo);
        assert_eq!(a, b, "a purge every {every} installs is observably the unlimited run");
        purged += lo.k.node_id_purges();
    }
    assert_eq!(hi.k.node_id_purges(), 0);
    assert!(purged >= 9, "the low tops really purged: {purged}");
}

/// **A restarted stamp meets live records of the old epoch and must not equal any of them.** After a purge that restarts the stamp at k, the new records get stamps k.. while the world's older records (stamps 1..)
/// are still live in other CNodes at other slots. For every k the workload is observably the unlimited run. Planted fault `plant_f29_cn_idx_zero` (every CNode reads as index 0, the U2a state)
/// -> RED: a new record at slot 4 with stamp 4 has the id of a live record at slot 4 of another CNode.
#[test]
fn a_restarted_stamp_never_equals_a_live_id() {
    let a = workload(&mut world());
    for k in 1..=12u64 {
        let mut w = world();
        w.k.node_purge_restart_at_for_test(k);
        assert_eq!(workload(&mut w), a, "restart at stamp {k}");
    }
}

/// **Ids stay unique across a purge**: records minted before and after one are all live and distinct, and deleting a post-purge record leaves a pre-purge record alone. Same plants as above -> RED.
#[test]
fn ids_stay_unique_across_a_purge() {
    let mut w = world();
    assert!(w.k.node_stamp_limit_for_test(2));
    for dest in [3u64, 4, 5, 7] {
        mint(&mut w, dest);
    }
    assert_eq!(w.k.node_id_purges(), 1);
    let srv = w.srv;
    for dest in [3u64, 4, 5, 7] {
        assert_eq!(lookup(&mut w, srv, dest)[0], 0, "slot {dest} is occupied");
    }
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    assert_eq!(gate(&mut w, srv, &mut m, 65, 7, [0; 4]).0, st::OK);
    assert_eq!(lookup(&mut w, srv, 3)[0], 0, "the pre-purge copy survives the post-purge copy's deletion");
    assert_eq!(lookup(&mut w, srv, 7)[0], 1);
}

/// **A transfer in flight across a purge delivers nothing**, exactly as for a deleted source: the message arrives, no capability does, and the receive slots stay empty. The control run (no purge between
/// send and receive) installs both. Planted faults `plant_f29_install_ignores_epoch` (the stale list installs) and `plant_f29_purge_skips_epoch` (the purge does not move the epoch) -> RED.
#[test]
fn a_transfer_in_flight_across_a_purge_delivers_nothing() {
    let mut ctl = world();
    assert_eq!(send_caps(&mut ctl, 1, 0xAA, &[3, 4]), st::OK);
    mint(&mut ctl, 3);
    let (s, kind, rec) = receive(&mut ctl, 2, 4);
    assert_eq!((s, kind, rec[4]), (st::OK, 1, 2), "control: no purge, both installed: {rec:?}");
    assert_eq!(ctl.k.node_id_purges(), 0);

    let mut w = world();
    assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
    w.k.node_purge_for_test();
    assert_eq!(w.k.node_id_purges(), 1, "exactly one purge");
    let (s, kind, rec) = receive(&mut w, 2, 4);
    assert_eq!((s, kind, rec[2], rec[4]), (st::OK, 1, 0xAA, 0), "the message arrives, no capability does: {rec:?}");
    let srv = w.srv;
    assert_eq!((lookup(&mut w, srv, 4)[0], lookup(&mut w, srv, 5)[0]), (1, 1), "the receive slots are still empty");
}

// ───────────────────────────────────────── HEAP-1 stage 2a: a reference is resolved by its LOCATION and accepted only on an equal stamp ─────────────────────────────────────────

/// `t` deletes its own slot `slot` (cnode_delete = 65): the status.
fn t_delete(w: &mut World, slot: u64) -> u64 {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    gate(w, t, &mut m, 65, slot, [0; 4]).0
}

/// `t` copies its slot `src` into its empty slot `dest` with `r` (cnode copy = 61): the status.
fn t_copy(w: &mut World, dest: u64, src: u64, r: Rights) -> u64 {
    let mut m = Mem { base: 0x1000, bytes: vec![0; 4096] };
    let t = w.t;
    gate(w, t, &mut m, 61, dest, [src, u64::from(r.bits()), 0, 0]).0
}

/// **A transfer whose source slot was EMPTIED AND REFILLED delivers nothing for that source** (F29-NODEID-1: the reference carries the stamp it was made with; the slot now holds a newer one, so the old
/// reference cannot name the new occupant, with no per-slot generation to retire). The sender puts slots 3 and 4 in flight, deletes slot 3, then re-derives a DIFFERENT capability into the very same slot
/// (a copy of its slot 5, then, in a second world, a copy of its slot 1): the receiver gets the message and exactly one capability (slot 4's), never the stranger in slot 3. The control run (no change
/// between send and receive) installs both. Planted fault `plant_heap1_resolve_by_location` (the stamp is not compared: the reference names whatever sits at its location) -> RED.
#[test]
fn a_transfer_whose_source_slot_was_emptied_and_refilled_delivers_nothing_for_that_source() {
    let mut ctl = world();
    assert_eq!(send_caps(&mut ctl, 1, 0xAA, &[3, 4]), st::OK);
    let (s, kind, rec) = receive(&mut ctl, 2, 4);
    assert_eq!((s, kind, rec[4]), (st::OK, 1, 2), "control: nothing changed, both installed: {rec:?}");

    // (variant, the slot to copy into the vacated slot 3)
    for (what, src) in [("a copy of slot 5 (a notification)", 5u64), ("a copy of slot 1 (an endpoint)", 1u64)] {
        let mut w = world();
        assert_eq!(send_caps(&mut w, 1, 0xAA, &[3, 4]), st::OK);
        assert_eq!(t_delete(&mut w, 3), st::OK, "the sender deletes the capability it put in flight");
        assert_eq!(t_copy(&mut w, 3, src, rights(&[Rights::WRITE])), st::OK, "{what} takes the same slot");
        let t = w.t;
        assert_eq!(lookup(&mut w, t, 3)[0], 0, "slot 3 is occupied again ({what})");
        let (s, kind, rec) = receive(&mut w, 2, 4);
        assert_eq!((s, kind, rec[2], rec[4]), (st::OK, 1, 0xAA, 1), "the message arrives and ONLY slot 4's capability: the old reference to slot 3 names nothing ({what}): {rec:?}");
        let srv = w.srv;
        assert_eq!(lookup(&mut w, srv, 4)[0], 1, "receive slot 4 (the first source's place) stays empty ({what})");
        assert_eq!(lookup(&mut w, srv, 5)[0], 0, "and slot 5 (the second source's place) holds sender slot 4's capability ({what})");
    }
}
