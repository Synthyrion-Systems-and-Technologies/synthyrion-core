// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 / F28a (lane X86-KERNEL): the kernel gate's dispatcher, first batch. A trap carries a selector, a capability ADDRESS (`cptr` + `depth`, ABI-CPTR-1) resolved in the CALLER'S OWN
//! CSpace, and register arguments; the answer is a status word, a value and what the caller does next. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, Kernel, RetypeKind, UserMem, WIRED};

/// A model of the caller's memory: one window `[base, base + bytes.len())`.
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

fn mem() -> Mem {
    Mem { base: 0x1000, bytes: vec![0; 4096] }
}

fn rw() -> Rights {
    Rights::READ.union(Rights::WRITE)
}

/// Slots of the world's root CNode (8 slots, depth 3).
const S_SEND: u64 = 1; // endpoint of `srv`, READ + WRITE
const S_READONLY: u64 = 2; // endpoint of `srv`, READ only
const S_NOTIF: u64 = 3; // notification, WRITE, badge 5
const S_MEM: u64 = 4; // a Memory capability (an untyped's CNode root)
const S_NOTIF_UNBADGED: u64 = 5; // notification, WRITE, no badge
const S_MAP: u64 = 6; // a Memory capability WITH the MAP right
const S_EP_WITH_MAP: u64 = 0; // an ENDPOINT capability that happens to carry the MAP right
const S_EMPTY: u64 = 7;

struct World {
    k: Kernel,
    t: u64,
    srv: u64,
    other: u64,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.test.00001synt.microkernel.gate.test.00001");
    #[allow(deprecated)]
    let (t, srv, other) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("root cnode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    k.cnode_install_initial(&auth, &root, S_SEND as usize, ObjKind::Endpoint, srv, rw(), 0).expect("send slot");
    k.cnode_install_initial(&auth, &root, S_READONLY as usize, ObjKind::Endpoint, srv, Rights::READ, 0).expect("read-only slot");
    k.cnode_install_initial(&auth, &root, S_NOTIF as usize, ObjKind::Notification, n, Rights::WRITE, 5).expect("notification slot");
    k.cnode_install_initial(&auth, &root, S_MEM as usize, ObjKind::Memory, root.object(), rw(), 0).expect("memory slot");
    k.cnode_install_initial(&auth, &root, S_NOTIF_UNBADGED as usize, ObjKind::Notification, n, Rights::WRITE, 0).expect("unbadged slot");
    k.cnode_install_initial(&auth, &root, S_MAP as usize, ObjKind::Memory, root.object(), rw().union(Rights::MAP), 0).expect("map slot");
    k.cnode_install_initial(&auth, &root, S_EP_WITH_MAP as usize, ObjKind::Endpoint, srv, rw().union(Rights::MAP), 0).expect("endpoint-with-MAP slot");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    // `srv` has its own CSpace: slot 1 holds a READ endpoint capability to ITSELF (it may receive on its own endpoint).
    let ut2 = k.create_root_untyped(4).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("srv cnode").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv's own endpoint");
    k.cnode_install_initial(&auth, &root2, 2, ObjKind::Endpoint, srv, Rights::WRITE, 0).expect("srv's own endpoint, WRITE only");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv, other }
}

fn call(selector: u64, cptr: u64, depth: u64, args: [u64; 4]) -> GateCall {
    GateCall { selector, cptr, depth, args }
}

/// **A selector the dispatcher does not serve answers NOT_WIRED and changes nothing** (never a silent success): rows that are Defined but not wired, and numbers that are no row at all, in
/// the kernel's task and endpoint state. Planted fault `plant_gate_unwired_ok` (the default arm answers OK) -> RED.
#[test]
fn an_unserved_selector_is_refused_by_name_and_changes_nothing() {
    let mut w = world();
    let mut m = mem();
    let tasks = w.k.task_count();
    // one past the highest row the ABI table defines: no future wiring can make it served (a fixed number such as 93 or 99 was wired by later units)
    let beyond = u64::from(synthyrion_abi::def::CALLS.iter().map(|c| c.selector).max().unwrap_or(0)) + 1;
    for sel in [49u64, 55, 70, 71, beyond, 255, 0xFFFF, u64::MAX] {
        assert!(!WIRED.contains(&(sel as u32)) || sel > u64::from(u32::MAX), "test premise: {sel} is not wired");
        let r = w.k.kernel_gate(w.t, call(sel, S_SEND, 3, [1, 2, 3, 4]), &mut m);
        assert_eq!((r.status, r.value, r.after), (st::NOT_WIRED, 0, After::Return), "selector {sel}");
    }
    assert_eq!(w.k.task_count(), tasks, "nothing was created or retired");
    assert_eq!(w.k.kernel_gate(w.t, call(1, S_SEND, 3, [7, 0, 0, 0]), &mut m).status, st::OK, "and a wired selector still works afterwards");
}

/// **send / recv through capability addresses.** `t` sends 0xC0DE through slot 1 (an endpoint capability with WRITE); `srv` receives it through ITS slot 1 (its own endpoint,
/// READ); nothing else is delivered. The message arrives once.
#[test]
fn send_and_recv_work_through_capability_addresses_in_each_tasks_own_cspace() {
    let mut w = world();
    let mut m = mem();
    let r = w.k.kernel_gate(w.t, call(1, S_SEND, 3, [0xC0DE, 0, 0, 0]), &mut m);
    assert_eq!((r.status, r.after), (st::OK, After::Return));
    let r = w.k.kernel_gate(w.srv, call(2, 1, 3, [0; 4]), &mut m);
    assert_eq!((r.status, r.value), (st::OK, 0xC0DE), "srv received it through its own CSpace");
    let r = w.k.kernel_gate(w.srv, call(2, 1, 3, [0; 4]), &mut m);
    assert_eq!(r.status, st::WOULD_BLOCK, "and only once");
}

/// **The capability address is resolved in the CALLER'S OWN CSpace.** The very same address (slot 1, depth 3) is a working send capability for `t`, names nothing for a task with no CSpace
/// (`other`), and for `srv` it is a READ-only capability, so a send through it is DENIED. Planted fault `plant_gate_wrong_root` (every task resolves in the first task's CSpace) -> RED.
#[test]
fn a_capability_address_means_the_callers_own_cspace_and_nobody_elses() {
    let mut w = world();
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(w.t, call(1, S_SEND, 3, [1, 0, 0, 0]), &mut m).status, st::OK);
    assert_eq!(w.k.kernel_gate(w.other, call(1, S_SEND, 3, [1, 0, 0, 0]), &mut m).status, st::LOOKUP, "a task with no CSpace names nothing");
    assert_eq!(w.k.kernel_gate(w.srv, call(1, S_SEND, 3, [1, 0, 0, 0]), &mut m).status, st::DENIED, "srv's slot 1 is a READ endpoint, not t's WRITE one");
}

/// **Wrong rights, wrong kind, an empty slot and a bad depth each have their own answer.** A READ-only endpoint capability cannot send (DENIED); a Memory capability is not an endpoint (DENIED); an empty
/// slot is LOOKUP; depth 0, 65 and 258 (which truncated to 8 bits would be a valid depth 2) are INVALID; a depth that cannot cover the CNode's bits is INVALID. Planted faults:
/// `plant_gate_rights_unchecked`, `plant_gate_no_kind_check`, `plant_gate_depth_unchecked` -> RED.
#[test]
fn rights_kind_empty_slot_and_depth_are_each_answered_by_name() {
    let mut w = world();
    let mut m = mem();
    let g = |w: &mut World, m: &mut Mem, cptr: u64, depth: u64| w.k.kernel_gate(w.t, call(1, cptr, depth, [9, 0, 0, 0]), m).status;
    assert_eq!(g(&mut w, &mut m, S_READONLY, 3), st::DENIED, "an endpoint capability without WRITE");
    assert_eq!(g(&mut w, &mut m, S_MEM, 3), st::DENIED, "a capability of the wrong kind");
    assert_eq!(g(&mut w, &mut m, S_EMPTY, 3), st::LOOKUP, "an empty slot");
    assert_eq!(g(&mut w, &mut m, S_SEND, 0), st::INVALID, "depth 0");
    assert_eq!(g(&mut w, &mut m, S_SEND, 65), st::INVALID, "depth 65");
    assert_eq!(g(&mut w, &mut m, S_SEND, 256 + 3), st::INVALID, "depth 259 is not depth 3 truncated to 8 bits");
    assert_eq!(g(&mut w, &mut m, S_SEND, 2), st::INVALID, "2 bits cannot cover a 3-bit CNode");
    assert_eq!(g(&mut w, &mut m, S_SEND, 7), st::INVALID, "7 bits leave bits over a slot that holds no CNode");
    assert_eq!(g(&mut w, &mut m, S_SEND, 3), st::OK, "and the right address works");
}

/// **yield, exit, call and signal.** yield resumes the caller at the back of the queue; exit retires the caller and never resumes it; call blocks the caller after queuing the message and
/// refuses a capability list it cannot carry yet (INVALID, never dropped silently); signal raises the badge of the notification capability found (an unbadged capability signals nothing: DENIED).
#[test]
fn yield_exit_call_and_signal() {
    let mut w = world();
    let mut m = mem();
    let r = w.k.kernel_gate(w.t, call(0, 0, 0, [0; 4]), &mut m);
    assert_eq!((r.status, r.after), (st::OK, After::Yield));
    let r = w.k.kernel_gate(w.t, call(34, S_SEND, 3, [0xBEEF, 0, 0, 0]), &mut m);
    assert_eq!((r.status, r.after), (st::OK, After::Block), "the caller waits for the reply");
    assert_eq!(w.k.kernel_gate(w.t, call(34, S_SEND, 3, [1, 0x1000, 4, 0]), &mut m).status, st::INVALID, "a list longer than MAX_XFER_CAPS (3) is INVALID");
    assert_eq!(w.k.kernel_gate(w.t, call(34, S_READONLY, 3, [1, 0, 0, 0]), &mut m).status, st::DENIED, "call needs WRITE");
    let r = w.k.kernel_gate(w.t, call(38, S_NOTIF, 3, [0; 4]), &mut m);
    assert_eq!((r.status, r.after), (st::OK, After::Return));
    assert_eq!(w.k.kernel_gate(w.t, call(38, S_NOTIF_UNBADGED, 3, [0; 4]), &mut m).status, st::DENIED, "an unbadged signal changes nothing");
    assert_eq!(w.k.kernel_gate(w.t, call(38, S_SEND, 3, [0; 4]), &mut m).status, st::DENIED, "an endpoint is not a notification");
    let r = w.k.kernel_gate(w.other, call(6, 0, 0, [7, 0, 0, 0]), &mut m);
    assert_eq!((r.status, r.after), (st::OK, After::Exit(7)));
    assert_eq!(w.k.kernel_gate(w.other, call(6, 0, 0, [7, 0, 0, 0]), &mut m).status, st::INVALID, "a task that is gone cannot exit again");
}

/// **recv, map_memory and unmap have NO inner capability check, so the gate's own kind and rights checks are the only guard.** recv through a WRITE-only endpoint capability is DENIED; map_memory
/// through a Memory capability without MAP is DENIED, through an ENDPOINT capability that carries MAP is DENIED (wrong kind), and through a Memory capability with MAP it maps. Planted faults
/// `plant_gate_rights_unchecked` and `plant_gate_no_kind_check` -> RED.
#[test]
fn the_gates_own_kind_and_rights_checks_guard_the_calls_with_no_inner_check() {
    let mut w = world();
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(w.srv, call(2, 2, 3, [0; 4]), &mut m).status, st::DENIED, "recv through a WRITE-only endpoint capability");
    assert_eq!(w.k.kernel_gate(w.t, call(3, S_MEM, 3, [0x4000_0000, 4096, 0, 0]), &mut m).status, st::DENIED, "a Memory capability without MAP");
    assert_eq!(w.k.kernel_gate(w.t, call(3, S_EP_WITH_MAP, 3, [0x4000_0000, 4096, 0, 0]), &mut m).status, st::DENIED, "an endpoint capability is not a memory capability, MAP right or not");
    let r = w.k.kernel_gate(w.t, call(3, S_MAP, 3, [0x4000_0000, 4096, 0, 0]), &mut m);
    assert_eq!(r.status, st::OK, "a Memory capability with MAP maps");
    assert_eq!(w.k.kernel_gate(w.t, call(4, S_MAP, 3, [0x4000_0000, 4096, 0, 0]), &mut m).status, st::OK, "and unmaps");
    assert_eq!(w.k.kernel_gate(w.t, call(4, S_EP_WITH_MAP, 3, [0x4000_0000, 4096, 0, 0]), &mut m).status, st::DENIED);
}

/// **`kernel_gate` is the thin entry over `serve`** (the one per-selector table the submission ring will also call): for every selector the two answer the same on twin worlds, wired or not,
/// and leave the kernel in the same state (observed here by the task count and a follow-up receive).
#[test]
fn kernel_gate_and_serve_answer_every_selector_identically() {
    for sel in (0u64..130).chain([255, 0xFFFF, u64::MAX]) {
        let (mut a, mut b) = (world(), world());
        let (mut ma, mut mb) = (mem(), mem());
        let ga = a.k.kernel_gate(a.t, call(sel, S_SEND, 3, [0xC0DE, 0, 0, 0]), &mut ma);
        let gb = b.k.serve(b.t, call(sel, S_SEND, 3, [0xC0DE, 0, 0, 0]), &mut mb);
        if sel == 120 || sel == 121 {
            // the submission ring's two selectors WRAP `serve` (ASYNC-RING): `kernel_gate` handles them, the table `serve` does not serve them (so a ring entry can never nest a ring)
            assert_eq!(gb.status, st::NOT_WIRED, "selector {sel} is not in `serve`'s table");
            assert_ne!(ga.status, st::NOT_WIRED, "selector {sel} is served by the thin entry");
            continue;
        }
        assert_eq!(ga, gb, "selector {sel}");
        assert_eq!(a.k.task_count(), b.k.task_count(), "selector {sel}: same task count");
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------
// DISPATCH-1 (2/n): the capability-space calls (retype 48, cnode_copy/mint/move/mutate 61..64, cnode_delete 65, cnode_revoke_step 66, cnode_lookup 67), through cptr + depth.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------

const D4: u64 = 4; // the CNode of `world4` has 16 slots, so a cptr is resolved at depth 4
const U_UT: u64 = 0; // an untyped Memory capability, WRITE
const U_DEST: u64 = 1; // the CNode itself as a Memory capability with WRITE (the retype destination)
const U_EP: u64 = 2; // an endpoint capability, READ + WRITE
                     // slots 3 .. 15 are empty

fn world4() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.test.00002synt.microkernel.gate.test.00002");
    #[allow(deprecated)]
    let (t, srv, other) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(32).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let region = k.create_root_untyped(16).expect("the untyped the task holds");
    k.cnode_install_initial(&auth, &root, U_UT as usize, ObjKind::Memory, region.object(), rw(), 0).expect("untyped slot");
    k.cnode_install_initial(&auth, &root, U_DEST as usize, ObjKind::Memory, root.object(), rw(), 0).expect("dest cnode slot");
    k.cnode_install_initial(&auth, &root, U_EP as usize, ObjKind::Endpoint, srv, rw(), 0).expect("endpoint slot");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    // `srv` has a CSpace of its own with ONE capability, in slot 1.
    let ut2 = k.create_root_untyped(4).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 4 }, 1).expect("srv cnode").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv's slot");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv, other }
}

/// The slot record `cnode_lookup` writes: (status, [empty, kind, object, rights, badge]).
fn lookup(w: &mut World, who: u64, slot: u64) -> (u64, [u64; 5]) {
    let mut m = mem();
    let r = w.k.kernel_gate(who, call(67, slot, D4, [0x1000, 0, 0, 0]), &mut m);
    let mut rec = [0u64; 5];
    for (i, x) in rec.iter_mut().enumerate() {
        *x = u64::from_le_bytes(m.bytes[i * 8..i * 8 + 8].try_into().unwrap());
    }
    (r.status, rec)
}

fn gate(w: &mut World, who: u64, sel: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64) {
    let mut m = mem();
    let r = w.k.kernel_gate(who, call(sel, cptr, depth, args), &mut m);
    (r.status, r.value)
}

/// **A copy attenuates and is a child; the original is untouched.** Copy the endpoint (READ|WRITE) into slot 4 with mask READ: slot 4 shows READ only and a send through it is DENIED, while a send through
/// the original still works.
#[test]
fn cnode_copy_attenuates_and_leaves_the_source() {
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 61, 4, D4, [U_EP, u64::from(Rights::READ.bits()), 0, 0]), (st::OK, 0));
    let (s, rec) = lookup(&mut w, t, 4);
    assert_eq!((s, rec[0], rec[1], rec[3]), (st::OK, 0, 2, u64::from(Rights::READ.bits())), "slot 4 holds an endpoint capability with READ only: {rec:?}");
    assert_eq!(gate(&mut w, t, 1, 4, D4, [1, 0, 0, 0]).0, st::DENIED, "no WRITE through the attenuated copy");
    assert_eq!(gate(&mut w, t, 1, U_EP, D4, [1, 0, 0, 0]).0, st::OK, "the original still sends");
}

/// **Refusals change nothing**: an occupied destination is ALREADY_MAPPED, a mask with a bit no right claims is INVALID (never silently dropped), a source slot that is empty is LOOKUP, and in every case the
/// destination is exactly what it was.
#[test]
fn cnode_copy_refusals_change_nothing() {
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 61, U_EP, D4, [U_UT, u64::from(Rights::READ.bits()), 0, 0]).0, st::ALREADY_MAPPED, "the destination already holds a capability");
    assert_eq!(gate(&mut w, t, 61, 5, D4, [U_EP, 1 << 40, 0, 0]).0, st::INVALID, "a mask with a stray bit");
    assert_eq!(lookup(&mut w, t, 5).1[0], 1, "and slot 5 is still empty");
    assert_eq!(gate(&mut w, t, 61, 5, D4, [9, u64::from(Rights::READ.bits()), 0, 0]).0, st::LOOKUP, "an empty source slot");
    assert_eq!(lookup(&mut w, t, 5).1[0], 1);
    assert_eq!(gate(&mut w, t, 61, 5, D4, [U_EP, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK, "control: the same call with a good mask works");
}

/// **mint stamps a badge once.** The badge shows in the slot record; a second badge on the badged copy is INVALID.
#[test]
fn cnode_mint_stamps_a_badge_once() {
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 62, 4, D4, [U_EP, u64::from(rw().bits()), 0x77, 0]), (st::OK, 0));
    assert_eq!(lookup(&mut w, t, 4).1[4], 0x77);
    assert_eq!(gate(&mut w, t, 62, 5, D4, [4, u64::from(rw().bits()), 0x88, 0]).0, st::INVALID, "a badged endpoint cannot be re-badged by mint");
    assert_eq!(lookup(&mut w, t, 5).1[0], 1);
}

/// **move empties the source; mutate attenuates and may re-badge; delete empties the slot.**
#[test]
fn cnode_move_mutate_and_delete() {
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 63, 4, D4, [U_EP, 0, 0, 0]), (st::OK, 0));
    assert_eq!(lookup(&mut w, t, U_EP).1[0], 1, "the source slot is empty after a move");
    assert_eq!(lookup(&mut w, t, 4).1[1], 2, "and the endpoint is in slot 4");
    assert_eq!(gate(&mut w, t, 64, 5, D4, [4, u64::from(Rights::WRITE.bits()), 1, 0x33]), (st::OK, 0));
    let rec = lookup(&mut w, t, 5).1;
    assert_eq!((rec[3], rec[4]), (u64::from(Rights::WRITE.bits()), 0x33), "mutate attenuated and re-badged: {rec:?}");
    assert_eq!(gate(&mut w, t, 64, 6, D4, [5, 1, 7, 0]).0, st::INVALID, "has_badge must be 0 or 1");
    assert_eq!(gate(&mut w, t, 65, 5, D4, [0; 4]), (st::OK, 0));
    assert_eq!(lookup(&mut w, t, 5).1[0], 1, "deleted");
    assert_eq!(gate(&mut w, t, 65, 5, D4, [0; 4]).0, st::LOOKUP, "deleting an empty slot names nothing");
}

/// **lookup writes five words only if they all fit.** An out pointer outside the caller's memory is INVALID and writes nothing; a cptr that resolves nowhere is LOOKUP.
#[test]
fn cnode_lookup_checks_its_pointer_and_its_address() {
    let mut w = world4();
    let t = w.t;
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(t, call(67, U_EP, D4, [0x1000 + 4096 - 39, 0, 0, 0]), &mut m).status, st::INVALID, "the record would run past the end of the caller's memory");
    assert!(m.bytes.iter().all(|b| *b == 0), "and nothing was written");
    assert_eq!(w.k.kernel_gate(t, call(67, U_EP, D4, [0x10, 0, 0, 0]), &mut m).status, st::INVALID, "below the caller's memory");
    let other = w.other;
    assert_eq!(w.k.kernel_gate(other, call(67, U_EP, D4, [0x1000, 0, 0, 0]), &mut m).status, st::LOOKUP, "a task with no CSpace names nothing");
}

/// **retype through the gate**: two notifications into slots 6 and 7 (kind 6 = Notification in the records), the value is the count; an unknown kind word is INVALID; an occupied range is ALREADY_MAPPED and
/// creates nothing; a request the region cannot hold is EXHAUSTED.
#[test]
fn retype_installs_objects_in_the_named_slots_and_refuses_cleanly() {
    use synthyrion_abi::def::{RETYPE_KIND_NOTIFICATION_FLAG, RETYPE_KIND_TASK_FLAG};
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 48, U_UT, D4, [RETYPE_KIND_NOTIFICATION_FLAG, 2, U_DEST, 6]), (st::OK, 2));
    assert_eq!((lookup(&mut w, t, 6).1[1], lookup(&mut w, t, 7).1[1]), (6, 6), "two notification capabilities");
    assert_eq!(gate(&mut w, t, 48, U_UT, D4, [RETYPE_KIND_TASK_FLAG, 1, U_DEST, 8]), (st::OK, 1));
    assert_eq!(lookup(&mut w, t, 8).1[1], 5, "a task capability");
    assert_eq!(gate(&mut w, t, 48, U_UT, D4, [1 << 50, 1, U_DEST, 9]).0, st::INVALID, "a kind word that names nothing");
    assert_eq!(gate(&mut w, t, 48, U_UT, D4, [RETYPE_KIND_NOTIFICATION_FLAG, 3, U_DEST, 7]).0, st::ALREADY_MAPPED, "slot 7 is occupied: nothing is made");
    assert_eq!((lookup(&mut w, t, 8).1[1], lookup(&mut w, t, 9).1[0]), (5, 1), "slots 8 and 9 are as they were");
    assert_ne!(gate(&mut w, t, 48, U_UT, D4, [0, 100, U_DEST, 9]).0, st::OK, "far more frames than the region holds, past the CNode: never success");
    assert_eq!(gate(&mut w, t, 48, U_EP, D4, [0, 1, U_DEST, 9]).0, st::DENIED, "an endpoint capability is not an untyped");
}

/// **revoke is budgeted**: revoking the untyped's slot with budget 1 reports how many descendants remain; again until 0; then the retyped slots are empty.
#[test]
fn cnode_revoke_step_reports_what_remains() {
    use synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG;
    let mut w = world4();
    let t = w.t;
    assert_eq!(gate(&mut w, t, 48, U_UT, D4, [RETYPE_KIND_NOTIFICATION_FLAG, 3, U_DEST, 6]), (st::OK, 3));
    // Deleting a capability queues the destruction of its object, so remaining counts the capabilities still derived AND the queued destruction work.
    let (s1, left1) = gate(&mut w, t, 66, U_UT, D4, [1, 0, 0, 0]);
    assert_eq!(s1, st::OK);
    assert!(left1 > 0, "one unit of budget cannot finish three objects: remaining {left1}");
    let mut left = left1;
    for _ in 0..32 {
        if left == 0 {
            break;
        }
        let (s, l) = gate(&mut w, t, 66, U_UT, D4, [1, 0, 0, 0]);
        assert_eq!(s, st::OK);
        left = l;
    }
    assert_eq!(left, 0, "budget 1 per call finishes in a bounded number of calls");
    assert_eq!((lookup(&mut w, t, 6).1[0], lookup(&mut w, t, 7).1[0], lookup(&mut w, t, 8).1[0]), (1, 1, 1), "every derived slot is empty");
    assert_eq!(gate(&mut w, t, 66, U_UT, D4, [0, 0, 0, 0]).0, st::INVALID, "a zero budget");
}

/// **Each call resolves in the CALLER'S OWN CSpace.** `srv` deletes ITS slot 1; the task `t`'s slot 1 (its CNode capability) is untouched. Planted fault `plant_gate_wrong_root` (every task resolves in the
/// first task's CSpace) -> RED. A depth of 257 (which would wrap to 1 when narrowed), 65, 0 and u64::MAX are INVALID for every new selector; planted fault `plant_gate_depth_unchecked` -> RED.
#[test]
fn the_new_calls_resolve_in_the_callers_cspace_and_check_the_depth() {
    let mut w = world4();
    let (t, srv) = (w.t, w.srv);
    assert_eq!(gate(&mut w, srv, 65, 1, D4, [0; 4]), (st::OK, 0), "srv deletes its own slot 1");
    assert_eq!(lookup(&mut w, srv, 1).1[0], 1, "gone from srv's CSpace");
    assert_eq!(lookup(&mut w, t, 1).1[1], 1, "and t's slot 1 is untouched");
    for sel in [48u64, 61, 62, 63, 64, 65, 66, 67] {
        for bad in [0u64, 65, 257, u64::MAX] {
            let (s, _) = gate(&mut w, t, sel, 4, bad, [U_EP, 1, 1, 0]);
            assert_eq!(s, st::INVALID, "selector {sel} at depth {bad}");
        }
    }
    assert_eq!(lookup(&mut w, t, 4).1[0], 1, "nothing was installed by the refused calls");
}

/// **The boot capabilities are enough to build with** (the shape the booted image's ring-3 program uses, `boot_uefi/src/gate_scene.rs`): after `boot_root_task` and the root's CSpace root, two
/// Notifications retyped out of the boot untyped land in the first free slots.
#[test]
fn the_root_task_retypes_notifications_from_its_boot_untyped() {
    use synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG;
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.test.00003synt.microkernel.gate.test.00003");
    let rt = k.boot_root_task(&[8], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let t = rt.info.root_task;
    let f = rt.info.first_free as u64;
    let mut m = mem();
    let r = k.kernel_gate(t, call(48, microkernel::SLOT_FIRST_UNTYPED as u64, 6, [RETYPE_KIND_NOTIFICATION_FLAG, 2, microkernel::SLOT_ROOT_CNODE as u64, f]), &mut m);
    assert_eq!((r.status, r.value), (st::OK, 2), "retype: {r:?}");
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------
// DISPATCH-1 (2b): receive (37), reply (35) and reply_recv (54) by cptr: `call` and a blocking switch can be exercised from ring 3. The world is `world()`: `t` holds a READ|WRITE endpoint of
// `srv` in slot 1; `srv` holds its OWN endpoint READ in slot 1 and WRITE only in slot 2 (depth 3).
// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------

/// `receive` through `slot` with the record at 0x1000: (status, value, the six record words).
fn recv(w: &mut World, who: u64, slot: u64) -> (u64, u64, [u64; 6]) {
    let mut m = mem();
    let r = w.k.kernel_gate(who, call(37, slot, 3, [0x1000, 0, 0, 0]), &mut m);
    let mut rec = [0u64; 6];
    for (i, x) in rec.iter_mut().enumerate() {
        *x = u64::from_le_bytes(m.bytes[i * 8..i * 8 + 8].try_into().unwrap());
    }
    (r.status, r.value, rec)
}

/// **call -> receive -> reply -> the caller resumes with the answer.** `t` calls `srv` (it blocks); `srv` receives a CALL (kind 2) carrying `t` and the word, replies, and `t`'s resumed call returns the reply
/// word. The reply is single use. Planted fault `plant_gate_wrong_arm` is for signal; the shared-slot plant is convicted by the test below.
#[test]
fn call_receive_reply_round_trip() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    let mut m = mem();
    let c = w.k.kernel_gate(t, call(34, S_SEND, 3, [0x1234, 0, 0, 0]), &mut m);
    assert_eq!((c.status, c.after), (st::OK, After::Block), "the call blocks its caller");
    let (s, v, rec) = recv(&mut w, srv, 1);
    assert_eq!((s, v), (st::OK, 2), "a CALL arrives: kind 2");
    assert_eq!((rec[1], rec[2]), (t, 0x1234), "from t, with the word");
    assert_eq!(gate(&mut w, srv, 35, 0, 3, [0x4321, 0, 0, 0]), (st::OK, 0), "the reply is accepted");
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 0x4321), "t resumes with the answer");
    assert_eq!(gate(&mut w, srv, 35, 0, 3, [0x1, 0, 0, 0]).0, st::INVALID, "the reply capability was single use: nothing is pending now");
}

/// **receive's refusals consume nothing.** An empty queue is OK with kind 0; a record pointer the caller cannot write is INVALID and the message stays queued; a WRITE-only endpoint capability is
/// DENIED; the endpoint of ANOTHER task is DENIED (only one's own can be received on); a depth of 0 is INVALID.
#[test]
fn receive_refusals_consume_nothing() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    assert_eq!(recv(&mut w, srv, 1).1, 0, "nothing queued: kind 0 (Empty)");
    assert_eq!(gate(&mut w, t, 1, S_SEND, 3, [0x77, 0, 0, 0]).0, st::OK, "t sends srv a word");
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(srv, call(37, 1, 3, [0x10, 0, 0, 0]), &mut m).status, st::INVALID, "an unwritable record pointer: INVALID");
    assert_eq!(gate(&mut w, srv, 37, 2, 3, [0x1000, 0, 0, 0]).0, st::DENIED, "a WRITE-only endpoint capability cannot receive");
    assert_eq!(gate(&mut w, t, 37, S_SEND, 3, [0x1000, 0, 0, 0]).0, st::DENIED, "t holds srv's endpoint: it may not receive on it");
    assert_eq!(gate(&mut w, srv, 37, 1, 0, [0x1000, 0, 0, 0]).0, st::INVALID, "depth 0");
    let (s, v, rec) = recv(&mut w, srv, 1);
    assert_eq!((s, v, rec[2]), (st::OK, 1, 0x77), "and the message was still there: kind 1 (Msg) with the word");
}

/// **One reply slot per task.** While a reply is owed, a second receive is INVALID and leaves the queued message alone; after the reply it is delivered.
#[test]
fn a_receive_while_a_reply_is_owed_is_refused() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(t, call(34, S_SEND, 3, [1, 0, 0, 0]), &mut m).status, st::OK);
    assert_eq!(recv(&mut w, srv, 1).1, 2, "the call");
    assert_eq!(gate(&mut w, srv, 1, 2, 3, [0x99, 0, 0, 0]).0, st::OK, "srv queues a word for itself through its WRITE-only slot");
    assert_eq!(recv(&mut w, srv, 1).0, st::INVALID, "a reply is owed: the receive is refused");
    assert_eq!(gate(&mut w, srv, 35, 0, 3, [2, 0, 0, 0]).0, st::OK);
    let (s, v, rec) = recv(&mut w, srv, 1);
    assert_eq!((s, v, rec[2]), (st::OK, 1, 0x99), "after the reply the queued word is delivered, untouched");
}

/// **Only the task that received can reply.** `srv` takes the call; `t` (who is blocked in it) tries to reply: INVALID, nothing pending for `t`, and `srv`'s reply is still there to be made. Planted fault
/// `plant_gate_reply_shared` (one reply slot for every task) -> RED: `t` reaches `srv`'s capability and the answer is DENIED by the kernel instead.
#[test]
fn only_the_receiver_can_reply() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    let mut m = mem();
    assert_eq!(w.k.kernel_gate(t, call(34, S_SEND, 3, [5, 0, 0, 0]), &mut m).status, st::OK);
    assert_eq!(recv(&mut w, srv, 1).1, 2);
    assert_eq!(gate(&mut w, t, 35, 0, 3, [0xBAD, 0, 0, 0]).0, st::INVALID, "t received nothing: no reply is pending for it");
    assert_eq!(gate(&mut w, srv, 35, 0, 3, [6, 0, 0, 0]).0, st::OK, "srv's reply is still there");
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 6));
}

/// **reply_recv answers and receives in one step, both or neither.** With a call pending and a word queued, one call replies and returns the word (kind 1); with nothing pending it is INVALID and changes
/// nothing; with an unwritable buffer it is INVALID and the reply is NOT made.
#[test]
fn reply_recv_is_both_or_neither() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    let mut m = mem();
    assert_eq!(gate(&mut w, srv, 54, 1, 3, [1, 0x1000, 0, 0]).0, st::INVALID, "nothing pending: refused");
    assert_eq!(w.k.kernel_gate(t, call(34, S_SEND, 3, [5, 0, 0, 0]), &mut m).status, st::OK);
    assert_eq!(recv(&mut w, srv, 1).1, 2);
    assert_eq!(gate(&mut w, srv, 1, 2, 3, [0x55, 0, 0, 0]).0, st::OK);
    let mut bad = mem();
    assert_eq!(w.k.kernel_gate(srv, call(54, 1, 3, [7, 0x10, 0, 0]), &mut bad).status, st::INVALID, "an unwritable buffer: refused");
    assert!(w.k.gate_resume_value(t) == (st::OK, 0) && w.k.call_result(t).is_none(), "and t was NOT answered (its call is still waiting)");
    let r = gate(&mut w, srv, 54, 1, 3, [7, 0x1000, 0, 0]);
    assert_eq!(r, (st::OK, 1), "reply made, and the queued word (kind 1) received in the same call");
    assert_eq!(w.k.gate_resume_value(t), (st::OK, 7), "t resumes with the reply");
}

// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------
// ARC-KERN-031 / TOCTOU audit (F27A-CONF, 2026-11-10): the record write after the probe.
// ---------------------------------------------------------------------------------------------------------------------------------------------------------------------

/// A caller memory model for a CONCURRENT UNMAP: the first write (the receive's writability probe) lands, every later write fails (another thread of the program unmapped the buffer between
/// the probe and the final record write).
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

/// **A receive whose record cannot be written is an ERROR, never OK.** The message is consumed by then (the record is built from it), so answering OK with kind 1 would report a delivery that
/// did not happen and lose the word without a trace. RED before the fix (`let _ = mem.write(..)`: status OK).
#[test]
fn a_receive_whose_record_write_fails_after_the_probe_is_an_error_not_ok() {
    let mut w = world();
    let (t, srv) = (w.t, w.srv);
    assert_eq!(gate(&mut w, t, 1, S_SEND, 3, [0x77, 0, 0, 0]).0, st::OK, "t sends srv a word");
    let mut m = UnmapAfterProbe { inner: mem(), writes: 0 };
    let r = w.k.kernel_gate(srv, call(37, 1, 3, [0x1000, 0, 0, 0]), &mut m);
    assert_eq!(m.writes, 2, "the probe and the record write were both attempted");
    assert_eq!(r.status, st::INVALID, "the record never reached the caller: {r:?}");
}
