// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ASYNC-RING unit 2 + 3 (owner ruling L5-PREFREEZE-1): the kernel's submission/completion ring through the real gate, and its DIFFERENTIAL proof.
//!
//! "Submit via the ring" must equal "call directly" for every operation of the menu: the same status, the same value and the same kernel state afterwards. Each test names the cargo feature (a PLANT,
//! never shipped) that turns it RED: `cargo test -p microkernel --test ring --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_ring::{CQE_BYTES, ENTER_BUDGET, FLAG_LINK, H_CQ_HEAD, H_CQ_TAIL, H_SQ_TAIL, IN_FLIGHT, SQE_BYTES};
use microkernel::gate_st as st;
use microkernel::{ring_ok, After, GateCall, Kernel, RetypeKind, UserMem, RING_CREATE, RING_ENTER, WIRED};

const BASE: u64 = 0x10000;
const WINDOW: usize = 0x8000;
const DEPTH: u64 = 4;

const RING_FULL: u64 = 19;
const CANCELED: u64 = 20;
const NOT_RINGABLE: u64 = 21;

/// The caller's memory: one window `[BASE, BASE + WINDOW)`.
struct Mem {
    bytes: Vec<u8>,
    /// A range the caller no longer holds (an unmapped page): any access that touches it fails.
    hole: Option<(u64, u64)>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        if self.hole.is_some_and(|(a, l)| addr < a + l && addr + out.len() as u64 > a) {
            return false;
        }
        let Some(off) = addr.checked_sub(BASE) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        if self.hole.is_some_and(|(a, l)| addr < a + l && addr + data.len() as u64 > a) {
            return false;
        }
        let Some(off) = addr.checked_sub(BASE) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

impl Mem {
    fn new() -> Mem {
        Mem { bytes: vec![0; WINDOW], hole: None }
    }
    fn word(&self, addr: u64) -> u64 {
        let mut b = [0u8; 8];
        assert!(self.read(addr, &mut b));
        u64::from_le_bytes(b)
    }
    fn set_word(&mut self, addr: u64, v: u64) {
        assert!(self.write(addr, &v.to_le_bytes()));
    }
}

/// `READ | WRITE` as the mask word of the capability-space calls.
const RW_BITS: u64 = 3;

fn rw() -> Rights {
    Rights::READ.union(Rights::WRITE)
}

// slots of the root CNode of `t` (16 slots, depth 4)
const S_SEND: u64 = 1; // endpoint of `srv`, READ + WRITE
const S_READONLY: u64 = 2; // endpoint of `srv`, READ only
const S_NOTIF: u64 = 3; // notification WRITE, badge 5
const S_MEM: u64 = 4; // a Memory capability that is not an untyped
const S_MAP: u64 = 6; // a Memory capability WITH MAP
const S_EMPTY: u64 = 7;
const S_UT: u64 = 8; // an untyped region, WRITE
const S_ROOT: u64 = 9; // the root CNode itself, as a Memory capability with WRITE (the destination of a retype)
const S_RING: u64 = 10; // where the ring capability lands
const S_RING2: u64 = 11;

struct World {
    k: Kernel,
    t: u64,
    srv: u64,
    root: synthyrion_capauth::SealedCap,
    ut: synthyrion_capauth::SealedCap,
    root2: synthyrion_capauth::SealedCap,
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.ring.test.00001synt.microkernel.ring.test.00001");
    #[allow(deprecated)]
    let (t, srv, _other) = (k.spawn(), k.spawn(), k.spawn());
    let ut0 = k.create_root_untyped(64).expect("region");
    let root = k.retype(&ut0, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let n = k.create_notification();
    let ut = k.create_root_untyped(32).expect("the ring's region");
    k.cnode_install_initial(&auth, &root, S_SEND as usize, ObjKind::Endpoint, srv, rw(), 0).expect("send slot");
    k.cnode_install_initial(&auth, &root, S_READONLY as usize, ObjKind::Endpoint, srv, Rights::READ, 0).expect("read-only slot");
    k.cnode_install_initial(&auth, &root, S_NOTIF as usize, ObjKind::Notification, n, Rights::WRITE, 5).expect("notification slot");
    k.cnode_install_initial(&auth, &root, S_MEM as usize, ObjKind::Memory, root.object(), rw(), 0).expect("memory slot");
    k.cnode_install_initial(&auth, &root, S_MAP as usize, ObjKind::Memory, root.object(), rw().union(Rights::MAP), 0).expect("map slot");
    k.cnode_install_initial(&auth, &root, S_UT as usize, ObjKind::Memory, ut.object(), rw(), 0).expect("untyped slot");
    k.cnode_install_initial(&auth, &root, S_ROOT as usize, ObjKind::Memory, root.object(), rw(), 0).expect("root slot");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    let ut2 = k.create_root_untyped(4).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 4 }, 1).expect("srv cnode").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv's own endpoint");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv, root, ut, root2 }
}

fn call(selector: u64, cptr: u64, depth: u64, args: [u64; 4]) -> GateCall {
    GateCall { selector, cptr, depth, args }
}

fn geometry(sq: u64, cq: u64) -> u64 {
    sq | (cq << 8)
}

fn create(w: &mut World, m: &mut Mem, sq: u64, cq: u64, slot: u64) -> u64 {
    let r = w.k.kernel_gate(w.t, call(u64::from(RING_CREATE), S_UT, DEPTH, [geometry(sq, cq), BASE, S_ROOT, slot]), m);
    r.status
}

/// The user's half of the ring in test memory.
struct User {
    tail: u64,
    cq_head: u64,
    sq_entries: u64,
    cq_entries: u64,
}

impl User {
    fn new(sq: u64, cq: u64) -> User {
        User { tail: 0, cq_head: 0, sq_entries: 1 << sq, cq_entries: 1 << cq }
    }
    fn push(&mut self, m: &mut Mem, selector: u64, flags: u64, user_data: u64, cptr: u64, depth: u64, args: [u64; 4]) {
        let slot = self.tail & (self.sq_entries - 1);
        let o = BASE + synthyrion_ring::HDR_BYTES + slot * SQE_BYTES;
        let w = [user_data, selector | (flags << 32), cptr, depth, args[0], args[1], args[2], args[3]];
        for (i, x) in w.iter().enumerate() {
            m.set_word(o + 8 * i as u64, *x);
        }
        self.tail += 1;
        m.set_word(BASE + H_SQ_TAIL, self.tail);
    }
    fn reap(&mut self, m: &mut Mem) -> Vec<[u64; 4]> {
        let mirror = m.word(BASE + H_CQ_TAIL);
        let cq_base = BASE + synthyrion_ring::HDR_BYTES + self.sq_entries * SQE_BYTES;
        let mut v = vec![];
        while self.cq_head != mirror {
            let o = cq_base + (self.cq_head & (self.cq_entries - 1)) * CQE_BYTES;
            v.push([m.word(o), m.word(o + 8), m.word(o + 16), m.word(o + 24)]);
            self.cq_head += 1;
        }
        m.set_word(BASE + H_CQ_HEAD, self.cq_head);
        v
    }
}

fn enter(w: &mut World, m: &mut Mem, slot: u64, n: u64) -> (u64, u64) {
    let r = w.k.kernel_gate(w.t, call(u64::from(RING_ENTER), slot, DEPTH, [n, 0, 0, 0]), m);
    (r.status, r.value)
}

/// What the kernel state looks like to an observer: every slot of both CNodes, and what `srv` can receive (drained; the same on both sides if the same calls were made).
fn fingerprint(w: &mut World, m: &mut Mem) -> (Vec<String>, Vec<String>, Vec<u64>) {
    let a: Vec<String> = w.k.cnode_dump(&w.root).expect("dump").iter().map(|s| format!("{s:?}")).collect();
    let b: Vec<String> = w.k.cnode_dump(&w.root2).expect("dump").iter().map(|s| format!("{s:?}")).collect();
    let mut got = vec![];
    for _ in 0..80 {
        let r = w.k.kernel_gate(w.srv, call(2, 1, DEPTH, [0; 4]), m);
        if r.status == st::OK {
            got.push(r.value);
        } else {
            break;
        }
    }
    (a, b, got)
}

// ---------------------------------------------------------------- ring_create

/// **`ring_create` makes a bound ring, charged one frame, in the named slot.** Plants: none (the basic path).
#[test]
fn ring_create_installs_the_ring_in_the_named_slot_and_charges_one_frame() {
    let mut w = world();
    let mut m = Mem::new();
    let before = w.k.untyped_free_frames(&w.ut).expect("free");
    assert_eq!(create(&mut w, &mut m, 4, 5, S_RING), st::OK);
    assert_eq!(w.k.untyped_free_frames(&w.ut).expect("free"), before - 1, "a ring is charged ONE frame to its untyped");
    let dump = w.k.cnode_dump(&w.root).expect("dump");
    let slot = dump.get(S_RING as usize).expect("slot").clone().expect("the ring capability is installed");
    assert_eq!(format!("{:?}", slot).contains("Memory"), true);
    assert_eq!(w.k.ring_object_count(), 1);
    // the header is in the caller's memory and says what the ring is
    assert_eq!(m.word(BASE), synthyrion_ring::MAGIC);
    assert_eq!(m.word(BASE + synthyrion_ring::H_SQ_ENTRIES), 16);
    assert_eq!(m.word(BASE + synthyrion_ring::H_CQ_ENTRIES), 32);
}

/// **A refused `ring_create` creates nothing**: not a frame charged, not a slot filled, not a ring. Bad geometry, an unaligned or unmapped base, an occupied slot, the wrong kind of capability and
/// an empty slot are each refused with their own word.
#[test]
fn a_refused_ring_create_changes_nothing() {
    let mut w = world();
    let mut m = Mem::new();
    let free = w.k.untyped_free_frames(&w.ut).expect("free");
    let go = |w: &mut World, m: &mut Mem, c: GateCall| w.k.kernel_gate(w.t, c, m).status;
    let ok_args = [geometry(3, 3), BASE, S_ROOT, S_RING];
    let cases: Vec<(&str, GateCall, u64)> = vec![
        ("sq_bits 0", call(120, S_UT, DEPTH, [geometry(0, 3), BASE, S_ROOT, S_RING]), st::INVALID),
        ("cq smaller than sq", call(120, S_UT, DEPTH, [geometry(5, 4), BASE, S_ROOT, S_RING]), st::INVALID),
        ("bits above the maximum", call(120, S_UT, DEPTH, [geometry(9, 9), BASE, S_ROOT, S_RING]), st::INVALID),
        ("geometry with high bits", call(120, S_UT, DEPTH, [geometry(3, 3) | (1 << 40), BASE, S_ROOT, S_RING]), st::INVALID),
        ("unaligned base", call(120, S_UT, DEPTH, [geometry(3, 3), BASE + 8, S_ROOT, S_RING]), st::INVALID),
        ("zero base", call(120, S_UT, DEPTH, [geometry(3, 3), 0, S_ROOT, S_RING]), st::INVALID),
        ("base outside the caller's memory", call(120, S_UT, DEPTH, [geometry(3, 3), 0x400000, S_ROOT, S_RING]), st::INVALID),
        ("a ring that runs off the end of the window", call(120, S_UT, DEPTH, [geometry(8, 8), BASE + 0x4000, S_ROOT, S_RING]), st::INVALID),
        ("base + size overflows", call(120, S_UT, DEPTH, [geometry(3, 3), u64::MAX & !0xFFF, S_ROOT, S_RING]), st::INVALID),
        ("depth 0", call(120, S_UT, 0, ok_args), st::INVALID),
        ("depth 65", call(120, S_UT, 65, ok_args), st::INVALID),
        ("an endpoint is not an untyped region", call(120, S_SEND, DEPTH, ok_args), st::DENIED),
        ("an empty slot names nothing", call(120, S_EMPTY, DEPTH, ok_args), st::LOOKUP),
        ("a Memory capability that is not an untyped", call(120, S_MEM, DEPTH, ok_args), st::INVALID),
        ("destination is not a CNode", call(120, S_UT, DEPTH, [geometry(3, 3), BASE, S_SEND, S_RING]), st::DENIED),
        ("destination slot out of range", call(120, S_UT, DEPTH, [geometry(3, 3), BASE, S_ROOT, 99]), st::INVALID),
        ("destination slot occupied", call(120, S_UT, DEPTH, [geometry(3, 3), BASE, S_ROOT, S_SEND]), st::ALREADY_MAPPED),
    ];
    for (name, c, want) in cases {
        let got = go(&mut w, &mut m, c);
        assert_eq!(got, want, "{name}");
        assert_eq!(w.k.untyped_free_frames(&w.ut).expect("free"), free, "{name}: nothing was charged");
        assert_eq!(w.k.ring_object_count(), 0, "{name}: no ring exists");
    }
    let dump = w.k.cnode_dump(&w.root).expect("dump");
    assert!(dump.get(S_RING as usize).expect("slot").is_none(), "no slot was filled");
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK, "and the very same call, correctly formed, works");
}

// ---------------------------------------------------------------- ring_enter basics

/// **`ring_enter` serves a batch in order, one completion each, and a 40-entry batch crosses the budget** (consumed 32, then 8). Plant `plant_ring_budget_unenforced` -> RED.
#[test]
fn a_batch_is_served_in_order_in_budgeted_calls() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 6, 6, S_RING), st::OK);
    let mut u = User::new(6, 6);
    for i in 0..40u64 {
        u.push(&mut m, 38, 0, 1000 + i, S_NOTIF, DEPTH, [0; 4]); // signal: a plain, repeatable success
    }
    let (s, v) = enter(&mut w, &mut m, S_RING, u64::MAX);
    assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, ENTER_BUDGET, 8), "the first call serves at most the budget");
    let (s, v) = enter(&mut w, &mut m, S_RING, u64::MAX);
    assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, 8, 0));
    let done = u.reap(&mut m);
    assert_eq!(done.len(), 40);
    for (i, c) in done.iter().enumerate() {
        assert_eq!((c[0], c[1]), (1000 + i as u64, st::OK), "completion {i} carries its user_data and the status the trap path would give");
        assert_ne!(c[1], IN_FLIGHT);
    }
}

/// **A full completion queue answers `RING_FULL` and serves nothing; nothing posted is overwritten.** Plants `plant_ring_cq_overwrite`, `plant_ring_lost_completion` -> RED.
#[test]
fn a_full_completion_queue_serves_nothing_more() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 2, 2, S_RING), st::OK);
    let mut u = User::new(2, 2);
    for i in 0..4u64 {
        u.push(&mut m, 38, 0, i, S_NOTIF, DEPTH, [0; 4]);
    }
    assert_eq!(enter(&mut w, &mut m, S_RING, 4).1 & 0xFFFF_FFFF, 4);
    // the user does not reap; the SQ has room again only after the kernel consumed, so one more fits
    u.push(&mut m, 38, 0, 99, S_NOTIF, DEPTH, [0; 4]);
    let (s, v) = enter(&mut w, &mut m, S_RING, 4);
    assert_eq!((s, v), (RING_FULL, 1 << 32), "nothing consumed, one still pending");
    let done = u.reap(&mut m);
    assert_eq!(done.iter().map(|c| c[0]).collect::<Vec<_>>(), vec![0, 1, 2, 3], "the four posted completions are intact");
    assert_eq!(enter(&mut w, &mut m, S_RING, 4), (st::OK, 1));
}

/// **Only the owner may enter, even with a copy of the capability.** `srv` is given a capability to the ring object in ITS OWN CSpace and is refused; the owner is served. A ring made by a plain
/// `retype` was never bound: `INVALID`. Plant `plant_ring_wrong_owner` -> RED.
#[test]
fn only_the_owner_task_may_enter_a_ring() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    let dump = w.k.cnode_dump(&w.root).expect("dump");
    let view = dump.get(S_RING as usize).expect("slot").clone().expect("installed");
    let object = view.object;
    let auth = w.k.sealed_schedule_cap(Rights::WRITE);
    w.k.cnode_install_initial(&auth, &w.root2, 5, ObjKind::Memory, object, rw(), 0).expect("a copy of the ring capability for srv");
    let r = w.k.kernel_gate(w.srv, call(u64::from(RING_ENTER), 5, DEPTH, [4, 0, 0, 0]), &mut m);
    assert_eq!(r.status, st::DENIED, "srv holds the capability but does not own the ring");
    let mut u = User::new(3, 3);
    u.push(&mut m, 38, 0, 7, S_NOTIF, DEPTH, [0; 4]);
    assert_eq!(enter(&mut w, &mut m, S_RING, 1), (st::OK, 1));
    assert_eq!(u.reap(&mut m)[0][1], st::OK);
    // a ring made by a plain retype is unbound
    let mut w2 = world();
    let mut m2 = Mem::new();
    let made = w2.k.retype(&w2.ut, RetypeKind::Ring { sq_bits: 2, cq_bits: 2 }, 1).expect("a ring by plain retype").remove(0);
    let auth2 = w2.k.sealed_schedule_cap(Rights::WRITE);
    w2.k.cnode_install_initial(&auth2, &w2.root, S_RING as usize, ObjKind::Memory, made.object(), rw(), 0).expect("slot");
    assert_eq!(enter(&mut w2, &mut m2, S_RING, 1).0, st::INVALID, "an unbound ring answers INVALID");
}

/// **A ring entry cannot be served in the wrong CSpace**: the very same capability address means the ring OWNER's slot, so a submission through slot 1 sends, and one through a slot the owner
/// does not hold is LOOKUP. Plant `plant_ring_wrong_caller` (entries served as the first task) -> RED in the differential below.
#[test]
fn a_ring_entry_is_served_as_the_owner() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    let mut u = User::new(3, 3);
    u.push(&mut m, 1, 0, 1, S_SEND, DEPTH, [0xC0DE, 0, 0, 0]);
    u.push(&mut m, 1, 0, 2, S_READONLY, DEPTH, [1, 0, 0, 0]);
    u.push(&mut m, 1, 0, 3, S_EMPTY, DEPTH, [1, 0, 0, 0]);
    assert_eq!(enter(&mut w, &mut m, S_RING, 3).0, st::OK);
    let c = u.reap(&mut m);
    assert_eq!((c[0][1], c[1][1], c[2][1]), (st::OK, st::DENIED, st::LOOKUP));
    let r = w.k.kernel_gate(w.srv, call(2, 1, DEPTH, [0; 4]), &mut m);
    assert_eq!((r.status, r.value), (st::OK, 0xC0DE), "the message the ring sent arrived once");
}

/// **A selector that can block, yield, retire the caller or open a ring is NOT_RINGABLE and is not served**, and it cancels the rest of its LINK chain. Plants `plant_ring_ok_all`,
/// `plant_ring_ineligible_ok` -> RED.
#[test]
fn what_cannot_be_carried_is_refused_by_name() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 4, 4, S_RING), st::OK);
    let mut u = User::new(4, 4);
    for (i, sel) in [0u64, 6, 34, 120, 121].iter().enumerate() {
        u.push(&mut m, *sel, 0, i as u64, S_SEND, DEPTH, [1, 0, 0, 0]);
    }
    u.push(&mut m, 34, FLAG_LINK, 10, S_SEND, DEPTH, [1, 0, 0, 0]);
    u.push(&mut m, 1, 0, 11, S_SEND, DEPTH, [0xBEEF, 0, 0, 0]);
    assert_eq!(enter(&mut w, &mut m, S_RING, 7).0, st::OK);
    let c: Vec<u64> = u.reap(&mut m).iter().map(|c| c[1]).collect();
    assert_eq!(c, vec![NOT_RINGABLE, NOT_RINGABLE, NOT_RINGABLE, NOT_RINGABLE, NOT_RINGABLE, NOT_RINGABLE, CANCELED]);
    // nothing reached the kernel: srv has no message, t is still alive, no second ring appeared
    let r = w.k.kernel_gate(w.srv, call(2, 1, DEPTH, [0; 4]), &mut m);
    assert_eq!(r.status, st::WOULD_BLOCK, "the cancelled send was not served either");
    assert_eq!(w.k.ring_object_count(), 1);
    assert_eq!(w.k.kernel_gate(w.t, call(1, S_SEND, DEPTH, [1, 0, 0, 0]), &mut m).status, st::OK, "t was neither retired nor blocked");
}

/// **`ring_ok` is pinned against `WIRED`.** Every wired selector is either ring-eligible (and its handler returns `After::Return` on every answer the menu can provoke) or on the explicit
/// not-ringable list, whose members demonstrably do NOT return to the caller. A newly wired selector forces a decision here.
#[test]
fn ring_ok_is_exactly_the_wired_selectors_that_return_to_the_caller() {
    const NOT_RINGABLE_LIST: [u32; 7] = [0, 6, 34, 111, 112, RING_CREATE, RING_ENTER]; // 111 and 112 (ioport_in / ioport_out): an allowed access comes back as After::Port, which a ring entry cannot carry
    for &s in WIRED {
        assert_eq!(ring_ok(s), !NOT_RINGABLE_LIST.contains(&s), "selector {s}");
    }
    assert!(!ring_ok(49) && !ring_ok(255) && !ring_ok(u32::MAX), "a selector that is not wired is not ring-eligible");
    // eligible: after == Return for success and failure variants, in fresh worlds
    let menu: Vec<GateCall> = menu_calls();
    for c in menu.iter().filter(|c| c.selector < u64::from(u32::MAX) && ring_ok(c.selector as u32)) {
        let mut w = world();
        let mut m = Mem::new();
        let r = w.k.serve(w.t, *c, &mut m);
        assert_eq!(r.after, After::Return, "eligible selector {} must always return to the caller", c.selector);
    }
    // not eligible: the handler really does not simply return
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(w.k.serve(w.t, call(0, 0, 0, [0; 4]), &mut m).after, After::Yield);
    assert_eq!(w.k.serve(w.t, call(34, S_SEND, DEPTH, [1, 0, 0, 0]), &mut m).after, After::Block);
    assert!(matches!(w.k.serve(w.t, call(6, 0, 0, [3, 0, 0, 0]), &mut m).after, After::Exit(3)));
    // the ring selectors are handled by kernel_gate only: through `serve` they are not served
    assert_eq!(w.k.serve(w.srv, call(120, S_UT, DEPTH, [0; 4]), &mut m).status, st::NOT_WIRED);
    assert_eq!(w.k.serve(w.srv, call(121, S_RING, DEPTH, [0; 4]), &mut m).status, st::NOT_WIRED);
}

/// **A hostile producer index is refused and nothing is served.** The user writes a `sq_tail` a whole ring ahead of what it submitted (or behind what was consumed, or a `cq_head` ahead of what was
/// posted): the call answers `INVALID`, consumes nothing and serves nothing, even though a valid entry is sitting in the queue. Plant `plant_ring_pending_unbounded` -> RED.
#[test]
fn a_hostile_index_is_refused_and_nothing_is_served() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    let mut u = User::new(3, 3);
    u.push(&mut m, 1, 0, 1, S_SEND, DEPTH, [0xAA, 0, 0, 0]);
    m.set_word(BASE + H_SQ_TAIL, 1000); // far past the ring
    assert_eq!(enter(&mut w, &mut m, S_RING, u64::MAX).0, st::INVALID);
    m.set_word(BASE + H_SQ_TAIL, 1); // the honest value again
    m.set_word(BASE + H_CQ_HEAD, 9); // reaped completions that were never posted
    assert_eq!(enter(&mut w, &mut m, S_RING, u64::MAX).0, st::INVALID);
    let r = w.k.kernel_gate(w.srv, call(2, 1, DEPTH, [0; 4]), &mut m);
    assert_eq!(r.status, st::WOULD_BLOCK, "the valid entry was not served under a lying index");
    m.set_word(BASE + H_CQ_HEAD, 0);
    assert_eq!(enter(&mut w, &mut m, S_RING, u64::MAX), (st::OK, 1), "and once the indices are honest it is served");
}

/// **A ring whose memory the owner no longer holds is refused, never a fault**, and a ring whose completion memory is gone serves nothing (the probe comes before the call).
#[test]
fn an_unmapped_ring_is_refused_never_a_fault() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    let mut u = User::new(3, 3);
    u.push(&mut m, 1, 0, 1, S_SEND, DEPTH, [0xBB, 0, 0, 0]);
    let cq_base = BASE + synthyrion_ring::HDR_BYTES + 8 * SQE_BYTES;
    m.hole = Some((cq_base, 8 * CQE_BYTES)); // the completion queue is unmapped
    let r = enter(&mut w, &mut m, S_RING, 1);
    assert_eq!(r.0, st::INVALID);
    let r = w.k.kernel_gate(w.srv, call(2, 1, DEPTH, [0; 4]), &mut m);
    assert_eq!(r.status, st::WOULD_BLOCK, "a submission whose completion cannot be posted was not served");
    m.hole = Some((BASE, 4096)); // now the header is gone
    assert_eq!(enter(&mut w, &mut m, S_RING, 1).0, st::INVALID);
    m.hole = None;
    assert_eq!(enter(&mut w, &mut m, S_RING, 1), (st::OK, 1), "and it works again when the memory is back");
}

// ---------------------------------------------------------------- the differential

/// Every ring-eligible selector with its success arguments and a table of failures, plus the ineligible ones (which a ring must refuse).
fn menu_calls() -> Vec<GateCall> {
    vec![
        call(1, S_SEND, DEPTH, [0x11, 0, 0, 0]),       // send ok
        call(1, S_SEND, DEPTH, [0, 0, 0, 0]),          // send 0
        call(1, S_READONLY, DEPTH, [2, 0, 0, 0]),      // missing right
        call(1, S_NOTIF, DEPTH, [3, 0, 0, 0]),         // wrong kind
        call(1, S_EMPTY, DEPTH, [4, 0, 0, 0]),         // empty slot
        call(1, 99, DEPTH, [5, 0, 0, 0]),              // out of range
        call(1, S_SEND, 0, [6, 0, 0, 0]),              // depth 0
        call(1, S_SEND, 65, [7, 0, 0, 0]),             // depth 65
        call(1, S_SEND, 258, [8, 0, 0, 0]),            // depth that wraps an 8-bit truncation
        call(2, S_SEND, DEPTH, [0; 4]),                // recv on an endpoint that is not t's own
        call(2, S_READONLY, DEPTH, [0; 4]),            // recv READ-only
        call(2, S_EMPTY, DEPTH, [0; 4]),
        call(3, S_MAP, DEPTH, [0x40_0000, 4096, 0, 0]), // map_memory
        call(3, S_MEM, DEPTH, [0x40_0000, 4096, 0, 0]), // no MAP right
        call(4, S_MAP, DEPTH, [0x40_0000, 4096, 0, 0]), // unmap
        call(4, S_EMPTY, DEPTH, [0x40_0000, 4096, 0, 0]),
        call(38, S_NOTIF, DEPTH, [0; 4]),              // signal ok (badge 5)
        call(38, S_SEND, DEPTH, [0; 4]),               // wrong kind
        call(38, S_EMPTY, DEPTH, [0; 4]),
        call(0, 0, 0, [0; 4]),                         // yield: not ringable
        call(6, 0, 0, [9, 0, 0, 0]),                   // exit: not ringable
        call(34, S_SEND, DEPTH, [1, 0, 0, 0]),         // call: not ringable
        call(120, S_UT, DEPTH, [geometry(2, 2), BASE, S_ROOT, S_RING2]), // no ring in a ring
        call(121, S_RING, DEPTH, [1, 0, 0, 0]),        // no ring in a ring
        call(48, S_SEND, DEPTH, [0, 1, S_ROOT, 12]),   // retype through a capability that is not an untyped
        call(48, S_UT, DEPTH, [0, 1, S_ROOT, 12]),     // retype a frame into slot 12
        call(48, S_UT, DEPTH, [0, 1, S_ROOT, 12]),     // ... and again: the slot is now occupied
        call(61, 12, DEPTH, [S_SEND, RW_BITS, 0, 0]),  // cnode_copy into slot 12 (empty or occupied, depending on the batch)
        call(61, 13, DEPTH, [S_SEND, RW_BITS, 0, 0]),
        call(61, 13, DEPTH, [S_EMPTY, RW_BITS, 0, 0]), // copy from an empty slot
        call(61, 14, DEPTH, [S_SEND, 0xFFFF_FFFF, 0, 0]), // a mask with bits no right claims
        call(62, 14, DEPTH, [S_SEND, RW_BITS, 7, 0]),  // cnode_mint with a badge
        call(62, 15, DEPTH, [S_NOTIF, RW_BITS, 7, 0]), // mint on a notification
        call(63, 15, DEPTH, [S_READONLY, 0, 0, 0]),    // cnode_move
        call(63, 12, DEPTH, [S_EMPTY, 0, 0, 0]),
        call(64, 13, DEPTH, [S_SEND, RW_BITS, 1, 9]),  // cnode_mutate with a badge
        call(65, S_READONLY, DEPTH, [0; 4]),           // cnode_delete
        call(65, S_EMPTY, DEPTH, [0; 4]),
        call(65, 12, DEPTH, [0; 4]),
        call(66, S_SEND, DEPTH, [4, 0, 0, 0]),         // cnode_revoke_step
        // (a revoke of the untyped is NOT in the menu: it destroys the ring itself, which `a_batch_that_destroys_its_own_ring_...` covers on its own)
        call(67, S_SEND, DEPTH, [BASE + 0x6000, 0, 0, 0]), // cnode_lookup writes five words in the caller's memory
        call(67, 12, DEPTH, [BASE + 0x6000, 0, 0, 0]),
        call(67, S_SEND, DEPTH, [0x400000, 0, 0, 0]),  // ... to memory the caller does not hold: INVALID
        call(49, S_SEND, DEPTH, [0; 4]),               // wired by nobody yet: not ringable
        call(255, S_SEND, DEPTH, [0; 4]),              // no row at all
    ]
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A call the direct side would execute, or the answer the oracle gives for one the ring must refuse.
fn direct(w: &mut World, m: &mut Mem, c: GateCall, cancelled: bool) -> (u64, u64) {
    if cancelled {
        return (CANCELED, 0);
    }
    // the oracle's own list (NOT `ring_ok`: the code under test must not be the judge of itself): every wired selector that returns to the caller: the first dispatcher batch, retype (48) and the capability-space calls (61..=67)
    if ![1u64, 2, 3, 4, 38, 48, 61, 62, 63, 64, 65, 66, 67].contains(&c.selector) {
        return (NOT_RINGABLE, 0); // the oracle: a ring must refuse these WITHOUT serving them; the direct side must not run them either (they would yield, retire or block)
    }
    let r = w.k.kernel_gate(w.t, c, m);
    assert_eq!(r.after, After::Return);
    (r.status, r.value)
}

/// **THE DIFFERENTIAL: submitting through the ring equals calling directly.** For every call of the menu, alone and in random batches of up to 70 entries (so batches cross the budget of 32), with LINK
/// chains, the ring's completions equal the direct statuses and values, and the two kernels end in the same observable state (both CNodes, what `srv` received). Plants:
/// `plant_ring_wrong_caller`, `plant_ring_ok_all`, `plant_ring_ineligible_ok`, `plant_ring_unmasked`, `plant_ring_pending_unbounded`, `plant_ring_budget_unenforced`, `plant_ring_lost_completion`,
/// `plant_ring_cq_overwrite`, `plant_ring_link_ignored` -> RED.
#[test]
fn submitting_through_the_ring_equals_calling_directly() {
    let menu = menu_calls();
    let mut checked = 0u64;
    // every menu call, alone
    for (i, c) in menu.iter().enumerate() {
        let (mut a, mut b) = (world(), world());
        let (mut ma, mut mb) = (Mem::new(), Mem::new());
        assert_eq!(create(&mut a, &mut ma, 3, 3, S_RING), st::OK);
        assert_eq!(create(&mut b, &mut mb, 3, 3, S_RING), st::OK);
        let want = direct(&mut a, &mut ma, *c, false);
        let mut u = User::new(3, 3);
        u.push(&mut mb, c.selector & 0xFFFF_FFFF, 0, 1, c.cptr, c.depth, c.args);
        let (s, v) = enter(&mut b, &mut mb, S_RING, 1);
        assert_eq!((s, v), (st::OK, 1), "menu call {i}");
        let got = u.reap(&mut mb);
        assert_eq!((got[0][1], got[0][2]), want, "menu call {i}: selector {} cptr {} depth {}", c.selector, c.cptr, c.depth);
        assert_eq!(fingerprint(&mut a, &mut ma), fingerprint(&mut b, &mut mb), "menu call {i}: the kernels disagree afterwards");
        checked += 1;
    }
    // random batches, with LINK chains
    for seed in 1..=120u64 {
        let mut g = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let (mut a, mut b) = (world(), world());
        let (mut ma, mut mb) = (Mem::new(), Mem::new());
        let sq = 3 + g.below(4); // 8 ..= 64 entries
        let cq = sq + g.below(2);
        assert_eq!(create(&mut a, &mut ma, sq, cq, S_RING), st::OK);
        assert_eq!(create(&mut b, &mut mb, sq, cq, S_RING), st::OK);
        let n = 1 + g.below(70);
        let mut u = User::new(sq, cq);
        let mut want: Vec<(u64, u64, u64)> = vec![];
        let mut cancelling = false;
        let mut sent = 0u64;
        let mut got: Vec<[u64; 4]> = vec![];
        while sent < n {
            // submit what fits in the SQ right now
            let batch = (1 + g.below(1 << sq)).min(n - sent);
            for _ in 0..batch {
                let c = menu[g.below(menu.len() as u64) as usize];
                let link = g.below(3) == 0;
                let r = direct(&mut a, &mut ma, c, cancelling);
                cancelling = link && (r.0 != st::OK || cancelling);
                want.push((1000 + sent, r.0, r.1));
                u.push(&mut mb, c.selector & 0xFFFF_FFFF, if link { FLAG_LINK } else { 0 }, 1000 + sent, c.cptr, c.depth, c.args);
                sent += 1;
            }
            // serve it all (budgeted calls), reaping so the CQ never stays full
            let mut guard = 0;
            loop {
                let (s, v) = enter(&mut b, &mut mb, S_RING, u64::MAX);
                assert!(matches!(s, st::OK | RING_FULL), "seed {seed}: {s}");
                assert!(v & 0xFFFF_FFFF <= ENTER_BUDGET, "seed {seed}: more than the budget in one call");
                got.extend(u.reap(&mut mb));
                if v >> 32 == 0 {
                    break;
                }
                guard += 1;
                assert!(guard < 100, "seed {seed}: no progress");
            }
        }
        let got: Vec<(u64, u64, u64)> = got.iter().map(|c| (c[0], c[1], c[2])).collect();
        assert_eq!(got, want, "seed {seed}: the ring's completions differ from the direct calls");
        assert_eq!(fingerprint(&mut a, &mut ma), fingerprint(&mut b, &mut mb), "seed {seed}: the kernels disagree afterwards");
        checked += n;
    }
    assert!(checked > 3000, "the differential ran {checked} calls");
}

/// **A batch that destroys its own ring still completes, and the ring is gone afterwards.** The batch is `signal`, `cnode_revoke_step` of the untyped the ring was made from (which deletes
/// the ring object, a descendant), `signal`: all three are served and completed, the kernel holds no ring afterwards, and the next `ring_enter` finds nothing (`LOOKUP`).
#[test]
fn a_batch_that_destroys_its_own_ring_completes_and_the_ring_is_gone() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    let mut u = User::new(3, 3);
    u.push(&mut m, 38, 0, 1, S_NOTIF, DEPTH, [0; 4]);
    u.push(&mut m, 66, 0, 2, S_UT, DEPTH, [16, 0, 0, 0]);
    u.push(&mut m, 38, 0, 3, S_NOTIF, DEPTH, [0; 4]);
    assert_eq!(enter(&mut w, &mut m, S_RING, 3), (st::OK, 3), "the whole batch is served even though entry 2 destroys the ring");
    let c = u.reap(&mut m);
    assert_eq!(c.iter().map(|x| x[1]).collect::<Vec<_>>(), vec![st::OK, st::OK, st::OK]);
    assert_eq!(w.k.ring_object_count(), 0, "the ring state went with the object");
    assert_eq!(enter(&mut w, &mut m, S_RING, 1).0, st::LOOKUP, "and the ring capability is dead");
}

/// **A ring dies with its capability**: after the last capability to the ring object is deleted `ring_enter` finds nothing and the kernel holds no ring state.
#[test]
fn a_ring_dies_with_its_capability() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 3, 3, S_RING), st::OK);
    assert_eq!(w.k.ring_object_count(), 1);
    assert_eq!(w.k.cs_delete(w.t, (S_RING, DEPTH as u8)), Ok(()));
    assert_eq!(w.k.ring_object_count(), 0, "the ring state went with the object");
    assert_eq!(enter(&mut w, &mut m, S_RING, 1).0, st::LOOKUP);
}

/// **The ring's layout words and status numbers are the ABI definition's** (the generated client and C header render the definition; the core and the kernel use the numbers directly).
#[test]
fn the_ring_numbers_are_the_abi_definitions() {
    use synthyrion_abi::def;
    assert_eq!((synthyrion_ring::RING_FULL, synthyrion_ring::CANCELED, synthyrion_ring::NOT_RINGABLE), (def::status::RING_FULL, def::status::CANCELED, def::status::NOT_RINGABLE));
    assert_eq!((synthyrion_ring::OK, synthyrion_ring::INVALID), (def::status::OK, def::status::INVALID));
    let want: Vec<(&str, u64)> = vec![
        ("MAX_BITS", u64::from(synthyrion_ring::RING_MAX_BITS)),
        ("ENTER_BUDGET", synthyrion_ring::ENTER_BUDGET),
        ("HDR_BYTES", synthyrion_ring::HDR_BYTES),
        ("SQE_BYTES", synthyrion_ring::SQE_BYTES),
        ("CQE_BYTES", synthyrion_ring::CQE_BYTES),
        ("MAGIC", synthyrion_ring::MAGIC),
        ("VERSION", synthyrion_ring::VERSION),
        ("H_SQ_ENTRIES", synthyrion_ring::H_SQ_ENTRIES),
        ("H_CQ_ENTRIES", synthyrion_ring::H_CQ_ENTRIES),
        ("H_SQ_TAIL", synthyrion_ring::H_SQ_TAIL),
        ("H_SQ_HEAD", synthyrion_ring::H_SQ_HEAD),
        ("H_CQ_HEAD", synthyrion_ring::H_CQ_HEAD),
        ("H_CQ_TAIL", synthyrion_ring::H_CQ_TAIL),
        ("FLAG_LINK", synthyrion_ring::FLAG_LINK),
        ("IN_FLIGHT", synthyrion_ring::IN_FLIGHT),
    ];
    assert_eq!(def::RING_CONSTS.to_vec(), want);
    assert_eq!((RING_CREATE, RING_ENTER), (120, 121));
    assert_eq!(def::by_selector(def::Gate::Kernel, 120).map(|c| c.name), Some("ring_create"));
    assert_eq!(def::by_selector(def::Gate::Kernel, 121).map(|c| c.name), Some("ring_enter"));
}

// ---------------------------------------------------------------- RING-ONE-HEAVY-1 (F29 R15)
//
// `ring_enter` serves at most ONE heavy entry per call (delete, revoke, retype, ...: the selectors `selector_is_heavy` names, whose arms can run the destroy queue or a revoke round). The rest of
// the ring stays queued, in order, and the next call continues. Plants: `plant_ring_heavy_uncapped` (no cap), `plant_ring_heavy_as_light` (the ring routes a heavy entry through the light half),
// `plant_gate_heavy_as_light` (the kernel classifies delete and revoke as light), `plant_gate_light_serves_heavy` (the light half runs a heavy arm) -> each RED below.

fn slot_is_empty(w: &mut World, slot: usize) -> bool {
    w.k.cnode_dump(&w.root).expect("dump")[slot].is_none()
}

/// **Copies are light, deletes are heavy: a ring with both is served in order, one delete per call, and the deletes really delete.** Ring: copy 12, copy 13, delete 12, delete 13, copy 14, delete 14.
#[test]
fn a_ring_serves_light_entries_around_one_heavy_entry_per_call() {
    let mut w = world();
    let mut m = Mem::new();
    assert_eq!(create(&mut w, &mut m, 4, 4, S_RING), st::OK);
    let mut u = User::new(4, 4);
    let copy = |slot: u64| (61u64, slot, [S_SEND, RW_BITS, 0, 0]);
    let del = |slot: u64| (65u64, slot, [0u64; 4]);
    let plan = [copy(12), copy(13), del(12), del(13), copy(14), del(14)];
    for (i, (sel, cptr, args)) in plan.iter().enumerate() {
        u.push(&mut m, *sel, 0, 50 + i as u64, *cptr, DEPTH, *args);
    }
    let (s, v) = enter(&mut w, &mut m, S_RING, u64::MAX);
    assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, 3, 3), "call 1: copy, copy, then the FIRST delete; the second delete waits");
    assert!(slot_is_empty(&mut w, 12) && !slot_is_empty(&mut w, 13), "delete 12 ran, delete 13 has not");
    let (s, v) = enter(&mut w, &mut m, S_RING, u64::MAX);
    assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, 2, 1), "call 2: delete 13 and the copy behind it; the last delete waits");
    assert!(slot_is_empty(&mut w, 13) && !slot_is_empty(&mut w, 14));
    let (s, v) = enter(&mut w, &mut m, S_RING, u64::MAX);
    assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, 1, 0), "call 3: the last delete");
    assert!(slot_is_empty(&mut w, 14));
    let done = u.reap(&mut m);
    assert_eq!(done.iter().map(|c| (c[0], c[1])).collect::<Vec<_>>(), (0..6).map(|i| (50 + i, st::OK)).collect::<Vec<_>>(), "every entry completed OK, in order");
}

/// **A ring of 32 deletes does exactly one per enter** and finishes over repeated enters, with the completions the direct calls give.
#[test]
fn a_ring_of_32_deletes_does_one_per_enter_and_finishes() {
    let (mut a, mut b) = (world(), world());
    let (mut ma, mut mb) = (Mem::new(), Mem::new());
    assert_eq!(create(&mut a, &mut ma, 6, 6, S_RING), st::OK);
    assert_eq!(create(&mut b, &mut mb, 6, 6, S_RING), st::OK);
    // slot 12 holds a copy of the send endpoint in both worlds; 32 deletes of it: the first deletes, the rest find it empty
    for (w, m) in [(&mut a, &mut ma), (&mut b, &mut mb)] {
        let r = w.k.kernel_gate(w.t, call(61, 12, DEPTH, [S_SEND, RW_BITS, 0, 0]), m);
        assert_eq!(r.status, st::OK);
    }
    let mut u = User::new(6, 6);
    let mut want = vec![];
    for i in 0..32u64 {
        let c = call(65, 12, DEPTH, [0; 4]);
        let r = direct(&mut a, &mut ma, c, false);
        want.push((300 + i, r.0, r.1));
        u.push(&mut mb, 65, 0, 300 + i, 12, DEPTH, [0; 4]);
    }
    assert_eq!(want[0].1, st::OK, "the first delete deletes");
    let mut got = vec![];
    for k in 1..=32u64 {
        let (s, v) = enter(&mut b, &mut mb, S_RING, u64::MAX);
        assert_eq!((s, v & 0xFFFF_FFFF, v >> 32), (st::OK, 1, 32 - k), "enter {k}: exactly one heavy entry");
        got.extend(u.reap(&mut mb));
    }
    let got: Vec<(u64, u64, u64)> = got.iter().map(|c| (c[0], c[1], c[2])).collect();
    assert_eq!(got, want);
    assert_eq!(fingerprint(&mut a, &mut ma), fingerprint(&mut b, &mut mb));
}

/// **The light half never serves a heavy selector, and the heavy half never serves a light one** (for every wired selector except the ring's own two), and a heavy selector handed to the light half
/// changes NOTHING: the light half cannot reach the destroy queue or a revoke round. Plants `plant_gate_light_serves_heavy`, `plant_gate_heavy_as_light` -> RED.
#[test]
fn the_light_half_cannot_run_a_heavy_arm_and_the_halves_partition_the_wired_selectors() {
    let mut heavy_count = 0;
    for &sel in WIRED.iter().filter(|&&s| s != RING_CREATE && s != RING_ENTER) {
        let c = call(u64::from(sel), S_UT, DEPTH, [S_SEND, 1, S_ROOT, 12]);
        let (mut w, mut m) = (world(), Mem::new());
        let heavy = microkernel::selector_is_heavy(u64::from(sel));
        if heavy {
            heavy_count += 1;
            let before = fingerprint(&mut w, &mut m);
            let free = w.k.untyped_free_frames(&w.ut);
            let r = w.k.serve_light(w.t, c, &mut m);
            assert_eq!(r.status, st::NOT_WIRED, "heavy selector {sel} reached the light half");
            assert_eq!(fingerprint(&mut w, &mut m), before, "heavy selector {sel} changed state through the light half");
            assert_eq!(w.k.untyped_free_frames(&w.ut), free, "heavy selector {sel} charged memory through the light half");
            let r = w.k.serve_heavy(w.t, c, &mut m);
            assert_ne!(r.status, st::NOT_WIRED, "heavy selector {sel} is not served by the heavy half");
        } else {
            assert_eq!(w.k.serve_heavy(w.t, c, &mut m).status, st::NOT_WIRED, "light selector {sel} reached the heavy half");
            assert_ne!(w.k.serve_light(w.t, c, &mut m).status, st::NOT_WIRED, "light selector {sel} is not served by the light half");
        }
    }
    assert!(heavy_count >= 8, "{heavy_count} heavy selectors");
    // the named ones: delete, revoke, retype, the retype-made sched context, receive and reply_recv (their rollback deletes), asid_pool_make, ept retype, vspace place/donate
    for s in [37u64, 48, 51, 54, 65, 66, 106, 136, 142, 148] {
        assert!(microkernel::selector_is_heavy(s), "{s} must be heavy");
    }
    // copy, mint, move and mutate REFUSE an occupied destination (they never overwrite, so they never delete the old occupant): they stay light
    for s in [61u64, 62, 63, 64, 38, 1, 4] {
        assert!(!microkernel::selector_is_heavy(s), "{s} must be light");
    }
}

/// **Copy, mint, move and mutate over an OCCUPIED destination are refused and destroy nothing** (the reason they are light: no overwrite, so no destroy of the old occupant).
#[test]
fn copy_mint_move_and_mutate_refuse_an_occupied_destination_and_destroy_nothing() {
    for (sel, args) in [(61u64, [S_SEND, RW_BITS, 0, 0]), (62, [S_SEND, RW_BITS, 7, 0]), (63, [S_SEND, 0, 0, 0]), (64, [S_SEND, RW_BITS, 1, 9])] {
        let mut w = world();
        let mut m = Mem::new();
        // the destination, slot 12, holds a copy of the notification
        assert_eq!(w.k.kernel_gate(w.t, call(61, 12, DEPTH, [S_NOTIF, RW_BITS, 0, 0]), &mut m).status, st::OK);
        let before = fingerprint(&mut w, &mut m);
        let r = w.k.kernel_gate(w.t, call(sel, 12, DEPTH, args), &mut m);
        assert_ne!(r.status, st::OK, "selector {sel} overwrote an occupied slot");
        assert_eq!(fingerprint(&mut w, &mut m), before, "selector {sel} changed state while refusing");
    }
}
