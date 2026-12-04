// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **HEAP-BORN CENSUS: how much kernel heap does a retyped object keep beyond an index entry?** (HEAP-1, lane SCHED-STATE, 2026-11-03). seL4 keeps a kernel object's state in the memory it was
//! retyped from. This kernel keeps most of it in kernel tables the charged frames only account for (F6/F7). Each test here is the ACCEPTANCE GATE of one HEAP-1 unit: it fails while that
//! kind's state is still heap-born, and it goes green in the unit that moves the state into the charged frames. A gate whose unit has not landed is `#[ignore]`d with the unit's name, so the
//! green suite stays green and the gap stays a written, runnable fact: `cargo test -p microkernel --test heap_born_census -- --ignored` prints every kind's number.
//!
//! The budget is ONE INDEX ENTRY: the kernel may keep an index (id to frame) for an object, nothing else. `INDEX_ENTRY_BUDGET` is that entry with margin (a map node's share, a guard record).
//!
//! Planted faults (`plants_heap_born_census.py`): see that file; the gate for a kind already in its frame (the notification) is live and goes RED if its state moves back.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn`, `spawn_rt` and `spawn_weighted` are the retained first-party boot spawns the sibling kernel tests use; admission is not what is under test (TEST-WARNINGS-1)

use microkernel::{Kernel, PhysMem, RetypeKind, FRAME_ARENA_BASE};
use std::cell::RefCell;
use std::rc::Rc;

/// The frames of the census kernel's modelled arena (a small one: the window below is a preallocated zero Vec of exactly this many frames, 16 MiB).
const ARENA_FRAMES: usize = 4096;

/// A preallocated RAM window over the whole arena: the kernel's object memory lives HERE, not in the kernel heap (and not in the host emulation). Allocated before any measurement, so the counting
/// allocator sees only what the KERNEL allocates. Real-memory kernels keep object state exactly like this.
#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn new() -> Self {
        Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * 512])))
    }
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * 4096).then_some((off / 8) as usize)
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, _pa: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

/// A census kernel: the modelled arena of [`ARENA_FRAMES`] frames with the object-memory window attached BEFORE anything exists.
fn windowed_kernel() -> Kernel {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.heap.born.v001.synt.microkernel.heap.born.v001.", ARENA_FRAMES);
    assert!(k.attach_object_memory(Box::new(Ram::new())).is_ok(), "the window attaches before any object exists");
    k
}

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// What the kernel may keep per object beyond its frames: an index entry with margin.
const INDEX_ENTRY_BUDGET: i64 = 1024;
const REGION: usize = 512;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// The heap bytes one retype of `kind` leaves live, averaged over `n` objects from a warmed kernel (the first allocations of each container are not counted against the kind).
fn heap_per_object(kind: RetypeKind, n: usize) -> i64 {
    let mut k = windowed_kernel();
    let ut = k.create_root_untyped(REGION).expect("a region");
    // warm: one object of the kind from another region, so a map's first node and the epoch tables are not counted
    let warm = k.create_root_untyped(64).expect("a warm-up region");
    let _ = k.retype(&warm, kind, 1);
    let mut kept = 0i64;
    let mut made = 0usize;
    for _ in 0..n {
        let (r, c) = synthyrion_testalloc::measure(|| k.retype(&ut, kind, 1).map(|v| v.len()));
        if r != Ok(1) {
            break;
        }
        kept += live(&c);
        made += 1;
    }
    assert!(made >= n / 2, "{kind:?}: only {made} of {n} objects could be made");
    kept / (made.max(1) as i64)
}

/// **A retyped NOTIFICATION keeps no more than an index entry** (its state is in its frame since F6/F7-g). LIVE gate: goes RED if the state moves back to the heap.
#[test]
fn a_notification_is_not_heap_born() {
    let per = heap_per_object(RetypeKind::Notification, 30);
    assert!(per <= INDEX_ENTRY_BUDGET, "a retyped notification keeps {per} heap bytes (budget {INDEX_ENTRY_BUDGET})");
}

/// **HEAP-1 UNIT 1 GATE: a retyped TASK keeps no more than an index entry.** Today a task's row and its inbox of 64 deliveries are kernel heap (a `Task` in a `BTreeMap`, a `VecDeque` built at
/// `INBOX_SLOTS`), several KB per task. LIVE since F6F7 item 2 (the row's pieces are in the task object's frames and the table keeps only an index; it was RED at 1,444 B per task).
#[test]
fn a_task_is_not_heap_born() {
    let per = heap_per_object(RetypeKind::Task, 12);
    println!("MEASURED (HEAP-1 unit 1 gap): a retyped task keeps {per} B of kernel heap; budget {INDEX_ENTRY_BUDGET} B");
    assert!(per <= INDEX_ENTRY_BUDGET, "a retyped task keeps {per} heap bytes (budget {INDEX_ENTRY_BUDGET}): its row and inbox are still in the kernel heap");
}

/// **HEAP-1 UNIT 2 GATE: a retyped CNode keeps no more than an index entry** while EMPTY: its header and its slots (and every capability record that will sit in them) are blocks in its own
/// frames (units 2b+2d and 2c), so the kernel keeps NO slot array and no per-slot state for it. LIVE since unit 2c (it was RED, 1,486 B for 16 slots, while the slot array and its guard were heap).
/// Planted fault (`plants_heap_born_census.py`): a slot array back on the heap -> RED.
#[test]
fn a_cnode_is_not_heap_born() {
    let per = heap_per_object(RetypeKind::CNode { bits: 4 }, 12);
    println!("MEASURED (HEAP-1 unit 2c): a retyped 16-slot CNode keeps {per} B of kernel heap while EMPTY; budget {INDEX_ENTRY_BUDGET} B");
    assert!(per <= INDEX_ENTRY_BUDGET, "a retyped 16-slot CNode keeps {per} heap bytes (budget {INDEX_ENTRY_BUDGET})");
}

/// **What is left of an empty CNode on the heap is what EVERY object keeps, and does not grow with its size** (unit 2c, the sharper gate): the kernel's `objs` header entry (HEAP-1 unit 4 moves
/// it), the same bytes a bare Frame object keeps. A CNode of 2 slots, one of 16 and one of 256 keep the same heap (to a few bytes: allocator size classes), and no more than a Frame plus 64 B, so
/// nothing of a CNode's own state (its slot array, its guard, its radix) is kernel heap any more.
/// Planted fault (`plants_heap_born_census.py`): a slot array back on the heap -> RED.
#[test]
fn an_empty_cnode_keeps_what_a_frame_keeps_whatever_its_size() {
    let frame = heap_per_object(RetypeKind::Frame, 12);
    let (c1, c4, c8) = (heap_per_object(RetypeKind::CNode { bits: 1 }, 12), heap_per_object(RetypeKind::CNode { bits: 4 }, 12), heap_per_object(RetypeKind::CNode { bits: 8 }, 12));
    println!("MEASURED (HEAP-1 unit 2c): a Frame keeps {frame} B; an empty CNode of 2 slots {c1} B, of 16 slots {c4} B, of 256 slots {c8} B");
    for (bits, c) in [(1u8, c1), (4, c4), (8, c8)] {
        assert!(c <= frame + 64, "an empty CNode of {bits} bits keeps {c} heap bytes, a Frame {frame}: its own state is on the heap");
    }
    assert!(c8 - c1 <= 16 && c4 - c1 <= 16, "an empty CNode's heap grows with its size: {c1} B at 2 slots, {c4} B at 16, {c8} B at 256");
}

/// What an object's HEADER may keep on the kernel heap once headers live in the reserved header region (HEAP-C unit 4): nothing but allocator rounding. A header entry is today a
/// `GMap<Obj>` node (working copy, guarded copy, children guard), 653 B.
const HEADER_HEAP_BUDGET: i64 = 64;

/// **HEAP-C UNIT 4 GATE: an object's `objs` header is not heap-born.** A Frame, an empty CNode of any size and an Untyped keep at most [`HEADER_HEAP_BUDGET`] heap bytes each (the headers
/// are words in a reserved frame region; the kernel keeps no per-object map entry). RED on main (653 B each) until `objhdr.rs` lands. Planted fault: a header map entry back on the heap -> RED.
#[test]
fn an_objs_header_is_not_heap_born() {
    // 40 objects fill two header frames and start a third: header frames are carved INSIDE the measured window (their words are in the window RAM, not on the heap)
    let frame = heap_per_object(RetypeKind::Frame, 40);
    let cnode = heap_per_object(RetypeKind::CNode { bits: 4 }, 12);
    let untyped = heap_per_object(RetypeKind::Untyped { frames: 1 }, 40);
    println!("MEASURED (HEAP-C unit 4): header heap per object: Frame {frame} B, CNode(16) {cnode} B, Untyped {untyped} B; budget {HEADER_HEAP_BUDGET} B");
    for (name, per) in [("Frame", frame), ("CNode", cnode), ("Untyped", untyped)] {
        assert!(per <= HEADER_HEAP_BUDGET, "a retyped {name} keeps {per} heap bytes for its header (budget {HEADER_HEAP_BUDGET}): the objs entry is still on the kernel heap");
    }
}


/// **A kernel with an object-memory window claims NO host-emulation dense blocks** (HEADER-WIRING-1: the dense blocks are the HOST's stand-in for physical frames, never used by a real-memory
/// kernel). 40 retyped frames carve several header frames; with a window every header word goes to the window. The control: the same work on a host-emulation kernel (no window) DOES claim blocks,
/// so the counter can read nonzero. Planted fault `plant_dense_claim_under_window` (the dense backing is used under a window) -> the first assertion goes RED.
#[test]
fn a_kernel_with_an_object_memory_window_claims_no_dense_blocks() {
    let mut k = windowed_kernel();
    let ut = k.create_root_untyped(REGION).expect("a region");
    for _ in 0..40 {
        k.retype(&ut, RetypeKind::Frame, 1).expect("a frame");
    }
    assert!(k.object_header_frames().len() >= 3, "40 objects carved several header frames: {}", k.object_header_frames().len());
    assert_eq!(k.object_dense_claimed(), 0, "a windowed kernel allocated host-emulation dense blocks");
    // the control
    let mut h = Kernel::with_secret(*b"synt.microkernel.heap.born.v002.synt.microkernel.heap.born.v002.");
    let hut = h.create_root_untyped(REGION).expect("a region");
    for _ in 0..40 {
        h.retype(&hut, RetypeKind::Frame, 1).expect("a frame");
    }
    assert!(h.object_dense_claimed() >= 3, "the host emulation keeps header frames in dense blocks: {}", h.object_dense_claimed());
}

/// **An object's header keeps NO kernel heap at all** (HEAP-C unit 2a). Until that unit each header cost one entry of `ID_LOCATOR_MAP` (`ObjHeaders.idx`, a heap `BTreeMap` from id to
/// locator: 31 B a Frame, measured RED on the unit-4 tree, log `heap_c_logs/u2a/red_id_locator_map_*.log`). The map is gone: a FRAME-window or UNTYPED-window id carries its header's place
/// (`objstore::hdr_id`), a CNode's locator sits in a table allocated once at `MAX_CNODES`. Frames, sub-regions and CNodes are the three kinds whose header was the only heap they kept.
#[test]
fn id_locator_map_is_not_heap() {
    let frame = heap_per_object(RetypeKind::Frame, 40);
    println!("MEASURED: a Frame's header keeps {frame} B of kernel heap; target 0 B");
    assert_eq!(frame, 0, "a Frame's header keeps {frame} heap bytes an object");
    let untyped = heap_per_object(RetypeKind::Untyped { frames: 2 }, 40);
    println!("MEASURED: a sub-region's header keeps {untyped} B of kernel heap; target 0 B");
    assert_eq!(untyped, 0, "an untyped's header keeps {untyped} heap bytes an object");
    let cnode = heap_per_object(RetypeKind::CNode { bits: 4 }, 20);
    println!("MEASURED: a CNode.s header keeps {cnode} B of kernel heap; target 0 B");
    assert_eq!(cnode, 0, "a CNode keeps {cnode} heap bytes an object");
}

/// What a capability in a slot may keep on the kernel heap once the region bookkeeping is a ring through the slots (HEAP-C unit 2b): nothing.
const CAPABILITY_HEAP_BUDGET: i64 = 0;

/// **HEAP-C UNIT 2b GATE: the region bookkeeping (`BornMap`) is not heap-born.** Every capability that keeps a region object alive used to add an entry to a heap `BTreeMap<object, Vec<id>>` plus
/// the guarded copy of its list (25 to 42 B a capability, measured on 83e3def21 by `heap_growth` and here); now its place in the ring of the capabilities that keep the object alive is a 16-byte
/// sidecar cell in its own slot, in the CNode's frames. Fifty capabilities are copied from one into a CNode of 64 slots and the heap bytes the copies leave live are counted: ZERO.
/// RED on 83e3def21 (BornMap bytes > 0), green on the unit. Planted fault: `plant_born_alloc` is an ALLOCATION plant (see `born_ring.rs`); a capability whose bookkeeping went back to the heap -> RED.
#[test]
fn the_region_bookkeeping_is_not_heap_born() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.heap.born.v003.synt.microkernel.heap.born.v003.");
    let t = k.spawn();
    let ut = k.create_root_untyped(256).expect("a region");
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 6 }, 1).expect("a CNode").remove(0);
    let auth = k.sealed_schedule_cap(synthyrion_caps::Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, synthyrion_caps::ObjKind::Memory, ut.object(), synthyrion_caps::Rights::ALL, 0).expect("slot 0");
    k.cnode_install_initial(&auth, &r, 1, synthyrion_caps::ObjKind::Memory, d.object(), synthyrion_caps::Rights::READ.union(synthyrion_caps::Rights::WRITE), 0).expect("slot 1");
    k.set_task_cspace(&auth, t, &r).expect("cspace");
    let at = |i: u64| ((1u64 << 6) | i, 10u8);
    k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0).expect("a frame capability");
    // warm: one copy and its delete, so a first-touch of the test kernel's emulated memory is not counted
    k.cs_copy(t, at(1), at(0), synthyrion_caps::Rights::ALL).expect("warm copy");
    k.cs_delete(t, at(1)).expect("warm delete");
    let (made, c) = synthyrion_testalloc::measure(|| (1..51u64).filter(|&i| k.cs_copy(t, at(i), at(0), synthyrion_caps::Rights::ALL).is_ok()).count());
    assert_eq!(made, 50, "fifty copies were made");
    let per = live(&c) / made as i64;
    println!("MEASURED (HEAP-C unit 2b): a capability that keeps a region object alive leaves {per} B of kernel heap live ({} B for {made})", live(&c));
    assert!(per <= CAPABILITY_HEAP_BUDGET, "a capability keeps {per} heap bytes of region bookkeeping (budget {CAPABILITY_HEAP_BUDGET}): the BornMap entry is back on the heap");
}
