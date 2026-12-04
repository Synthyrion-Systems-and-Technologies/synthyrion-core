// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A FILLED CNODE HOLDS NO MORE KERNEL HEAP THAN ITS REGION WAS CHARGED** (F6/F7 gap 6, lane SCHED-STATE, 2026-11-03). F6/F7-f (`heap_charge.rs`) measured every object kind retyped
//! to exhaustion, but a CNode only EMPTY: its slots were charged 40 B each. A capability in a slot is a guarded node in the kernel's capability table, and a CNode of 256 slots filled
//! by copying one capability into every slot kept 166,700 B of kernel heap against the 12,288 B it was charged (13.6 times at the time, 14 to 15 times in the worst fill): the claim "the charge bounds the heap" was false for
//! capability copies, derivations and mints, the operations that fill a CNode. Found by this test; fixed by charging every slot FULL (`CAP_NODE_BYTES`, `CNODE_SLOT_BYTES`,
//! `cnode_frames`).
//!
//! What it shows (HOST-TESTED, the workspace's counting allocator): for CNodes of 4 to 256 slots, filled by copy fan-out, by a derivation chain and by badged mints, the heap the retype
//! and the fill leave live is at most the frames charged; deleting every capability and filling again (three rounds) does not grow it; the per-capability cost is at most
//! `CAP_NODE_BYTES` and the worst fill (the chain) at least half of it (the charge is not slack, so a change that makes capabilities cheaper must lower the constant, and one that makes them dearer is caught).
//! A task's inbox is allocated once: sending until it is full, and being refused, allocates nothing.
//! What it does NOT show: the heap of operations on other tables (frame mappings, page tables, shares), which are bounded by their own limits and not measured here; and that the
//! capability nodes live IN the charged frames (they do not: they are kernel table entries bounded by this charge, the stated design difference).
//! Planted faults (`plants_heap_growth.py`): a capability charged 40 B again, `cnode_frames` ignoring the filled slots, a charge 6 times too large (slack), a delete that leaves its node.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{Kernel, RetypeKind, CAP_NODE_BYTES, INBOX_CAP};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const FRAME: usize = 4096;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// The capability pointer of slot `i` of the CNode in root slot 1 (`bits` wide): root index 1 in the top four bits, then the slot.
fn at(bits: u8, i: u64) -> u64 {
    (1u64 << bits) | i
}

/// A kernel with a task `t`, a region, a root CNode `r` (16 slots: the untyped in slot 0, D in slot 1, an unbadged endpoint capability for `t` in slot 2) and a CNode `D` of `bits`
/// bits. Returns the kernel, the task, the frames D was charged, and the heap bytes retyping D left live.
fn world(bits: u8) -> (Kernel, u64, usize, i64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.heap.growth.v01synt.microkernel.heap.growth.v01");
    let t = k.spawn();
    let ut = k.create_root_untyped(256).expect("a region");
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let free0 = k.untyped_free_frames(&ut).expect("region");
    let (d, c) = synthyrion_testalloc::measure(|| k.retype(&ut, RetypeKind::CNode { bits }, 1).expect("a CNode").remove(0));
    let charged = free0 - k.untyped_free_frames(&ut).expect("region");
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).expect("slot 0");
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).expect("slot 1");
    k.cnode_install_initial(&auth, &r, 2, ObjKind::Endpoint, t, Rights::ALL, 0).expect("slot 2");
    k.set_task_cspace(&auth, t, &r).expect("cspace");
    (k, t, charged, live(&c))
}

/// Fill slots `1..n` of D by `how`, returning the heap bytes that left live and how many capabilities were made.
fn fill(k: &mut Kernel, t: u64, bits: u8, how: &str) -> (i64, u64) {
    let depth = 4 + bits;
    let n = 1u64 << bits;
    let (made, c) = synthyrion_testalloc::measure(|| {
        let mut made = 0u64;
        match how {
            "fan-out" => {
                // one capability copied into every other slot
                if k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0).is_ok() {
                    made += 1;
                }
                for i in 1..n {
                    made += u64::from(k.cs_copy(t, (at(bits, i), depth), (at(bits, 0), depth), Rights::ALL).is_ok());
                }
            }
            "chain" => {
                // each slot copied from the one before it (a derivation chain)
                if k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 0).is_ok() {
                    made += 1;
                }
                for i in 1..n {
                    made += u64::from(k.cs_copy(t, (at(bits, i), depth), (at(bits, i - 1), depth), Rights::ALL).is_ok());
                }
            }
            "mint" => {
                // a badged endpoint capability minted into every slot from the unbadged one in the root
                for i in 0..n {
                    made += u64::from(k.cs_mint(t, (at(bits, i), depth), (2, 4), Rights::WRITE, i + 1).is_ok());
                }
            }
            other => panic!("unknown fill {other}"),
        }
        made
    });
    (live(&c), made)
}

/// **A CNode filled every way holds at most what it was charged, the per-capability cost sits inside its constant, and churn does not grow it.**
/// Planted faults: `CAP_NODE_BYTES` 40 / `cnode_frames` ignoring the filled slots (-> the held-versus-charged assertion goes RED); `CAP_NODE_BYTES` 6 times too large (-> the
/// not-slack assertion goes RED); a delete that leaves its node (-> the churn assertion goes RED).
#[test]
fn a_filled_cnode_holds_no_more_kernel_heap_than_its_region_was_charged() {
    let mut report = Vec::new();
    let mut failures = Vec::new();
    for bits in [2u8, 3, 4, 5, 6, 7, 8] {
        for how in ["fan-out", "chain", "mint"] {
            let (mut k, t, charged_frames, retype_heap) = world(bits);
            let charged = (charged_frames * FRAME) as i64;
            let (fill_heap, made) = fill(&mut k, t, bits, how);
            let held = retype_heap + fill_heap;
            report.push(format!("{how:7} {bits} bits: {made} capabilities, retype {retype_heap} B + fill {fill_heap} B = {held} B kept for {charged} B charged"));
            if (made as usize) < (1usize << bits) - 1 {
                failures.push(format!("{how} at {bits} bits made only {made} capabilities"));
            }
            if held > charged {
                failures.push(format!("{how} at {bits} bits: the kernel keeps {held} heap bytes for a CNode charged {charged} ({made} capabilities)"));
            }
            // the per-capability cost against its constant, where amortisation is stable (from 64 slots), for the two fills that bound it: the copy fan-out (653 B) and the derivation chain (the worst, 720 B)
            if bits >= 6 && (how == "fan-out" || how == "chain") {
                let per = fill_heap / (made.max(1) as i64);
                if per > CAP_NODE_BYTES as i64 {
                    failures.push(format!("{how} at {bits} bits: {per} B per capability exceeds CAP_NODE_BYTES = {CAP_NODE_BYTES}"));
                }
                if how == "chain" && per * 2 < CAP_NODE_BYTES as i64 {
                    failures.push(format!("{how} at {bits} bits: {per} B per capability is under half of CAP_NODE_BYTES = {CAP_NODE_BYTES}: the charge is slack"));
                }
            }
        }
    }
    for line in &report {
        println!("{line}");
    }
    assert!(failures.is_empty(), "{failures:#?}");
    // churn: delete every capability and fill again, three rounds; what is kept afterwards is no more than after the first fill
    let bits = 6u8;
    let (mut k, t, _charged, _r) = world(bits);
    let (first, _) = fill(&mut k, t, bits, "mint");
    for _ in 0..3 {
        let (freed, c) = synthyrion_testalloc::measure(|| {
            for i in 0..(1u64 << bits) {
                let _ = k.cs_delete(t, (at(bits, i), 4 + bits));
            }
        });
        let _ = freed;
        assert!(live(&c) <= 0, "deleting the capabilities kept {} more heap bytes", live(&c));
        let (again, made) = fill(&mut k, t, bits, "mint");
        assert_eq!(made, 1u64 << bits, "every slot could be filled again");
        assert!(again <= first + FRAME as i64 / 2, "a refill kept {again} B against {first} B for the first fill: deleted capabilities leak heap");
    }
}

fn send(k: &mut Kernel, from: u64, to: u64, msg: u64) -> SysResult {
    let cap = k.sealed_endpoint_cap(to, Rights::WRITE);
    k.syscall_sealed(from, SealedRequest { call: Syscall::Send, cap, args: [msg, 0, 0, 0] })
}

/// **Queued messages grow nothing**: the inbox is allocated once (`INBOX_SLOTS`, charged with the task object), so sending until it is full, and the refusal of the next message, leave the
/// kernel heap exactly as it was.
/// Planted fault: an inbox that is built with no capacity (grows as messages queue) -> this goes RED.
#[test]
fn queued_messages_do_not_grow_the_kernel_heap() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.heap.growth.v02synt.microkernel.heap.growth.v02");
    let rx = k.spawn();
    let senders: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    // one warm-up message and its read, so a map's first node is not counted against the sends
    assert_eq!(send(&mut k, senders[0], rx, 1), SysResult::Ok(0));
    let rcv = k.sealed_endpoint_cap(rx, Rights::READ);
    assert_eq!(k.syscall_sealed(rx, SealedRequest { call: Syscall::Recv, cap: rcv, args: [0; 4] }), SysResult::Ok(1));
    let (sent, c) = synthyrion_testalloc::measure(|| {
        let mut sent = 0usize;
        for round in 0..(INBOX_CAP / 4 + 1) {
            for (i, &s) in senders.iter().enumerate() {
                sent += usize::from(send(&mut k, s, rx, (round * 4 + i) as u64) == SysResult::Ok(0));
            }
        }
        sent
    });
    println!("{sent} queued messages left {} B of kernel heap live", live(&c));
    assert_eq!(sent, INBOX_CAP, "the inbox took exactly its capacity and refused the rest");
    assert!(live(&c) <= 0, "{sent} queued messages kept {} bytes of kernel heap; the inbox was allocated once", live(&c));
}
