// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F6/F7-c: reply slots are part of their CALLER'S task object, so the reply table is bounded by the number of tasks and is charged with them.
//!
//! seL4 MCS has separate Reply objects. Here a task has AT MOST ONE outstanding call or fault at any time (a call needs an idle caller, a fault needs a task that is not held, and both
//! hold it), so the reply slot is one fixed-size field of its caller and `TASK_OBJECT_FRAMES` charges for it. This test checks the property that makes that true: after EVERY
//! operation of every short sequence of calls, receives, replies, faults, restarts and exits over three tasks, `ipc_invariants` holds (no caller has two slots, every slot belongs to a live
//! held task, the table is never longer than the task table).
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; the subject here is the reply table

use synthyrion_caps::Rights;
use microkernel::{Fault, FaultKind, Kernel, Received};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.replies.tests.1synt.microkernel.replies.tests.1")
}

/// **No sequence of IPC operations ever gives a task two reply slots or leaves a slot for a dead or free task.** Ten operations in every order up to length 5 (100,000 sequences).
/// Planted faults: a second call is accepted from a task that is already waiting / a fault is raised on a held task / a retired caller keeps its slot -> this goes RED.
#[test]
fn every_short_sequence_of_calls_faults_replies_and_exits_keeps_the_reply_table_bounded_by_the_tasks() {
    const OPS: usize = 10;
    const LEN: usize = 5;
    let mut seq = [0usize; LEN];
    let mut total = 0u64;
    let mut slots_seen = 0usize;
    loop {
        let mut k = kernel();
        let t = [k.spawn(), k.spawn(), k.spawn()];
        let ep = |k: &Kernel, who: u64, r: Rights| k.sealed_endpoint_cap(who, r);
        assert_eq!(k.set_fault_handler(&k.sealed_task_cap(t[0], Rights::WRITE), &ep(&k, t[2], Rights::WRITE)), synthyrion_abi::SysResult::Ok(0));
        let mut replies: Vec<(u64, synthyrion_capauth::SealedCap)> = Vec::new();
        for (step, &op) in seq.iter().enumerate() {
            match op {
                0 => drop(k.call(t[0], &ep(&k, t[1], Rights::WRITE.union(Rights::GRANT)), 1, &[])),
                1 => drop(k.call(t[1], &ep(&k, t[2], Rights::WRITE), 2, &[])),
                2 => drop(k.call(t[2], &ep(&k, t[0], Rights::WRITE), 3, &[])),
                3..=5 => {
                    let who = t[op - 3];
                    if let Ok(Received::Call { reply, .. } | Received::BadgedCall { reply, .. } | Received::Fault { reply, .. }) = k.receive(who, &ep(&k, who, Rights::READ)) {
                        replies.push((who, reply));
                    }
                }
                6 => {
                    if let Some((who, cap)) = replies.first().copied() {
                        replies.remove(0);
                        let _ = k.reply(who, &cap, 9, &[]);
                    }
                }
                7 => {
                    let cap = k.sealed_task_cap(t[1], Rights::EMPTY);
                    let _ = k.syscall_sealed(t[1], synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Exit, cap, args: [0; 4] });
                }
                8 => drop(k.raise_fault(t[0], Fault { kind: FaultKind::PageRead, addr: 0x1000, ip: 0x2000 })),
                _ => drop(k.restart_task(&k.sealed_task_cap(t[0], Rights::WRITE))),
            }
            assert_eq!(k.ipc_invariants(), Ok(()), "sequence {seq:?} step {step}");
            slots_seen = slots_seen.max(k.open_calls());
        }
        total += 1;
        let mut i = LEN;
        loop {
            if i == 0 {
                assert_eq!(total, (OPS as u64).pow(LEN as u32));
                assert!(slots_seen >= 2, "the sweep reached {slots_seen} simultaneous reply slots: it never exercised more than one");
                return;
            }
            i -= 1;
            seq[i] += 1;
            if seq[i] < OPS {
                break;
            }
            seq[i] = 0;
        }
    }
}

/// **The charge covers the reply slot.** A task object is charged the frames its LAYOUT occupies (`TASK_LAYOUT_WORDS`, `TASK_OBJECT_FRAMES`: TASK-OBJECT-CHARGE-1) and the reply slot is part of that
/// layout: the frames are exactly the layout's words rounded up (derived, no literal), they hold the whole heap-sized row they replace (`TASK_OBJECT_BYTES`: row, reply slot, inbox), and the slot
/// itself is proved to be stored inside the charged frames by `taskframe::tests::the_reply_slot_is_stored_inside_the_charged_frames_and_reads_back`.
/// Planted faults: the reply slot left out of the layout (`plant_reply_slot_not_stored`) -> that unit test goes RED; the charge one frame short (`plant_taskframe_undercount`) -> this goes RED.
#[test]
fn the_task_object_charge_includes_the_reply_slot() {
    use microkernel::{INBOX_BYTES, REPLY_SLOT_BYTES, TASK_LAYOUT_WORDS, TASK_OBJECT_BYTES, TASK_OBJECT_FRAMES, TASK_ROW_BYTES};
    const FRAME_WORDS: usize = 4096 / 8;
    assert!(REPLY_SLOT_BYTES >= 24, "a reply slot holds two task ids and two flags ({REPLY_SLOT_BYTES} bytes)");
    assert_eq!(TASK_OBJECT_BYTES, TASK_ROW_BYTES + REPLY_SLOT_BYTES + INBOX_BYTES, "the heap row the charge replaced is the row, the reply slot and the inbox");
    assert_eq!(TASK_OBJECT_FRAMES, TASK_LAYOUT_WORDS.div_ceil(FRAME_WORDS), "the charge is the layout's words rounded up to frames");
    assert!(TASK_OBJECT_FRAMES * 4096 >= TASK_OBJECT_BYTES, "the charged frames hold everything the heap row held (row, reply slot, inbox)");
}
