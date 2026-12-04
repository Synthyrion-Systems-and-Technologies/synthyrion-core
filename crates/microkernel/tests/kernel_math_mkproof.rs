// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Multikernel protocol proof (L5 "verified multikernel"), the REAL-KERNEL row: the DATA path of the protocol. `synthyrion_kmath::mkproof` refines the implementation against the protocol model on every edge; the model's
//! delivery property (D1: ordered, at-most-once, no loss) says that what a node's ring delivers to node `b` is `1, 2, 3, ...` in order. Here every delivered prefix the delivery sweep reaches is driven through the
//! REAL kernel's endpoint IPC (the receiving node's kernel: a send for each delivered message, a receive for each), and the kernel must hand the messages back in exactly that order, one each, and then report an
//! empty queue.
//!
//! Stated limit: this ties the DELIVERY step to the real kernel's IPC; the ownership hand-off (offer / accept / commit / join) is refined against the model by `mkproof` and run on QEMU by `boot_uefi/src/mk.rs`,
//! it is not a kernel object. Wiring `mk.rs` to the `mkproof` functions is a named open item.
#![forbid(unsafe_code)]

mod kmath_admit;
use synthyrion_abi::SysResult;
use synthyrion_appreg::KernelAdmit;
use synthyrion_kmath::ipcref::{ipc_replay, IpcCap, IpcOp};
use synthyrion_kmath::mkproof::delivered_prefixes;
use kmath_admit::first_party;
use microkernel::Kernel;

fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(first_party(), 1)
}

const WRITE: u32 = 2;
const READ: u32 = 1;

#[test]
fn every_delivered_prefix_of_the_protocol_model_comes_back_in_order_from_the_real_kernel() {
    let prefixes = delivered_prefixes();
    assert!(prefixes.contains(&0) && prefixes.contains(&3) && prefixes.len() >= 4, "{prefixes:?}");
    for &n in &prefixes {
        // node 0's ring delivers ids 1..=n to node 1: a send by task 0 to task 1 and a receive by task 1 for each, then one receive too many
        let mut ops = Vec::new();
        for id in 1..=u64::from(n) {
            ops.push(IpcOp::Send { from: 0, to: 1, cap: IpcCap::Fresh(WRITE), tag: id });
            ops.push(IpcOp::Recv { by: 1, on: 1, cap: IpcCap::Fresh(READ) });
        }
        ops.push(IpcOp::Recv { by: 1, on: 1, cap: IpcCap::Fresh(READ) });
        let (_, steps) = ipc_replay(*b"synt.kmath.mkproof.replay.key.01synt.kmath.mkproof.replay.key.01", unconfined, &ops);
        for id in 1..=u64::from(n) {
            let i = 2 * (id as usize - 1);
            assert_eq!(steps[i].0, SysResult::Ok(0), "send {id} of {n}");
            assert_eq!(steps[i + 1].0, SysResult::Ok(id), "the kernel delivered something other than message {id} of {n}");
        }
        assert_eq!(steps.last().expect("a last step").0, SysResult::WouldBlock, "after {n} deliveries the queue is empty");
    }
    eprintln!("delivered prefixes {prefixes:?} replayed on the real kernel's IPC: in order, one each, then empty");
}

/// The replay can fail: deliver the SAME ids in the order the model forbids (2 before 1) and the kernel's answer differs from `1, 2`.
#[test]
fn a_reordered_delivery_is_caught_by_the_replay() {
    let ops = [
        IpcOp::Send { from: 0, to: 1, cap: IpcCap::Fresh(WRITE), tag: 2 },
        IpcOp::Send { from: 0, to: 1, cap: IpcCap::Fresh(WRITE), tag: 1 },
        IpcOp::Recv { by: 1, on: 1, cap: IpcCap::Fresh(READ) },
    ];
    let (_, steps) = ipc_replay(*b"synt.kmath.mkproof.replay.key.01synt.kmath.mkproof.replay.key.01", unconfined, &ops);
    assert_ne!(steps[2].0, SysResult::Ok(1), "message 2 was sent first, so it must come out first: a replay of the model's order would notice");
}
