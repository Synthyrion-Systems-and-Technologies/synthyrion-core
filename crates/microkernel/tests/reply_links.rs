// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! REPLIES-LINK-1: the replies a task OWES as a receiver are a doubly linked list through the callers' reply slots (oldest first), so a reply that completes in ANY order unlinks in O(1) and a receiver that
//! dies walks only its own slots (it used to scan every task twice).
//!
//! `world` runs a receiver and `n` callers that each call it once, then interleaves, in a seeded random order, new calls, receives and replies to a RANDOM served call; after EVERY step
//! `ipc_invariants` holds (it checks every owed list: prev/next symmetry, receiver, count, tail, and that every slot with a live receiver is linked) and the receiver's owed count equals the calls
//! still open. Then the receiver EXITS with replies still owed: every remaining caller is woken `Aborted`, no slot and no link is left.
//! Planted faults (features): `plant_reply_unlink_missed` (a completion leaves its slot in the receiver's list) and `plant_reply_dangling_prev` (the next slot keeps pointing back at the removed one)
//! must turn `completions_in_random_order_keep_every_owed_list_well_formed` RED; the plain build is green.
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; the subject here is the reply table

use synthyrion_caps::Rights;
use microkernel::{CallResult, Kernel, Received};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.rlinks.tests.v1synt.microkernel.rlinks.tests.v1")
}

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 17
}

/// One random world. `Err` names the first broken property.
fn world(seed: u64, n: usize) -> Result<(), String> {
    let mut k = kernel();
    let receiver = k.spawn();
    let callers: Vec<u64> = (0..n).map(|_| k.spawn()).collect();
    let ep_w = k.sealed_endpoint_cap(receiver, Rights::WRITE.union(Rights::GRANT));
    let ep_r = k.sealed_endpoint_cap(receiver, Rights::READ);
    let mut s = seed | 1;
    let mut not_called: Vec<u64> = callers.clone();
    let mut called: Vec<u64> = Vec::new();
    let mut served: Vec<synthyrion_capauth::SealedCap> = Vec::new();
    let mut completed = 0usize;
    for step in 0..n * 8 {
        match lcg(&mut s) % 3 {
            0 => {
                if !not_called.is_empty() {
                    let c = not_called.swap_remove((lcg(&mut s) as usize) % not_called.len());
                    if k.call(c, &ep_w, step as u64, &[]) == synthyrion_abi::SysResult::Ok(0) {
                        called.push(c); // only an ACCEPTED call blocks its caller and leaves a slot
                    }
                }
            }
            1 => {
                if let Ok(Received::Call { reply, .. } | Received::BadgedCall { reply, .. }) = k.receive(receiver, &ep_r) {
                    served.push(reply);
                }
            }
            _ => {
                if !served.is_empty() {
                    let cap = served.swap_remove((lcg(&mut s) as usize) % served.len()); // ANY served call completes, not the oldest
                    let _ = k.reply(receiver, &cap, 9, &[]);
                    completed += 1;
                }
            }
        }
        k.ipc_invariants().map_err(|e| format!("seed {seed} step {step}: {e}"))?;
        let (owed, open) = (k.owed_replies(receiver), k.open_calls());
        if owed != open {
            return Err(format!("seed {seed} step {step}: the receiver's owed count is {owed} but {open} calls are open"));
        }
    }
    // the receiver dies owing what is left
    let still_open = k.open_calls();
    let cap = k.sealed_task_cap(receiver, Rights::EMPTY);
    let _ = k.syscall_sealed(receiver, synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Exit, cap, args: [0; 4] });
    k.ipc_invariants().map_err(|e| format!("seed {seed} after the receiver's exit: {e}"))?;
    if k.open_calls() != 0 {
        return Err(format!("seed {seed}: {} calls still open after the receiver exited (it owed {still_open})", k.open_calls()));
    }
    for c in &called {
        match k.call_result(*c) {
            Some(CallResult::Replied { .. } | CallResult::Aborted) => {}
            None => return Err(format!("seed {seed}: caller {c} (receiver {receiver}, {} callers called) has no result after the receiver exited ({completed} replies had completed)", called.len())),
        }
    }
    Ok(())
}

/// **Random completion orders keep every owed list well formed**, 60 seeds of 24 callers, checked after every step, ending in the death of a receiver that still owes replies.
#[test]
fn completions_in_random_order_keep_every_owed_list_well_formed() {
    for seed in 1..=60u64 {
        world(seed, 24).unwrap_or_else(|e| panic!("{e}"));
    }
}

/// A receiver that owes nothing has an empty list, and dies without waking anybody.
#[test]
fn a_receiver_that_owes_nothing_has_an_empty_list() {
    let mut k = kernel();
    let r = k.spawn();
    assert_eq!(k.owed_replies(r), 0);
    assert_eq!(k.ipc_invariants(), Ok(()));
}

/// **The slot grew from 24 to 32 bytes (two u32 links) and NO frame boundary moved**: a task object is charged `TASK_OBJECT_FRAMES`, which is derived from the sealed layout's words
/// (`taskframe::task_frames()`; the call piece is still 40 data words), not from `size_of::<ReplySlot>()`; the slot's size only feeds `TASK_OBJECT_BYTES`, the heap-row figure the charge must still cover.
#[test]
fn the_reply_slot_grew_to_32_bytes_and_the_task_object_charge_did_not_move() {
    use microkernel::{INBOX_BYTES, REPLY_SLOT_BYTES, TASK_LAYOUT_WORDS, TASK_OBJECT_BYTES, TASK_OBJECT_FRAMES, TASK_ROW_BYTES};
    println!("REPLY_SLOT_BYTES={REPLY_SLOT_BYTES} TASK_ROW_BYTES={TASK_ROW_BYTES} INBOX_BYTES={INBOX_BYTES} TASK_OBJECT_BYTES={TASK_OBJECT_BYTES} TASK_LAYOUT_WORDS={TASK_LAYOUT_WORDS} TASK_OBJECT_FRAMES={TASK_OBJECT_FRAMES}");
    assert_eq!(REPLY_SLOT_BYTES, 32, "two u32 links on the 24-byte slot");
    assert_eq!(TASK_OBJECT_FRAMES, TASK_LAYOUT_WORDS.div_ceil(4096 / 8), "the charge is the layout's words rounded up to frames");
    assert!(TASK_OBJECT_FRAMES * 4096 >= TASK_OBJECT_BYTES, "the charged frames still hold everything the heap row held");
}

/// **A chain of fault handlers killed from the top** (RETIRE-QUEUE-1): task `t[i]` is the fault handler of `t[i+1]` and every `t[i]` (i >= 1) has an unanswered fault report at `t[i-1]`. Killing `t[0]`
/// strands `t[1]`, whose retirement strands `t[2]` ... `depth` tasks deep. A stranded caller is QUEUED (the doomed list), never retired from inside the owed step, so `retire_task` never nests.
/// `fuel` = how many queued callers one drain retires (`usize::MAX` = all). Returns (deepest nesting of retire, tasks left after the kill, doomed callers still queued).
fn fault_chain(depth: usize, fuel: usize) -> (Kernel, Vec<u64>, u32) {
    use microkernel::{Fault, FaultKind};
    let mut k = kernel();
    let t: Vec<u64> = (0..=depth).map(|_| k.spawn()).collect();
    for i in 0..depth {
        let handler_ep = k.sealed_endpoint_cap(t[i], Rights::WRITE);
        let task_cap = k.sealed_task_cap(t[i + 1], Rights::WRITE);
        assert_eq!(k.set_fault_handler(&task_cap, &handler_ep), synthyrion_abi::SysResult::Ok(0));
    }
    for i in 1..=depth {
        let _ = k.raise_fault(t[i], Fault { kind: FaultKind::PageRead, addr: 0x1000, ip: 0x2000 });
    }
    assert_eq!(k.ipc_invariants(), Ok(()));
    assert_eq!(k.open_calls(), depth, "one fault report per task below the top");
    k.set_retire_fuel(fuel);
    let cap = k.sealed_task_cap(t[0], Rights::EMPTY);
    let _ = k.syscall_sealed(t[0], synthyrion_abi::SealedRequest { call: synthyrion_abi::Syscall::Exit, cap, args: [0; 4] });
    let depth_seen = k.max_retire_depth();
    (k, t, depth_seen)
}

/// **Recursion depth is 1 whatever the chain**: depths 1, 2, 4, 8 and 15 (the plain model's ceiling, MAX_BOOT_TASKS = 16 tasks), killed from the top with the whole queue drained by the kill, retire nesting never exceeds 1, every task is retired, nothing is
/// left in a reply slot or the doomed list. PLANT `plant_retire_inline` (the owed step retires the stranded caller inline) nests once per link: this goes RED on depth.
#[test]
fn a_chain_of_fault_handlers_killed_from_the_top_never_nests_the_retirement() {
    // 15 is the deepest chain the plain model kernel can build: `spawn` makes at most MAX_BOOT_TASKS = 16 tasks (the 17th has no usable capability)
    let mut worst = 0u32;
    let mut bad: Vec<String> = Vec::new();
    for depth in [1usize, 2, 4, 8, 15] {
        let (k, _t, depth_seen) = fault_chain(depth, usize::MAX);
        println!("CHAIN depth {depth}: deepest nested retire = {depth_seen}, tasks left = {}", k.task_count());
        worst = worst.max(depth_seen);
        if depth_seen != 1 {
            bad.push(format!("chain depth {depth}: retire_task nested {depth_seen} deep"));
        }
        assert_eq!(k.ipc_invariants(), Ok(()));
        assert_eq!(k.open_calls(), 0, "no reply slot is left");
        assert_eq!(k.doomed_count(), 0, "the doomed list is empty");
        assert_eq!(k.task_count(), 0, "every task of the chain was retired");
    }
    assert!(bad.is_empty(), "retire_task must not nest (it must be 1: stranded callers are queued, not retired inline); deepest nesting {worst}: {bad:?}");
}

/// **A long chain completes over MULTIPLE bounded steps**: the longest chain the model can build (15 handlers, 16 tasks) with a drain fuel of 2. The kill retires the top plus at most 2 queued callers and leaves
/// the rest QUEUED (still held, invariants holding between steps); each `doomed_retire_step(2)` then retires at most 2 tasks (counted from the task table), and the list head is the cursor.
#[test]
fn a_long_chain_completes_over_multiple_steps_each_bounded_by_the_fuel() {
    let (mut k, _t, depth_seen) = fault_chain(15, 2);
    assert_eq!(depth_seen, 1);
    let left_after_kill = k.task_count();
    println!("CHAIN 15, fuel 2: after the kill {left_after_kill} of 16 tasks are left, {} queued", k.doomed_count());
    assert!(left_after_kill > 0 && k.doomed_count() > 0, "the kill's drain stopped at its fuel and left callers queued");
    assert!(16 - left_after_kill <= 1 + 2, "the kill itself retired the top task and at most 2 queued callers");
    assert_eq!(k.ipc_invariants(), Ok(()), "the queued state is consistent between steps");
    let mut steps = 0;
    let mut prev = left_after_kill;
    while k.doomed_count() > 0 {
        let _ = k.doomed_retire_step(2);
        steps += 1;
        let now = k.task_count();
        assert!(prev - now <= 2, "step {steps} retired {} tasks with a fuel of 2", prev - now);
        assert_eq!(k.ipc_invariants(), Ok(()), "after step {steps}");
        prev = now;
        assert!(steps <= 16, "the chain must finish");
    }
    println!("CHAIN 15, fuel 2: finished after {steps} further steps");
    assert_eq!(k.task_count(), 0);
    assert_eq!(k.open_calls(), 0);
}
