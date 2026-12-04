// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F14: the IPC fast path for call and replyRecv is DIFFERENTIALLY EQUAL to the slow path, and it is actually taken (measured).
//!
//! The slow path (`call`, `reply_recv`) is the specification. The fast variants (`call_fast`, `reply_recv_fast`) take a straight-line route only in the common case and hand
//! everything else to the slow path. Two identical kernels run the same operation sequence, one through each path; after EVERY step the results, the server's queue, both
//! clients' blocked state and call results, the number of open calls and the scheduler's whole state must be equal. Each test names the planted fault that turns it RED
//! (`90_support/parity/sel4test/plants_equiv.py`).
#![forbid(unsafe_code)]
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{Kernel, Received};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.fastpath.test.1synt.microkernel.fastpath.test.1")
}

/// **THE DIFFERENTIAL SWEEP.** Operations: (0) client A calls, (1) client B calls, (2) the server receives, (3) the server reply-recvs on its oldest held reply capability,
/// (4) the server reply-recvs on one it already used (a refusal), (5) client B sends a plain word message to the server (so the receiver is NOT waiting and a call must fall
/// back), (6) client A calls carrying a capability (not a word message: always the slow path). 7 operations, depth 6, in two worlds (no scheduling context; client A on one, so
/// its calls DONATE it): 235,298 sequences, two kernels each.
/// Planted faults: the fast call delivers badge 0 / does not block the caller / the fast reply drops the result word / the fast reply forgets to remove the slot -> RED.
#[test]
fn the_fast_path_equals_the_slow_path_over_every_sequence_and_is_actually_taken() {
    // SUITE-SPEED-1: the sequence space is cut into DISJOINT contiguous shards, one per thread; every sequence is still compared, the per-shard tallies are summed, and the
    // union is proved equal to the whole space (count and index-sum). The verdict is unchanged: any failing sequence panics its shard with its own "world .. sequence .. step .." message.
    let total = 2 * OPS.pow(DEPTH as u32) as u64;
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16) as u64;
    let shard = total.div_ceil(threads);
    let tallies: Vec<Tally> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads).map(|t| s.spawn(move || sweep_range(t * shard, ((t + 1) * shard).min(total)))).collect();
        handles.into_iter().map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
    });
    let sum = |f: fn(&Tally) -> u64| tallies.iter().map(f).sum::<u64>();
    assert_eq!(sum(|t| t.sequences), total, "the shards cover exactly the whole sequence space (count)");
    assert_eq!(sum(|t| t.index_sum), total * (total - 1) / 2, "the shards visit every sequence index exactly once (index sum)");
    let (compared, taken, fell_back, donated_steps) = (sum(|t| t.compared), sum(|t| t.taken), sum(|t| t.fell_back), sum(|t| t.donated_steps));
    assert!(compared > 1_000_000, "{compared} steps were compared");
    assert!(taken > 10_000, "the fast path was taken only {taken} times: the sweep would prove nothing about it");
    assert!(donated_steps > 10_000, "the server ran on a donated context in only {donated_steps} steps: the donation sequences were not exercised");
    assert!(fell_back > 10_000, "the slow-path fallback ran only {fell_back} times: the ineligible cases were not exercised");
}

/// The sweep builds two kernels per sequence (940,000+ in all). The default model arena is 65,536 frames and its per-frame columns are allocated and filled on EVERY build (about 5 MiB each), which was most of the
/// sweep's time; the sequences touch no frame, so the sweep uses the smallest legal arena (`MIN_MODEL_ARENA_FRAMES`, a configuration of the MODEL as in b13_objects). The other tests here keep the default arena.
/// HEAPROW-INBOX unit 6: a sweep world makes three tasks (a server and two clients) before the hand-off: the lean arena holds the smallest legal kernel PLUS exactly that reserve (the reserve is inside the arena).
const SWEEP_BOOT_TASKS: usize = 3;
fn sweep_kernel() -> Kernel {
    Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.fastpath.test.1synt.microkernel.fastpath.test.1", microkernel::MIN_MODEL_ARENA_FRAMES + microkernel::boot_reserve_frames(SWEEP_BOOT_TASKS), SWEEP_BOOT_TASKS)
}

const OPS: usize = 7;
const DEPTH: usize = 6;

#[derive(Default)]
struct Tally {
    sequences: u64,
    index_sum: u64,
    compared: u64,
    taken: u64,
    fell_back: u64,
    donated_steps: u64,
}

/// One shard of the sweep: sequences `lo..hi` of the `2 * OPS^DEPTH` space (the body is the original loop, unchanged).
fn sweep_range(lo: u64, hi: u64) -> Tally {
    // Two worlds: (0) no scheduling contexts, (1) client A runs on a scheduling context, so A's call DONATES it to the passive server and the reply must give it back
    // (the donation sequences: only these can convict a fast reply that admits a donated slot).
    let mut tally = Tally::default();
    let (mut compared, mut taken, mut fell_back, mut donated_steps) = (0u64, 0u64, 0u64, 0u64);
    for world_n in lo..hi {
        let world_n = world_n as usize;
        tally.sequences += 1;
        tally.index_sum += world_n as u64;
        let (world, n) = (world_n / OPS.pow(DEPTH as u32), world_n % OPS.pow(DEPTH as u32));
        let (mut slow, mut fast) = (sweep_kernel(), sweep_kernel());
        let ids: Vec<[u64; 3]> = [&mut slow, &mut fast].into_iter().map(|k| [k.spawn(), k.spawn(), k.spawn()]).collect();
        assert_eq!(ids[0], ids[1]);
        let [srv, a, b] = ids[0];
        if world == 1 {
            for k in [&mut slow, &mut fast] {
                let auth = k.sealed_schedule_cap(Rights::WRITE);
                let sc = k.create_sched_context(&auth, 4, 10).expect("a context of 4 ticks in 10");
                assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(a, Rights::WRITE)), Ok(()));
            }
        }
        let ep_of = |k: &Kernel, rights: Rights| k.sealed_endpoint_cap(srv, rights);
        let own = ep_of(&slow, Rights::READ);
        let (mut held_s, mut held_f): (Vec<SealedCap>, Vec<SealedCap>) = (vec![], vec![]);
        let mut used: Option<(SealedCap, SealedCap)> = None;
        // a capability for client A to carry (GRANT needed on the endpoint, so the carrying call uses a GRANT endpoint capability)
        let carried = (slow.sealed_endpoint_cap(b, Rights::WRITE), fast.sealed_endpoint_cap(b, Rights::WRITE));
        let mut m = n;
        for step in 0..DEPTH {
            let op = m % OPS;
            m /= OPS;
            let word = step as u64;
            match op {
                0 | 1 => {
                    let who = if op == 0 { a } else { b };
                    let r_s = slow.call(who, &ep_of(&slow, Rights::WRITE), word, &[]);
                    let r_f = fast.call_fast(who, &ep_of(&fast, Rights::WRITE), word);
                    assert_eq!(r_s, r_f, "world {world} sequence {n} step {step}: call");
                }
                2 => {
                    let (r_s, r_f) = (slow.receive(srv, &own), fast.receive(srv, &own));
                    assert_eq!(r_s, r_f, "world {world} sequence {n} step {step}: receive");
                    if let Ok(Received::Call { reply, .. }) = r_s {
                        held_s.push(reply);
                    }
                    if let Ok(Received::Call { reply, .. }) = r_f {
                        held_f.push(reply);
                    }
                }
                3 | 4 => {
                    let pick = if op == 3 && !held_s.is_empty() {
                        let (c_s, c_f) = (held_s.remove(0), held_f.remove(0));
                        used = Some((c_s, c_f));
                        Some((c_s, c_f))
                    } else {
                        used
                    };
                    let Some((c_s, c_f)) = pick else { continue };
                    let r_s = slow.reply_recv(srv, &c_s, 1000 + word, &[], &own);
                    let r_f = fast.reply_recv_fast(srv, &c_f, 1000 + word, &own);
                    assert_eq!(r_s, r_f, "world {world} sequence {n} step {step}: reply_recv");
                }
                5 => {
                    let r_s = slow.send_caps(b, &ep_of(&slow, Rights::WRITE), 500 + word, &[]);
                    let r_f = fast.send_caps(b, &ep_of(&fast, Rights::WRITE), 500 + word, &[]);
                    assert_eq!(r_s, r_f, "world {world} sequence {n} step {step}: send");
                }
                6 => {
                    let with_grant = |k: &Kernel| k.sealed_endpoint_cap(srv, Rights::WRITE.union(Rights::GRANT));
                    let r_s = slow.call(a, &with_grant(&slow), word, std::slice::from_ref(&carried.0));
                    // there is no fast variant with capabilities: the request goes the slow way on the fast kernel too (the sweep proves the two kernels stay equal)
                    let r_f = fast.call(a, &with_grant(&fast), word, std::slice::from_ref(&carried.1));
                    assert_eq!(r_s, r_f, "world {world} sequence {n} step {step}: call with a capability");
                }
                _ => unreachable!(),
            }
            assert_eq!(slow.inbox_snapshot(srv), fast.inbox_snapshot(srv), "world {world} sequence {n} step {step}: server queue");
            assert_eq!(slow.open_calls(), fast.open_calls(), "world {world} sequence {n} step {step}: open calls");
            assert_eq!(slow.stride_snapshot(), fast.stride_snapshot(), "world {world} sequence {n} step {step}: the scheduler's whole state");
            donated_steps += u64::from(world == 1 && slow.sched_context_remaining(srv).is_some());
            for who in [srv, a, b] {
                assert_eq!(slow.sched_context_remaining(who), fast.sched_context_remaining(who), "world {world} sequence {n} step {step}: task {who}'s scheduling-context budget (donation)");
            }
            for who in [a, b] {
                assert_eq!(slow.is_waiting_reply(who), fast.is_waiting_reply(who), "world {world} sequence {n} step {step}: client {who} blocked");
                assert_eq!(slow.call_result(who), fast.call_result(who), "world {world} sequence {n} step {step}: client {who} result");
            }
            compared += 1;
        }
        let (t, f) = fast.fast_path_stats();
        taken += t;
        fell_back += f;
        assert_eq!(slow.fast_path_stats(), (0, 0), "the slow kernel never touches the fast path");
    }
    tally.compared = compared;
    tally.taken = taken;
    tally.fell_back = fell_back;
    tally.donated_steps = donated_steps;
    tally
}

/// **The fast path is measured**: a call and its reply_recv on a waiting server take the straight-line route (`fast_path_stats` counts it), a call to a server whose inbox is
/// not empty and a reply on a fault report fall back and are counted as such. Planted fault: the fast call is never eligible -> `taken` stays 0 and this goes RED.
#[test]
fn a_call_to_a_waiting_server_and_its_reply_take_the_fast_path_and_a_busy_server_does_not() {
    let mut k = kernel();
    let (srv, a, b) = (k.spawn(), k.spawn(), k.spawn());
    let own = k.sealed_endpoint_cap(srv, Rights::READ);
    let to_srv = k.sealed_endpoint_cap(srv, Rights::WRITE);
    assert_eq!(k.call_fast(a, &to_srv, 1), SysResult::Ok(0));
    assert_eq!(k.fast_path_stats(), (1, 0), "the server was waiting: the straight-line route");
    assert_eq!(k.call_fast(b, &to_srv, 2), SysResult::Ok(0));
    assert_eq!(k.fast_path_stats(), (1, 1), "the server's inbox is not empty: handed to the slow path, and counted");
    let first = match k.receive(srv, &own) {
        Ok(Received::Call { reply, .. }) => reply,
        other => panic!("expected the first call, got {other:?}"),
    };
    assert!(matches!(k.reply_recv_fast(srv, &first, 10, &own), Ok(Received::Call { msg: 2, .. })), "the reply is made and the second call is received");
    assert_eq!(k.fast_path_stats(), (2, 1));
    assert_eq!(k.reply_recv_fast(srv, &first, 11, &own), Err(SysResult::Invalid), "a reply capability already used: the slow path refuses it");
    assert_eq!(k.fast_path_stats(), (2, 2));
    // a call to oneself is never eligible (the slow route refuses it as Invalid, and the count says it was not taken)
    let c = k.spawn(); // a fresh task: idle, empty inbox, so only the self-call test can refuse it
    let to_self = k.sealed_endpoint_cap(c, Rights::WRITE);
    assert_eq!(k.call_fast(c, &to_self, 3), SysResult::Invalid);
    assert_eq!(k.fast_path_stats(), (2, 3), "a self-call is handed to the slow path, not taken");
}

/// **A fault report is not a call**: the reply on a fault resumes the suspended task with the resume word, which only the slow path knows how to do, so the fast reply must
/// hand it over (and count the fall-back). Planted fault: the fast reply also accepts a fault report -> the task is "answered" as if it had called and never resumes: RED.
#[test]
fn a_reply_to_a_fault_report_is_handed_to_the_slow_path_and_resumes_the_task() {
    use microkernel::{Fault, FaultDisposition, FaultKind};
    let mut k = kernel();
    let (h, v) = (k.spawn(), k.spawn());
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(v, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Ok(0));
    let fault = Fault { kind: FaultKind::PageRead, addr: 0x1000, ip: 0x2000 };
    assert_eq!(k.raise_fault(v, fault), FaultDisposition::Delivered { handler: h });
    let own = k.sealed_endpoint_cap(h, Rights::READ);
    let reply = match k.receive(h, &own) {
        Ok(Received::Fault { reply, .. }) => reply,
        other => panic!("expected the fault report, got {other:?}"),
    };
    assert!(matches!(k.reply_recv_fast(h, &reply, 5, &own), Ok(Received::Empty)));
    assert_eq!(k.fast_path_stats(), (0, 1), "a fault reply is never taken on the fast path");
    assert_eq!(k.faulted(v), None, "the reply resumed the faulted task");
    assert_eq!(k.take_fault_resume(v), Some(5), "and handed it the resume word");
}
