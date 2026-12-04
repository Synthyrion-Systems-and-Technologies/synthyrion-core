// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F14 (arch level): the GATE's call (selector 34) and reply (35, and the reply half of reply_recv 54) take the straight-line route, and are DIFFERENTIALLY EQUAL to the slow route.
//!
//! The ring-3 trap lands in `Kernel::kernel_gate`; its `call` and `reply` arms now go through `cs_call_fast` / `reply_word_fast`. `set_gate_force_slow(true)` makes the same arms take the
//! specification (`cs_call` / `reply`) instead. Two identical worlds run the same gate-call sequence, one forced slow, one fast; after EVERY step the gate's returned status, value and
//! `after`, the record the receive wrote into the caller's memory, the server's queue, the open calls, the scheduler's whole state, both clients' blocked state and call results and every
//! scheduling-context budget must be equal. Planted faults that turn it RED: `plant_gate_fast_*` (the fast call forgets to block the caller / the fast reply drops the word) in
//! `ipcx.rs`; and the non-vacuity asserts below turn it RED for a route that is never taken.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task

use synthyrion_caps::{ObjKind, Rights};
use microkernel::{After, GateCall, GateReturn, Kernel, RetypeKind, UserMem};

struct Mem {
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        let Some(end) = (off as usize).checked_add(out.len()) else { return false };
        match self.bytes.get(off as usize..end) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        let Some(end) = (off as usize).checked_add(data.len()) else { return false };
        match self.bytes.get_mut(off as usize..end) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const S_SEND: u64 = 1; // a client's endpoint slot: srv, READ + WRITE
const S_READONLY: u64 = 2; // srv, READ only
const OUT: u64 = 0x1000;

struct World {
    k: Kernel,
    srv: u64,
    a: u64,
    b: u64,
    mem: Mem,
}

fn world(sched_a: bool, slow: bool) -> World {
    world_in(Kernel::with_secret(*b"synt.microkernel.gatefast.test.1synt.microkernel.gatefast.test.1"), sched_a, slow)
}

/// The sweep builds two worlds per sequence (470,000+ kernels in all). The default model arena is 65,536 frames and its per-frame columns are allocated and filled on EVERY build (about 5 MiB each), which was most
/// of the sweep's time; a world here needs a few dozen frames (three 4-frame untyped regions and their CNodes), so the sweep uses the smallest legal arena plus a stated margin (a configuration of the MODEL, as in
/// b13_objects). The other tests here keep the default arena.
fn sweep_world(sched_a: bool, slow: bool) -> World {
    const SWEEP_BOOT_TASKS: usize = 3; // HEAPROW-INBOX unit 6: the three tasks of a world are born in a reserve that lives INSIDE the lean arena
    const SWEEP_ARENA_FRAMES: usize = microkernel::MIN_MODEL_ARENA_FRAMES + microkernel::boot_reserve_frames(SWEEP_BOOT_TASKS) + 64;
    world_in(Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.gatefast.test.1synt.microkernel.gatefast.test.1", SWEEP_ARENA_FRAMES, SWEEP_BOOT_TASKS), sched_a, slow)
}

fn world_in(mut k: Kernel, sched_a: bool, slow: bool) -> World {
    let (srv, a, b) = (k.spawn(), k.spawn(), k.spawn());
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let rw = Rights::READ.union(Rights::WRITE);
    for who in [a, b] {
        let ut = k.create_root_untyped(4).expect("region");
        let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("cnode").remove(0);
        k.cnode_install_initial(&auth, &root, S_SEND as usize, ObjKind::Endpoint, srv, rw, 0).expect("send slot");
        k.cnode_install_initial(&auth, &root, S_READONLY as usize, ObjKind::Endpoint, srv, Rights::READ, 0).expect("read-only slot");
        assert_eq!(k.set_task_cspace(&auth, who, &root), Ok(()));
    }
    let ut = k.create_root_untyped(4).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("srv cnode").remove(0);
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv's own endpoint");
    assert_eq!(k.set_task_cspace(&auth, srv, &root), Ok(()));
    if sched_a {
        let sc = k.create_sched_context(&auth, 4, 10).expect("a context of 4 ticks in 10");
        assert_eq!(k.bind_sched_context(&sc, &k.sealed_task_cap(a, Rights::WRITE)), Ok(()));
    }
    k.set_gate_force_slow(slow);
    World { k, srv, a, b, mem: Mem { bytes: vec![0; 4096] } }
}

fn gate(w: &mut World, who: u64, selector: u64, cptr: u64, args: [u64; 4]) -> GateReturn {
    w.k.kernel_gate(who, GateCall { selector, cptr, depth: 3, args }, &mut w.mem)
}

/// **THE DIFFERENTIAL SWEEP.** Operations: (0) client A calls, (1) client B calls, (2) the server receives, (3) the server replies, (4) the server reply_recvs, (5) client B sends a plain
/// word (so the receiver is not waiting), (6) client A calls through the READ-ONLY slot (a refusal) or with a capability list (INVALID). 7 operations, depth 6, in two worlds (client A on a
/// scheduling context, so its calls donate it): 235,298 sequences, two kernels each. It asserts the fast route was taken and was refused eligibility many times, so it cannot pass
/// vacuously.
#[test]
fn the_gate_fast_route_equals_the_slow_route_over_every_sequence_and_is_actually_taken() {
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
    assert!(taken > 10_000, "the gate fast route was taken only {taken} times: the sweep would prove nothing about it");
    assert!(fell_back > 10_000, "the slow-path fallback ran only {fell_back} times: the ineligible cases were not exercised");
    assert!(donated_steps > 10_000, "the server ran on a donated context in only {donated_steps} steps: the donation sequences were not exercised");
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
    let per_world = OPS.pow(DEPTH as u32);
    let mut tally = Tally::default();
    let (mut taken, mut fell_back, mut compared, mut donated_steps) = (0u64, 0u64, 0u64, 0u64);
    for world_n in lo..hi {
        let world_n = world_n as usize;
        tally.sequences += 1;
        tally.index_sum += world_n as u64;
        let (sched, n) = (world_n / per_world == 1, world_n % per_world);
        let (mut slow, mut fast) = (sweep_world(sched, true), sweep_world(sched, false));
        assert_eq!((slow.srv, slow.a, slow.b), (fast.srv, fast.a, fast.b));
        let (srv, a, b) = (slow.srv, slow.a, slow.b);
        let mut m = n;
        for step in 0..DEPTH {
            let op = m % OPS;
            m /= OPS;
            let word = 100 + step as u64;
            let (r_s, r_f): (GateReturn, GateReturn) = match op {
                0 | 1 => {
                    let who = if op == 0 { a } else { b };
                    (gate(&mut slow, who, 34, S_SEND, [word, 0, 0, 0]), gate(&mut fast, who, 34, S_SEND, [word, 0, 0, 0]))
                }
                2 => (gate(&mut slow, srv, 37, 1, [OUT, 0, 0, 0]), gate(&mut fast, srv, 37, 1, [OUT, 0, 0, 0])),
                3 => (gate(&mut slow, srv, 35, 0, [1000 + word, 0, 0, 0]), gate(&mut fast, srv, 35, 0, [1000 + word, 0, 0, 0])),
                4 => (gate(&mut slow, srv, 54, 1, [1000 + word, OUT, 0, 0]), gate(&mut fast, srv, 54, 1, [1000 + word, OUT, 0, 0])),
                5 => (gate(&mut slow, b, 1, S_SEND, [500 + word, 0, 0, 0]), gate(&mut fast, b, 1, S_SEND, [500 + word, 0, 0, 0])),
                6 => {
                    let (cptr, args) = if step % 2 == 0 { (S_READONLY, [word, 0, 0, 0]) } else { (S_SEND, [word, 0x1000, 2, 0]) };
                    (gate(&mut slow, a, 34, cptr, args), gate(&mut fast, a, 34, cptr, args))
                }
                _ => unreachable!(),
            };
            assert_eq!(r_s, r_f, "world {sched} sequence {n} step {step} op {op}: the gate's answer");
            assert_eq!(slow.mem.bytes, fast.mem.bytes, "world {sched} sequence {n} step {step} op {op}: the record written into the caller's memory");
            assert_eq!(slow.k.inbox_snapshot(srv), fast.k.inbox_snapshot(srv), "world {sched} sequence {n} step {step}: server queue");
            assert_eq!(slow.k.open_calls(), fast.k.open_calls(), "world {sched} sequence {n} step {step}: open calls");
            assert_eq!(slow.k.stride_snapshot(), fast.k.stride_snapshot(), "world {sched} sequence {n} step {step}: the scheduler's whole state");
            donated_steps += u64::from(sched && slow.k.sched_context_remaining(srv).is_some());
            for who in [srv, a, b] {
                assert_eq!(slow.k.sched_context_remaining(who), fast.k.sched_context_remaining(who), "world {sched} sequence {n} step {step}: task {who}'s scheduling-context budget");
            }
            for who in [a, b] {
                assert_eq!(slow.k.is_waiting_reply(who), fast.k.is_waiting_reply(who), "world {sched} sequence {n} step {step}: client {who} blocked");
                assert_eq!(slow.k.call_result(who), fast.k.call_result(who), "world {sched} sequence {n} step {step}: client {who} result");
            }
            compared += 1;
        }
        let (t, f) = fast.k.fast_path_stats();
        taken += t;
        fell_back += f;
        assert_eq!(slow.k.fast_path_stats(), (0, 0), "the forced-slow kernel never touches the fast path");
    }
    tally.compared = compared;
    tally.taken = taken;
    tally.fell_back = fell_back;
    tally.donated_steps = donated_steps;
    tally
}

/// **The gate's answers on the fast route, spelled out**: a word call to a waiting server blocks the caller (`After::Block`), the server's receive sees the word, and the reply wakes the caller
/// with the reply word; counted as two fast-route hits and no fall-back. Planted fault: `cs_call_fast` never takes the route -> `taken` stays 0 and this goes RED.
#[test]
fn a_gate_call_and_its_reply_take_the_fast_route_and_say_what_the_slow_route_says() {
    let mut w = world(false, false);
    let (srv, a) = (w.srv, w.a);
    let c = gate(&mut w, a, 34, S_SEND, [0xCAFE, 0, 0, 0]);
    assert_eq!((c.status, c.after), (0, After::Block));
    assert_eq!(w.k.fast_path_stats(), (1, 0), "the server was waiting: the straight-line route");
    let r = gate(&mut w, srv, 37, 1, [OUT, 0, 0, 0]);
    assert_eq!((r.status, r.value), (0, 2), "a Call record (kind 2)");
    let rec: Vec<u64> = w.mem.bytes[..48].chunks(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect();
    assert_eq!((rec[0], rec[1], rec[2]), (2, a, 0xCAFE), "kind, sender, the word");
    let rep = gate(&mut w, srv, 35, 0, [0xF00D, 0, 0, 0]);
    assert_eq!(rep.status, 0);
    assert_eq!(w.k.fast_path_stats(), (2, 0), "the reply to a live call slot with nothing donated: the straight-line route");
    assert_eq!(w.k.gate_resume_value(a), (0, 0xF00D), "the woken caller sees the reply word");
    // a busy server (inbox not empty) is not eligible: counted as a fall-back, answered all the same
    let c1 = gate(&mut w, a, 34, S_SEND, [1, 0, 0, 0]);
    assert_eq!(c1.status, 0);
    let b = w.b;
    let c2 = gate(&mut w, b, 34, S_SEND, [2, 0, 0, 0]);
    assert_eq!((c2.status, c2.after), (0, After::Block));
    assert_eq!(w.k.fast_path_stats(), (3, 1), "the second call found the server's inbox not empty: handed to the slow route");
}

/// **`cs_call_fast` refuses what `cs_call` refuses, and changes nothing** (its own rights check; under the gate the arm checks WRITE first, so only a direct call convicts a fast route that forgot the
/// check): a READ-only capability, a depth the CSpace cannot satisfy and an empty slot are each answered exactly as the slow route answers them, no call is opened, nothing is queued, and the fast
/// route is not counted. Planted fault: the fast route is taken without checking WRITE -> the READ-only call is accepted and this goes RED.
#[test]
fn cs_call_fast_refuses_what_cs_call_refuses_and_changes_nothing() {
    let (mut fast, mut slow) = (world(false, false), world(false, true));
    let a = fast.a;
    for (cptr, depth) in [(S_READONLY, 3u8), (S_SEND, 5), (5, 3)] {
        let r_f = fast.k.cs_call_fast(a, cptr, depth, 7);
        let r_s = slow.k.cs_call(a, cptr, depth, 7, &[]);
        assert_eq!(r_f, r_s, "cptr {cptr} depth {depth}");
        assert_ne!(r_f, synthyrion_abi::SysResult::Ok(0), "cptr {cptr} depth {depth}: refused");
        assert_eq!(fast.k.open_calls(), slow.k.open_calls());
        assert_eq!(fast.k.inbox_snapshot(fast.srv), slow.k.inbox_snapshot(slow.srv));
    }
    assert_eq!(fast.k.fast_path_stats().0, 0, "a refused request never takes the straight-line route");
}
