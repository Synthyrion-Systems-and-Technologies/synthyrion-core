// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **PRIORITY INHERITANCE OVER CALL** (F10, lane SMP+SCHED, 2026-10-29). A task blocked in a CALL lends its priority to the task that serves it: the server's EFFECTIVE
//! priority is the highest of its own and that of every task blocked in a call to it, transitively through servers that are themselves blocked calling further, and only
//! inside one scheduling partition (SCHED-DOMAIN-1). The priority tier (`pick_priority`, on the global and the partitioned dispatch paths) orders by the effective
//! priority, so a medium task can no longer starve a low server that a high client waits on (the unbounded inversion).
//!
//! These tests drive the real kernel (`call`, `receive`, `reply`, `schedule_2tier`, `schedule_partitioned`) and check the pure decision `inherited_priorities` against an
//! independent specification over every small configuration. Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_pi.py`; the planted
//! line carries `SYNTHYRION-PROBE-PLANTED`). Evidence strength: HOST tests (cargo test on this PC), no VM, no silicon.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::SysResult;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{inherited_priorities, Dispatch, Kernel, Received, Window};

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.f10.prio.inher1synt.microkernel.f10.prio.inher1")
}

/// A kernel with a root task (blocked forever, MCP 255) standing for the boot-time authority, and `n` workers.
fn world(n: usize) -> (Kernel, u64, Vec<u64>) {
    let mut k = kernel();
    let root = k.spawn();
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.set_task_mcp_sealed(&sched, root, 255), SysResult::Ok(0));
    k.set_blocked(root);
    let ws = (0..n).map(|_| k.spawn()).collect();
    (k, root, ws)
}

fn prio(k: &mut Kernel, root: u64, t: u64, p: u8) {
    let a = k.sealed_task_cap(root, Rights::WRITE);
    let c = k.sealed_task_cap(t, Rights::WRITE);
    assert_eq!(k.set_task_priority(root, &a, &c, p), SysResult::Ok(u64::from(p)));
}

fn call(k: &mut Kernel, from: u64, to: u64) {
    let ep = k.sealed_endpoint_cap(to, Rights::WRITE);
    assert_eq!(k.call(from, &ep, 7, &[]), SysResult::Ok(0), "task {from} calls task {to}");
}

fn take(k: &mut Kernel, who: u64) -> SealedCap {
    let ep = k.sealed_endpoint_cap(who, Rights::READ);
    match k.receive(who, &ep) {
        Ok(Received::Call { reply, .. }) => reply,
        other => panic!("expected a call at task {who}, got {other:?}"),
    }
}

fn who(d: Dispatch) -> Option<u64> {
    match d {
        Dispatch::BestEffort(i) | Dispatch::RealTime(i) => Some(i),
        Dispatch::Idle => None,
    }
}

/// **The inversion is bounded: a low server serving a high client runs before a medium task.** H (10) calls L (1) while M (5) is runnable. From the call until the
/// answer, L's effective priority is 10 and only L runs (queued and while serving); M never runs while H waits. The answer ends the loan: L is back at 1, H runs.
/// Planted faults: inheritance OFF; the call edge reversed (the server lends to its client).
#[test]
fn a_low_server_serving_a_high_client_runs_before_a_medium_task() {
    let (mut k, root, w) = world(3);
    let (h, m, l) = (w[0], w[1], w[2]);
    prio(&mut k, root, h, 10);
    prio(&mut k, root, m, 5);
    prio(&mut k, root, l, 1);
    assert_eq!(who(k.schedule_2tier()), Some(h), "before the call the highest runs");
    call(&mut k, h, l);
    assert_eq!(k.effective_priority(l), Some(10), "the server inherits its blocked client's priority");
    assert_eq!(k.effective_priority(h), Some(10));
    assert_eq!(k.effective_priority(m), Some(5));
    assert!((0..5).all(|_| who(k.schedule_2tier()) == Some(l)), "the call is queued: the server runs to take it, the medium task does not");
    let reply = take(&mut k, l);
    assert!((0..5).all(|_| who(k.schedule_2tier()) == Some(l)), "while it serves, the server keeps the client's priority");
    assert_eq!(k.reply(l, &reply, 1, &[]), SysResult::Ok(0));
    assert_eq!(k.effective_priority(l), Some(1), "the answer ends the loan");
    assert_eq!(who(k.schedule_2tier()), Some(h), "the answered client runs again at its own priority");
    k.set_blocked(h);
    assert_eq!(who(k.schedule_2tier()), Some(m), "with the client gone, the medium task outranks the server again");
}

/// **A best-effort server joins the tier while it serves a prioritised client.** L has no priority (stride tier); H (10) calls it; M (5) is runnable: L runs, at 10.
/// Planted fault: inheritance OFF (M runs, L waits behind every prioritised task).
#[test]
fn a_best_effort_server_serving_a_prioritised_client_joins_the_tier() {
    let (mut k, root, w) = world(3);
    let (h, m, l) = (w[0], w[1], w[2]);
    prio(&mut k, root, h, 10);
    prio(&mut k, root, m, 5);
    assert_eq!(k.effective_priority(l), None);
    call(&mut k, h, l);
    assert_eq!(k.effective_priority(l), Some(10));
    assert_eq!(who(k.schedule_2tier()), Some(l), "the unprioritised server runs for its high client");
}

/// **Transitive: a server blocked calling another server passes on what it inherited.** H (10) calls S1 (1); S1 takes the call and calls S2 (1); M (5) is runnable.
/// S2's effective priority is 10 and S2 runs; S1 and H are blocked. When S2 answers S1, the chain shortens: S1 runs (still at 10 for H).
/// Planted fault: NOT transitive (S2 inherits S1's OWN priority 1, so M runs).
#[test]
fn inheritance_is_transitive_through_a_chain_of_calls() {
    let (mut k, root, w) = world(4);
    let (h, m, s1, s2) = (w[0], w[1], w[2], w[3]);
    prio(&mut k, root, h, 10);
    prio(&mut k, root, m, 5);
    prio(&mut k, root, s1, 1);
    prio(&mut k, root, s2, 1);
    call(&mut k, h, s1);
    let r1 = take(&mut k, s1);
    call(&mut k, s1, s2);
    assert_eq!(k.effective_priority(s1), Some(10));
    assert_eq!(k.effective_priority(s2), Some(10), "the end of the chain inherits the head's priority");
    assert!((0..5).all(|_| who(k.schedule_2tier()) == Some(s2)), "the end of the chain runs, the medium task does not");
    let r2 = take(&mut k, s2);
    assert_eq!(k.reply(s2, &r2, 1, &[]), SysResult::Ok(0));
    assert_eq!(k.effective_priority(s2), Some(1), "S2 answered: its loan ends");
    assert_eq!(who(k.schedule_2tier()), Some(s1), "S1 is answered and still serves H at 10");
    assert_eq!(k.reply(s1, &r1, 1, &[]), SysResult::Ok(0));
    assert_eq!(k.effective_priority(s1), Some(1));
}

/// **The chain is followed whatever order its calls were made in.** S1 (1) calls S2 (1) FIRST, and only then does H (10) call S1 (queued behind S1's own call): the
/// later call must still reach S2. M (5) is runnable: S2 runs, at 10. (The order matters to an implementation that walks the outstanding calls once, oldest first: it
/// would raise S1 after it had already passed S1's priority on to S2. The plants run found that the first chain test alone could not see that.)
/// Planted fault: ONE relaxation pass (S2 stays at 1, M runs).
#[test]
fn a_chain_built_back_to_front_is_still_followed_to_its_end() {
    let (mut k, root, w) = world(4);
    let (h, m, s1, s2) = (w[0], w[1], w[2], w[3]);
    prio(&mut k, root, h, 10);
    prio(&mut k, root, m, 5);
    prio(&mut k, root, s1, 1);
    prio(&mut k, root, s2, 1);
    call(&mut k, s1, s2);
    call(&mut k, h, s1);
    assert_eq!(k.effective_priority(s1), Some(10), "S1 is called by H (queued: S1 is itself blocked)");
    assert_eq!(k.effective_priority(s2), Some(10), "the later call still reaches the end of the chain");
    assert!((0..5).all(|_| who(k.schedule_2tier()) == Some(s2)), "the end of the chain runs, the medium task does not");
}

/// **Never across partitions (SCHED-DOMAIN-1).** H (10) in P1 calls L (1) in P2, where M (5) also lives. In P2's window M runs, not L, and L's effective priority stays 1:
/// a priority in P1 decides nothing in P2. Inside one partition the same call does lend (control).
/// Planted fault: the partition check dropped (L runs in P2's window at P1's priority).
#[test]
fn inheritance_never_crosses_a_partition() {
    let (mut k, root, w) = world(4);
    let (h, m, l, h2) = (w[0], w[1], w[2], w[3]);
    prio(&mut k, root, h, 10);
    prio(&mut k, root, m, 5);
    prio(&mut k, root, l, 1);
    prio(&mut k, root, h2, 9);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    for (t, p) in [(h, P1), (m, P2), (l, P2), (h2, P1)] {
        assert!(matches!(k.move_task_partition_sealed(&auth, t, p), SysResult::Ok(_)), "task {t} to partition {p:#x}");
    }
    call(&mut k, h, l);
    assert_eq!(k.effective_priority(l), Some(1), "a client in another partition lends nothing");
    k.set_blocked(h2);
    // P1's window: nothing of P1 can run (h waits, h2 blocked); P2's window: M (5) outranks L (1)
    let seq: Vec<Option<u64>> = (0..4).map(|_| who(k.schedule_partitioned())).collect();
    assert_eq!(seq, vec![None, Some(m), None, Some(m)], "P2's window runs P2's own highest, never the cross-partition server");
    // control: the same shape inside ONE partition lends
    assert!(matches!(k.move_task_partition_sealed(&auth, l, P1), SysResult::Ok(_)), "L to P1");
    assert_eq!(k.effective_priority(l), Some(10), "inside one partition the call lends");
}

/// The specification, written independently of `inherited_priorities`: a caller blocked in one call has ONE outgoing edge (`calls[c]`); task `r`'s effective priority is
/// the highest own priority of every task `c` whose chain of calls `c -> calls[c] -> ...` reaches `r` with every task on the way in `r`'s partition (`r` itself included).
fn spec(own: &[Option<u8>], part: &[u64], calls: &[Option<usize>]) -> Vec<Option<u8>> {
    let n = own.len();
    (0..n)
        .map(|r| {
            let mut best = own[r];
            for c in 0..n {
                let mut at = c;
                for _ in 0..n {
                    if part[at] != part[r] {
                        break;
                    }
                    if at == r {
                        best = best.max(own[c]);
                        break;
                    }
                    match calls[at] {
                        Some(next) => at = next,
                        None => break,
                    }
                }
            }
            best
        })
        .collect()
}

/// **BOUNDED-EXHAUSTIVE (the pure decision): `inherited_priorities` equals its specification on every configuration of up to 4 tasks**: each task's own priority
/// (none, 1, 2), its partition (one of two) and the task it is blocked calling (none, or any other task; cycles included): 331,776 configurations of 4 tasks, plus
/// every smaller size. The count of configurations where inheritance CHANGED a priority is checked too, so the test cannot pass on a world without any lending.
/// Planted faults: OFF, NOT transitive, partitions ignored.
#[test]
fn bounded_exhaustive_inherited_priorities_equals_its_specification() {
    let prios = [None, Some(1u8), Some(2u8)];
    let mut checked = 0u64;
    let mut lent = 0u64;
    let mut lent_by_chain = 0u64;
    for n in 1..=4usize {
        let np = 3usize.pow(n as u32);
        let nq = 1usize << n;
        let nc = n.pow(n as u32); // calls[i] in 0..n, where i itself means "not calling"
        for pi in 0..np {
            let own: Vec<Option<u8>> = (0..n).map(|i| prios[pi / 3usize.pow(i as u32) % 3]).collect();
            for qi in 0..nq {
                let part: Vec<u64> = (0..n).map(|i| ((qi >> i) & 1) as u64).collect();
                for ci in 0..nc {
                    let calls: Vec<Option<usize>> = (0..n).map(|i| Some(ci / n.pow(i as u32) % n).filter(|&t| t != i)).collect();
                    let edges: Vec<(usize, usize)> = calls.iter().enumerate().filter_map(|(c, r)| r.map(|r| (c, r))).collect();
                    let got = inherited_priorities(&own, &part, &edges);
                    let want = spec(&own, &part, &calls);
                    assert_eq!(got, want, "own {own:?} partitions {part:?} calls {calls:?}");
                    checked += 1;
                    if got != own {
                        lent += 1;
                        // a value that only a chain of two or more calls can give
                        let direct: Vec<Option<u8>> =
                            (0..n).map(|r| (0..n).filter(|&c| calls[c] == Some(r) && part[c] == part[r]).map(|c| own[c]).fold(own[r], Option::max)).collect();
                        if got != direct {
                            lent_by_chain += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 3 * 2 + 9 * 4 * 4 + 27 * 8 * 27 + 81 * 16 * 256, "every configuration was checked");
    assert!(lent > 10_000 && lent_by_chain > 1_000, "{lent} configurations lent a priority, {lent_by_chain} through a chain");
}
