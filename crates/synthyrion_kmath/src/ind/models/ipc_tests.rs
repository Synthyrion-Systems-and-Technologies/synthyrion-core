// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests of `ipc.rs`: the endpoint system conforms to the REAL `ipcref::ipc_step`, the properties are proved for
//! queues of any length, and the plants are convicted.

use std::collections::BTreeSet;

use synthyrion_abi::SysResult;

use super::ipc::{endpoint, message, Plant};
use super::{convicted_by, run};
use crate::ind::term::eval;
use crate::ipcref::{ipc_step, IpcCap, IpcEntry, IpcModelState, IpcOp};

fn xs(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

fn code(r: &SysResult) -> u128 {
    match r {
        SysResult::Ok(_) => 0,
        SysResult::Denied => 1,
        SysResult::Invalid => 2,
        SysResult::WouldBlock => 3,
        SysResult::Bounced(_) => 4,
    }
}

/// The endpoint system's state `[sent, recvd, bnc, orph, infl, len, lenb, run, alive, revoked]` for task 0.
fn project(s: &IpcModelState) -> Vec<u128> {
    let infl: usize = s.tasks.iter().flatten().map(|(q, _)| q.len()).sum();
    let (len, lenb, run, alive) = match &s.tasks[0] {
        Some((q, r)) => (q.len(), q.iter().filter(|e| e.1.is_none()).count(), *r as u128, 1u128),
        None => (0, 0, 0, 0),
    };
    vec![infl as u128, 0, infl as u128, len as u128, lenb as u128, run, alive, s.revoked.contains(&0) as u128]
}

fn random_state(seed: &mut u64) -> IpcModelState {
    let mut tasks = Vec::new();
    for t in 0..3usize {
        if xs(seed).is_multiple_of(6) {
            tasks.push(None);
            continue;
        }
        let n = (xs(seed) % 4) as usize;
        let mut q: Vec<IpcEntry> = Vec::new();
        for i in 0..n {
            let sender = match xs(seed) % 3 {
                0 => None,
                _ => {
                    let f = (xs(seed) % 3) as usize;
                    if f == t { None } else { Some(f) }
                }
            };
            q.push((i as u64 + 1, sender));
        }
        tasks.push(Some((q, xs(seed).is_multiple_of(2))));
    }
    let mut revoked = BTreeSet::new();
    for t in 0..3 {
        if xs(seed).is_multiple_of(3) {
            revoked.insert(t);
        }
    }
    IpcModelState { tasks, revoked }
}

fn cap_inputs(cap: IpcCap) -> (u128, u128) {
    match cap {
        IpcCap::Fresh(r) => (0, r as u128),
        IpcCap::Boot => (1, 3),
        IpcCap::Forged => (2, 0),
    }
}

/// The endpoint system accepts exactly what `ipc_step` does, projected onto task 0 and the aggregate.
#[test]
fn ipc_endpoint_conforms_to_the_real_ipc_step() {
    let (m, f) = endpoint(Plant::None);
    let ctx = &m.sys.ctx;
    let mut seed = 0x1BC0FFEEu64;
    let caps = [IpcCap::Fresh(1), IpcCap::Fresh(2), IpcCap::Fresh(3), IpcCap::Boot, IpcCap::Forged];
    let (mut compared, mut non_trivial) = (0usize, 0usize);
    for _ in 0..30_000 {
        let s = random_state(&mut seed);
        let alive = |t: usize| s.tasks[t].is_some();
        let cap = caps[(xs(&mut seed) % 5) as usize];
        let (capk, caprights) = cap_inputs(cap);
        let a = (xs(&mut seed) % 3) as usize;
        let b = (xs(&mut seed) % 3) as usize;
        let op = match xs(&mut seed) % 4 {
            0 if a != b => IpcOp::Send { from: a, to: b, cap, tag: 99 },
            1 => IpcOp::Recv { by: a, on: b, cap },
            2 => IpcOp::Exit(a),
            3 => IpcOp::Revoke(a),
            _ => continue,
        };
        let Some((res, next)) = ipc_step(&s, op) else { continue };
        let before = project(&s);
        let after = project(&next);
        // (system op, hb, x, y, z) for this operation, or None when the system treats it as a stutter on task 0
        let mut sys_op: Option<(u128, u128, u128, u128, u128)> = None;
        match op {
            IpcOp::Send { to: 0, .. } => sys_op = Some((0, 0, 0, 0, 0)),
            IpcOp::Send { .. } => {
                if matches!(res, SysResult::Ok(_)) {
                    sys_op = Some((1, 0, 0, 0, 0));
                }
            }
            IpcOp::Recv { by, on, .. } if by == 0 && on == 0 => {
                let hb = s.tasks[0].as_ref().and_then(|(q, _)| q.first()).is_some_and(|e| e.1.is_none());
                sys_op = Some((2, hb as u128, 0, 0, 0));
            }
            IpcOp::Recv { by: 0, .. } => sys_op = Some((3, 0, 0, 0, 0)),
            IpcOp::Recv { .. } => {
                if matches!(res, SysResult::Ok(_) | SysResult::Bounced(_)) {
                    sys_op = Some((4, matches!(res, SysResult::Bounced(_)) as u128, 0, 0, 0));
                }
            }
            IpcOp::Exit(0) => {
                let q = &s.tasks[0].as_ref().unwrap().0;
                let x = q.iter().filter(|e| e.1.is_some_and(|f| f != 0 && alive(f))).count();
                sys_op = Some((5, 0, x as u128, 0, 0));
            }
            IpcOp::Exit(t) => {
                let q = &s.tasks[t].as_ref().unwrap().0;
                let (mut x, mut y, mut z) = (0u128, 0u128, 0u128);
                for e in q {
                    match e.1 {
                        Some(f) if f == 0 && alive(0) => x += 1,
                        Some(f) if f != t && f != 0 && alive(f) => y += 1,
                        _ => z += 1,
                    }
                }
                sys_op = Some((6, 0, x, y, z));
            }
            IpcOp::Revoke(0) => sys_op = Some((7, 0, 0, 0, 0)),
            IpcOp::Revoke(_) => {}
        }
        let (opn, hb, x, y, z) = sys_op.unwrap_or((15, 0, 0, 0, 0));
        // inputs: op capk caprights hb x y z
        let inputs = vec![opn, capk, caprights, hb, x, y, z];
        let en = eval(ctx, f.enabled, &before, &inputs, &before);
        assert_eq!(en, 1, "the system refuses a step ipc_step takes: {op:?} on {s:?}");
        if matches!(opn, 0 | 2 | 3) {
            assert_eq!(eval(ctx, f.res, &before, &inputs, &before), code(&res), "result code of {op:?} on {s:?}");
        }
        let got: Vec<u128> = f.succ.iter().map(|&t| eval(ctx, t, &before, &inputs, &before)).collect();
        // compare len, lenb, infl, alive, revoked, and run while the task lives
        for (name, i) in [("infl", 2usize), ("len", 3), ("lenb", 4), ("alive", 6), ("revoked", 7)] {
            assert_eq!(got[i], after[i], "{name} after {op:?} on {s:?}: system {got:?} vs model {after:?}");
        }
        if after[6] == 1 {
            assert_eq!(got[5], after[5], "run after {op:?} on {s:?}");
        }
        compared += 1;
        if before != after {
            non_trivial += 1;
        }
    }
    eprintln!("ipc conformance: {compared} steps matched ({non_trivial} changed task 0's view)");
    assert!(compared > 10_000 && non_trivial > 1_000);
}

#[test]
fn ipc_endpoint_properties_are_proved_for_any_queue_length() {
    let p = run(endpoint(Plant::None).0).expect("ipc endpoint proved");
    eprintln!("ipc.endpoint: {p:?}");
    assert_eq!(p.props.len(), 8);
}

#[test]
fn ipc_message_properties_are_proved_for_any_queue_length() {
    let p = run(message(Plant::None).0).expect("ipc message proved");
    eprintln!("ipc.message: {p:?}");
    assert_eq!(p.props.len(), 4);
}

#[test]
fn ipc_plants_are_refuted() {
    let mut covered = std::collections::BTreeSet::new();
    for (plant, must_name) in [
        (Plant::ExitDiscards, "ipc.queue_within_inflight"),
        (Plant::RecvOrphans, "ipc.orphan_only_on_exit"),
        (Plant::SendIgnoresWrite, "ipc.send_needs_authority"),
        (Plant::RecvNotOwnerOnly, "ipc.recv_owner_only"),
        (Plant::RevokeIgnored, "ipc.revoke_is_total"),
        (Plant::NoWake, "ipc.delivery_wakes_receiver"),
        (Plant::RefusalMutates, "ipc.refusal_changes_nothing"),
        (Plant::ForgedVerifies, "ipc.forged_never_verifies"),
    ] {
        let v = convicted_by(endpoint(plant).0).expect("solver");
        eprintln!("{plant:?}: convicted by {v:?}");
        assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
        covered.extend(v);
    }
    super::assert_plant_coverage(&endpoint(Plant::None).0.props, &covered);
    let mut mcovered = std::collections::BTreeSet::new();
    for (plant, must_name) in [
        (Plant::MsgOvertake, "ipc.fifo_order"),
        (Plant::MsgExitDrops, "ipc.message_never_vanishes"),
        (Plant::MsgPosKeep, "ipc.pos_below_queue"),
        (Plant::MsgResend, "ipc.delivered_is_final"),
    ] {
        let v = convicted_by(message(plant).0).expect("solver");
        eprintln!("{plant:?}: convicted by {v:?}");
        assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
        mcovered.extend(v);
    }
    super::assert_plant_coverage(&message(Plant::None).0.props, &mcovered);
}

/// Diagnostic (ignored): the cost of each invariant conjunct's consecution on its own.
#[test]
#[ignore]
fn ipc_endpoint_consecution_cost_per_conjunct() {
    use crate::ind::blast::Unroller;
    use synthyrion_vsat::{Answer, Solver};
    use std::time::Instant;
    let (m, _) = endpoint(Plant::None);
    for (i, &cand) in m.cands.iter().enumerate() {
        let mut u = Unroller::new(&m.sys);
        for &c in &m.cands {
            u.assert_true(c, 0);
        }
        u.assert_trans(m.sys.trans, 0);
        u.assert_false(cand, 1);
        let cnf = u.cnf();
        let mut s = Solver::new(cnf.nvars);
        for c in &cnf.clauses {
            s.add_clause(c);
        }
        let t0 = Instant::now();
        let r = s.solve_certified();
        let v = match r.answer {
            Answer::Unsat => "UNSAT",
            Answer::Sat(_) => "SAT",
            Answer::Unknown { .. } => "UNKNOWN",
        };
        eprintln!("conjunct {i}: {v} ({} lemmas) in {} ms", r.proof.len(), t0.elapsed().as_millis());
    }
}

#[test]
#[ignore]
fn ipc_endpoint_consecution_cost() {
    super::diag_consecution(&endpoint(Plant::None).0, 100_000);
}
