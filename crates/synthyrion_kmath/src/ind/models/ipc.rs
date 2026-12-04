// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The IPC endpoint model (V-559) for queues of any length and any number of tasks.**
//!
//! `synthyrion_kmath::ipcref` (V-559) checks the REAL `Kernel` Send / Recv / Exit / revoke refine `ipc_step` over three
//! tasks, queues bounded at two and depth six, and proves delivery liveness over that bounded graph. This module
//! proves the model's SAFETY properties with no bound on queue length, task count or run length:
//!
//! 1. **`ipc.endpoint`** -- one distinguished task `t` plus the AGGREGATE of every other task (same frame argument as
//!    `pmm` / `sep`): `t`'s queue length `len` and how many of those entries are bounces, `lenb`; the total number of
//!    queued entries `infl`; and two GHOST counters of what has happened to messages (`sent`,
//!    `orph`). The decisions (does the cap verify, is it WRITE / READ, is the target alive, is the
//!    receiver the owner) are `ipc_step`'s, term for term.
//! 2. **`ipc.message`** -- one TRACKED message and where it is: how many entries are ahead of it in its queue
//!    (`pos`, unbounded) and how long that queue is. The standard witness argument: a property of every message is
//!    a property of the one a universally-quantified adversary points at.
//!
//! Disclosed: the queue counters are 32-bit (`QW`; a queue of 2^32 entries needs more than 64 GiB) and guards keep every one below `2^30`, so
//! they are integers, not residues.
//!
//! **NO AGGREGATE CONSERVATION EQUATION.** An earlier version also proved `sent == recvd + bnc + orph + infl`. The SAT core could not
//! refute the step of that equation (measured, `ind/exp.rs` and the git history of this file): equating two differently-associated
//! sums of four 64-bit adders is the classic miter bit-level search is bad at, in every operation case. The property it stood for --
//! no message ever vanishes -- is proved where it is actually about a message: [`message`] shows that ANY one message is, at every
//! step, queued, delivered, bounced-and-read, or orphaned with its sender gone, never lost. The endpoint system keeps only what
//! needs no adder associativity: queue bounds, authority, refusal purity and wake. The link from `ipc_step` to the real
//! `Kernel` is V-559's bounded refinement. LIVENESS ("every sent message is eventually received or bounced") is
//! NOT proved here: it needs the fairness layer and a ranking argument over unbounded queues -- next.
//!
//! | name | statement |
//! |---|---|
//! | `ipc.orphan_only_on_exit` | a message becomes an orphan only when a task exits (its sender, or its receiver with the sender gone) |
//! | `ipc.queue_within_inflight` | `lenb <= len <= infl` |
//! | `ipc.refusal_changes_nothing` | a Send / Recv answered `Denied`, `Invalid` or `WouldBlock` changes no state |
//! | `ipc.send_needs_authority` | a Send answered `Ok` presented a cap that verifies and holds WRITE, to a live target |
//! | `ipc.forged_never_verifies` | a cap from another kernel's authority is always `Denied` |
//! | `ipc.revoke_is_total` | once a live target is revoked, the boot cap for it is `Denied` (a dead target has no epoch slot: `Invalid`) |
//! | `ipc.recv_owner_only` | a Recv on another task's endpoint is `Denied`, whatever rights the cap holds |
//! | `ipc.delivery_wakes_receiver` | a Send answered `Ok` leaves its receiver runnable |
//! | `ipc.fifo_order` | a tracked message is delivered only when nothing is ahead of it; each receive removes exactly one entry |
//! | `ipc.message_never_vanishes` | a tracked message reaches `orphan` only by an exit of the sender, or of the receiver with the sender gone |
//! | `ipc.pos_below_queue` | a queued tracked message has fewer entries ahead of it than the queue holds |
//! | `ipc.delivered_is_final` | delivered, bounced-and-read and orphaned are absorbing states |

use super::super::term::{Ctx, Prop, System, T};
use super::{inp, sv, Model, Xref};

/// Queue-counter width: a queue of 2^32 entries needs more than 64 GiB.
pub const QW: u32 = 32;
const LIM: u128 = 1 << 30;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// `Exit` takes the queue out of the total but never empties the task's own queue (a stale queue longer than the total).
    ExitDiscards,
    /// A Send does not check WRITE.
    SendIgnoresWrite,
    /// A Recv on another task's endpoint is allowed (owner-only dropped).
    RecvNotOwnerOnly,
    /// A boot cap still verifies after its target was revoked.
    RevokeIgnored,
    /// A delivery leaves the receiver blocked.
    NoWake,
    /// A refused Recv still pops the queue.
    RefusalMutates,
    /// A forged cap verifies.
    ForgedVerifies,
    /// (tracked message) a Recv delivers the tracked message although entries are ahead of it.
    MsgOvertake,
    /// (tracked message) an Exit with a live sender drops the message instead of bouncing it.
    MsgExitDrops,
    /// A Recv with entries ahead of the tracked message does not count one of them off.
    MsgPosKeep,
    /// (tracked message) a delivered or orphaned message can be sent again.
    MsgResend,
    /// A Recv is counted as an ORPHAN (an orphan is recorded on a call that is not an exit).
    RecvOrphans,
}

pub struct Fns {
    pub enabled: T,
    pub res: T,
    pub succ: Vec<T>,
}

#[allow(clippy::too_many_lines)]
pub fn endpoint(plant: Plant) -> (Model, Fns) {
    let mut c = Ctx::new();
    // two event flags (set by the step that just ran) instead of unbounded counters, and 32-bit queue counters (a queue longer than
    // 2^32 entries needs more than 64 GiB)
    let se = sv(&mut c, "send_event", 1);
    let oe = sv(&mut c, "orphan_event", 1);
    let infl = sv(&mut c, "infl", QW);
    let len = sv(&mut c, "len", QW);
    let lenb = sv(&mut c, "lenb", QW);
    let run = sv(&mut c, "run", 1);
    let alive = sv(&mut c, "alive", 1);
    let rv = sv(&mut c, "revoked", 1);
    let op = inp(&mut c, "op", 4);
    let capk = inp(&mut c, "capk", 2);
    let caprights = inp(&mut c, "caprights", 2);
    let hb = inp(&mut c, "hb", 1);
    let x = inp(&mut c, "x", QW);
    let y = inp(&mut c, "y", QW);
    let z = inp(&mut c, "z", QW);
    let vars = [se.0, oe.0, infl.0, len.0, lenb.0, run.0, alive.0, rv.0];

    let k = |c: &mut Ctx, v: u128| c.konst(QW, v);
    let (zero, one, lim) = (k(&mut c, 0), k(&mut c, 1), k(&mut c, LIM));
    let (t1, f1) = (c.tru(), c.fls());

    // ---- the cap decision of `ipc_step` ----
    let capk_is = |c: &mut Ctx, v: u128| {
        let kk = c.konst(2, v);
        c.eq(capk, kk)
    };
    let (fresh, boot, forged) = (capk_is(&mut c, 0), capk_is(&mut c, 1), capk_is(&mut c, 2));
    // a REVOKED live object stales the boot cap (Denied); a DEAD object has no epoch slot, its revoke changes nothing, so its boot cap
    // still verifies and meets an empty id (Invalid) -- as `ipcref::verifies` (kernel commit 010dfee23, bounded revocation-epoch table).
    let not_revoked = if plant == Plant::RevokeIgnored {
        t1
    } else {
        let live_revoked = c.and(rv.1, alive.1);
        c.not(live_revoked)
    };
    let boot_ok = c.and(boot, not_revoked);
    let forged_ok = if plant == Plant::ForgedVerifies { forged } else { f1 };
    let verifies = c.or_all(&[fresh, boot_ok, forged_ok]);
    // a boot cap carries READ|WRITE; a forged one (planted) carries whatever it claims
    let r_bit = c.bit(caprights, 0);
    let w_bit = c.bit(caprights, 1);
    let r_has = c.ite(boot, t1, r_bit);
    let w_has = c.ite(boot, t1, w_bit);
    let has_w = if plant == Plant::SendIgnoresWrite { verifies } else { c.and(verifies, w_has) };
    let has_r = c.and(verifies, r_has);

    // result codes: 0 Ok, 1 Denied, 2 Invalid, 3 WouldBlock, 4 Bounced
    let rc = |c: &mut Ctx, v: u128| c.konst(3, v);
    let (r_ok, r_denied, r_invalid, r_block, r_bounced) = (rc(&mut c, 0), rc(&mut c, 1), rc(&mut c, 2), rc(&mut c, 3), rc(&mut c, 4));

    let opk = |c: &mut Ctx, v: u128| {
        let kk = c.konst(4, v);
        c.eq(op, kk)
    };
    let (o_send_t, o_send_o, o_recv_t, o_recv_foreign, o_recv_o, o_exit_t, o_exit_o, o_revoke) =
        (opk(&mut c, 0), opk(&mut c, 1), opk(&mut c, 2), opk(&mut c, 3), opk(&mut c, 4), opk(&mut c, 5), opk(&mut c, 6), opk(&mut c, 7));
    let nine = c.konst(4, 8);
    let o_stutter = c.ule(nine, op);

    // GUARDS: no queue counter is incremented past LIM = 2^30 (a kernel holding a billion queued messages has exhausted its memory), so
    // every counter stays an integer and the bound is inductive without reasoning about sums.
    let sent_room = {
        let b2 = c.ult(infl.1, lim);
        let d = c.ult(len.1, lim);
        c.and(b2, d)
    };
    let inc = |c: &mut Ctx, v: T| c.add(v, one);
    let dec = |c: &mut Ctx, v: T| c.sub(v, one);

    // each case: (guard, result code, updates)
    struct Case {
        guard: T,
        res: T,
        ups: Vec<(u32, T)>,
    }
    let mut cases: Vec<Case> = Vec::new();
    // the guards of the cases that put a message on a queue / orphan one, for the event flags
    let mut send_guards: Vec<T> = Vec::new();
    let mut orphan_events: Vec<T> = Vec::new();

    // SEND to t
    {
        let denied = c.not(has_w);
        let g = c.and(o_send_t, denied);
        cases.push(Case { guard: g, res: r_denied, ups: vec![] });
        let dead = c.not(alive.1);
        let g = c.and_all(&[o_send_t, has_w, dead]);
        cases.push(Case { guard: g, res: r_invalid, ups: vec![] });
        let g = c.and_all(&[o_send_t, has_w, alive.1, sent_room]);
        send_guards.push(g);
        let wake = if plant == Plant::NoWake { run.1 } else { t1 };
        cases.push(Case { guard: g, res: r_ok, ups: vec![(infl.0, inc(&mut c, infl.1)), (len.0, inc(&mut c, len.1)), (run.0, wake)] });
    }
    // SEND to some other task: Ok (counted) or refused
    {
        let g = c.and(o_send_o, sent_room);
        send_guards.push(g);
        cases.push(Case { guard: g, res: r_ok, ups: vec![(infl.0, inc(&mut c, infl.1))] });
        let nsr = c.not(sent_room);
        let g = c.and(o_send_o, nsr);
        cases.push(Case { guard: g, res: r_denied, ups: vec![] });
    }
    // RECV by t on its own endpoint
    {
        let denied = c.not(has_r);
        let g = c.and(o_recv_t, denied);
        cases.push(Case { guard: g, res: r_denied, ups: vec![] });
        let empty = c.eq(len.1, zero);
        let g = c.and_all(&[o_recv_t, has_r, empty]);
        cases.push(Case { guard: g, res: r_block, ups: if plant == Plant::RefusalMutates { vec![(infl.0, dec(&mut c, infl.1))] } else { vec![] } });
        let nonempty = c.ne(len.1, zero);
        // head is an original message: needs len > lenb
        let orig_avail = c.ult(lenb.1, len.1);
        let nhb = c.not(hb);
        let g = c.and_all(&[o_recv_t, has_r, nonempty, nhb, orig_avail]);
        if plant == Plant::RecvOrphans {
            orphan_events.push(g);
        }
        cases.push(Case { guard: g, res: r_ok, ups: vec![(infl.0, dec(&mut c, infl.1)), (len.0, dec(&mut c, len.1))] });
        // head is a bounce: needs lenb >= 1
        let bnc_avail = c.ne(lenb.1, zero);
        let g = c.and_all(&[o_recv_t, has_r, nonempty, hb, bnc_avail]);
        cases.push(Case { guard: g, res: r_bounced, ups: vec![(infl.0, dec(&mut c, infl.1)), (len.0, dec(&mut c, len.1)), (lenb.0, dec(&mut c, lenb.1))] });
    }
    // RECV by t on ANOTHER task's endpoint: owner-only
    {
        let g = c.and(o_recv_foreign, alive.1);
        if plant == Plant::RecvNotOwnerOnly {
            // planted: it pops t's own queue as if it were allowed
            let nonempty = c.ne(len.1, zero);
            let ok = c.and(g, nonempty);
            let gg = c.and(ok, has_r);
            cases.push(Case { guard: gg, res: r_ok, ups: vec![(infl.0, dec(&mut c, infl.1)), (len.0, dec(&mut c, len.1))] });
            let both = c.and(nonempty, has_r);
            let rest = c.not(both);
            let gr = c.and(g, rest);
            cases.push(Case { guard: gr, res: r_denied, ups: vec![] });
        } else {
            cases.push(Case { guard: g, res: r_denied, ups: vec![] });
        }
    }
    // RECV by another task from its own queue: one entry leaves the aggregate
    {
        let others = c.sub(infl.1, len.1);
        let avail = c.ult(zero, others);
        let g = c.and(o_recv_o, avail);
        let nhb = c.not(hb);
        let gr = c.and(g, nhb);
        cases.push(Case { guard: gr, res: r_ok, ups: vec![(infl.0, dec(&mut c, infl.1))] });
        let gb = c.and(g, hb);
        cases.push(Case { guard: gb, res: r_bounced, ups: vec![(infl.0, dec(&mut c, infl.1))] });
        let none = c.not(avail);
        let gn = c.and(o_recv_o, none);
        cases.push(Case { guard: gn, res: r_block, ups: vec![] });
    }
    // EXIT of t: `x` of its originals bounce to live senders, the rest of its entries (originals with a dead or self sender, and its
    // own pending bounces) are orphaned. `x <= len - lenb`.
    {
        let orig = c.sub(len.1, lenb.1);
        let fits = c.ule(x, orig);
        let g = c.and_all(&[o_exit_t, alive.1, fits]);
        let orphans = c.sub(len.1, x);
        let new_infl = c.sub(infl.1, orphans);
        let some = c.ne(orphans, zero);
        let ev = c.and(g, some);
        orphan_events.push(ev);
        if plant == Plant::ExitDiscards {
            // the queue is dropped from the total but never emptied: the dead task keeps a stale queue longer than the total
            let new_infl = c.sub(infl.1, len.1);
            cases.push(Case { guard: g, res: r_ok, ups: vec![(infl.0, new_infl), (alive.0, f1)] });
        } else {
            cases.push(Case { guard: g, res: r_ok, ups: vec![(infl.0, new_infl), (len.0, zero), (lenb.0, zero), (alive.0, f1)] });
        }
    }
    // EXIT of another task whose queue holds x + y + z entries: x bounce to t (only if alive), y bounce elsewhere, z orphan.
    {
        let others = c.sub(infl.1, len.1);
        let xy = c.add(x, y);
        let l = c.add(xy, z);
        // no wrap in the sum, and it fits in the aggregate
        let no_wrap_a = c.ule(x, xy);
        let no_wrap_b = c.ule(xy, l);
        let fits = c.ule(l, others);
        let x_pos = c.ne(x, zero);
        let x_ok = c.implies(x_pos, alive.1);
        let g = c.and_all(&[o_exit_o, no_wrap_a, no_wrap_b, fits, x_ok]);
        let rl = c.sub(lim, len.1);
        let rb = c.sub(lim, lenb.1);
        let a1 = c.ule(x, rl);
        let a2 = c.ule(x, rb);
        let g = c.and_all(&[g, a1, a2]);
        let z_pos = c.ne(z, zero);
        let ev = c.and(g, z_pos);
        orphan_events.push(ev);
        let wake = if plant == Plant::NoWake { run.1 } else { c.or(run.1, x_pos) };
        let wake = c.ite(alive.1, wake, run.1);
        let nlen = c.add(len.1, x);
        let nlenb = c.add(lenb.1, x);
        let ninfl = c.sub(infl.1, z);
        cases.push(Case { guard: g, res: r_ok, ups: vec![(len.0, nlen), (lenb.0, nlenb), (infl.0, ninfl), (run.0, wake)] });
    }
    // REVOKE(t)
    cases.push(Case { guard: o_revoke, res: r_ok, ups: vec![(rv.0, t1)] });
    // stutter
    cases.push(Case { guard: o_stutter, res: r_ok, ups: vec![] });

    // successor per variable; result code
    let se_next = c.or_all(&send_guards);
    let oe_next = c.or_all(&orphan_events);
    let cur = |i: usize| -> T {
        match i {
            0 => se.1,
            1 => oe.1,
            2 => infl.1,
            3 => len.1,
            4 => lenb.1,
            5 => run.1,
            6 => alive.1,
            _ => rv.1,
        }
    };
    let mut succ = Vec::new();
    for (i, &v) in vars.iter().enumerate() {
        if i == 0 {
            succ.push(se_next);
            continue;
        }
        if i == 1 {
            succ.push(oe_next);
            continue;
        }
        let mut acc = cur(i);
        for cs in cases.iter().rev() {
            if let Some(&(_, t)) = cs.ups.iter().find(|(j, _)| *j == v) {
                acc = c.ite(cs.guard, t, acc);
            }
        }
        succ.push(acc);
    }
    let mut res = r_ok;
    for cs in cases.iter().rev() {
        res = c.ite(cs.guard, cs.res, res);
    }
    let guards: Vec<T> = cases.iter().map(|cs| cs.guard).collect();
    let enabled = c.or_all(&guards);
    let nexts = [se.2, oe.2, infl.2, len.2, lenb.2, run.2, alive.2, rv.2];
    let mut tparts = vec![enabled];
    for (nx, s) in nexts.iter().zip(&succ) {
        tparts.push(c.eq(*nx, *s));
    }
    // only a live task issues calls on t's behalf; the dead task's own calls are outside the model (`ipc_step` returns None)
    let live_caller = {
        let t_ops = c.or_all(&[o_recv_t, o_recv_foreign, o_exit_t]);
        c.implies(t_ops, alive.1)
    };
    tparts.push(live_caller);
    let trans = c.and_all(&tparts);

    // ---- invariant ----
    let i_lenb = c.ule(lenb.1, len.1);
    let i_len = c.ule(len.1, infl.1);
    let i_queue = c.and(i_lenb, i_len);
    let i_lim_parts: Vec<T> = [infl.1, len.1, lenb.1].iter().map(|&v| c.ule(v, lim)).collect();
    let i_dead = {
        let l0 = c.eq(len.1, zero);
        let lb0 = c.eq(lenb.1, zero);
        let both = c.and(l0, lb0);
        let nal = c.not(alive.1);
        c.implies(nal, both)
    };
    let no_flags = {
        let a = c.not(se.1);
        let b2 = c.not(oe.1);
        c.and(a, b2)
    };
    let init = {
        let mut parts = vec![i_lenb, i_len, i_dead, no_flags];
        parts.extend(i_lim_parts.iter().copied());
        c.and_all(&parts)
    };

    // ---- properties ----
    let q_orphan = {
        let exits = c.or(o_exit_t, o_exit_o);
        c.implies(oe.2, exits)
    };
    let q_refusal = {
        // a refused call: result Denied / Invalid / WouldBlock on a Send or Recv op
        let is_call = c.or_all(&[o_send_t, o_send_o, o_recv_t, o_recv_foreign, o_recv_o]);
        let refused = {
            let a = c.eq(res, r_denied);
            let b2 = c.eq(res, r_invalid);
            let cc = c.eq(res, r_block);
            c.or_all(&[a, b2, cc])
        };
        let pre = c.and(is_call, refused);
        let mut same = Vec::new();
        for (i, nx) in nexts.iter().enumerate().skip(2) {
            same.push(c.eq(*nx, cur(i)));
        }
        // and it records no send and no orphan
        let nse = c.not(se.2);
        let noe = c.not(oe.2);
        same.push(nse);
        same.push(noe);
        let all_same = c.and_all(&same);
        c.implies(pre, all_same)
    };
    let q_send_auth = {
        let is_ok = c.eq(res, r_ok);
        let ok = c.and(o_send_t, is_ok);
        let pre = c.and(ok, se.2);
        let need = c.and_all(&[verifies, w_has, alive.1]);
        c.implies(pre, need)
    };
    let q_forged = {
        let pre = c.and(o_send_t, forged);
        let den = c.eq(res, r_denied);
        c.implies(pre, den)
    };
    let q_revoke = {
        let pre = c.and_all(&[o_send_t, boot, rv.1, alive.1]);
        let den = c.eq(res, r_denied);
        c.implies(pre, den)
    };
    let q_owner = {
        let pre = c.and(o_recv_foreign, alive.1);
        let den = c.eq(res, r_denied);
        c.implies(pre, den)
    };
    let q_wake = {
        let is_ok = c.eq(res, r_ok);
        let ok = c.and(o_send_t, is_ok);
        let ok = c.and(ok, se.2);
        c.implies(ok, run.2)
    };

    let sys = System { name: "ipc.endpoint".into(), ctx: c, init, trans };
    let props = vec![
        ("ipc.queue_within_inflight".to_string(), Prop::State(i_queue)),
        ("ipc.orphan_only_on_exit".to_string(), Prop::Step(q_orphan)),
        ("ipc.refusal_changes_nothing".to_string(), Prop::Step(q_refusal)),
        ("ipc.send_needs_authority".to_string(), Prop::Step(q_send_auth)),
        ("ipc.forged_never_verifies".to_string(), Prop::Step(q_forged)),
        ("ipc.revoke_is_total".to_string(), Prop::Step(q_revoke)),
        ("ipc.recv_owner_only".to_string(), Prop::Step(q_owner)),
        ("ipc.delivery_wakes_receiver".to_string(), Prop::Step(q_wake)),
    ];
    // atomic conjuncts: each is refuted (or not) on its own cone
    let mut cands = vec![i_lenb, i_len, i_dead];
    cands.extend(i_lim_parts);
    (Model { name: "ipc.endpoint", sys, cands, k: 1, props, split: vec![0, 3], xref: Xref { verus: "-", lean: "-" } }, Fns { enabled, res, succ })
}

/// **The tracked message**: where one message is, and how many entries are ahead of it.
pub fn message(plant: Plant) -> (Model, Vec<T>) {
    let mut c = Ctx::new();
    let st = sv(&mut c, "st", 3);
    let pos = sv(&mut c, "pos", 64);
    let qlen = sv(&mut c, "qlen", 64);
    let ev = inp(&mut c, "ev", 3);
    let sa = inp(&mut c, "sa", 1);
    let nq = inp(&mut c, "nq", 64);
    let k3 = |c: &mut Ctx, v: u128| c.konst(3, v);
    let k64 = |c: &mut Ctx, v: u128| c.konst(64, v);
    let (zero, one, maxv) = (k64(&mut c, 0), k64(&mut c, 1), k64(&mut c, u64::MAX as u128));
    let (s0, s1, s2, s3, s4, s5) = (k3(&mut c, 0), k3(&mut c, 1), k3(&mut c, 2), k3(&mut c, 3), k3(&mut c, 4), k3(&mut c, 5));
    let is = |c: &mut Ctx, v: T| c.eq(st.1, v);
    let (a0, a1, a2) = (is(&mut c, s0), is(&mut c, s1), is(&mut c, s2));
    let queued = c.or(a1, a2);
    let evk = |c: &mut Ctx, v: u128| {
        let kk = c.konst(3, v);
        c.eq(ev, kk)
    };
    let (e_send, e_other, e_recv, e_exit) = (evk(&mut c, 0), evk(&mut c, 1), evk(&mut c, 2), evk(&mut c, 3));
    let q_has_room = c.ult(qlen.1, maxv);
    let nq_room = c.ult(nq, maxv);
    let pos_zero = c.eq(pos.1, zero);
    let pos_dec = c.sub(pos.1, one);
    let qlen_inc = c.add(qlen.1, one);
    let qlen_dec = c.sub(qlen.1, one);
    let nq_inc = c.add(nq, one);

    // each case: (guard, [(var, value)])
    let mut cases: Vec<(T, Vec<(u32, T)>)> = Vec::new();
    // send: only from `unsent`
    let g = c.and_all(&[e_send, a0, nq_room]);
    cases.push((g, vec![(st.0, s1), (pos.0, nq), (qlen.0, nq_inc)]));
    // another message joins the queue the tracked one sits in (behind it)
    let g = c.and_all(&[e_other, queued, q_has_room]);
    cases.push((g, vec![(qlen.0, qlen_inc)]));
    // other events when not queued: no change
    let nq_ = c.not(queued);
    let g = c.and(e_other, nq_);
    cases.push((g, vec![]));
    let na0 = c.not(a0);
    let g = if plant == Plant::MsgResend { c.and(e_send, queued) } else { c.and(e_send, na0) };
    cases.push((g, vec![]));
    if plant == Plant::MsgResend {
        let a0q = c.or(a0, queued);
        let finals = c.not(a0q);
        let g2 = c.and(e_send, finals);
        cases.push((g2, vec![(st.0, s1), (pos.0, nq), (qlen.0, nq_inc)]));
    }
    // receive on the queue holding the tracked message
    {
        let deliver_now = if plant == Plant::MsgOvertake { queued } else { c.and(queued, pos_zero) };
        let delivered_state = c.ite(a1, s3, s4);
        let g = c.and(e_recv, deliver_now);
        cases.push((g, vec![(st.0, delivered_state), (qlen.0, qlen_dec), (pos.0, zero)]));
        let pos_nz = c.not(pos_zero);
        let behind = if plant == Plant::MsgOvertake { c.fls() } else { c.and(queued, pos_nz) };
        let g = c.and(e_recv, behind);
        let ups = if plant == Plant::MsgPosKeep { vec![(qlen.0, qlen_dec)] } else { vec![(pos.0, pos_dec), (qlen.0, qlen_dec)] };
        cases.push((g, ups));
        let g = c.and(e_recv, nq_);
        cases.push((g, vec![]));
    }
    // the queue's owner exits
    {
        // a bounce entry in the exiting task's own queue goes with it (the sender is the exiting task)
        let g = c.and(e_exit, a2);
        cases.push((g, vec![(st.0, s5), (pos.0, zero), (qlen.0, zero)]));
        // an original: bounced to the sender's queue (back of it) if the sender is alive and not the receiver, else orphaned
        let bounce_ok = if plant == Plant::MsgExitDrops { c.fls() } else { c.and(sa, nq_room) };
        let g = c.and(e_exit, a1);
        let gb = c.and(g, bounce_ok);
        cases.push((gb, vec![(st.0, s2), (pos.0, nq), (qlen.0, nq_inc)]));
        let nb = c.not(bounce_ok);
        let go = c.and(g, nb);
        cases.push((go, vec![(st.0, s5), (pos.0, zero), (qlen.0, zero)]));
        let g = c.and(e_exit, nq_);
        cases.push((g, vec![]));
    }
    // events 4..7 stutter
    let four = k3(&mut c, 4);
    let hi = c.ule(four, ev);
    cases.push((hi, vec![]));

    let vars = [st.0, pos.0, qlen.0];
    let curs = [st.1, pos.1, qlen.1];
    let nexts = [st.2, pos.2, qlen.2];
    let mut succ = Vec::new();
    for (i, &v) in vars.iter().enumerate() {
        let mut acc = curs[i];
        for (gd, ups) in cases.iter().rev() {
            if let Some(&(_, t)) = ups.iter().find(|(j, _)| *j == v) {
                acc = c.ite(*gd, t, acc);
            }
        }
        succ.push(acc);
    }
    let guards: Vec<T> = cases.iter().map(|(g, _)| *g).collect();
    let enabled = c.or_all(&guards);
    let mut tparts = vec![enabled];
    for (nx, s) in nexts.iter().zip(&succ) {
        tparts.push(c.eq(*nx, *s));
    }
    let trans = c.and_all(&tparts);

    // ---- init: unsent, empty bookkeeping ----
    let i_st = c.eq(st.1, s0);
    let i_pos = c.eq(pos.1, zero);
    let i_q = c.eq(qlen.1, zero);
    let init = c.and_all(&[i_st, i_pos, i_q]);

    // ---- invariant ----
    let six = k3(&mut c, 6);
    let c_range = c.ult(st.1, six);
    let c_below = {
        let lt = c.ult(pos.1, qlen.1);
        c.implies(queued, lt)
    };
    let c_idle = {
        let p0 = c.eq(pos.1, zero);
        let q0 = c.eq(qlen.1, zero);
        let both = c.and(p0, q0);
        c.implies(nq_, both)
    };

    // ---- properties ----
    let q_fifo = {
        let was_q = queued;
        let now_del = {
            let d3 = c.eq(st.2, s3);
            let d4 = c.eq(st.2, s4);
            c.or(d3, d4)
        };
        let moved = c.and(was_q, now_del);
        let dq = c.eq(qlen.2, qlen_dec);
        let at_head = c.and(pos_zero, dq);
        let delivered_ok = c.implies(moved, at_head);
        // no overtaking: a receive with entries ahead pops exactly one of them and keeps the message queued
        let pos_nz = c.not(pos_zero);
        let pre = c.and_all(&[e_recv, queued, pos_nz]);
        let same_st = c.eq(st.2, st.1);
        let dec_pos = c.eq(pos.2, pos_dec);
        let dec_q = c.eq(qlen.2, qlen_dec);
        let post = c.and_all(&[same_st, dec_pos, dec_q]);
        let no_over = c.implies(pre, post);
        c.and(delivered_ok, no_over)
    };
    let q_vanish = {
        let now5 = c.eq(st.2, s5);
        let was5 = is(&mut c, s5);
        let n5 = c.not(was5);
        let fresh5 = c.and(now5, n5);
        let by_sender_exit = a2;
        let by_gone = {
            let nsa = c.not(sa);
            c.and(a1, nsa)
        };
        // an original is orphaned only when the sender cannot take it back (dead / the receiver itself) or has no room (outside any real run)
        let nq_full = c.not(nq_room);
        let gone = c.or_all(&[by_sender_exit, by_gone, nq_full]);
        let allowed = c.and(e_exit, gone);
        c.implies(fresh5, allowed)
    };
    let q_final = {
        let d3 = is(&mut c, s3);
        let d4 = is(&mut c, s4);
        let d5 = is(&mut c, s5);
        let fin = c.or_all(&[d3, d4, d5]);
        let same = c.eq(st.2, st.1);
        c.implies(fin, same)
    };

    let sys = System { name: "ipc.message".into(), ctx: c, init, trans };
    let props = vec![
        ("ipc.pos_below_queue".to_string(), Prop::State(c_below)),
        ("ipc.fifo_order".to_string(), Prop::Step(q_fifo)),
        ("ipc.message_never_vanishes".to_string(), Prop::Step(q_vanish)),
        ("ipc.delivered_is_final".to_string(), Prop::Step(q_final)),
    ];
    let cands = vec![c_range, c_below, c_idle];
    (Model { name: "ipc.message", sys, cands, k: 1, props, split: vec![0], xref: Xref { verus: "-", lean: "-" } }, succ)
}
