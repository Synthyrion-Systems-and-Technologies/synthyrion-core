// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SMP in the model (B15 / F23), the REPLAY row: every serial operation order the multi-core big-lock model (`synthyrion_kmath::smp`) produced, over its whole stated domain, is run on the
//! REAL `Kernel` -- from this crate, so an edit to the dispatcher stales the row. Every result and every intermediate abstract state must equal the model's step.
//!
//! Why this closes the multi-core claim at the bounds stated in `synthyrion_kmath::smp`: with the lock discipline every execution of the model IS a serial execution (invariant I2); the
//! real kernel, run in that serial order, does what the model's single-core step does. So the multi-core system refines the single-core model over the stated cores / script lengths.
#![forbid(unsafe_code)]

mod kmath_admit;
#[path = "common/shard.rs"]
mod shard;
use synthyrion_appreg::KernelAdmit;
use kmath_admit::first_party;

use synthyrion_kmath::ipcref::{ipc_replay, ipc_replay_reference, ipc_step};
use synthyrion_kmath::smp::{initial_state, prove_smp, serial_orders, Checks, Discipline, SmpOutcome, Terminal};
use microkernel::Kernel;

const SECRET: [u8; 64] = *b"synt.kmath.smp.replay.secret.001synt.kmath.smp.replay.secret.001";

fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(first_party(), 1)
}

/// **Row (SMP replay)** -- each serial order of the big-lock model replays on the real kernel result-for-result and state-for-state.
/// SUITE-SPEED-5: the orders are independent, so they are cut into disjoint shards over every core (`common/shard.rs`: count and index-sum union proof, first failure stops all),
/// each replayed on a minimal-arena kernel (`ipc_replay` asserts every replay touches no frame); `the_sharded_replay_equals_the_serial_default_arena_replay` pins that this changes nothing.
#[test]
fn every_serial_order_of_the_big_lock_model_is_what_the_real_kernel_does() {
    let outcome = prove_smp(Discipline::Correct, Checks { mutual_exclusion: true });
    let SmpOutcome::Holds { cases, states, .. } = &outcome else { panic!("the model itself failed: {outcome:?}") };
    let orders = serial_orders(&outcome);
    assert!(orders.len() > 5_000, "{} serial orders", orders.len());
    let tallies = shard::sharded_items::<_, usize>(orders, shard::all_cores(), |_, t, steps| {
        let (init, real) = ipc_replay(SECRET, unconfined, &t.ops);
        assert_eq!(init, initial_state(3), "the real kernel's initial abstract state is not the model's");
        let mut m = initial_state(3);
        assert_eq!(real.len(), t.ops.len());
        for (i, op) in t.ops.iter().enumerate() {
            let (want, next) = ipc_step(&m, *op).expect("a model step");
            let (got, state) = &real[i];
            assert_eq!(*got, want, "op {i} {op:?} of {:?}: the real kernel returned {got:?}, the model {want:?}", t.ops);
            assert_eq!(*got, t.results[i], "the multi-core model committed a different result than the serial one");
            assert_eq!(*state, next, "op {i} {op:?} of {:?}: the real kernel's state differs from the model's", t.ops);
            m = next;
            *steps += 1;
        }
        assert_eq!(m, t.final_state, "the multi-core model's final state is not the serial one");
    });
    let steps: usize = tallies.iter().sum();
    eprintln!("SMP replay: {cases} script combinations, {states} model states, {} serial orders replayed on the real kernel ({steps} operations)", orders.len());
}

/// The replay can fail: run the real kernel on an order whose first two operations are SWAPPED and it must disagree with what the model recorded for the original order,
/// order of the set -- otherwise the replay above would not notice a wrong commit order.
#[test]
fn a_swapped_commit_order_is_caught_by_the_replay() {
    let outcome = prove_smp(Discipline::Correct, Checks { mutual_exclusion: true });
    let picked: Vec<&Terminal> = serial_orders(&outcome).iter().filter(|t| t.ops.len() >= 2).take(20_000).collect();
    let tallies = shard::sharded_items::<_, (usize, usize)>(&picked, shard::all_cores(), |_, t, tally| {
        let mut swapped = t.ops.clone();
        swapped.swap(0, 1);
        let (_, real) = ipc_replay(SECRET, unconfined, &swapped);
        tally.0 += 1;
        if real.iter().map(|r| r.0).collect::<Vec<_>>() != t.results {
            tally.1 += 1;
        }
    });
    let (checked, caught) = tallies.iter().fold((0usize, 0usize), |a, t| (a.0 + t.0, a.1 + t.1));
    assert!(checked > 1_000 && caught > 0, "checked {checked}, caught {caught}: the replay would not notice a wrong commit order");
    eprintln!("a swapped commit order changed the real kernel's answers in {caught} of {checked} orders");
}

/// **SUITE-SPEED-5: the sharded lean-arena replay equals the serial default-arena replay, order for order.** The first 2,000 serial orders are replayed twice: one at a time on the
/// DEFAULT model arena (`ipc_replay_reference`, the replay exactly as it was) and sharded over 8 threads on the minimal arena (`ipc_replay`); every `(initial state, [(result,
/// state)])` must be equal, in order. Planted fault: a shard boundary that drops or repeats an order is refused by `sharded_items` (count and index sum) by name; a lean arena that
/// changed an answer fails the equality.
#[test]
fn the_sharded_replay_equals_the_serial_default_arena_replay() {
    let outcome = prove_smp(Discipline::Correct, Checks { mutual_exclusion: true });
    let orders: Vec<&Terminal> = serial_orders(&outcome).iter().take(2_000).collect();
    assert_eq!(orders.len(), 2_000);
    let serial: Vec<_> = orders.iter().map(|t| ipc_replay_reference(SECRET, unconfined, &t.ops)).collect();
    let tallies = shard::sharded_items::<_, Vec<(usize, _)>>(&orders, 8, |i, t, tally| tally.push((i, ipc_replay(SECRET, unconfined, &t.ops))));
    let mut sharded: Vec<(usize, _)> = tallies.into_iter().flatten().collect();
    sharded.sort_by_key(|(i, _)| *i);
    assert_eq!(sharded.len(), serial.len());
    for ((i, got), want) in sharded.iter().zip(&serial) {
        assert_eq!(got, want, "order {i}: the sharded lean replay differs from the serial default-arena replay");
    }
}
