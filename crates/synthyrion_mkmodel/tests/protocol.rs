// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Exhaustive exploration of the multikernel protocol model. The designed protocol must satisfy every invariant in EVERY reachable state; each seeded bug
//! (the plants) must produce a counter-example, and the test prints the trace so the failure is read, not just counted.
#![forbid(unsafe_code)]
use synthyrion_mkmodel::*;

#[test]
fn the_designed_protocol_keeps_every_invariant_in_every_reachable_state() {
    match explore(Bug::None) {
        Ok(r) => {
            println!("MKMODEL OK: {} reachable states, N={} R={} ring depth K={} epochs 0..={} (bounded; not an unbounded claim)", r.states, r.n, r.r, r.k, r.emax);
            assert!(r.states > 1000, "the exploration must be non-trivial, saw {}", r.states);
        }
        Err(c) => panic!("violation under the designed protocol: {} after {:?}", c.what, c.trace),
    }
}

fn convicted(bug: Bug, expect: &str) {
    match explore(bug) {
        Ok(r) => panic!("PLANT {:?} was NOT convicted over {} states: the model cannot fail on this property", bug, r.states),
        Err(c) => {
            println!("PLANT {:?} convicted after {} states: {} via {:?}", bug, c.states_visited, c.what, c.trace);
            assert!(c.what.starts_with(expect), "wrong violation: {} (wanted {})", c.what, expect);
            assert!(!c.trace.is_empty());
        }
    }
}

#[test]
fn a_commit_without_the_compare_and_set_makes_two_owners() {
    convicted(Bug::NoCas, "I"); // the double commit shows first as I2 (the table no longer records what the first owner holds); I3 would follow
}
#[test]
fn an_overwriting_ring_loses_messages() {
    convicted(Bug::Overwrite, "D1");
}
#[test]
fn reclaiming_a_live_owners_resource_is_caught() {
    convicted(Bug::ReclaimLive, "I");
}
