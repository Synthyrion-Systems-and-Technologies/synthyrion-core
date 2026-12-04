// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests for `flow`. The first is the row's proof test.
#![allow(deprecated)]
use super::*;

/// **THE ROW'S PROOF TEST.** Over all 4096 grant policies the four flow rules hold. The planted fault
/// (the sealed authority gate no longer checks `verify`) lets a revoked capability move a message, which
/// this sweep refutes.
#[test]
fn messages_flow_only_along_live_granted_write_capabilities() {
    match prove_capability_flow() {
        FlowProof::Proven { policies, sends } => {
            assert_eq!(policies, 4096);
            assert!(sends > 100_000, "only {sends} sends attempted — smaller than the domain claimed");
        }
        other => panic!("expected the capability flow rules to hold over every policy: {other:?}"),
    }
}

/// A cap minted for one task never moves a message to another: the destination is the cap's object.
#[test]
fn the_destination_is_the_capability_object_not_the_callers_choice() {
    let mut k = Kernel::new();
    let a = k.spawn();
    let b = k.spawn();
    let c = k.spawn();
    let to_b = k.sealed_endpoint_cap(b, Rights::WRITE);
    assert_eq!(send(&mut k, a, to_b, 42), SysResult::Ok(0));
    assert_eq!(drain(&mut k, b), vec![42]);
    assert!(drain(&mut k, c).is_empty());
}

/// A cap from a DIFFERENT authority (another kernel's secret) is refused — forgery does not flow.
#[test]
fn a_foreign_authority_cap_does_not_flow() {
    let mut k = Kernel::with_secret([7; 64]);
    let a = k.spawn();
    let b = k.spawn();
    let other = Kernel::with_secret([9; 64]);
    let forged = other.sealed_endpoint_cap(b, Rights::WRITE);
    assert_eq!(send(&mut k, a, forged, 1), SysResult::Denied);
    assert!(drain(&mut k, b).is_empty());
}
