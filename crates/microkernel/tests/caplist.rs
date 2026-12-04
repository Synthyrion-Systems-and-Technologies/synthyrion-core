// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE RECEIVED CAPABILITY LIST IS FIXED, AND ITS UNUSED PLACES ARE NEVER READ** (F29). `CapList` holds at most `MAX_XFER_CAPS` (the per-message limit `check_xfer` already enforces);
//! a longer list is the typed error `CapListFull`, never a truncation; the places past the length hold the inert filler and the list never hands one out.
//! Planted faults: `plant_f29_caplist_truncates` (a longer list is cut to the capacity and accepted) turns `a_list_longer_than_the_per_message_limit_is_a_typed_error` RED;
//! `plant_f29_caplist_exposes_filler` (the whole array is exposed) turns `the_unused_places_are_never_read_past_the_length` RED.
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use
use synthyrion_abi::SysResult;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{CapList, CapListFull, CallResult, Kernel, Received, MAX_XFER_CAPS};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

#[test]
fn a_list_longer_than_the_per_message_limit_is_a_typed_error() {
    let k = kernel();
    let c = k.sealed_endpoint_cap(1, Rights::WRITE);
    let full = vec![c; MAX_XFER_CAPS];
    assert_eq!(CapList::from_slice(&full).map(|l| l.len()), Ok(MAX_XFER_CAPS), "exactly the per-message limit fits");
    let over = vec![c; MAX_XFER_CAPS + 1];
    assert_eq!(CapList::from_slice(&over), Err(CapListFull), "one more is refused, not cut");
    let mut l = CapList::from_slice(&full).unwrap_or_default();
    assert_eq!(l.push(c), Err(CapListFull), "a full list refuses a push");
    assert_eq!(l.len(), MAX_XFER_CAPS);
}

#[test]
fn the_unused_places_are_never_read_past_the_length() {
    let k = kernel();
    let c = k.sealed_endpoint_cap(1, Rights::WRITE);
    let l = CapList::from_slice(&[c]).unwrap_or_default();
    assert_eq!(l.len(), 1);
    assert_eq!(l.as_slice().len(), 1, "the slice is as long as the list, not as long as the array");
    assert_eq!(l.iter().count(), 1);
    assert!(l.nth(1).is_none(), "the first unused place is not handed out");
    assert!(l.nth(MAX_XFER_CAPS).is_none(), "a place past the array is not handed out");
    assert!(CapList::EMPTY.is_empty() && CapList::EMPTY.as_slice().is_empty());
}

#[test]
fn the_inert_filler_cannot_be_pushed_as_a_capability() {
    let mut l = CapList::EMPTY;
    assert_eq!(l.push(synthyrion_capauth::SealedCap::FILLER), Err(CapListFull), "the filler is not a capability");
    assert!(l.is_empty());
}

/// Receiving a message and a call result carries the full per-message limit through the fixed list, in order.
#[test]
fn a_received_message_and_a_call_result_carry_the_per_message_limit_in_order() {
    let mut k = kernel();
    let (a, b, c, d, e) = (k.spawn(), k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let caps = [k.sealed_endpoint_cap(c, Rights::WRITE), k.sealed_endpoint_cap(d, Rights::WRITE), k.sealed_endpoint_cap(e, Rights::WRITE)];
    let grant = |k: &Kernel, to: u64| k.sealed_endpoint_cap(to, Rights::WRITE.union(Rights::GRANT));
    assert_eq!(k.send_caps(a, &grant(&k, b), 1, &caps), SysResult::Ok(0));
    let rd = k.sealed_endpoint_cap(b, Rights::READ);
    assert_eq!(k.receive(b, &rd), Ok(Received::Msg { from: a, msg: 1, caps: caps.into() }));
    // a call answered with the full list
    assert_eq!(k.call(a, &grant(&k, b), 2, &[]), SysResult::Ok(0));
    let Ok(Received::Call { reply, .. }) = k.receive(b, &rd) else { panic!("expected the call") };
    assert_eq!(k.reply(b, &reply, 3, &caps), SysResult::Ok(0));
    assert_eq!(k.take_call_result(a), Some(CallResult::Replied { msg: 3, caps: caps.into() }));
    let _ = ObjKind::Memory;
}
