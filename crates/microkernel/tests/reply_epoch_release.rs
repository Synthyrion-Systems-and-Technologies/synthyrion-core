// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A REPLY OBJECT'S EPOCH SLOT IS FREED WHEN THE REPLY IS CONSUMED** (found 2026-10-30 by the F27a Linux guest: the VMM answers every VM-exit with a reply, and after exactly `EPOCH_CAP` =
//! 20,808 of them every further reply was `Denied` and the guest stopped). Each call or fault report mints a reply capability over a fresh reply id, which reserves a slot in the bounded
//! revocation-epoch table (`epochs.rs`); `reply`, the fast reply route and the death of a receiver removed the reply SLOT but never released the EPOCH slot, so the table filled and every
//! mint after it returned a capability that can never verify. A server could answer only 20,808 calls in the life of a boot. Host evidence; plant: see
//! `90_support/parity/sel4test/plants_reply_epoch.py` (each of the three consuming paths with its release removed).
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Kernel, Received};

fn call_and_answer(k: &mut Kernel, a: u64, b: u64) -> SysResult {
    let ep_b = k.sealed_endpoint_cap(b, Rights::WRITE);
    assert_eq!(k.call(a, &ep_b, 7, &[]), SysResult::Ok(0));
    let rx = k.sealed_endpoint_cap(b, Rights::READ);
    let Ok(Received::Call { reply, .. }) = k.receive(b, &rx) else { panic!("the call was not received") };
    k.reply(b, &reply, 8, &[])
}

/// **More replies than the epoch table has slots all succeed**: 25,000 call / reply exchanges (the table holds 20,808).
#[test]
fn a_server_can_answer_more_calls_than_the_epoch_table_has_slots() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.reply.epoch.001synt.microkernel.reply.epoch.001");
    let (a, b) = (k.spawn(), k.spawn());
    for i in 0..25_000u32 {
        let r = call_and_answer(&mut k, a, b);
        assert_eq!(r, SysResult::Ok(0), "reply {i} was refused: the reply objects leaked their epoch slots");
        let _ = k.take_call_result(a);
    }
}

/// **A consumed reply capability is dead**: answering twice with the same capability is refused (the slot is gone, and the capability no longer verifies once its epoch was released).
#[test]
fn a_reply_capability_answers_once() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.reply.epoch.002synt.microkernel.reply.epoch.002");
    let (a, b) = (k.spawn(), k.spawn());
    let ep_b = k.sealed_endpoint_cap(b, Rights::WRITE);
    assert_eq!(k.call(a, &ep_b, 7, &[]), SysResult::Ok(0));
    let rx = k.sealed_endpoint_cap(b, Rights::READ);
    let Ok(Received::Call { reply, .. }) = k.receive(b, &rx) else { panic!("not received") };
    assert_eq!(k.reply(b, &reply, 8, &[]), SysResult::Ok(0));
    assert_ne!(k.reply(b, &reply, 9, &[]), SysResult::Ok(0), "a reply capability is one-shot");
}
