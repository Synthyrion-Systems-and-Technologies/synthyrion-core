// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R13 (SEL4-CASCADE-KEEP-1): a destruction call finishes every cascade that fits in its budget: the destroy of a unit runs OUTSIDE the cheap loop, but the call goes on to the next round** (lane F29-CAP, 2026-11-29).
//! `drain` is `DESTROYS_PER_CALL` rounds of one counted cheap loop plus one `dq_run_destroy`. Two frame objects are queued for destruction directly (their capabilities are not deleted: only the COUNT of destroys per call is under test):
//! `destroy_step(10)` destroys both and answers `Done` in ONE call, as the pre-R13 `drain` did (the contract `sel4_equiv` encodes: when the call that started a cascade returns, a cascade within its budget is done).
//! Plant `plant_drain_one_destroy` (the call stops after its first destroy): the first call answers `More`, so the test goes RED.
use crate::{BootDevice, Kernel, RetypeKind, RevokeStep, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};
use synthyrion_caps::Rights;

const D: u8 = 6;

#[allow(deprecated)]
fn world() -> (Kernel, u64, usize) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.onedestroy.tst1synt.microkernel.onedestroy.tst1");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    (k, rt.info.root_task, rt.info.first_free)
}

#[cfg(feature = "fault_injection")]
#[test]
fn a_destruction_call_finishes_every_cascade_that_fits_in_its_budget() {
    let (mut k, t, at) = world();
    assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, 2, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    // two frame objects, queued for destruction directly (their capabilities are not deleted: only the COUNT of destroys per call is under test)
    let objs: Vec<u64> = (0..2).map(|i| k.cs_lookup(t, (at + i) as u64, D).unwrap().expect("a frame capability").object).collect();
    for o in &objs {
        k.queue_expand(*o);
    }
    let queued = k.pending_destruction();
    assert_eq!(queued, 2, "two roots are queued (the test is not vacuous)");
    // ONE call: both roots destroyed (budget 10 covers the cascade), then Done
    assert!(matches!(k.destroy_step(10), Ok(RevokeStep::Done { .. })), "one call finishes a cascade that fits in its budget");
    assert_eq!(k.pending_destruction(), 0);
}
