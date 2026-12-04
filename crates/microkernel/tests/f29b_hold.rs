// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29B (PREEMPTIBLE-LONG-OPS-1), ept_map_frame plan unit H: the frames freed while a shootdown is pending are HELD; completing the shootdown releases AT MOST `HOLD_RELEASE_STEP` of them per call
//! (the rest stay held, the safe state, and go with the next completed shootdown), so the release is a counted loop and not a scan of everything ever held. Plant `plant_f29b_hold_release_unbounded`.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, TlbInval, HOLD_RELEASE_STEP};

const V0: u64 = 0x5000_0000;
const PAGE: u64 = 4096;
const RA: u64 = 0xA000_0000;

fn map_anon(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, PAGE, 0, 0] })
}
fn unmap(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}
fn finish(k: &mut Kernel) -> usize {
    let mut buf = [TlbInval::default(); 16];
    let plan = k.tlb_shootdown_begin(0, &mut buf).expect("begin");
    k.tlb_shootdown_complete(plan.ticket).expect("complete")
}

#[test]
fn a_completed_shootdown_releases_at_most_the_step_and_the_rest_wait_for_the_next() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.f29b.hold.test1synt.microkernel.f29b.hold.test1");
    let ut = k.create_root_untyped(64).expect("region");
    let anchor = k.retype(&ut, synthyrion_caps_retype(), 1).expect("anchor")[0];
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert!(k.place_authorized(&sb, t, RA).is_ok());
    assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    let n = HOLD_RELEASE_STEP + 5;
    for i in 0..n as u64 {
        assert!(matches!(map_anon(&mut k, t, V0 + i * PAGE), SysResult::Ok(_)), "page {i}");
    }
    assert_eq!(k.smp_tlb_enable(1), Ok(()));
    for i in 0..n as u64 {
        assert_eq!(unmap(&mut k, t, V0 + i * PAGE), SysResult::Ok(PAGE), "unmap {i}");
    }
    assert_eq!(k.tlb_held_frames(), n, "every freed frame is held");
    assert_eq!(finish(&mut k), HOLD_RELEASE_STEP, "one completed shootdown releases at most the step");
    assert_eq!(k.tlb_held_frames(), 5, "the rest stay held");
    assert_eq!(finish(&mut k), 5, "and the next completed shootdown releases them");
    assert_eq!(k.tlb_held_frames(), 0);
}

fn synthyrion_caps_retype() -> microkernel::RetypeKind {
    microkernel::RetypeKind::Frame
}

/// **SMP tracking switches on once, and a second enable is refused.** RETIRED with HEAP-UC unit 1 (reason: the test it replaces, `a_failed_hold_reserve_is_exhausted_and_switches_nothing_on`, injected a refused
/// `try_reserve` of the hold LIST at enable and checked that a failed reserve leaves tracking off; the hold list is gone (the held frames are an intrusive queue through columns sized once with the arena,
/// `framelink.rs`), so enable reserves nothing for them and the refusal path it tested no longer exists; the plant `plant_f29b_enable_before_reserve` and the `fault_injection` hook went with it).
/// What still holds, and is asserted here: the enable succeeds with no frame held, and a second enable is `Invalid`. That enabling allocates nothing for the held frames is
/// `tests/frame_links_uc2.rs::enabling_smp_tracking_reserves_nothing_for_the_held_frames`.
#[test]
fn smp_tracking_switches_on_once() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.f29b.hold.test2synt.microkernel.f29b.hold.test2");
    assert_eq!(k.smp_tlb_enable(2), Ok(()));
    assert_eq!(k.tlb_held_frames(), 0);
    assert_eq!(k.smp_tlb_enable(2), Err(microkernel::ObjError::Invalid), "a second enable is refused");
}
