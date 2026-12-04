// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F28a U5 (ROWS lane): the kernel gate's driver report rows 150 `driver_report` and 151 `driver_report_read`. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_driver --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{gate_st as st, BootDevice, GateCall, Kernel, UserMem, DRIVER_REPORT_SLOTS};

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

/// A booted kernel whose root task holds two Device capabilities: slot `rw` (read | write) and slot `ro` (read only), plus its own Task capability at slot 1.
fn world() -> (Kernel, u64, u64, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.f28a.u5.driver.synt.microkernel.f28a.u5.driver.");
    let devs = [BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }, BootDevice { object: 0x60, rights: Rights::READ }];
    let rt = k.boot_root_task(&[8], &devs, 6).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("the root CSpace");
    let (rw, ro) = (rt.info.devices[0].slot as u64, rt.info.devices[1].slot as u64);
    (k, rt.info.root_task, rw, ro)
}

fn call(k: &mut Kernel, root: u64, sel: u64, cptr: u64, depth: u64, a0: u64, a1: u64) -> (u64, u64) {
    let g = k.kernel_gate(root, GateCall { selector: sel, cptr, depth, args: [a0, a1, 0, 0] }, &mut NoMem);
    (g.status, g.value)
}

/// **A driver's word is stored and read back; a slot nobody wrote reads `u64::MAX`.** Planted fault `plant_gate_driver_dropped`: the rows fall through to NOT_WIRED -> RED.
#[test]
fn a_reported_word_reads_back_and_an_unwritten_slot_is_u64_max() {
    let (mut k, root, rw, _) = world();
    assert_eq!(call(&mut k, root, 151, rw, 6, 3, 0), (st::OK, u64::MAX), "nothing was stored in slot 3");
    assert_eq!(call(&mut k, root, 150, rw, 6, 3, 0xBEEF), (st::OK, 0), "a Device capability with WRITE stores a word");
    assert_eq!(call(&mut k, root, 151, rw, 6, 3, 0), (st::OK, 0xBEEF));
    assert_eq!(k.driver_report(3), Some(0xBEEF), "the boot reads the same word through the host accessor");
    assert_eq!(k.driver_report(4), None);
    k.driver_report_clear(3);
    assert_eq!(k.driver_report(3), None, "a cleared slot reads as never written");
    assert_eq!(call(&mut k, root, 151, rw, 6, 3, 0), (st::OK, u64::MAX));
}

/// **A Device capability without WRITE cannot store; without READ cannot read; the wrong kind and an empty slot are refused; nothing is stored by a refused call.** Planted fault
/// `plant_gate_driver_norights`: the right is not checked -> RED.
#[test]
fn the_rows_refuse_a_device_capability_without_the_right_the_wrong_kind_and_an_empty_slot() {
    let (mut k, root, rw, ro) = world();
    assert_eq!(call(&mut k, root, 150, ro, 6, 5, 0x77).0, st::DENIED, "a READ-only Device capability cannot store");
    assert_eq!(k.driver_report(5), None, "and nothing was stored");
    assert_eq!(call(&mut k, root, 150, rw, 6, 5, 0x77), (st::OK, 0));
    assert_eq!(call(&mut k, root, 151, ro, 6, 5, 0), (st::OK, 0x77), "a READ-only Device capability reads");
    assert_eq!(call(&mut k, root, 150, 1, 6, 5, 0x99).0, st::DENIED, "the root's own Task capability (slot 1) is the wrong kind");
    assert_eq!(call(&mut k, root, 150, 60, 6, 5, 0x99).0, st::LOOKUP, "an empty slot");
    assert_eq!(call(&mut k, root, 150, rw, 0, 5, 0x99).0, st::INVALID, "depth 0");
    assert_eq!(k.driver_report(5), Some(0x77), "no refused call changed the stored word");
}

/// **A slot out of range is INVALID for both rows and stores nothing.**
#[test]
fn a_slot_out_of_range_is_invalid() {
    let (mut k, root, rw, _) = world();
    let bad = DRIVER_REPORT_SLOTS as u64;
    assert_eq!(call(&mut k, root, 150, rw, 6, bad, 1).0, st::INVALID);
    assert_eq!(call(&mut k, root, 151, rw, 6, bad, 0).0, st::INVALID);
    assert_eq!(call(&mut k, root, 150, rw, 6, u64::MAX, 1).0, st::INVALID);
    assert_eq!(k.driver_report(DRIVER_REPORT_SLOTS), None);
}
