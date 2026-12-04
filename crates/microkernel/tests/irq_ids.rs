// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! irq_ids: a legacy interrupt-line capability names its line in its OWN id range (`IRQ_LINE_BASE | line`), through ONE mapping function, never by the raw number.
//!
//! The raw number was the object id, in the same id space as every other object, which broke two things on main (both reproduced there before this unit): line 0 IS `SCHEDULE_OBJECT`
//! (the reserved-authority rule stripped the rights of the first line of every domain host, so `dom_ipc_proof --uefi --scenario irq` failed), and line N shares the id of task N,
//! endpoint N and notification N (`revoke_object_caps(N)` withdraws every kind with an epoch slot for `N`: a dying task 5 stripped the capability of line 5; main answered `Denied`).
//! Each test names the planted fault that turns it RED (`90_support/parity/sel4test/plants_equiv.py`, the line carries `SYNTHYRION-PROBE-PLANTED`).
#![forbid(unsafe_code)]
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task

use synthyrion_abi::SysResult;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{BootDevice, IOMMU_OBJECT, irq_line_object, irq_object_line, Kernel, IRQ_LINE_BASE, IRQ_LINE_LIMIT, KERNEL_OBJECT_FLOOR, RESERVED_AUTHORITY_OBJECTS};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.irqids.tests.01synt.microkernel.irqids.tests.01")
}

/// **ONE mapping function, both ways, and the range is its own.** `irq_line_object` and `irq_object_line` are inverses on `0..IRQ_LINE_LIMIT`; a line at or past the limit has no
/// object; an id outside the range has no line (not the small ids of tasks, endpoints and notifications, not any reserved authority object, not the limit itself); and every line's
/// object is inside the kernel's range (at or above `KERNEL_OBJECT_FLOOR`) and is none of the reserved authority objects (line 0 is not `SCHEDULE_OBJECT`).
/// Planted faults: line 0 mapped back to id 0 / the inverse accepts any id / the inverse drops the range check -> this goes RED.
#[test]
fn the_line_to_object_mapping_is_one_function_both_ways_and_its_range_is_its_own() {
    for line in [0u64, 1, 5, 11, 0x10, 255, 0xFFFF, IRQ_LINE_LIMIT - 1] {
        let o = irq_line_object(line).expect("a line in range has an object");
        assert_eq!(irq_object_line(o), Some(line), "line {line} round-trips");
        assert_eq!(o, IRQ_LINE_BASE | line);
        assert!(o >= KERNEL_OBJECT_FLOOR, "line {line}: its object is in the kernel's range");
        assert!(!RESERVED_AUTHORITY_OBJECTS.contains(&o), "line {line}: its object is no reserved authority");
    }
    assert_ne!(irq_line_object(0), Some(0), "line 0 is NOT SCHEDULE_OBJECT");
    assert_eq!(irq_line_object(IRQ_LINE_LIMIT), None, "a line at the limit has no object");
    assert_eq!(irq_line_object(u64::MAX), None);
    for id in [0u64, 1, 2, 5, 11, 0x10, 1000, IRQ_LINE_LIMIT, IRQ_LINE_BASE - 1, IRQ_LINE_BASE + IRQ_LINE_LIMIT, KERNEL_OBJECT_FLOOR, u64::MAX, u64::MAX - 3]
        .into_iter()
        .chain(RESERVED_AUTHORITY_OBJECTS)
    {
        assert_eq!(irq_object_line(id), None, "{id:#x} is not an interrupt-line object");
    }
}

/// **Line 0 binds and fires (the red on main).** The first line of a domain host is line 0: its capability binds a signal, the interrupt delivers it, unbind frees it. Before this unit
/// the rights of the line-0 capability were stripped because id 0 is `SCHEDULE_OBJECT`.
/// Planted faults: line 0 mapped to id 0 -> the bind is `Denied` and this goes RED.
#[test]
fn line_zero_binds_fires_and_unbinds() {
    let mut k = kernel();
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 1).unwrap();
    let l0 = k.sealed_irq_cap(0, Rights::WRITE);
    assert!(l0.allows(Rights::WRITE), "the line-0 capability keeps its rights");
    assert_eq!(k.bind_irq(&l0, &sig), SysResult::Ok(0));
    assert!(k.irq_bound(0));
    assert!(k.irq_fired(0), "the interrupt on line 0 reaches the notification");
    assert_eq!(k.notification_word(n), Some(1));
    assert_eq!(k.unbind_irq(&l0), SysResult::Ok(0));
    assert!(!k.irq_bound(0));
}

/// **A dying task, endpoint or notification N no longer strips line N.** Task 5, notification 5 and endpoint 5 exist and line 5's capability was minted: revoking object 5 (what a
/// dying object does) leaves the line capability valid, and the capability of the revoked TASK 5 is dead as before. On main the same sequence answered `Denied` to the line.
/// Planted faults: the bind keys the table by the raw object id / the mint names the raw line -> the line is stripped or does not fire and this goes RED.
#[test]
fn revoking_object_n_does_not_strip_interrupt_line_n() {
    let mut k = kernel();
    let ids: Vec<u64> = (0..6).map(|_| k.spawn()).collect();
    let task5 = ids[4];
    assert_eq!(task5, 5, "the ids are the small counters that line numbers equal");
    let nots: Vec<u64> = (0..5).map(|_| k.create_notification()).collect();
    assert_eq!(nots[4], 5, "notification 5 exists too");
    let sig = k.sealed_signal_cap(nots[0], 1).unwrap();
    let line5 = k.sealed_irq_cap(5, Rights::WRITE);
    let task_cap = k.sealed_task_cap(5, Rights::WRITE);
    let ep_cap = k.sealed_endpoint_cap(5, Rights::WRITE);
    k.revoke_object_caps(5);
    assert_eq!(k.tcb_suspend(&task_cap), SysResult::Denied, "control: the revoked task's own capability is dead");
    let _ = ep_cap;
    assert_eq!(k.bind_irq(&line5, &sig), SysResult::Ok(0), "line 5's capability survives the revoke of object 5");
    assert!(k.irq_fired(5));
    // a line capability minted AFTER the revoke is as good as one minted before
    assert_eq!(k.unbind_irq(&k.sealed_irq_cap(5, Rights::WRITE)), SysResult::Ok(0));
}

/// **Only a line capability binds a line.** A Device capability that is not in the interrupt-line range (the IOMMU authority's, a capability over an out-of-range number) and
/// capabilities of other kinds are `Denied` by `bind_irq` and `unbind_irq`; a line capability without WRITE is `Denied`; the line the capability names is the line that is bound
/// (`irq_bound`, `irq_fired` take the plain number).
/// Planted faults: the bind accepts any Device capability's object as a line / ignores WRITE -> RED.
#[test]
fn only_a_line_capability_with_write_binds_its_line() {
    let mut k = kernel();
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 1).unwrap();
    let out_of_range = k.sealed_irq_cap(IRQ_LINE_LIMIT + 5, Rights::WRITE);
    assert!(!out_of_range.allows(Rights::WRITE), "a number past the range is inert");
    assert_eq!(k.bind_irq(&out_of_range, &sig), SysResult::Denied);
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(7, Rights::READ), &sig), SysResult::Denied, "no WRITE");
    assert_eq!(k.bind_irq(&k.sealed_task_cap(7, Rights::WRITE), &sig), SysResult::Denied, "a Task capability is not a line");
    assert_eq!(k.unbind_irq(&k.sealed_task_cap(7, Rights::WRITE)), SysResult::Denied);
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(7, Rights::WRITE), &sig), SysResult::Ok(0));
    assert!(k.irq_bound(7) && !k.irq_bound(8), "line 7, and only line 7, is bound");
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(7, Rights::WRITE), &sig), SysResult::Invalid, "a line has one binding");
    let cap = k.sealed_irq_cap(7, Rights::WRITE);
    assert_eq!((cap.kind(), cap.object()), (ObjKind::Device, IRQ_LINE_BASE | 7));

    // a GENUINE Device capability with WRITE that is not a line: the IOMMU authority the boot hands the root task. It names no line, so it neither binds one nor frees one
    // (without the range check its object would be read as a line number)
    let mut boot = kernel();
    let iommu = boot.boot_root_task(&[2], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot").devices[0];
    assert!(iommu.allows(Rights::WRITE) && iommu.kind() == ObjKind::Device);
    let n2 = boot.create_notification();
    let sig2 = boot.sealed_signal_cap(n2, 1).unwrap();
    assert_eq!(boot.bind_irq(&iommu, &sig2), SysResult::Denied, "the IOMMU authority binds no line");
    assert!(!boot.irq_bound(7) && !boot.irq_bound(IOMMU_OBJECT & 0xFFFF_FFFF));
    assert_eq!(boot.bind_irq(&boot.sealed_irq_cap(7, Rights::WRITE), &sig2), SysResult::Ok(0));
    assert_eq!(boot.unbind_irq(&iommu), SysResult::Denied, "and frees none");
    assert!(boot.irq_bound(7), "line 7 is still bound");
}
