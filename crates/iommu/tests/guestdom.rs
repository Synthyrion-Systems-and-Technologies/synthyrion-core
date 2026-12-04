// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! B24 -- a guest's assigned device in its OWN VT-d domain (iommu::guestdom). The table bytes are checked through the spec walk
//! (`vtd::model_translate`); the invalidation protocol through a register mock that records every command. Planted faults
//! (`90_support/parity/sel4test/plants_b24.py`, each line carries SYNTHYRION-PROBE-PLANTED) turn the named tests RED.

use core::cell::RefCell;

use iommu::guestdom::*;
use iommu::vtd::*;

const BASE: u64 = 0x40_0000;
const POOL_PAGES: usize = 64;
const KERNEL: (u64, u64) = (0x10_0000, 0x20_0000);
const NIC: (u8, u8) = (0, 0x18);
const DISK: (u8, u8) = (0, 0x20);

const CAP: u64 = (0b110 << 8) | (0x20 << 24);
const ECAP: u64 = 1 | (0x40 << 8);

#[derive(Default)]
struct Mock {
    log: RefCell<Vec<(&'static str, u32)>>,
}
impl Regs for Mock {
    fn read32(&self, off: u32) -> u32 {
        match off {
            REG_CAP => CAP as u32,
            o if o == REG_CAP + 4 => (CAP >> 32) as u32,
            REG_ECAP => ECAP as u32,
            o if o == REG_ECAP + 4 => (ECAP >> 32) as u32,
            _ => 0,
        }
    }
    fn write32(&self, off: u32, v: u32) {
        if off == REG_CCMD + 4 && v >> 31 & 1 == 1 {
            self.log.borrow_mut().push(("CCMD", v));
        }
        if off == 0x40 * 16 + 8 + 4 && v >> 31 & 1 == 1 {
            self.log.borrow_mut().push(("IOTLB", v));
        }
    }
}

fn pool() -> Vec<u8> {
    vec![0u8; POOL_PAGES * 4096]
}

fn two_guests(mem: &mut [u8]) -> GuestDomains<'_> {
    let t = Tables::new(mem, BASE, Width::Bits48).unwrap();
    let mut g = GuestDomains::new(t, &[KERNEL]);
    g.create_guest(1).unwrap();
    g.create_guest(2).unwrap();
    g.assign_device(NIC.0, NIC.1, 1).unwrap();
    g.assign_device(DISK.0, DISK.1, 2).unwrap();
    // guest 1: gpa 0x0 -> hpa 0x80_0000 (rw), gpa 0x1000 -> 0x80_1000 (ro); guest 2: gpa 0x0 -> 0x90_0000 (rw)
    g.map(1, 0x0, 0x80_0000, true).unwrap();
    g.map(1, 0x1000, 0x80_1000, false).unwrap();
    g.map(2, 0x0, 0x90_0000, true).unwrap();
    g
}

#[test]
fn an_assigned_device_reaches_exactly_its_guests_pages_with_its_rights() {
    let mut mem = pool();
    let g = two_guests(&mut mem);
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x80_0000));
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x1ff8, false), Ok(0x80_1ff8), "inside the second page, with its offset");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x1000, true), Err(Fault::WriteDenied), "read-only page: a device WRITE faults");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x1000, false), Ok(0x80_1000), "read-only page: a device READ works");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x2000, false), Err(Fault::ReadDenied), "the page just past the grant faults");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x4000_0000, false), Err(Fault::ReadDenied), "far outside the grant faults");
    assert_eq!(g.device_translate(NIC.0, 0x30, 0x0, false), Err(Fault::ContextNotPresent), "an unassigned device faults everywhere");
}

#[test]
fn two_guests_are_isolated_and_a_frame_is_never_shared_across_guests() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    // the same guest-physical page 0 means different host frames per guest
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x80_0000));
    assert_eq!(g.device_translate(DISK.0, DISK.1, 0x0, true), Ok(0x90_0000));
    // guest 2's device cannot reach guest 1's second page
    assert_eq!(g.device_translate(DISK.0, DISK.1, 0x1000, false), Err(Fault::ReadDenied));
    // giving guest 2 the frame guest 1 holds is refused, and changes nothing
    assert_eq!(g.map(2, 0x5000, 0x80_0000, true), Err(GuestDomError::FrameOfAnotherGuest));
    assert_eq!(g.device_translate(DISK.0, DISK.1, 0x5000, false), Err(Fault::ReadDenied));
    assert_eq!(g.mappings(2), vec![(0x0, 0x90_0000, true)]);
}

#[test]
fn a_protected_frame_can_never_be_given_to_a_guest() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    assert_eq!(g.map(1, 0x8000, KERNEL.0, true), Err(GuestDomError::Protected), "kernel first page");
    assert_eq!(g.map(1, 0x8000, KERNEL.1 - 0x1000, false), Err(GuestDomError::Protected), "kernel last page, even read-only");
    assert_eq!(g.map(1, 0x8000, BASE, true), Err(GuestDomError::Protected), "the IOMMU's own table pool");
    assert_eq!(g.map(1, 0x8000, BASE + (POOL_PAGES as u64 - 1) * 0x1000, true), Err(GuestDomError::Protected), "the last pool page");
    assert_eq!(g.map(1, 0x8000, KERNEL.1, true), Ok(()), "the first page past the kernel is fine (half-open range)");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x8000, false), Ok(KERNEL.1));
}

#[test]
fn bad_requests_are_refused_by_name_and_change_nothing() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    let before = (g.mappings(1), g.mappings(2));
    assert_eq!(g.map(1, 0x0, 0x81_0000, true), Err(GuestDomError::Overlap), "a second frame at an occupied guest page");
    assert_eq!(g.map(1, 0x0, 0x80_0000, false), Err(GuestDomError::Overlap), "or the same frame with other rights");
    assert_eq!(g.map(1, 0x3001, 0x82_0000, true), Err(GuestDomError::Unaligned));
    assert_eq!(g.map(1, 0x3000, 0x82_0001, true), Err(GuestDomError::Unaligned));
    assert_eq!(g.map(9, 0x3000, 0x82_0000, true), Err(GuestDomError::NoGuest));
    assert_eq!(g.create_guest(0), Err(GuestDomError::BadId));
    assert_eq!(g.create_guest(1), Err(GuestDomError::BadId));
    assert_eq!(g.assign_device(1, 0, 9), Err(GuestDomError::NoGuest));
    assert!(matches!(g.unmap(1, 0x7000), Err(GuestDomError::NotMapped)));
    assert!(matches!(g.unmap(1, 0x7001), Err(GuestDomError::Unaligned)));
    assert_eq!(before, (g.mappings(1), g.mappings(2)));
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x80_0000), "the grant is intact");
}

#[test]
fn a_device_lives_in_exactly_one_domain() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    assert_eq!(g.assign_device(NIC.0, NIC.1, 2), Err(GuestDomError::AlreadyAssigned), "the NIC is guest 1's: guest 2 cannot take it");
    assert_eq!(g.assign_device(NIC.0, NIC.1, 1), Err(GuestDomError::AlreadyAssigned), "nor can it be bound twice to its own guest");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x80_0000), "still guest 1's mapping");
    assert!(matches!(g.detach_device(NIC.0, NIC.1, 2), Err(GuestDomError::NotAssigned)), "guest 2 cannot detach guest 1's device");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x80_0000));
}

#[test]
fn detach_makes_every_dma_fault_and_needs_the_context_invalidation() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    let p = g.detach_device(NIC.0, NIC.1, 1).unwrap();
    assert!(p.context, "a context entry changed");
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, false), Err(Fault::ContextNotPresent));
    let m = Mock::default();
    p.commit(&m).unwrap();
    assert_eq!(m.log.borrow().iter().map(|e| e.0).collect::<Vec<_>>(), vec!["CCMD", "IOTLB"], "context-cache then IOTLB invalidation");
    // the device can go to another guest afterwards
    g.assign_device(NIC.0, NIC.1, 2).unwrap();
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, true), Ok(0x90_0000), "now it sees guest 2's memory and not guest 1's");
}

#[test]
fn unmap_faults_the_page_and_its_invalidation_is_selective_to_that_guests_domain() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    let p = g.unmap(1, 0x0).unwrap();
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, false), Err(Fault::ReadDenied));
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x1000, false), Ok(0x80_1000), "the neighbour is untouched");
    assert_eq!(g.device_translate(DISK.0, DISK.1, 0x0, true), Ok(0x90_0000), "and the other guest's page 0 too");
    assert!(!p.context);
    let m = Mock::default();
    p.commit(&m).unwrap();
    let log = m.log.borrow();
    assert_eq!(log.len(), 1, "only the IOTLB: no context entry changed");
    assert_eq!(log[0].0, "IOTLB");
    assert_eq!(log[0].1 >> 28 & 3, 2, "domain-selective");
    assert_eq!(log[0].1 & 0xFFFF, 1, "of guest 1's domain id, not 0 and not guest 2's");
    drop(log);
    // the frame is free again: guest 2 may now be given it
    assert_eq!(g.map(2, 0x6000, 0x80_0000, true), Ok(()));
}

#[test]
fn the_device_sees_what_the_guest_ept_holds_and_never_more() {
    let mut mem = pool();
    let g = two_guests(&mut mem);
    let ept = [(0x0u64, 0x80_0000u64, true), (0x1000, 0x80_1000, false), (0x2000, 0x99_0000, true)];
    assert_eq!(g.mirror_check(1, &ept), Ok(()), "same frames, rights no wider");
    // the device may write a page the guest's EPT only lets it read
    let ro_ept = [(0x0u64, 0x80_0000u64, false), (0x1000, 0x80_1000, false)];
    assert_eq!(g.mirror_check(1, &ro_ept), Err(0x0), "write through the device where the guest cannot write");
    // a page in the domain that the guest does not have at all
    assert_eq!(g.mirror_check(1, &ept[..1]), Err(0x1000));
    // the same guest page at a DIFFERENT frame in the EPT
    let moved = [(0x0u64, 0x80_0000u64, true), (0x1000, 0x85_0000, false)];
    assert_eq!(g.mirror_check(1, &moved), Err(0x1000));
}

#[test]
fn destroying_a_guest_detaches_its_devices_unmaps_its_pages_and_leaves_the_other_guest() {
    let mut mem = pool();
    let mut g = two_guests(&mut mem);
    let pend = g.destroy_guest(1).unwrap();
    assert_eq!(pend.len(), 1 + 2, "one device detach, two page unmaps");
    assert!(pend.iter().filter(|p| p.context).count() == 1);
    assert_eq!(g.device_translate(NIC.0, NIC.1, 0x0, false), Err(Fault::ContextNotPresent));
    assert!(g.mappings(1).is_empty());
    assert_eq!(g.device_translate(DISK.0, DISK.1, 0x0, true), Ok(0x90_0000), "guest 2 is untouched");
    assert_eq!(g.map(2, 0x7000, 0x80_0000, true), Ok(()), "guest 1's frames are free again");
}
