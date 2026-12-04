// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U8 R1 evidence (HOST tests): the policy for a domain that forwards calls to the kernel's capability gate (`DSys::KernelGate` = 40). A domain gets the gate only by GRANT (default
//! none, taken away at retirement, per domain), and the call block must lie wholly inside the domain's own memory. The planted switches show the refusals are what stop the access.
#![forbid(unsafe_code)]
use synthyrion_driver::domain::*;

const BASE: u64 = 0x0215_0000;
const SIZE: u64 = 0x0010_0000;

fn host() -> (DomainHost, usize, usize) {
    let mut h = DomainHost::new();
    let vmm = h.create("vmm", 1).unwrap();
    let other = h.create("other", 1).unwrap();
    (h, vmm, other)
}

#[test]
fn the_syscall_number_is_appended_and_the_old_ones_are_unchanged() {
    assert_eq!(DSys::from_u64(40), Some(DSys::KernelGate));
    assert_eq!(DSys::KernelGate as u64, 40);
    for (n, s) in [(1, DSys::Yield), (2, DSys::Exit), (3, DSys::Log), (4, DSys::PciRead), (5, DSys::PciWrite), (6, DSys::IpcSend), (7, DSys::IpcRecv), (8, DSys::DmaCheck), (9, DSys::IrqPoll), (10, DSys::GrantQuery), (11, DSys::PortIn), (12, DSys::PortOut), (39, DSys::NotifWait)] {
        assert_eq!(DSys::from_u64(n), Some(s));
    }
    assert_eq!(DSys::from_u64(41), None);
    assert_eq!(KGATE_BLOCK_BYTES, 56, "seven words");
}

fn check(h: &mut DomainHost, d: usize, ptr: u64) -> Result<(), Refusal> {
    h.check_kernel_gate(d, ptr, BASE, SIZE)
}

fn scenario(plant_nogrant: bool, plant_permit: bool) -> Result<(), String> {
    let (mut h, vmm, other) = host();
    if plant_nogrant {
        h.plant_kgate_nogrant();
    }
    if plant_permit {
        h.plant_permit_all();
    }
    // no grant, no gate
    if check(&mut h, vmm, BASE + 0x1000).is_ok() {
        return Err("an ungranted domain was allowed the kernel gate".into());
    }
    h.grant_kernel_gate(vmm).map_err(|e| format!("{e:?}"))?;
    if check(&mut h, vmm, BASE + 0x1000).is_err() {
        return Err("the granted domain was refused a block inside its memory".into());
    }
    // the grant is per domain
    if check(&mut h, other, BASE + 0x1000).is_ok() {
        return Err("a grant to one domain opened the gate for another".into());
    }
    // the block must be wholly inside the domain's memory: first byte, last fitting byte, one past, below, and an address that overflows
    if check(&mut h, vmm, BASE).is_err() || check(&mut h, vmm, BASE + SIZE - KGATE_BLOCK_BYTES).is_err() {
        return Err("a block at either edge of the domain's memory was refused".into());
    }
    for bad in [BASE + SIZE - KGATE_BLOCK_BYTES + 1, BASE - 1, 0, u64::MAX - 8, BASE + SIZE] {
        if check(&mut h, vmm, bad).is_ok() {
            return Err(format!("a block at {bad:#x} (outside the domain's memory) was accepted"));
        }
    }
    // retirement takes the gate away
    h.retire(vmm);
    if check(&mut h, vmm, BASE + 0x1000).is_ok() {
        return Err("a retired domain still has the gate".into());
    }
    if h.grant_kernel_gate(vmm).is_ok() {
        return Err("a dead domain was granted the gate".into());
    }
    // an unknown domain
    if check(&mut h, 99, BASE).err() != Some(Refusal::UnknownDomain) && !plant_permit && !plant_nogrant {
        return Err("an unknown domain was not refused by name".into());
    }
    Ok(())
}

#[test]
fn the_gate_is_by_grant_per_domain_inside_its_own_memory_and_ends_with_the_domain() {
    scenario(false, false).unwrap();
}

#[test]
fn refusals_are_counted_and_named() {
    let (mut h, vmm, _) = host();
    assert_eq!(check(&mut h, vmm, BASE), Err(Refusal::KernelGateNotGranted));
    h.grant_kernel_gate(vmm).unwrap();
    assert_eq!(check(&mut h, vmm, 0), Err(Refusal::PointerOutsideDomain));
    assert_eq!(h.info(vmm).unwrap().refusals, 2);
    assert_eq!(Refusal::KernelGateNotGranted.label(), "kernel-gate-not-granted");
}

#[test]
fn plants_convict() {
    assert!(scenario(true, false).is_err(), "a host that ignores the grant must be convicted");
    assert!(scenario(false, true).is_err(), "a permit-all host must be convicted");
}

/// **The window rule every gate access is judged by (F27a U8 R2).** Edges in, one past out, empty out, below out, and every overflow out.
#[test]
fn the_window_rule_is_exact_at_the_edges_and_total_on_overflow() {
    assert!(window_contains(0x1000, 0x1000, 0x1000, 1));
    assert!(window_contains(0x1000, 0x1000, 0x1FFF, 1));
    assert!(window_contains(0x1000, 0x1000, 0x1000, 0x1000));
    assert!(!window_contains(0x1000, 0x1000, 0x2000, 1), "one past the end");
    assert!(!window_contains(0x1000, 0x1000, 0x1FFF, 2), "runs one byte past the end");
    assert!(!window_contains(0x1000, 0x1000, 0xFFF, 1), "one below the base");
    assert!(!window_contains(0x1000, 0x1000, 0x1800, 0), "an empty range names nothing");
    assert!(!window_contains(0x1000, 0x1000, u64::MAX, 2), "address + length overflows");
    assert!(!window_contains(u64::MAX, 2, u64::MAX, 1), "base + length overflows");
}
