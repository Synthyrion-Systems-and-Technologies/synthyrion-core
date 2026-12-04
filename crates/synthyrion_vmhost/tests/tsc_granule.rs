// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! G-TSC (ARC-KERN-031, F27A-NEXT unit D) HOST tests: what a trapped RDTSC returns. The guest's TSC is the VMM's ONE virtual clock (virt_ns), advanced by `ns_per_exit` per exit and by whole VMX-preemption slices,
//! so two consecutive trapped reads differ by at least the GRANULE G = ns_per_exit x GUEST_TSC_KHZ / 10^6 = 1,000 ns x 2,000,000 kHz = 2,000 cycles, and a read depends on NOTHING the host measured (no host TSC).
//! G is not a tunable: it is what the VMM already assumes (`vmm::DEFAULT_NS_PER_EXIT`, `vmm::GUEST_TSC_KHZ`, and `linux_scene.rs` answering `virt_ns * TSC_MHZ / 1000`); the test pins it so a change to either shows here.
//! Plant (cargo feature, never shipped): `plant_tsc_host_leak` (the answer carries the host counter's low bits: finer than G, host-dependent). The defects that live in the exit path (RDTSC exiting left off, the exit not
//! charged) are VM-level plants of the next step, where the trap bit and the charge are. Run: `cargo test -p synthyrion_vmhost --test tsc_granule` and with `--features plant_tsc_host_leak`.
use synthyrion_vmhost::timemodel::*;
use synthyrion_vmhost::vmm::{DEFAULT_NS_PER_EXIT, GUEST_TSC_KHZ};

#[test]
fn the_granule_is_what_the_vmm_already_assumes() {
    assert_eq!(TSC_GRANULE_CYCLES, 2_000, "1 us at the guest's 2 GHz");
    assert_eq!(min_read_delta_cycles(DEFAULT_NS_PER_EXIT, GUEST_TSC_KHZ), TSC_GRANULE_CYCLES);
}

#[test]
fn a_read_is_the_virtual_clock_in_cycles() {
    assert_eq!(guest_tsc(1_000, GUEST_TSC_KHZ, 0), 2_000);
    assert_eq!(guest_tsc(0, GUEST_TSC_KHZ, 12345), 0, "at virtual time 0 the guest reads 0 whatever the host counter says");
}

#[test]
fn a_read_does_not_depend_on_the_host_counter() {
    for v in [0u64, 1, 999, 1_000, 1_000_000, 123_456_789] {
        let a = guest_tsc(v, GUEST_TSC_KHZ, 0);
        for host in [1u64, 7, 255, 4096, 0xDEAD_BEEF, u64::MAX] {
            assert_eq!(guest_tsc(v, GUEST_TSC_KHZ, host), a, "virt_ns {v}, host {host}: the answer moved with the hardware counter");
        }
    }
}

#[test]
fn consecutive_trapped_reads_differ_by_at_least_the_granule() {
    // the loop of a guest that reads back to back: each read is an exit that charges ns_per_exit
    let mut virt = 0u64;
    let mut prev = guest_tsc(virt, GUEST_TSC_KHZ, 0);
    let mut min_delta = u64::MAX;
    for i in 0..10_000u64 {
        virt += DEFAULT_NS_PER_EXIT; // the exit this read is charges its 1 us
        let now = guest_tsc(virt, GUEST_TSC_KHZ, i); // the host counter is a small unrelated number: a read that leaks it cannot reach the granule
        min_delta = min_delta.min(now - prev);
        prev = now;
    }
    assert!(min_delta >= 2_000, "two consecutive reads were only {min_delta} cycles apart, the granule is 2000 (1 us at 2 GHz)");
}

#[test]
fn the_clock_is_monotone_and_saturates_never_wraps() {
    let mut last = 0u64;
    for v in [0u64, 1, 2, 1_000, 1_000_000_000, u64::MAX / 4, u64::MAX / 2, u64::MAX - 1, u64::MAX] {
        let t = guest_tsc(v, GUEST_TSC_KHZ, u64::MAX - v.min(u64::MAX / 2)); // a host counter that FALLS as virtual time rises: a read that follows it goes backwards
        assert!(t >= last, "virt_ns {v} read {t} after {last}: the guest's TSC went backwards");
        last = t;
    }
}
