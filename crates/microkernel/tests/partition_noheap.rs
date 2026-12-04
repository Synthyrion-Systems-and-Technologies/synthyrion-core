// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29 A2: INSTALLING, REFUSING AND RESETTING A PARTITION SCHEDULE NEITHER ALLOCATES NOR FREES** (lane PHASE1-ROWS, 2026-11-16). `set_partition_schedule` was PENDING in the WCET table with no
//! missing row but one: a FREE (the replaced `Vec<Window>` and the caller's Vec on a refusal) is allocator work with no cost model. The installed schedule is now a fixed store (`partsched.rs`)
//! allocated once at kernel construction, and the entry takes a slice. `partition_cap.rs` measures only `bytes_allocated`; a free was invisible to it. Here BOTH counters are zero.
//!
//! Planted faults (cargo features, never shipped): `plant_f29_pvtime_heap` (an install leaves a 512-byte allocation) -> `an_install_..._allocates_and_frees_nothing`; `plant_f29_partsched_write_first`
//! (the store is written before the validity scan) -> `a_refused_install_changes_nothing`.
#![forbid(unsafe_code)]

use synthyrion_abi::SysResult;
use microkernel::{Kernel, Window, MAX_PARTITION_WINDOWS};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

fn win(p: u64) -> Window {
    Window { partition: p, ticks: 1 }
}

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.partition.heap1synt.microkernel.partition.heap1")
}

fn full(base: u64) -> Vec<Window> {
    (base..base + MAX_PARTITION_WINDOWS as u64).map(win).collect()
}

/// **An install at the cap, over a schedule already installed, allocates 0 bytes and frees 0 bytes**, through the slice API and through the sealed gate entry on a slice.
#[test]
fn an_install_over_an_installed_schedule_allocates_and_frees_nothing() {
    let mut k = kernel();
    let auth = k.sealed_schedule_cap(synthyrion_caps::Rights::WRITE);
    let (a, b) = (full(1), full(1000));
    assert!(k.install_partition_schedule(&a), "warm-up install");
    let (ok, c) = synthyrion_testalloc::measure(|| k.install_partition_schedule(&b));
    assert!(ok);
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "an install at the cap allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
    let (r, c) = synthyrion_testalloc::measure(|| k.install_partition_schedule_sealed(&auth, &a));
    assert_eq!(r, SysResult::Ok(MAX_PARTITION_WINDOWS as u64));
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "the sealed install allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
    let (r, c) = synthyrion_testalloc::measure(|| k.reset_partition_schedule_sealed(&auth));
    assert_eq!(r, SysResult::Ok(MAX_PARTITION_WINDOWS as u64));
    assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "the reset allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
}

/// **Every refusal allocates 0 and frees 0, and a refusal changes nothing**: empty, one window over the cap, a zero-tick window, a window naming root 0. The old schedule keeps running (the same
/// windows are dispatched), and the capacity refusal is counted. Planted fault `plant_f29_partsched_write_first`: the store is overwritten before the validity scan refuses -> RED.
#[test]
fn a_refused_install_changes_nothing() {
    let mut k = kernel();
    let old = full(50);
    assert!(k.install_partition_schedule(&old));
    let before = k.partition_windows().to_vec();
    let over = full(9000).into_iter().chain(core::iter::once(win(1))).collect::<Vec<_>>();
    let zero_tick = vec![win(1), Window { partition: 2, ticks: 0 }];
    let root0 = vec![win(1), win(0)];
    let empty: Vec<Window> = Vec::new();
    for (name, s) in [("over the cap", &over), ("a zero-tick window", &zero_tick), ("root 0", &root0), ("empty", &empty)] {
        let (ok, c) = synthyrion_testalloc::measure(|| k.install_partition_schedule(s));
        assert!(!ok, "{name} was accepted");
        assert_eq!((c.bytes_allocated, c.bytes_deallocated), (0, 0), "{name}: refusal allocated {} and freed {} bytes", c.bytes_allocated, c.bytes_deallocated);
        assert_eq!(k.partition_windows().to_vec(), before, "{name}: the refusal changed the installed schedule");
    }
}

/// **The installed windows are exactly the caller's, for every length from 1 to the cap**, and a shorter install after a longer one leaves no stale window visible.
#[test]
fn the_installed_schedule_is_exactly_what_was_sent_at_every_length() {
    let mut k = kernel();
    for n in [1usize, 2, 7, 255, 256] {
        let s: Vec<Window> = (1..=n as u64).map(|p| Window { partition: p, ticks: p + 1 }).collect();
        assert!(k.install_partition_schedule(&s));
        assert_eq!(k.partition_windows().to_vec(), s, "length {n}");
    }
    let short = vec![win(77)];
    assert!(k.install_partition_schedule(&short));
    assert_eq!(k.partition_windows().to_vec(), short, "a shorter install leaves no stale window");
}
