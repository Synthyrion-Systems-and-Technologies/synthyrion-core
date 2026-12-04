// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29 unit U1 (WCET, set/reset_partition_schedule): the partition schedule at its capacity, over it, and the per-partition virtual-time table it fills.
//!
//! The capacity is `MAX_PARTITION_WINDOWS` (256). A schedule at the cap is accepted and every distinct partition in it gets its own virtual time; a schedule over the cap is REFUSED and COUNTED
//! whatever else is wrong with it (the capacity is checked FIRST, so the validity scan is bounded by the cap, not by what the caller sent). Each test names the cargo feature (a PLANT, never shipped)
//! that turns it RED: `cargo test -p microkernel --test partition_cap --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::SysResult;
use microkernel::{Kernel, Limit, Window, MAX_PARTITION_WINDOWS};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.partition.cap.1synt.microkernel.partition.cap.1")
}

fn win(p: u64) -> Window {
    Window { partition: p, ticks: 1 }
}

/// **AN OVER-CAP SCHEDULE IS REFUSED AND COUNTED, EVEN WITH AN INVALID WINDOW IN IT.** Before this unit the validity scan ran first over everything the caller sent, so a schedule over the cap that also had a
/// zero-tick window answered `false` WITHOUT a count (and the scan was bounded by the caller, not by the capacity). Now the capacity is checked first. Behaviour change, documented: an over-cap
/// schedule with an invalid window is refused AND counted (`Limit::PartitionWindows`). Planted fault `plant_f29_partition_scan_before_cap` (the old order) -> RED.
#[test]
fn an_over_cap_schedule_with_an_invalid_window_is_refused_and_counted() {
    let mut k = kernel();
    let mut sched: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64 + 1).map(win).collect();
    sched[3] = Window { partition: 4, ticks: 0 }; // an invalid window inside it
    assert!(!k.set_partition_schedule(sched), "an over-cap schedule is refused");
    assert_eq!(k.limit_refusals(Limit::PartitionWindows), 1, "and the refusal is counted, whatever else is wrong with it");
    assert_eq!(k.stride_snapshot().1.len(), 0, "nothing was installed");
}

/// An invalid window in a schedule WITHIN the cap is still refused and not counted as a capacity refusal (zero ticks, zero partition).
#[test]
fn an_invalid_window_within_the_cap_is_refused_and_not_counted() {
    let mut k = kernel();
    assert!(!k.set_partition_schedule(vec![win(1), Window { partition: 2, ticks: 0 }]));
    assert!(!k.set_partition_schedule(vec![win(1), Window { partition: 0, ticks: 1 }]));
    assert!(!k.set_partition_schedule(Vec::new()));
    assert_eq!(k.limit_refusals(Limit::PartitionWindows), 0, "not a capacity refusal");
}

/// **A SCHEDULE AT THE CAP GIVES EVERY DISTINCT PARTITION ITS OWN VIRTUAL TIME, AND A REPEATED PARTITION ONE.** 256 windows over 256 distinct partitions: 256 pairs; the same schedule with every partition
/// named twice (128 distinct): 128 pairs. The pairs come out in partition order. Planted fault `plant_f29_pvtime_not_recorded` (the table stays empty) -> RED.
#[test]
fn a_schedule_at_the_cap_records_one_virtual_time_per_distinct_partition() {
    let mut k = kernel();
    let sched: Vec<Window> = (1..=MAX_PARTITION_WINDOWS as u64).map(win).collect();
    assert!(k.set_partition_schedule(sched), "exactly the capacity is accepted");
    let (vtime, pairs, _) = k.stride_snapshot();
    assert_eq!(pairs.len(), MAX_PARTITION_WINDOWS, "one entry per distinct partition");
    assert!(pairs.iter().all(|&(_, v)| v == vtime), "each starts where the system's virtual time is");
    assert!(pairs.windows(2).all(|w| w[0].0 < w[1].0), "in partition order");
    // every partition named twice: 128 distinct
    let twice: Vec<Window> = (0..MAX_PARTITION_WINDOWS as u64).map(|i| win(1 + i / 2)).collect();
    assert!(k.set_partition_schedule(twice));
    assert_eq!(k.stride_snapshot().1.len(), MAX_PARTITION_WINDOWS / 2, "a repeated partition has ONE entry");
}

/// A reset empties the table and the schedule; a later install starts again (the same state a first install produces).
#[test]
fn a_reset_empties_the_virtual_time_table() {
    let mut k = kernel();
    let schedule = {
        let rt = k.boot_root_task(&[16, 16], &[], 6).expect("boot");
        rt.schedule.clone()
    };
    let n = 5u64;
    assert_eq!(k.set_partition_schedule_sealed(&schedule, (1..=n).map(win).collect()), SysResult::Ok(n));
    assert_eq!(k.stride_snapshot().1.len(), n as usize);
    assert_eq!(k.reset_partition_schedule_sealed(&schedule), SysResult::Ok(n), "the reset reports the windows it removed");
    assert_eq!(k.stride_snapshot().1.len(), 0, "the table is empty after a reset");
}

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// **INSTALLING AND RESETTING A SCHEDULE ALLOCATES NOTHING.** The per-partition virtual-time table is a fixed array inside the kernel (no heap, F29 U1); the schedule the caller hands in is the
/// caller's own `Vec`, moved in. With the schedules built OUTSIDE the measured window and one warm-up install first, an install at the cap allocates 0 bytes, and so does a reset. Planted fault
/// `plant_f29_pvtime_heap` (the install leaks a 512-byte allocation) -> RED.
#[test]
fn installing_and_resetting_a_schedule_allocates_nothing() {
    let mut k = kernel();
    let schedule = {
        let rt = k.boot_root_task(&[16, 16], &[], 6).expect("boot");
        rt.schedule.clone()
    };
    let full = |base: u64| -> Vec<Window> { (base..base + MAX_PARTITION_WINDOWS as u64).map(win).collect() };
    assert!(k.set_partition_schedule(full(1)), "warm-up install");
    let next = full(1000);
    let (ok, c) = synthyrion_testalloc::measure(|| k.set_partition_schedule(next));
    assert!(ok);
    assert_eq!(c.bytes_allocated, 0, "an install at the cap allocated {} bytes", c.bytes_allocated);
    let (r, c) = synthyrion_testalloc::measure(|| k.reset_partition_schedule_sealed(&schedule));
    assert_eq!(r, SysResult::Ok(MAX_PARTITION_WINDOWS as u64));
    assert_eq!(c.bytes_allocated, 0, "a reset allocated {} bytes", c.bytes_allocated);
}
