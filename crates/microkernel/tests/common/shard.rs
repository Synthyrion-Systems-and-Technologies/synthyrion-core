// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SUITE-SPEED-5: shard a list of INDEPENDENT items over the cores, with the union proof. Included by path (`#[path = "common/shard.rs"] mod shard;`); each includer uses a subset.
//!
//! The items are cut into `threads` disjoint contiguous shards run in `std::thread::scope`; each shard gets its own tally (`T: Default`), and the helper ASSERTS that the shards
//! covered exactly `items.len()` indices (count) and each exactly once (index sum), so the union of the shards is the whole list. The first failing item stops every shard (a
//! planted fault is convicted in seconds, not after the slowest shard) and that shard's own panic message is the one re-raised.
#![allow(dead_code)]

/// Every core, 1 to 16.
pub fn all_cores() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16)
}

/// Run `body(index, &item, &mut tally)` for every item and return the per-shard tallies, in shard order.
pub fn sharded_items<I: Sync, T: Default + Send>(items: &[I], threads: usize, body: impl Fn(usize, &I, &mut T) + Sync) -> Vec<T> {
    let threads = threads.max(1);
    let total = items.len();
    let shard = total.div_ceil(threads).max(1);
    let body = &body;
    let failed = std::sync::atomic::AtomicBool::new(false);
    let failed = &failed;
    let out: Vec<(T, u64, u64)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                sc.spawn(move || {
                    let mut tally = T::default();
                    let (mut count, mut index_sum) = (0u64, 0u64);
                    for n in (t * shard).min(total)..((t + 1) * shard).min(total) {
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| body(n, &items[n], &mut tally)));
                        if let Err(payload) = ran {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            std::panic::resume_unwind(payload);
                        }
                        count += 1;
                        index_sum += n as u64;
                    }
                    (tally, count, index_sum)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
    });
    let total64 = total as u64;
    assert_eq!(out.iter().map(|o| o.1).sum::<u64>(), total64, "the shards cover exactly the whole list (count)");
    assert_eq!(out.iter().map(|o| o.2).sum::<u64>(), total64 * total64.saturating_sub(1) / 2, "the shards visit every index exactly once (index sum)");
    out.into_iter().map(|o| o.0).collect()
}
