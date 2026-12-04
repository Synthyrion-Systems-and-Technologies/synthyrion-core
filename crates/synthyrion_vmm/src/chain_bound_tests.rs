// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **R12 (CHAIN-BOUND-1): a chain walk takes at most `CHAIN_MAX_STEPS` steps, and one still going there is a counted chain fault** (lane F29-CAP, 2026-11-28).
//! The loops of `walk_into`, `walk_rev_into` and `links_into` were `for f in it.by_ref()` over the `Chain` iterator, ended only by the store's own count `n`; the WCET analyser cannot cost an iterator adaptor, nor bound a loop by a runtime count.
//! They are now counted loops of `CHAIN_MAX_STEPS = SORT_MAX_ENTRIES = 2^20` over `Chain::step`. A real chain never reaches it (a space holds at most 2^20 frames); a CYCLIC chain with a count above it does, and must stop there with a counted fault, not walk on.
//! The test builds exactly that (one table record whose `next_t` is itself, count `usize::MAX`) in a small in-crate memory and asserts the walk ENDS with a counted fault; a control chain of one frame, correctly counted, is no fault.
//! Plant `plant_chain_past_bound_silent` (the pair-loop's end-of-walk check is skipped) turns the past-the-bound test RED.
use super::*;
use alloc::boxed::Box;
use alloc::vec::Vec;

// the test double sits in an inline `#[cfg(test)] mod` so the WCET trait-dispatch scan (which strips such blocks) does not count it as an implementor of TableMem
#[cfg(test)]
mod small_mem {
    use super::*;
    /// A table memory of a few frames: the words and the sidecar of each, found by a linear scan (a test double).
    #[derive(Clone, Default)]
    pub struct SmallMem {
        frames: Vec<(u64, Vec<u64>, Vec<u32>)>,
    }

    impl TableMem for SmallMem {
        fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
            self.frames.iter().find(|f| f.0 == base).map(|f| (f.1.as_slice(), f.2.as_slice()))
        }
        fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
            self.frames.iter_mut().find(|f| f.0 == base).map(|f| (f.1.as_mut_slice(), f.2.as_mut_slice()))
        }
        fn provide(&mut self, table: u64, _sidecar: u64) -> bool {
            self.frames.push((table, alloc::vec![0u64; 512], alloc::vec![0u32; tablelink::SIDECAR_U32S]));
            true
        }
        fn clone_box(&self) -> Box<dyn TableMem> {
            Box::new(self.clone())
        }
        fn frames(&self) -> usize {
            self.frames.len()
        }
    }

}
use small_mem::SmallMem;

const ROOT: u64 = 0x1_0000;

/// A store with one table frame `ROOT`, owned by `ROOT`, on the table chain; its record's `next_t` is `next`, the store's table count is `n`.
fn store(next: u64, n: usize) -> ChargedTables<SmallMem> {
    let mut mem = SmallMem::default();
    assert!(mem.provide(ROOT, 0));
    let mut s = ChargedTables::new(mem);
    s.owner = ROOT;
    assert!(s.mem.tables_mut(ROOT).map(|(_, sd)| tablelink::format(sd, ROOT)).unwrap_or(false));
    let marker = s.marker(tablelink::F_TABLE);
    assert!(s.link_put(ROOT, tablelink::Link { marker, next_t: next, next_s: 0, side: 0 }));
    s.tab_head = ROOT;
    s.tab_n = n;
    s
}

fn release(s: &mut ChargedTables<SmallMem>) -> Option<usize> {
    let mut buf = [0u64; 8];
    let mut n = 0usize;
    let mut sink = FrameSink::new(&mut buf, &mut n);
    s.release_links_into(&mut sink)
}

#[test]
fn a_correctly_counted_one_frame_chain_is_no_fault() {
    let mut s = store(0, 1);
    assert_eq!(release(&mut s), Some(0));
    assert_eq!(s.link_faults(), 0, "the control chain is intact: no fault");
}

#[test]
fn a_cyclic_chain_with_a_count_past_the_bound_ends_at_the_bound_with_a_counted_fault() {
    // the record of ROOT points to itself and the count is usize::MAX: before R12 the pair loop walked `left` = usize::MAX steps
    let mut s = store(ROOT, usize::MAX);
    assert_eq!(s.link_faults(), 0);
    let got = release(&mut s);
    assert_eq!(got, Some(0), "the walk ended (it listed no pair frames)");
    assert!(s.link_faults() > 0, "a walk still going at CHAIN_MAX_STEPS is a counted chain fault, not a longer walk");
}
