// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 1: THE HEAP A TREE HOLDS IS CONSTANT IN ITS TABLE FRAMES.
//!
//! The tree's lists (its tables, the donated frames waiting in its supply, the ones it took) used to be kernel-heap collections that grew with the tree's table frames. They are chains through the frames' own
//! sidecars now. Over a window that allocates NOTHING after it is built (like the machine's physical window), adding 100 supply frames and building 60 new tables must leave the heap exactly as it was.
//! RED on the tree before this unit (the BTreeSet and the two Vecs grow); the control shows the counter is live.
#![forbid(unsafe_code)]

use synthyrion_vmm::{AddressSpace, ChargedTables, PRESENT, USER, WRITABLE};

const ROOT: u64 = 0x1_0000;
const RW: u64 = PRESENT | WRITABLE | USER;
const FRAME: u64 = 0x1000;


#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// A window that allocates NOTHING after it is built (like the machine's physical window): `n` frames of 512 words and a 1,024-word sidecar each, carved once up front; `provide` only marks a frame.
#[derive(Default)]
struct ArenaMem {
    n: usize,
    words: Vec<u64>,
    side: Vec<u32>,
    have: Vec<bool>,
}

impl ArenaMem {
    fn new(n: usize) -> Self {
        ArenaMem { n, words: vec![0; n * 512], side: vec![0; n * 1024], have: vec![false; n] }
    }
    fn idx(&self, f: u64) -> Option<usize> {
        let k = f.checked_sub(ROOT)?;
        (k % FRAME == 0 && (k / FRAME) < self.n as u64).then_some((k / FRAME) as usize)
    }
}

impl synthyrion_vmm::TableMem for ArenaMem {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        let i = self.idx(base)?;
        if !self.have.get(i).copied()? {
            return None;
        }
        Some((self.words.get(i * 512..(i + 1) * 512)?, self.side.get(i * 1024..(i + 1) * 1024)?))
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        let i = self.idx(base)?;
        if !self.have.get(i).copied()? {
            return None;
        }
        Some((self.words.get_mut(i * 512..(i + 1) * 512)?, self.side.get_mut(i * 1024..(i + 1) * 1024)?))
    }
    fn provide(&mut self, table: u64, _sidecar: u64) -> bool {
        match self.idx(table) {
            Some(i) => {
                if let Some(h) = self.have.get_mut(i) {
                    *h = true;
                }
                true
            }
            None => false,
        }
    }
    fn clone_box(&self) -> Box<dyn synthyrion_vmm::TableMem> {
        Box::new(ArenaMem { n: self.n, words: self.words.clone(), side: self.side.clone(), have: self.have.clone() })
    }
    fn frames(&self) -> usize {
        self.have.iter().filter(|h| **h).count()
    }
}

#[test]
fn the_heap_a_tree_holds_is_constant_in_its_table_frames() {
    let mut mem = ArenaMem::new(128);
    for k in 0..128u64 {
        assert!(synthyrion_vmm::TableMem::provide(&mut mem, ROOT + k * FRAME, 0));
    }
    let mut s = match AddressSpace::new_in(ROOT, ChargedTables::new(mem)) {
        Ok(s) => s,
        Err(_) => panic!("the root frame is provided"),
    };
    let supply: Vec<u64> = (10..=109).map(|k| ROOT + k * FRAME).collect();
    // warm: nothing in the measured block may owe its first allocation to luck of order
    assert_eq!(s.map(0x1000, 0x70_0000, RW), Ok(()));
    let ((), counts) = synthyrion_testalloc::measure(|| {
        s.add_table_frames(&supply);
        // thirty mappings in thirty different 1 GiB ranges: each builds a PD and a PT (the PDPT is shared)
        for i in 0..30u64 {
            assert_eq!(s.map(0x4000_0000 + i * (1 << 30), 0x71_0000 + i * FRAME, RW), Ok(()));
        }
    });
    let live = counts.bytes_allocated as i64 - counts.bytes_deallocated as i64;
    let (_, control) = synthyrion_testalloc::measure(|| std::mem::forget(std::hint::black_box(Box::new([7u64; 16]))));
    assert!(control.bytes_allocated >= 128, "the counting allocator is installed and sees a 128-byte allocation");
    println!("100 supply frames, 60 new tables: {} B allocated, {} B released, {live} B held", counts.bytes_allocated, counts.bytes_deallocated);
    assert_eq!(live, 0, "a tree's supply and table frames left {live} bytes on the heap: its lists grow with its table frames");
    assert_eq!(s.table_frames().len(), 1 + 3 + 60, "the tables are all there (root, the first map's three, sixty more)");
    assert_eq!(s.supplied_table_frames().len(), 60);
    assert!(!s.is_poisoned());
}

