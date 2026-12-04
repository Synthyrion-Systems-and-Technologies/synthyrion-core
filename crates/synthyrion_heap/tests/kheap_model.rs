// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! **KERNEL9 — the kernel heap core against a reference model.**
//!
//!   K1 RANDOMISED SEQUENCES vs a byte-exact ownership model: every allocation is in bounds, aligned to its
//!      request (1..=4096 and beyond), disjoint from every live allocation, and survives untouched until its
//!      free; the audit (`check`) holds throughout; counters equal the model's.
//!   K2 CUMULATIVE VOLUME far beyond the region: a 16 MiB region serves >= 1 GiB of allocate/free, and the
//!      high-water mark stays under the region.
//!   K3 ADVERSARIAL PATTERNS — sawtooth fragmentation, max-alignment runs, exhaust-then-drain, LIFO/FIFO —
//!      with fragmentation MEASURED and printed.
//!   K4 DOUBLE FREE and INVALID FREE are refused BY NAME and change nothing (the next allocations are still
//!      disjoint and the audit holds).
//!   K5 EXHAUSTION IS A VALUE, with the request in it; the heap keeps working after it.
//!   K6 CORRUPTED METADATA never panics: random byte damage, then operations, return `Result`s.
use synthyrion_heap::kheap::{meta_bytes_for, HeapError, KHeap, MAX_SLAB, PAGE};

/// Deterministic xorshift64*, so a failure names a seed that reproduces it.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Live {
    off: usize,
    size: usize,
    align: usize,
    id: u32,
}

/// A heap plus a byte-exact ownership map of its region.
struct Model {
    meta: Vec<u8>,
    owner: Vec<u32>,
    region: usize,
    live: Vec<Live>,
    next_id: u32,
    peak_requested: usize,
}

impl Model {
    fn new(region: usize) -> Model {
        let mut meta = vec![0u8; meta_bytes_for(region)];
        KHeap::format(&mut meta, region).expect("format");
        Model { meta, owner: vec![0; region], region, live: Vec::new(), next_id: 1, peak_requested: 0 }
    }
    fn heap(&mut self) -> KHeap<'_> {
        KHeap::attach(&mut self.meta).expect("attach")
    }
    fn alloc(&mut self, size: usize, align: usize) -> Result<usize, HeapError> {
        let off = self.heap().alloc(size, align)?;
        assert_eq!(off % align, 0, "K1-MISALIGNED off={off:#x} align={align}");
        assert!(off + size <= self.region, "K1-OUT-OF-BOUNDS off={off:#x} size={size}");
        let id = self.next_id;
        self.next_id += 1;
        for (i, o) in self.owner[off..off + size].iter_mut().enumerate() {
            assert_eq!(*o, 0, "K1-OVERLAP byte {:#x} already owned by allocation {}", off + i, *o);
            *o = id;
        }
        self.live.push(Live { off, size, align, id });
        let requested: usize = self.live.iter().map(|l| l.size).sum();
        self.peak_requested = self.peak_requested.max(requested);
        Ok(off)
    }
    fn free_index(&mut self, i: usize) {
        let l = self.live.swap_remove(i);
        for (k, o) in self.owner[l.off..l.off + l.size].iter_mut().enumerate() {
            assert_eq!(*o, l.id, "K1-CLOBBERED byte {:#x} of allocation {} is owned by {}", l.off + k, l.id, *o);
            *o = 0;
        }
        self.heap().free(l.off, l.size, l.align).unwrap_or_else(|e| panic!("K1-LIVE-FREE-REFUSED {e:?}"));
    }
    fn audit(&mut self) {
        let live_allocs = self.live.len();
        let requested: usize = self.live.iter().map(|l| l.size).sum();
        let h = self.heap();
        h.check().unwrap_or_else(|e| panic!("K1-AUDIT {e}"));
        let s = h.stats();
        assert_eq!((s.live_allocs, s.requested_live_bytes), (live_allocs, requested), "K1-COUNTERS");
    }
}

fn random_size(r: &mut Rng) -> usize {
    match r.below(10) {
        0..=5 => 1 + r.below(64) as usize,
        6 | 7 => 1 + r.below(MAX_SLAB as u64) as usize,
        8 => 1 + r.below(4 * PAGE as u64) as usize,
        _ => 1 + r.below(64 * PAGE as u64) as usize,
    }
}

fn random_align(r: &mut Rng) -> usize {
    1usize << r.below(13) // 1 ..= 4096
}

#[test]
fn k1_random_sequences_match_the_model() {
    for seed in [1u64, 0xDEAD_BEEF, 42, 7_777_777, 0x0123_4567_89AB_CDEF] {
        let mut r = Rng(seed);
        let mut m = Model::new(4 * 1024 * 1024);
        let (mut ok, mut refused) = (0u64, 0u64);
        for step in 0..20_000 {
            if m.live.is_empty() || r.below(100) < 55 {
                match m.alloc(random_size(&mut r), random_align(&mut r)) {
                    Ok(_) => ok += 1,
                    Err(HeapError::Exhausted { .. }) => refused += 1,
                    Err(e) => panic!("K1-UNEXPECTED seed={seed} step={step} {e:?}"),
                }
            } else {
                let i = r.below(m.live.len() as u64) as usize;
                m.free_index(i);
            }
            if step % 997 == 0 {
                m.audit();
            }
        }
        while !m.live.is_empty() {
            m.free_index(0);
        }
        m.audit();
        let s = m.heap().stats();
        assert_eq!((s.live_bytes, s.free_pages), (0, s.pages - s.meta_pages), "K1-DRAIN seed={seed}");
        println!("K1 seed={seed:#x} allocs_ok={ok} exhausted={refused} high_water={:#x} peak_requested={:#x}", s.high_water_bytes, m.peak_requested);
    }
}

#[test]
fn k2_cumulative_volume_far_beyond_the_region() {
    const REGION: usize = 16 * 1024 * 1024;
    let mut m = Model::new(REGION);
    let mut r = Rng(0x5EED);
    let mut cumulative = 0usize;
    let mut n = 0u64;
    while cumulative < 1024 * 1024 * 1024 {
        let size = random_size(&mut r);
        let align = random_align(&mut r);
        if m.live.len() >= 64 {
            let i = r.below(64) as usize;
            m.free_index(i);
        }
        m.alloc(size, align).unwrap_or_else(|e| panic!("K2-EXHAUSTED at cumulative={cumulative:#x} {e:?}"));
        cumulative += size;
        n += 1;
    }
    m.audit();
    let s = m.heap().stats();
    assert!(s.high_water_bytes < REGION, "K2-HIGH-WATER {:#x}", s.high_water_bytes);
    println!("K2 cumulative={cumulative:#x} ({} x the region) allocations={n} high_water={:#x} total_frees={}", cumulative / REGION, s.high_water_bytes, s.total_frees);
}

/// Measured, not asserted beyond sanity: what each adversarial pattern costs.
#[test]
fn k3_adversarial_patterns_with_fragmentation_measured() {
    const REGION: usize = 16 * 1024 * 1024;

    // (a) SAWTOOTH: fill with single-page runs, free every other one, then ask for two-page runs. First fit
    // cannot place one in the holes; this is the fragmentation a page-run allocator is expected to show.
    // (The first version freed by `swap_remove` index, which freed a CONTIGUOUS half and measured nothing:
    // it printed largest_free_run=2024 and "placed". Holes are now chosen by OFFSET parity.)
    let mut m = Model::new(REGION);
    while m.alloc(3000, 1).is_ok() {}
    let filled = m.live.len();
    let mut i = 0;
    while i < m.live.len() {
        if (m.live[i].off / PAGE) % 2 == 0 {
            m.free_index(i); // swap_remove: re-examine index i
        } else {
            i += 1;
        }
    }
    m.audit();
    let (free_pages, largest) = {
        let h = m.heap();
        (h.stats().free_pages, h.largest_free_run())
    };
    let two_page = m.alloc(2 * PAGE, 1);
    println!("K3a sawtooth: filled={filled} runs, free_pages={free_pages} largest_free_run={largest} two_page_request={:?}", two_page.map(|_| "placed"));
    assert!(free_pages >= filled / 2 - 1, "K3a half the runs were freed");
    assert!(largest <= 2, "K3a the holes must alternate, or this measures nothing");

    // (b) SMALL SLOTS INTERLEAVED ACROSS EVERY CLASS, then free all but one per page: pages stay pinned.
    let mut m = Model::new(REGION);
    let mut r = Rng(9);
    for _ in 0..20_000 {
        let class = 16usize << r.below(8);
        m.alloc(class, 1).expect("small");
    }
    let mut k = 0;
    while k < m.live.len() {
        if m.live[k].id % 8 != 0 {
            m.free_index(k);
        } else {
            k += 1;
        }
    }
    m.audit();
    let s = m.heap().stats();
    println!(
        "K3b pinned slabs: live={} requested={:#x} consumed={:#x} pages_in_use={} (internal+slab fragmentation {:.1}x)",
        s.live_allocs, s.requested_live_bytes, s.live_bytes, s.pages - s.meta_pages - s.free_pages,
        ((s.pages - s.meta_pages - s.free_pages) * PAGE) as f64 / s.requested_live_bytes.max(1) as f64
    );

    // (c) MAX ALIGNMENT beyond a page: runs land on the stride.
    let mut m = Model::new(REGION);
    for align in [8192usize, 16_384, 65_536, 1 << 20] {
        let off = m.alloc(5000, align).expect("aligned run");
        assert_eq!(off % align, 0);
    }
    m.audit();

    // (d) EXHAUST THEN DRAIN, LIFO and FIFO: the region comes back whole.
    for lifo in [true, false] {
        let mut m = Model::new(REGION);
        let mut r = Rng(if lifo { 3 } else { 4 });
        loop {
            match m.alloc(random_size(&mut r), random_align(&mut r)) {
                Ok(_) => {}
                Err(HeapError::Exhausted { .. }) => break,
                Err(e) => panic!("K3d {e:?}"),
            }
        }
        let s = m.heap().stats();
        let used_fraction = s.live_bytes as f64 / ((s.pages - s.meta_pages) * PAGE) as f64;
        let requested_fraction = s.requested_live_bytes as f64 / ((s.pages - s.meta_pages) * PAGE) as f64;
        while let Some(last) = m.live.len().checked_sub(1) {
            m.free_index(if lifo { last } else { 0 });
        }
        m.audit();
        let s2 = m.heap().stats();
        assert_eq!(s2.free_pages, s2.pages - s2.meta_pages, "K3d-NOT-WHOLE lifo={lifo}");
        assert_eq!(m.heap().largest_free_run(), s2.pages - s2.meta_pages, "K3d-NOT-COALESCED lifo={lifo}");
        println!("K3d exhausted at consumed={:.3} requested={:.3} of the data pages; drained {} -> whole", used_fraction, requested_fraction, if lifo { "LIFO" } else { "FIFO" });
    }
}

#[test]
fn k4_double_free_is_refused_by_name_and_corrupts_nothing() {
    let mut m = Model::new(1024 * 1024);
    let small = m.heap().alloc(24, 8).expect("small");
    let run = m.heap().alloc(3 * PAGE, 1).expect("run");
    let neighbour = m.heap().alloc(24, 8).expect("neighbour"); // keeps the slab page live
    m.heap().free(small, 24, 8).expect("first free");
    m.heap().free(run, 3 * PAGE, 1).expect("first free");
    let before = m.heap().stats();

    assert_eq!(m.heap().free(small, 24, 8), Err(HeapError::DoubleFree { offset: small }), "K4-DOUBLE-FREE-SLOT-ACCEPTED");
    assert_eq!(m.heap().free(run, 3 * PAGE, 1), Err(HeapError::DoubleFree { offset: run }), "K4-DOUBLE-FREE-RUN-ACCEPTED");
    let after = m.heap().stats();
    assert_eq!(after.refused_frees, before.refused_frees + 2);
    assert_eq!((after.live_allocs, after.live_bytes, after.free_pages), (before.live_allocs, before.live_bytes, before.free_pages));
    m.heap().check().expect("K4-AUDIT-AFTER-REFUSAL");

    // The bytes are handed out ONCE: two fresh allocations of the same shape are different slots.
    let a = m.heap().alloc(24, 8).expect("a");
    let b = m.heap().alloc(24, 8).expect("b");
    assert!(a != b && a != neighbour && b != neighbour, "K4-SLOT-ISSUED-TWICE a={a:#x} b={b:#x} n={neighbour:#x}");
}

#[test]
fn k4b_invalid_frees_are_refused_by_name() {
    let region = 1024 * 1024;
    let mut m = Model::new(region);
    let slot = m.heap().alloc(100, 1).expect("slot"); // 128-byte class
    let run = m.heap().alloc(2 * PAGE, 1).expect("run");
    let h = &mut m.heap();
    assert_eq!(h.free(slot + 1, 100, 1), Err(HeapError::FreeMisaligned { offset: slot + 1 }));
    assert_eq!(h.free(run + PAGE, 2 * PAGE, 1), Err(HeapError::FreeMisaligned { offset: run + PAGE }));
    assert_eq!(h.free(run + 8, 2 * PAGE, 1), Err(HeapError::FreeMisaligned { offset: run + 8 }));
    assert_eq!(h.free(slot, 300, 1), Err(HeapError::LayoutMismatch { offset: slot, size: 300, align: 1, held: 128 }));
    assert_eq!(h.free(run, PAGE, 1), Err(HeapError::LayoutMismatch { offset: run, size: PAGE, align: 1, held: 2 * PAGE }));
    assert_eq!(h.free(region, 8, 1), Err(HeapError::FreeOutsideRegion { offset: region }));
    assert_eq!(h.free(usize::MAX, 8, 1), Err(HeapError::FreeOutsideRegion { offset: usize::MAX }));
    assert_eq!(h.free(0, 8, 1), Err(HeapError::FreeOfMetadata { offset: 0 }));
    assert_eq!(h.free(slot, 0, 1), Err(HeapError::BadLayout { size: 0, align: 1 }));
    assert_eq!(h.free(slot, 8, 3), Err(HeapError::BadLayout { size: 8, align: 3 }));
    assert_eq!(h.stats().refused_frees, 10);
    h.check().expect("K4b-AUDIT");
    // And the real frees still work.
    h.free(slot, 100, 1).expect("slot");
    h.free(run, 2 * PAGE, 1).expect("run");
    h.check().expect("K4b-AUDIT-2");
    let names: Vec<&str> = [
        HeapError::DoubleFree { offset: 0 },
        HeapError::FreeMisaligned { offset: 0 },
        HeapError::LayoutMismatch { offset: 0, size: 0, align: 0, held: 0 },
        HeapError::Exhausted { size: 0, align: 0, need: 0 },
    ]
    .iter()
    .map(|e| e.name())
    .collect();
    assert_eq!(names, ["double-free", "free-misaligned", "layout-mismatch", "exhausted"]);
}

#[test]
fn k5_exhaustion_is_a_value_and_the_heap_keeps_working() {
    let region = 256 * PAGE;
    let mut m = Model::new(region);
    let err = loop {
        match m.alloc(3 * PAGE, 1) {
            Ok(_) => {}
            Err(e) => break e,
        }
    };
    assert_eq!(err, HeapError::Exhausted { size: 3 * PAGE, align: 1, need: 3 * PAGE }, "K5-WRONG-ERROR");
    assert_eq!(m.heap().stats().failed_allocs, 1);
    m.free_index(0);
    m.alloc(3 * PAGE, 1).expect("K5-NO-REUSE-AFTER-EXHAUSTION");
    m.audit();
    // Geometry refusals are values too.
    let mut tiny = vec![0u8; 10];
    assert!(matches!(KHeap::format(&mut tiny, region), Err(HeapError::MetadataTooSmall { .. })));
    // A ONE-page region: its metadata (header + one record) needs that whole page, so nothing is left to
    // issue. (Two pages is NOT too small -- one metadata page, one data page -- and the first version of
    // this line asserted otherwise; the allocator was right and the test was wrong.)
    let mut one = vec![0u8; meta_bytes_for(PAGE)];
    assert!(matches!(KHeap::format(&mut one, PAGE), Err(HeapError::RegionTooSmall { pages: 1 })));
    let mut two = vec![0u8; meta_bytes_for(2 * PAGE)];
    assert!(KHeap::format(&mut two, 2 * PAGE).is_ok(), "a two-page region has one data page and must format");
    let mut junk = vec![0xA5u8; 4096];
    assert_eq!(KHeap::attach(&mut junk).err(), Some(HeapError::NotFormatted));
}

#[test]
fn k6_corrupted_metadata_never_panics() {
    let region = 1024 * 1024;
    let mut r = Rng(0xC0FFEE);
    let mut outcomes = [0u64; 3]; // ok, err, attach refused
    for round in 0..400 {
        let mut meta = vec![0u8; meta_bytes_for(region)];
        {
            let mut h = KHeap::format(&mut meta, region).expect("format");
            let mut live = Vec::new();
            for _ in 0..200 {
                let (s, a) = (random_size(&mut r) % (8 * PAGE) + 1, random_align(&mut r));
                if let Ok(o) = h.alloc(s, a) {
                    live.push((o, s, a));
                }
            }
            for (o, s, a) in live.iter().take(50) {
                h.free(*o, *s, *a).expect("pre-damage free");
            }
        }
        // Damage: flip random bytes anywhere in the metadata, header included on some rounds.
        let flips = 1 + r.below(64) as usize;
        for _ in 0..flips {
            let at = if round % 5 == 0 { r.below(128) as usize } else { r.below(meta.len() as u64) as usize };
            meta[at] ^= 1 << r.below(8);
        }
        match KHeap::attach(&mut meta) {
            Err(_) => outcomes[2] += 1,
            Ok(mut h) => {
                for _ in 0..300 {
                    let res = if r.below(2) == 0 {
                        h.alloc(random_size(&mut r), random_align(&mut r)).map(|_| ())
                    } else {
                        h.free((r.below(region as u64) as usize) & !15, 1 + r.below(PAGE as u64 * 2) as usize, random_align(&mut r))
                    };
                    outcomes[res.is_err() as usize] += 1;
                }
                let _ = h.check();
                let _ = h.largest_free_run();
            }
        }
    }
    println!("K6 corrupted rounds: op ok={} op err={} attach refused={}", outcomes[0], outcomes[1], outcomes[2]);
    assert!(outcomes[1] > 0 && outcomes[0] > 0, "K6 must exercise both outcomes");
}

// ════════════════════════════════════════════════════════════════════════════════════════════════════
// HEAP-1 (2026-10-25): THE SEVEN INVARIANTS, MODEL-CHECKED, EACH WITH A PLANT THAT TURNS IT RED BY NAME
// ════════════════════════════════════════════════════════════════════════════════════════════════════
//
// The owner's list (HEAP-1), as checkers over a system-under-test (`Sut`) that is the REAL `KHeap` plus a byte store for the
// region (so contents can be checked):
//
//   INV-NO-OVERLAP     no two live blocks overlap                         (+ INV-ALIGNED: every block is aligned to its request)
//   INV-IN-HEAP        every block lies inside the data part of the heap
//   INV-REUSE          a freed block is reusable, and ONLY ONCE (INV-REUSE-ONCE)
//   INV-DOUBLE-FREE    a double free is refused by name;  INV-FOREIGN-FREE: a foreign / interior / mis-sized / outside free is refused;
//                      INV-REFUSAL-HARMLESS: after any refusal the heap audit holds and nothing is issued twice
//   INV-REALLOC        realloc keeps the first min(old, new) bytes;  INV-REALLOC-OOM: a refused growth keeps the old block live and intact
//   INV-COALESCE       freeing every block, in ANY order, leaves one free run (the audit holds, the largest run is every data page)
//   INV-OOM            exhaustion (and an absurd request) is `Err`, never `Ok`, never a panic, and leaves the heap consistent
//
// BOUNDS (stated, not hidden):
//   * EXHAUSTIVE: every sequence of up to `DFS_DEPTH` (6) operations over a 16-page (64 KiB) region, the alloc menu
//     {16, 100, 2048, 2049, 4096, 4096@4096, 3*4096+1} bytes and every free of a live block. Every state reached is audited (`check`)
//     and compared with the ownership map.
//   * EXHAUSTIVE: every ORDER of freeing 6 adjacent blocks (720 orders x 3 shapes).
//   * SWEPT: realloc over 13 old sizes x 13 new sizes x 4 alignments (676 cases) with live neighbours on both sides.
//   * RANDOMISED (not exhaustive): K1 (20,000 steps x 5 seeds on 4 MiB), K2 (>= 1 GiB through 16 MiB), K6 (corrupted metadata).
// NOT COVERED: concurrency (the allocator takes `&mut self`; the lock is the pointer half's), regions beyond the 16 MiB / 4 MiB the
// random runs use (65,535 pages), and the pointer half (offset <-> address) -- that is the boot image's, argued and host-tested there.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Plant {
    None,
    /// hands the SAME block to the second allocation of a size
    Overlap,
    /// returns an offset past the end of the heap for a page-sized request
    OutOfHeap,
    /// `free` reports success and releases nothing
    NoReuse,
    /// `free` swallows the double-free refusal and reports success
    DoubleFreeAccepted,
    /// `free` swallows every foreign-free refusal and reports success
    ForeignFreeAccepted,
    /// realloc moves the block and forgets to copy
    ReallocNoCopy,
    /// realloc copies only half of min(old, new)
    ReallocShortCopy,
    /// `free` of a multi-page run leaves a stale tail record behind (the free list is no longer consistent)
    CoalesceBroken,
    /// exhaustion is answered with a block, not a refusal
    OomAnswered,
    /// `free` reports success when the heap refuses it as Corrupt (a clamped count, a hidden disagreement)
    SwallowCorrupt,
}

#[derive(Clone)]
struct Sut {
    meta: Vec<u8>,
    mem: Vec<u8>,
    region: usize,
    plant: Plant,
    last_by_size: Vec<(usize, usize)>,
}

impl Sut {
    fn new(region: usize, plant: Plant) -> Sut {
        let mut meta = vec![0u8; meta_bytes_for(region)];
        KHeap::format(&mut meta, region).expect("format");
        Sut { meta, mem: vec![0; region], region, plant, last_by_size: Vec::new() }
    }
    fn heap(&mut self) -> KHeap<'_> {
        KHeap::attach(&mut self.meta).expect("attach")
    }
    fn data_start(&mut self) -> usize {
        self.heap().stats().meta_pages * PAGE
    }
    fn data_pages(&mut self) -> usize {
        let s = self.heap().stats();
        s.pages - s.meta_pages
    }
    fn alloc(&mut self, size: usize, align: usize) -> Result<usize, HeapError> {
        if self.plant == Plant::Overlap {
            if let Some((_, off)) = self.last_by_size.iter().find(|(s, _)| *s == size) {
                return Ok(*off);
            }
        }
        let r = self.heap().alloc(size, align);
        match (&r, self.plant) {
            (Ok(off), Plant::Overlap) => self.last_by_size.push((size, *off)),
            (Ok(off), Plant::OutOfHeap) if size >= PAGE => return Ok(*off + self.region),
            (Err(HeapError::Exhausted { .. }), Plant::OomAnswered) => return Ok(PAGE),
            _ => {}
        }
        r
    }
    fn free(&mut self, off: usize, size: usize, align: usize) -> Result<(), HeapError> {
        match self.plant {
            Plant::NoReuse => return Ok(()),
            Plant::SwallowCorrupt => {
                return match self.heap().free(off, size, align) {
                    Err(HeapError::Corrupt { .. }) => Ok(()),
                    other => other,
                };
            }
            Plant::DoubleFreeAccepted => {
                return match self.heap().free(off, size, align) {
                    Err(HeapError::DoubleFree { .. }) => Ok(()),
                    other => other,
                };
            }
            Plant::ForeignFreeAccepted => {
                return match self.heap().free(off, size, align) {
                    Err(HeapError::FreeMisaligned { .. })
                    | Err(HeapError::LayoutMismatch { .. })
                    | Err(HeapError::FreeOutsideRegion { .. })
                    | Err(HeapError::FreeOfMetadata { .. })
                    | Err(HeapError::BadLayout { .. }) => Ok(()),
                    other => other,
                };
            }
            _ => {}
        }
        let r = self.heap().free(off, size, align);
        if self.plant == Plant::CoalesceBroken && r.is_ok() && size >= 2 * PAGE {
            // leave a stale TAIL record (kind 3) on the second page of the run just freed
            let rec = 128 + (off / PAGE + 1) * 48;
            self.meta[rec] = 3;
        }
        r
    }
    /// realloc as the pointer half does it: the heap decides, THIS copies, then frees the old block.
    fn realloc(&mut self, off: usize, old: usize, align: usize, new: usize) -> Result<usize, HeapError> {
        let plan = self.heap().realloc_plan(off, old, align, new)?;
        if plan.moved {
            let n = match self.plant {
                Plant::ReallocNoCopy => 0,
                Plant::ReallocShortCopy => plan.copy_len / 2,
                _ => plan.copy_len,
            };
            self.mem.copy_within(off..off + n, plan.offset);
            self.heap().free(off, old, align).expect("realloc: the old block must still be freeable");
        }
        Ok(plan.offset)
    }
    fn audit(&mut self) -> Result<(), String> {
        self.heap().check().map_err(|e| format!("INV-AUDIT {e}"))
    }
}

/// The ownership map the checkers share: which live allocation owns each byte of the region.
#[derive(Clone)]
struct Own {
    owner: Vec<u32>,
    live: Vec<(usize, usize, usize, u32)>, // off, size, align, id
    next: u32,
}

impl Own {
    fn new(region: usize) -> Own {
        Own { owner: vec![0; region], live: Vec::new(), next: 1 }
    }
    /// Record a block the SUT claims to have issued, naming the invariant it breaks.
    fn issue(&mut self, s: &mut Sut, off: usize, size: usize, align: usize) -> Result<u32, String> {
        if off % align != 0 {
            return Err(format!("INV-ALIGNED off={off:#x} align={align}"));
        }
        let start = s.data_start();
        if off < start || off.checked_add(size).is_none_or(|e| e > s.region) {
            return Err(format!("INV-IN-HEAP off={off:#x} size={size} data=[{start:#x},{:#x})", s.region));
        }
        let id = self.next;
        self.next += 1;
        for b in off..off + size {
            if self.owner[b] != 0 {
                return Err(format!("INV-NO-OVERLAP byte {b:#x} already owned by {}", self.owner[b]));
            }
            self.owner[b] = id;
        }
        self.live.push((off, size, align, id));
        Ok(id)
    }
    fn retire(&mut self, i: usize) -> (usize, usize, usize) {
        let (off, size, align, id) = self.live.swap_remove(i);
        for b in off..off + size {
            assert_eq!(self.owner[b], id, "model bug");
            self.owner[b] = 0;
        }
        (off, size, align)
    }
}

fn pattern(id: u32, i: usize) -> u8 {
    (id as usize).wrapping_mul(31).wrapping_add(i.wrapping_mul(7)) as u8 | 1
}

fn fill(s: &mut Sut, off: usize, size: usize, id: u32) {
    for i in 0..size {
        s.mem[off + i] = pattern(id, i);
    }
}

/// INV-NO-OVERLAP, INV-IN-HEAP, INV-ALIGNED: a long random run, every issue checked against the ownership map.
fn inv_no_overlap_in_heap(plant: Plant) -> Result<(), String> {
    let mut s = Sut::new(4 * 1024 * 1024, plant);
    let mut own = Own::new(s.region);
    let mut r = Rng(0x4845_4150);
    for _ in 0..4_000 {
        if own.live.is_empty() || r.below(100) < 58 {
            let (size, align) = (random_size(&mut r), random_align(&mut r));
            match s.alloc(size, align) {
                Ok(off) => {
                    own.issue(&mut s, off, size, align)?;
                }
                Err(HeapError::Exhausted { .. }) => {}
                Err(e) => return Err(format!("unexpected {e:?}")),
            }
        } else {
            let i = r.below(own.live.len() as u64) as usize;
            let (off, size, align) = own.retire(i);
            s.free(off, size, align).map_err(|e| format!("INV-LIVE-FREE-REFUSED {e:?}"))?;
        }
    }
    s.audit()
}

/// INV-REUSE / INV-REUSE-ONCE, for page runs and for slab slots.
fn inv_reuse(plant: Plant) -> Result<(), String> {
    for (size, align) in [(PAGE, 1usize), (3 * PAGE, 1), (16, 16), (100, 1), (2048, 8)] {
        let mut s = Sut::new(48 * PAGE, plant);
        let mut blocks = Vec::new();
        loop {
            match s.alloc(size, align) {
                Ok(o) => blocks.push(o),
                Err(HeapError::Exhausted { .. }) => break,
                Err(e) => return Err(format!("unexpected {e:?}")),
            }
        }
        let victim = blocks[blocks.len() / 2];
        s.free(victim, size, align).map_err(|e| format!("INV-REUSE free refused {e:?}"))?;
        match s.alloc(size, align) {
            Ok(o) if o == victim => {}
            Ok(o) => return Err(format!("INV-REUSE size={size}: the freed block {victim:#x} was not the one reissued ({o:#x})")),
            Err(e) => return Err(format!("INV-REUSE size={size}: the freed block was not reusable ({e:?})")),
        }
        if let Ok(o) = s.alloc(size, align) {
            return Err(format!("INV-REUSE-ONCE size={size}: a second request was served ({o:#x}) from one freed block"));
        }
    }
    Ok(())
}

/// INV-DOUBLE-FREE, INV-FOREIGN-FREE, INV-REFUSAL-HARMLESS.
fn inv_double_and_foreign_free(plant: Plant) -> Result<(), String> {
    let mut s = Sut::new(64 * PAGE, plant);
    let slot = s.alloc(100, 1).map_err(|e| format!("{e:?}"))?;
    let run = s.alloc(3 * PAGE, 1).map_err(|e| format!("{e:?}"))?;
    let keep = s.alloc(100, 1).map_err(|e| format!("{e:?}"))?;
    s.free(slot, 100, 1).map_err(|e| format!("{e:?}"))?;
    s.free(run, 3 * PAGE, 1).map_err(|e| format!("{e:?}"))?;
    if s.free(slot, 100, 1).is_ok() {
        return Err("INV-DOUBLE-FREE a second free of a slot was accepted".into());
    }
    if s.free(run, 3 * PAGE, 1).is_ok() {
        return Err("INV-DOUBLE-FREE a second free of a run was accepted".into());
    }
    let live_slot = s.alloc(200, 1).map_err(|e| format!("{e:?}"))?; // 256-byte class: a different shape from `keep`
    let live_run = s.alloc(2 * PAGE, 1).map_err(|e| format!("{e:?}"))?;
    let region = s.region;
    for (what, off, size, align) in [
        ("interior of a slot", live_slot + 1, 200usize, 1usize),
        ("interior of a run", live_run + 8, 2 * PAGE, 1),
        ("second page of a run", live_run + PAGE, 2 * PAGE, 1),
        ("wrong size class", live_slot, 20, 1),
        ("wrong page count", live_run, PAGE, 1),
        ("past the heap", region, 8, 1),
        ("far past the heap", usize::MAX, 8, 1),
        ("the metadata", 0, 8, 1),
        ("zero size", live_slot, 0, 1),
        ("bad alignment", live_slot, 8, 3),
    ] {
        if s.free(off, size, align).is_ok() {
            return Err(format!("INV-FOREIGN-FREE accepted: {what}"));
        }
    }
    s.audit().map_err(|e| format!("INV-REFUSAL-HARMLESS {e}"))?;
    let (a, b) = (s.alloc(100, 1).map_err(|e| format!("{e:?}"))?, s.alloc(100, 1).map_err(|e| format!("{e:?}"))?);
    if a == b || a == keep || b == keep || a == live_slot || b == live_slot {
        return Err(format!("INV-REFUSAL-HARMLESS a refused free let a block be issued twice ({a:#x}, {b:#x})"));
    }
    Ok(())
}

/// INV-REALLOC and INV-REALLOC-OOM.
fn inv_realloc(plant: Plant) -> Result<(), String> {
    let sizes = [1usize, 15, 16, 17, 100, 2048, 2049, 4096, 4097, 5000, 8192, 3 * PAGE + 1, 20_000];
    let aligns = [1usize, 8, 64, PAGE];
    for &old in &sizes {
        for &new in &sizes {
            for &align in &aligns {
                let mut s = Sut::new(96 * PAGE, plant);
                let mut own = Own::new(s.region);
                let before = s.alloc(40, 8).map_err(|e| format!("{e:?}"))?;
                own.issue(&mut s, before, 40, 8)?;
                let off = s.alloc(old, align).map_err(|e| format!("{e:?}"))?;
                let id = own.issue(&mut s, off, old, align)?;
                let after = s.alloc(40, 8).map_err(|e| format!("{e:?}"))?;
                let after_id = own.issue(&mut s, after, 40, 8)?;
                fill(&mut s, off, old, id);
                fill(&mut s, after, 40, after_id);
                let moved_to = s.realloc(off, old, align, new).map_err(|e| format!("INV-REALLOC refused old={old} new={new} align={align}: {e:?}"))?;
                let keep = old.min(new);
                for i in 0..keep {
                    if s.mem[moved_to + i] != pattern(id, i) {
                        return Err(format!("INV-REALLOC old={old} new={new} align={align}: byte {i} of {keep} not preserved"));
                    }
                }
                // the old block is gone, the new one is the only owner of its range
                let idx = own.live.iter().position(|l| l.3 == id).expect("live");
                own.retire(idx);
                own.issue(&mut s, moved_to, new, align)?;
                for i in 0..40 {
                    if s.mem[after + i] != pattern(after_id, i) {
                        return Err(format!("INV-REALLOC old={old} new={new}: the neighbour was clobbered"));
                    }
                }
                s.audit()?;
                // the new layout is the one that frees
                s.free(moved_to, new, align).map_err(|e| format!("INV-REALLOC the reallocated block would not free: {e:?}"))?;
            }
        }
    }
    // INV-REALLOC-OOM: growth that cannot be served keeps the old block live and intact.
    let mut s = Sut::new(8 * PAGE, plant);
    let off = s.alloc(100, 1).map_err(|e| format!("{e:?}"))?;
    for i in 0..100 {
        s.mem[off + i] = 0x5A;
    }
    while s.alloc(PAGE, 1).is_ok() {}
    match s.realloc(off, 100, 1, 3 * PAGE) {
        Err(HeapError::Exhausted { .. }) => {}
        other => return Err(format!("INV-REALLOC-OOM growth beyond the heap answered {other:?}")),
    }
    if s.mem[off..off + 100].iter().any(|&b| b != 0x5A) {
        return Err("INV-REALLOC-OOM the old block was damaged by a refused growth".into());
    }
    s.free(off, 100, 1).map_err(|e| format!("INV-REALLOC-OOM the old block is no longer live: {e:?}"))?;
    s.audit()
}

/// Every permutation of `0..n`.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(cur: &mut Vec<usize>, used: &mut Vec<bool>, n: usize, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                go(cur, used, n, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    go(&mut Vec::new(), &mut vec![false; n], n, &mut out);
    out
}

/// INV-COALESCE: free six adjacent blocks in EVERY order (720 x 3 shapes); one free run must result.
fn inv_coalesce(plant: Plant) -> Result<(), String> {
    for (size, align) in [(2 * PAGE, 1usize), (PAGE, 1), (2048, 1)] {
        for order in permutations(6) {
            let mut s = Sut::new(40 * PAGE, plant);
            let mut blocks = Vec::new();
            for _ in 0..6 {
                blocks.push(s.alloc(size, align).map_err(|e| format!("{e:?}"))?);
            }
            for &i in &order {
                s.free(blocks[i], size, align).map_err(|e| format!("INV-COALESCE free refused {e:?}"))?;
            }
            s.audit().map_err(|e| format!("INV-COALESCE {e} (size={size} order={order:?})"))?;
            let (run, data) = (s.heap().largest_free_run(), s.data_pages());
            if run != data {
                return Err(format!("INV-COALESCE size={size} order={order:?}: largest free run {run} of {data} data pages"));
            }
            s.alloc(data * PAGE, 1).map_err(|e| format!("INV-COALESCE the whole data area could not be issued after the drain: {e:?}"))?;
        }
    }
    Ok(())
}

/// INV-OOM: exhaustion is a refusal; an absurd request is a refusal; neither damages the heap.
fn inv_oom(plant: Plant) -> Result<(), String> {
    let mut s = Sut::new(32 * PAGE, plant);
    let mut r = Rng(0x00AA);
    let mut held = Vec::new();
    let mut refused = 0;
    while refused < 50 {
        let (size, align) = (random_size(&mut r) % (3 * PAGE) + 1, random_align(&mut r));
        match s.alloc(size, align) {
            Ok(o) => held.push((o, size, align)),
            Err(HeapError::Exhausted { .. }) => refused += 1,
            Err(e) => return Err(format!("unexpected {e:?}")),
        }
        if held.len() > 4_000 {
            return Err("INV-OOM never exhausted".into());
        }
    }
    // drain the last scraps so even the smallest request is refused
    while let Ok(o) = s.alloc(16, 1) {
        held.push((o, 16, 1));
    }
    while let Ok(o) = s.alloc(PAGE, 1) {
        held.push((o, PAGE, 1));
    }
    for (size, align) in [(16, 1), (PAGE, 1), (usize::MAX, 1), (usize::MAX - 4095, 1), (usize::MAX / 2, 8), (1 << 40, 1), (16, 1 << 40), (PAGE, 1 << 62)] {
        match s.alloc(size, align) {
            Err(HeapError::Exhausted { .. }) | Err(HeapError::BadLayout { .. }) => {}
            Ok(o) => return Err(format!("INV-OOM request ({size:#x}, {align:#x}) was answered with a block {o:#x}")),
            Err(e) => return Err(format!("INV-OOM request ({size:#x}, {align:#x}) answered {e:?}")),
        }
    }
    s.audit().map_err(|e| format!("INV-OOM {e}"))?;
    let (o, size, align) = held[0];
    s.free(o, size, align).map_err(|e| format!("INV-OOM the heap would not free after exhaustion: {e:?}"))?;
    s.audit()
}

/// The bounded-exhaustive search: every operation sequence up to `DFS_DEPTH` over a 16-page region.
const DFS_DEPTH: usize = 6;
const DFS_MENU: [(usize, usize); 7] = [(16, 1), (100, 1), (2048, 1), (2049, 1), (PAGE, 1), (PAGE, PAGE), (3 * PAGE + 1, 1)];

fn dfs(s: &Sut, own: &Own, depth: usize, states: &mut u64) -> Result<(), String> {
    *states += 1;
    if depth == DFS_DEPTH {
        return Ok(());
    }
    for &(size, align) in &DFS_MENU {
        let (mut s2, mut own2) = (s.clone(), own.clone());
        match s2.alloc(size, align) {
            Ok(off) => {
                own2.issue(&mut s2, off, size, align)?;
                s2.audit()?;
                dfs(&s2, &own2, depth + 1, states)?;
            }
            Err(HeapError::Exhausted { .. }) => {
                s2.audit()?;
            }
            Err(e) => return Err(format!("unexpected {e:?}")),
        }
    }
    for i in 0..own.live.len() {
        let (mut s2, mut own2) = (s.clone(), own.clone());
        let (off, size, align) = own2.retire(i);
        s2.free(off, size, align).map_err(|e| format!("INV-LIVE-FREE-REFUSED {e:?}"))?;
        s2.audit()?;
        dfs(&s2, &own2, depth + 1, states)?;
    }
    Ok(())
}

fn inv_exhaustive(plant: Plant) -> Result<u64, String> {
    let s = Sut::new(16 * PAGE, plant);
    let own = Own::new(s.region);
    let mut states = 0;
    dfs(&s, &own, 0, &mut states)?;
    Ok(states)
}

/// INV-EXACT-COUNT (HEAP-1 tightening): a count that must be EXACT is refused when it disagrees with the records, never clamped.
/// A heap whose `used`, live-allocs, live-bytes, requested-bytes or free-page count has been corrupted must answer `Corrupt` to the
/// operation that depends on it, and must have changed NOTHING (the same free succeeds once the damage is repaired).
fn inv_exact_counts(plant: Plant) -> Result<(), String> {
    const H_FREE_PAGES: usize = 40;
    const H_LIVE_ALLOCS: usize = 48;
    const H_LIVE_BYTES: usize = 56;
    const H_REQUESTED: usize = 104;
    fn r64(m: &[u8], o: usize) -> u64 {
        u64::from_le_bytes(m[o..o + 8].try_into().unwrap())
    }
    fn w64(m: &mut [u8], o: usize, v: u64) {
        m[o..o + 8].copy_from_slice(&v.to_le_bytes());
    }
    // (what is corrupted, the block it is corrupted under)
    for (what, size, align) in [
        ("slab used=0", 100usize, 1usize),
        ("live allocs=0", 100, 1),
        ("live bytes=0", 100, 1),
        ("requested=0", 100, 1),
        ("free pages=pages (slab page cannot be given back)", 16, 1),
        ("live allocs=0 (run)", 3 * PAGE, 1),
        ("live bytes=0 (run)", 3 * PAGE, 1),
        ("free pages=pages (run)", 3 * PAGE, 1),
    ] {
        let mut s = Sut::new(64 * PAGE, plant);
        let off = s.alloc(size, align).map_err(|e| format!("{e:?}"))?;
        let _other = s.alloc(size, align).map_err(|e| format!("{e:?}"))?; // keeps a slab page from being the last block
        let page = off / PAGE;
        let used_at = 128 + page * 48 + 2;
        let pages = s.region / PAGE;
        // damage
        let (field, saved) = match what {
            "slab used=0" => (used_at, u64::from(s.meta[used_at]) | u64::from(s.meta[used_at + 1]) << 8),
            w if w.starts_with("live allocs=0") => (H_LIVE_ALLOCS, r64(&s.meta, H_LIVE_ALLOCS)),
            w if w.starts_with("live bytes=0") => (H_LIVE_BYTES, r64(&s.meta, H_LIVE_BYTES)),
            "requested=0" => (H_REQUESTED, r64(&s.meta, H_REQUESTED)),
            _ => (H_FREE_PAGES, r64(&s.meta, H_FREE_PAGES)),
        };
        let damage = |meta: &mut Vec<u8>, repair: bool| {
            let v = if repair { saved } else if what.starts_with("free pages") { pages as u64 } else { 0 };
            if field == used_at {
                meta[used_at] = v as u8;
                meta[used_at + 1] = (v >> 8) as u8;
            } else {
                w64(meta, field, v);
            }
        };
        // for the slab "free pages" case the page must be the LAST block of its slab so the page really goes back: free the neighbour first
        if what.starts_with("free pages=pages (slab") {
            s.free(_other, size, align).map_err(|e| format!("{e:?}"))?;
        }
        damage(&mut s.meta, false);
        let before: Vec<u8> = s.meta.clone();
        match s.free(off, size, align) {
            Ok(()) => return Err(format!("INV-EXACT-COUNT {what}: the free of a live block SUCCEEDED against a corrupted count")),
            Err(HeapError::Corrupt { .. }) => {}
            Err(e) => return Err(format!("INV-EXACT-COUNT {what}: refused, but as {e:?} and not Corrupt")),
        }
        // nothing changed except the refused-free statistic (header bytes 96..104)
        let mut after = s.meta.clone();
        after[96..104].copy_from_slice(&before[96..104]);
        if after != before {
            let at = (0..before.len()).find(|&i| after[i] != before[i]).unwrap_or(0);
            return Err(format!("INV-EXACT-COUNT {what}: the refused free CHANGED metadata (first byte {at})"));
        }
        // repair the one counter: the same free now succeeds, so the refusal was exactly the disagreement
        damage(&mut s.meta, true);
        s.free(off, size, align).map_err(|e| format!("INV-EXACT-COUNT {what}: after repair the free was refused: {e:?}"))?;
        s.audit()?;
    }
    // the allocation side: a live-allocs counter that cannot take one more block refuses, and issues nothing
    let mut s = Sut::new(64 * PAGE, plant);
    w64(&mut s.meta, H_LIVE_ALLOCS, u64::MAX);
    match s.alloc(100, 1) {
        Err(HeapError::Corrupt { .. }) => {}
        other => return Err(format!("INV-EXACT-COUNT live allocs=u64::MAX: alloc answered {other:?}, not Corrupt")),
    }
    Ok(())
}

type Check = fn(Plant) -> Result<(), String>;

/// The real heap passes every checker; every plant is convicted by the checker whose NAME it carries.
#[test]
fn heap1_every_invariant_holds_and_every_plant_turns_it_red_by_name() {
    let checks: [(&str, Check); 8] = [
        ("inv_exact_counts", inv_exact_counts),
        ("inv_no_overlap_in_heap", inv_no_overlap_in_heap),
        ("inv_reuse", inv_reuse),
        ("inv_double_and_foreign_free", inv_double_and_foreign_free),
        ("inv_realloc", inv_realloc),
        ("inv_coalesce", inv_coalesce),
        ("inv_oom", inv_oom),
        ("inv_exhaustive", |p| inv_exhaustive(p).map(|_| ())),
    ];
    for (name, c) in checks {
        c(Plant::None).unwrap_or_else(|e| panic!("{name}: the REAL heap violates {e}"));
    }
    let states = inv_exhaustive(Plant::None).expect("exhaustive");
    println!("HEAP-1 exhaustive: {states} states (depth {DFS_DEPTH}, 16-page region, {} alloc shapes) all audited, all disjoint, all in the heap", DFS_MENU.len());
    assert!(states > 100_000, "the search must be large enough to mean something: {states}");

    let plants: [(Plant, Check, &str); 11] = [
        (Plant::SwallowCorrupt, inv_exact_counts, "INV-EXACT-COUNT"),
        (Plant::Overlap, inv_no_overlap_in_heap, "INV-NO-OVERLAP"),
        (Plant::OutOfHeap, inv_no_overlap_in_heap, "INV-IN-HEAP"),
        (Plant::NoReuse, inv_reuse, "INV-REUSE"),
        (Plant::DoubleFreeAccepted, inv_double_and_foreign_free, "INV-DOUBLE-FREE"),
        (Plant::ForeignFreeAccepted, inv_double_and_foreign_free, "INV-FOREIGN-FREE"),
        (Plant::ReallocNoCopy, inv_realloc, "INV-REALLOC"),
        (Plant::ReallocShortCopy, inv_realloc, "INV-REALLOC"),
        (Plant::CoalesceBroken, inv_coalesce, "INV-COALESCE"),
        (Plant::OomAnswered, inv_oom, "INV-OOM"),
        (Plant::Overlap, |p| inv_exhaustive(p).map(|_| ()), "INV-NO-OVERLAP"),
    ];
    for (plant, c, want) in plants {
        match c(plant) {
            Ok(()) => panic!("PLANT {plant:?} was NOT convicted: the {want} checker cannot fail"),
            Err(e) => {
                assert!(e.starts_with(want), "PLANT {plant:?}: convicted, but as {e:?} and not as {want}");
                println!("PLANT {plant:?} -> RED: {e}");
            }
        }
    }
}
