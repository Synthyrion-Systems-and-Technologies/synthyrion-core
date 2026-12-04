// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TABLE WINDOW OVER THE MEMORY THE KERNEL WAS GIVEN** (the x86-64 image's half of F7 step 3b-3b-3, ruling TABLE-WINDOW-HANDLES-1). A CHARGED address space keeps its page tables in two frames of its
//! untyped: the HARDWARE table (512 words, real addresses) and a SIDECAR (check words + parity). The kernel hands this window the REAL addresses of both frames (it translates model to real before asking) and
//! reads and writes the tables through it. UEFI maps physical memory 1:1 for the whole boot, so the window is the identity over EXACTLY the regions the kernel was handed: any frame outside every region, or one
//! that straddles a region's end, is REFUSED (never reaches the machine), so a kernel bug cannot make this window hand out the loader, this image or the firmware's own memory.
//!
//! ONE window per arch (the region list below, set once at boot) and ONE zero-sized handle over it (the kernel keeps each table frame's sidecar in its frame table and names the pair on every access). Two confined `unsafe` sites, both here, both building a slice over a frame that `covers` just checked.
use alloc::boxed::Box;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
use microkernel::TableMem;

/// The most regions the window can hold; a layout with more is refused at `set_regions` (the kernel then REQUIRES a window it does not have, so it refuses to place a charged tree: fail closed).
const MAX_REGIONS: usize = 8;
const FRAME: u64 = 4096;
static START: [AtomicU64; MAX_REGIONS] = [const { AtomicU64::new(0) }; MAX_REGIONS];
static BYTES: [AtomicU64; MAX_REGIONS] = [const { AtomicU64::new(0) }; MAX_REGIONS];
static COUNT: AtomicUsize = AtomicUsize::new(0);

/// Set the regions `(physical start, frames)` the window covers. `false`: more than `MAX_REGIONS` (nothing is set).
pub(crate) fn set_regions(regions: &[(u64, u64)]) -> bool {
    if regions.len() > MAX_REGIONS {
        return false;
    }
    for (i, &(start, frames)) in regions.iter().enumerate() {
        START[i].store(start, SeqCst);
        BYTES[i].store(frames.saturating_mul(FRAME), SeqCst);
    }
    COUNT.store(regions.len(), SeqCst);
    true
}

/// Whether the whole frame `[pa, pa + 4096)` lies inside ONE region and `pa` is frame-aligned.
fn covers(pa: u64) -> bool {
    if pa % FRAME != 0 {
        return false;
    }
    let Some(end) = pa.checked_add(FRAME) else { return false };
    let n = COUNT.load(SeqCst).min(MAX_REGIONS);
    (0..n).any(|i| {
        let (s, b) = (START[i].load(SeqCst), BYTES[i].load(SeqCst));
        s.checked_add(b).is_some_and(|rend| pa >= s && end <= rend)
    })
}

/// The window's handle: NO state (BYROOT-1 unit 3). It used to remember, per tree, which sidecar frame belongs to which table frame (a `BTreeMap` on the kernel heap that grew with the tree's table frames). The kernel now
/// keeps each table frame's sidecar in the frame table's per-frame column and hands this handle the PAIR on every access (`pair` / `pair_mut`), so the handle is a zero-sized value over the statics above.
#[derive(Clone, Copy, Default)]
pub(crate) struct TableWindow;

impl TableMem for TableWindow {
    fn tables(&self, _base: u64) -> Option<(&[u64], &[u32])> {
        None // the handle does not know a frame's sidecar: the kernel names the pair (`pair`)
    }
    fn tables_mut(&mut self, _base: u64) -> Option<(&mut [u64], &mut [u32])> {
        None
    }
    fn pair(&self, table: u64, side: u64) -> Option<(&[u64], &[u32])> {
        if table == side || !covers(table) || !covers(side) {
            return None;
        }
        // SAFETY: CLASS 3 (identity window): UEFI maps physical memory 1:1 for the whole boot; `table` and `side` were checked frame-aligned, inside ONE region the kernel owns (so valid, 8- and 4-byte aligned, 4096 bytes each) and DISTINCT frames (so the
        // table and its sidecar never overlap); this is the shared view, the kernel is single-threaded here.
        #[allow(unsafe_code)]
        Some(unsafe { (core::slice::from_raw_parts(table as *const u64, 512), core::slice::from_raw_parts(side as *const u32, 1024)) })
    }
    fn pair_mut(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32])> {
        if table == side || !covers(table) || !covers(side) {
            return None;
        }
        // SAFETY: CLASS 3 (identity window): as in `pair`; the exclusive borrow of THE ONE handle is the only way the kernel reaches table frames, so the two mutable slices of one call are not aliased by any other slice
        // (two calls cannot overlap: each returned pair borrows the handle), and a frame belongs to one table of one tree.
        #[allow(unsafe_code)]
        Some(unsafe { (core::slice::from_raw_parts_mut(table as *mut u64, 512), core::slice::from_raw_parts_mut(side as *mut u32, 1024)) })
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        table != sidecar && covers(table) && covers(sidecar)
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        table != sidecar && covers(table) && covers(sidecar)
    }
    fn frames(&self) -> usize {
        0
    }
    // F29-MAP B2 (DISPATCH-DEFAULT-BODY-1): forwards to the ONE shared body of the trait default, so the dispatch row can name this implementor's cost
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        microkernel::default_tables_mut_map(self, base)
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        microkernel::default_entry_map()
    }
    fn unprovide(&mut self, _table: u64) {} // a window over real memory has nothing to release (the trait default, written out for the WCET dispatch row)
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(*self) // a zero-sized handle: nothing is allocated
    }
}

impl microkernel::LeafTableMem for TableWindow {
    fn clone_leaf(&self) -> Box<dyn microkernel::LeafTableMem> {
        Box::new(*self) // a zero-sized handle: nothing is allocated
    }
}

/// The factory the kernel is given: the ONE handle over the one window (the kernel calls it once, when the factory is attached).
pub(crate) fn factory(_root: u64) -> Box<dyn microkernel::LeafTableMem> {
    Box::new(TableWindow)
}

/// Attach the table window to a kernel just built over `regions` (`true` when it owns them and the factory attached, which also makes the kernel REQUIRE a window); `false` for a kernel on the model arena
/// (nothing to attach) or when the window could not be set up (more regions than `MAX_REGIONS`, or the kernel already holds trees). Called right after the object window is attached.
pub(crate) fn attach_over(k: &mut microkernel::Kernel, from_map: bool, regions: &[(u64, u64)]) -> bool {
    if from_map {
        k.require_table_window(); // EVERY real-memory kernel requires a window: a boot that cannot set one up refuses to place a charged tree instead of keeping its tables on the heap
    }
    #[cfg(feature = "rootas_plant_windowless")]
    return false; // the plant: the requirement stays on and no window is attached, so the root task's placement of its child must be refused
    #[cfg(not(feature = "rootas_plant_windowless"))]
    {
        from_map && set_regions(regions) && k.attach_table_window_factory(factory).is_ok()
    }
}
