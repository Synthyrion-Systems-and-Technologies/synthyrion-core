// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL'S VIEW OF THE SHARED TABLE WINDOW** (BYROOT-1 unit 3, BYROOT-UNIT3-SHAPE-1): the memory a tree's view reads and writes its table frames through. The window every tree shares is ONE handle; a table
//! frame's SIDECAR is found in the frame table's per-frame column (w4, high 32 bits: the sidecar's frame index plus one, 0 = none), so the window handle keeps no map of its own (the arch window used to hold a
//! `sidecar_of` map per tree: a kernel heap table that grew with the tree's table frames).
//!
//! [`KView`] lends the window and the column to ONE view for ONE operation, either for writing ([`KView::new`]) or for READING only ([`KView::ro`]: a `&self` observer's view cannot write through it, `tables_mut`
//! and `provide` refuse). It is ONE type for both, so the address-space code (map, walk, scrub, heal) is instantiated ONCE in the kernel image, not once per kind of view (a second instantiation cost about 4 KB
//! of the disk slot). Both answer a table frame's pair from the column in O(1): one index, no search.
use crate::frametab::FrameTab;
use crate::tablemem::KWindow;
use synthyrion_vmm::{NoMem, TableMem};

/// The window, lent for writing, for reading, or not at all (the detached default).
#[derive(Default)]
enum Win<'a> {
    #[default]
    Detached,
    Write(&'a mut KWindow),
    Read(&'a KWindow),
}

impl Win<'_> {
    fn get(&self) -> Option<&KWindow> {
        match self {
            Win::Detached => None,
            Win::Write(w) => Some(&**w),
            Win::Read(w) => Some(*w),
        }
    }
    fn get_mut(&mut self) -> Option<&mut KWindow> {
        match self {
            Win::Write(w) => Some(&mut **w),
            _ => None,
        }
    }
}

/// The sidecar column, lent for writing or for reading.
#[derive(Default)]
enum Col<'a> {
    #[default]
    Detached,
    Write(&'a mut FrameTab),
    Read(&'a FrameTab),
}

impl Col<'_> {
    fn get(&self) -> Option<&FrameTab> {
        match self {
            Col::Detached => None,
            Col::Write(c) => Some(&**c),
            Col::Read(c) => Some(*c),
        }
    }
    fn get_mut(&mut self) -> Option<&mut FrameTab> {
        match self {
            Col::Write(c) => Some(&mut **c),
            _ => None,
        }
    }
}

/// The window and the sidecar column, lent for the length of one operation.
#[derive(Default)]
pub(crate) struct KView<'a> {
    win: Win<'a>,
    sides: Col<'a>,
}

impl<'a> KView<'a> {
    /// A view that may write.
    pub(crate) fn new(win: &'a mut KWindow, sides: &'a mut FrameTab) -> Self {
        KView { win: Win::Write(win), sides: Col::Write(sides) }
    }

    /// A view that only reads: `tables_mut` and `provide` refuse.
    pub(crate) fn ro(win: &'a KWindow, sides: &'a FrameTab) -> Self {
        KView { win: Win::Read(win), sides: Col::Read(sides) }
    }
}

impl TableMem for KView<'_> {
    // F29-MAP B2: written with `match`, not `?`: the `?` on an `Option<&_>` is a call to a core `Try::branch` / `FromResidual::from_residual` instance the WCET table would need a row for (a row whose only caller
    // is this function); a `match` has no call and behaves the same
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        let side = match self.sides.get() {
            Some(c) => c.side_of(base),
            None => return None,
        };
        match self.win.get() {
            Some(w) => w.pair(base, side),
            None => None,
        }
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        let side = match self.sides.get() {
            Some(c) => c.side_of(base),
            None => return None,
        };
        match self.win.get_mut() {
            Some(w) => w.pair_mut(base, side),
            None => None,
        }
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        let (Some(win), Some(sides)) = (self.win.get_mut(), self.sides.get_mut()) else { return false };
        if !win.provide(table, sidecar) {
            return false;
        }
        // a frame outside the arena has no column entry: only the host emulation (keyed by table frame) ever holds one, and it needs no sidecar address
        let _ = sides.set_side(table, sidecar);
        true
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        match self.win.get() {
            Some(w) => w.can_provide(table, sidecar),
            None => false,
        }
    }
    fn clone_box(&self) -> alloc::boxed::Box<dyn TableMem> {
        alloc::boxed::Box::new(NoMem)
    }
    fn frames(&self) -> usize {
        self.win.get().map_or(0, |w| w.frames())
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        match self.win.get() {
            Some(w) => w.entry_map(),
            None => &[],
        }
    }
    // F29-MAP B2: `match`, not `?` (no core Try / FromResidual instance to cost)
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        let side = match self.sides.get() {
            Some(c) => c.side_of(base),
            None => return None,
        };
        match self.win.get_mut() {
            Some(w) => w.pair_mut_map(base, side),
            None => None,
        }
    }
    fn unprovide(&mut self, table: u64) {
        if let (Some(win), Some(sides)) = (self.win.get_mut(), self.sides.get_mut()) {
            win.unprovide(table);
            sides.clear_side(table);
        }
    }
}
