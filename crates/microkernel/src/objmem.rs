// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **KERNEL OBJECT STATE IN THE OBJECT'S OWN FRAME** (F6/F7-g, lane SMP+SCHED, 2026-10-29). seL4's property: a kernel object's state lives in the memory the user retyped it from,
//! so the kernel has no heap of its own to exhaust. The F6/F7 rows stated the gap at the mechanism: here the state of retyped objects lived in kernel `BTreeMap`s that the charged
//! frames only ACCOUNTED for. This is the seam that closes it class by class: the kernel reads and writes an object's words at the PHYSICAL address of the frame it was charged,
//! through [`PhysMem`] (the trait the arch layer already implements with its own `unsafe` for the gate's page walk, `userwalk.rs`).
//!
//! Two backings, one interface:
//! * an ATTACHED window ([`Kernel::attach_object_memory`]): the arch layer's view of physical memory (the machine), or a test's preallocated RAM (so a counting allocator sees only
//!   the KERNEL's heap, never the RAM's);
//! * the built-in EMULATION, when nothing is attached: a sparse map of the words written (zero words are absent, so a scrubbed frame holds nothing). It is the HOST's stand-in for
//!   physical memory, used by every test that never attaches one; it is not the kernel heap on a machine that attached a window.
//!
//! Addresses are the MODEL frame addresses of `space.rs` translated by `Spaces::real_phys` (identity on the model arena, the real region's address for a kernel built over
//! real memory), so an attached window sees the physical address the frame really has.
//!
//! A window that refuses an access is COUNTED ([`Kernel::object_memory_faults`]) and reads as zero: never silent, never a panic. The arch layer must cover every region it handed
//! the kernel; a fault count above zero is the alarm that it did not.
//!
//! Classes moved so far: NOTIFICATIONS (`ipcx.rs`: the pending word, the bound task and the waiter queue's head and tail, four words like seL4's `notification_t`; the queue
//! is linked through the waiting tasks, as seL4 links its TCBs).
use crate::PhysMem;
use alloc::boxed::Box;
#[cfg(any(test, feature = "host-emu"))]
use alloc::vec::Vec;

/// **THE MOST WORDS THE HOST EMULATION CAN HOLD, derived from what keeps state in it** (F29: the analyser needs a real bound on the map it searches and shifts, and an
/// ENFORCED one, so a write past it is refused, never grown into). A word is held only while it is NONZERO. The users are: notifications (`NTFN_WORD_COUNT` = 4 words each, at most
/// `MAX_NOTIFICATIONS`, enforced at creation), the scheduling-context table (`MAX_SCHED_CONTEXTS` slots of `SLOT_WORDS`) and the share table (`MAX_SHARES` entries of
/// `SHARE_ENTRY_WORDS`), the badged-endpoint and signal-slot tables, the VCPU records (`MAX_VCPUS` of `VCPU_WORDS`, HEAP-1) and the IO spaces (HEAP-1 for IO spaces: one leaf word per mapping, `MAX_IO_MAPS`; one word per bound device, `MAX_IO_DEVICES`; one counts word per space, `MAX_IOSPACES`; the installed tables' parent entries are bounded by the tables the holder retyped, as for an EPT). Their sum is the capacity (written as a literal, which the WCET table checks against; a test pins it to the sum).
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const EMU_WORDS: usize = 119_520;
// The capacity is a literal (the WCET table checks it); THIS assertion keeps it the sum of its users: notifications, the scheduling-context table, the share table, the badged-endpoint table.
#[cfg(any(test, feature = "host-emu"))]
const _: () = assert!(EMU_WORDS == NTFN_WORD_COUNT * crate::limits::MAX_NOTIFICATIONS + crate::objects::MAX_SCHED_CONTEXTS * crate::objects::SC_BLOCK_WORDS + crate::MAX_SHARES * crate::sharetab::SHARE_ENTRY_WORDS + crate::MAX_BADGED_ENDPOINTS * crate::pairrec::PAIR_BLOCK_WORDS + crate::MAX_VCPUS * crate::vcpu::VCPU_WORDS + crate::MAX_SIGNAL_SLOTS * crate::pairrec::PAIR_BLOCK_WORDS + crate::MAX_IO_MAPS + crate::MAX_IO_DEVICES + crate::MAX_IOSPACES + crate::mapchain::MAP_REC_EMU_WORDS + crate::ring::RING_WORD_COUNT * crate::ring::MAX_RINGS + crate::MAX_IOSPACES, "EMU_WORDS must be the sum of what keeps state in it");
/// Words of one notification's state (the pending word, the bound task, the waiter queue's head and tail).
pub(crate) const NTFN_WORD_COUNT: usize = 4;
/// Binary-search probes over `EMU_WORDS` entries: `floor(log2 EMU_WORDS) + 1`, a COUNTED loop (a test pins it to the formula).
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const EMU_PROBES: usize = 17;

/// The host's stand-in for physical memory: a SORTED array of (address, word) pairs, allocated ONCE at its full capacity (zero-filled, so the allocator hands back untouched pages) and never
/// grown. Search is a counted binary search; insert and remove shift with counted loops. A write that would exceed `EMU_WORDS` is REFUSED.
#[cfg(any(test, feature = "host-emu"))]
struct Emu {
    a: Vec<(u64, u64)>,
    n: usize,
}

#[cfg(any(test, feature = "host-emu"))]
impl Emu {
    fn new() -> Self {
        Self::with_capacity(EMU_WORDS)
    }

    /// An emulation holding at most `words` nonzero words (EPOCHS-WIRE-1: the capability authority's own table, 2 * EPOCH_CAP words, never more than `EMU_WORDS`).
    fn with_capacity(words: usize) -> Self {
        Emu { a: alloc::vec![(0u64, 0u64); words.min(EMU_WORDS)], n: 0 }
    }

    /// No storage at all (once a window is attached the emulation is not used): every read is 0, every nonzero write is refused.
    fn empty() -> Self {
        Emu { a: Vec::new(), n: 0 }
    }

    /// The index of the first entry whose address is at least `pa` (`n` when none): at most `EMU_PROBES` probes.
    fn lower(&self, pa: u64) -> usize {
        let (mut lo, mut hi) = (0usize, self.n);
        let mut probes = 0usize;
        while lo < hi && probes < EMU_PROBES {
            // lo < hi, so hi - lo cannot underflow and lo + half cannot overflow; checked anyway, so no overflow assertion is left in the object
            let half = hi.checked_sub(lo).map_or(0, |d| d / 2);
            let Some(mid) = lo.checked_add(half) else { break };
            match self.a.get(mid) {
                Some(e) if e.0 < pa => match mid.checked_add(1) {
                    Some(next) => lo = next,
                    None => break,
                },
                _ => hi = mid,
            }
            probes = probes.saturating_add(1); // a loop counter bounded by EMU_PROBES, not a permission or range value
        }
        lo
    }

    fn get(&self, pa: u64) -> u64 {
        let i = self.lower(pa);
        match self.a.get(i) {
            Some(e) if i < self.n && e.0 == pa => e.1,
            _ => 0,
        }
    }

    /// Set the word at `pa`. `false` when the write was REFUSED (a new nonzero word with the array full).
    fn set(&mut self, pa: u64, v: u64) -> bool {
        let i = self.lower(pa);
        let present = matches!(self.a.get(i), Some(e) if i < self.n && e.0 == pa);
        if v == 0 {
            if present {
                // remove: shift the tail down one place (a counted loop, at most EMU_WORDS steps; every step is a checked one)
                let mut j = i;
                for _ in 0..EMU_WORDS {
                    let Some(nj) = j.checked_add(1) else { break };
                    if nj >= self.n {
                        break;
                    }
                    let next = self.a.get(nj).copied().unwrap_or((0, 0));
                    if let Some(slot) = self.a.get_mut(j) {
                        *slot = next;
                    }
                    j = nj;
                }
                let Some(last_ix) = self.n.checked_sub(1) else { return true };
                if let Some(last) = self.a.get_mut(last_ix) {
                    *last = (0, 0);
                }
                self.n = last_ix;
            }
            return true;
        }
        if present {
            if let Some(e) = self.a.get_mut(i) {
                e.1 = v;
            }
            return true;
        }
        // The capacity is the ARRAY'S length, not the literal: a kernel built WITHOUT the emulation (`Emu::empty`, the real-memory arena) has an array of length 0, and a new word must be
        // REFUSED there too. Before 2026-11-05 (lane main_fix_arm_cnode_frames) the bound was the literal `EMU_WORDS`, so a write to the empty array "succeeded" (n grew, nothing was
        // stored, no fault counted): every capability record of a real-memory kernel with no window attached was dropped SILENTLY (the AArch64 root CNode read back empty).
        let cap = self.a.len();
        #[cfg(not(feature = "plant_f29_emu_overflow"))]
        let full = self.n >= cap;
        // PLANT: the bound is off by one, so the array is written one entry past its capacity
        #[cfg(feature = "plant_f29_emu_overflow")]
        let full = self.n > cap;
        let Some(grown) = self.n.checked_add(1) else { return false };
        if full {
            return false;
        }
        // insert: shift the tail up one place (a counted loop, at most EMU_WORDS steps; every step is a checked one)
        let mut j = self.n;
        for _ in 0..EMU_WORDS {
            if j <= i {
                break;
            }
            let Some(pj) = j.checked_sub(1) else { break };
            let prev = self.a.get(pj).copied().unwrap_or((0, 0));
            if let Some(slot) = self.a.get_mut(j) {
                *slot = prev;
            }
            j = pj;
        }
        if let Some(e) = self.a.get_mut(i) {
            *e = (pa, v);
        }
        self.n = grown;
        true
    }
}

/// The memory kernel objects' state is kept in. See the module documentation.
pub(crate) struct ObjRam {
    attached: Option<Box<dyn PhysMem>>,
    /// HEAPROW-INBOX-1c: the attached window is the one a MODEL kernel gave its own boot-task reserve (machine build): a scene's own window may take its place while no boot task exists.
    auto_window: bool,
    /// How many auto windows this kernel LEAKED (never dropped) when a scene's own window took their place. A one-time, bounded cost: at most ONE per kernel construction (the flag is cleared by the
    /// replacement, so a second replacement cannot happen); `tests::the_auto_window_is_leaked_at_most_once` pins it.
    leaked_windows: u8,
    #[cfg(any(test, feature = "host-emu"))]
    emu: Emu,
    faults: core::cell::Cell<u64>,
    /// TEST HOOK: writes still allowed before the memory REFUSES every write (`None` = unlimited): a cut-point test cuts a multi-word update at every prefix.
    #[cfg(any(test, feature = "fault_injection"))]
    cut: core::cell::Cell<Option<usize>>,
    /// TEST HOOK (fault_injection and test builds only): physical addresses `[lo, hi)` whose writes are REFUSED (a bad region of the memory): a test refuses the words of ONE slot while the words beside it still
    /// write. `None` (the default) refuses nothing and the memory behaves exactly as without the hook.
    #[cfg(any(test, feature = "fault_injection"))]
    deny: core::cell::Cell<Option<(u64, u64)>>,
    /// **DENSE HOST BACKING FOR HEADER FRAMES** (HEADER-WIRING-1 ruling 1): one lazily allocated 512-word block per HEADER FRAME of the host arena, indexed by frame number, O(1) and bounded by the arena's
    /// frames (`dense.len()`, fixed at construction). It is the host's stand-in for the physical frames headers live in, kept APART from the sorted-array emulation (whose capacity cannot scale with an
    /// unbounded object count). Used only by [`crate::objhdr::HdrMem`] and only for claimed frames; with a window attached, or without emulation, there is none.
    #[cfg(any(test, feature = "host-emu"))]
    dense: Vec<Option<Box<DenseChunk>>>,
    /// Frames the dense range covers (fixed at construction).
    #[cfg(any(test, feature = "host-emu"))]
    dense_frames: usize,
    #[cfg(any(test, feature = "host-emu"))]
    dense_base: u64,
}

/// Frames of the arena one directory entry covers: the directory is `frames / DENSE_CHUNK` pointers (a 65,536-frame arena is a 1,024-entry directory, 8 KiB), chunks are allocated when first used.
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const DENSE_CHUNK: usize = 64;

/// One chunk: the dense blocks of `DENSE_CHUNK` consecutive frames.
#[cfg(any(test, feature = "host-emu"))]
#[derive(Clone)]
pub(crate) struct DenseChunk([Option<Box<[u64; DENSE_WORDS]>>; DENSE_CHUNK]);

#[cfg(any(test, feature = "host-emu"))]
impl DenseChunk {
    fn new() -> Self {
        DenseChunk(core::array::from_fn(|_| None))
    }
}

/// Words of one dense block (a 4 KiB frame).
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const DENSE_WORDS: usize = 512;

impl ObjRam {
    /// With the host emulation (the default arena the host tests use).
    #[cfg(any(test, feature = "host-emu"))]
    #[allow(dead_code)] // the host constructors of the model arena use `with_dense`; tests build bare ObjRams
    pub(crate) fn new() -> Self {
        ObjRam { attached: None, auto_window: false, leaked_windows: 0, emu: Emu::new(), faults: core::cell::Cell::new(0),
            #[cfg(any(test, feature = "fault_injection"))]
            cut: core::cell::Cell::new(None), dense: Vec::new(), dense_frames: 0, dense_base: 0, #[cfg(any(test, feature = "fault_injection"))] deny: core::cell::Cell::new(None) }
    }

    /// With the host emulation AND a dense backing for up to `frames` header frames starting at physical `base` (the host arena).
    #[cfg(any(test, feature = "host-emu"))]
    pub(crate) fn with_dense(base: u64, frames: usize) -> Self {
        // a directory of `DENSE_CHUNK`-frame chunks, zeroed (`vec![None; n]` of an `Option<Box<_>>` is a zeroed allocation): a kernel is built thousands of times in the tests, and a flat per-frame
        // table was a 512 KiB write each time
        let dense: Vec<Option<Box<DenseChunk>>> = alloc::vec![None; frames.div_ceil(DENSE_CHUNK)];
        ObjRam { attached: None, auto_window: false, leaked_windows: 0, emu: Emu::new(), faults: core::cell::Cell::new(0),
            #[cfg(any(test, feature = "fault_injection"))]
            cut: core::cell::Cell::new(None), dense, dense_frames: frames, dense_base: base, #[cfg(any(test, feature = "fault_injection"))] deny: core::cell::Cell::new(None) }
    }

    /// The dense block index of the 8-aligned address `pa` and the word in it; `None` outside the dense range.
    #[cfg(any(test, feature = "host-emu"))]
    fn dense_ix(&self, pa: u64) -> Option<(usize, usize)> {
        // PLANT (feature `plant_dense_claim_under_window`): the dense backing is used even with a window attached (a real-memory kernel would allocate host emulation memory)
        #[cfg(not(feature = "plant_dense_claim_under_window"))]
        if self.attached.is_some() {
            return None;
        }
        let off = pa.checked_sub(self.dense_base)?;
        let (blk, w) = ((off / 4096) as usize, ((off % 4096) / 8) as usize);
        if blk >= self.dense_frames || pa % 8 != 0 {
            return None;
        }
        Some((blk, w))
    }

    /// Claim the 4 KiB frame at `frame` as a dense block (zeroed). `false` when there is no dense range, the frame is outside it or already claimed (nothing changes; counted).
    #[cfg(any(test, feature = "host-emu"))]
    pub(crate) fn dense_claim(&mut self, frame: u64) -> bool {
        let Some((blk, _)) = self.dense_ix(frame) else {
            self.note_fault_cell();
            return false;
        };
        let chunk = match self.dense.get_mut(blk / DENSE_CHUNK) {
            Some(c) => c.get_or_insert_with(|| Box::new(DenseChunk::new())),
            None => {
                self.note_fault_cell();
                return false;
            }
        };
        match chunk.0.get_mut(blk % DENSE_CHUNK) {
            Some(slot) if slot.is_none() && frame % 4096 == 0 => {
                *slot = Some(Box::new([0u64; DENSE_WORDS]));
                true
            }
            _ => {
                self.note_fault_cell();
                false
            }
        }
    }

    /// How many dense blocks are CLAIMED: the host's stand-in memory for header frames. A kernel that has an object-memory WINDOW attached keeps its headers in the window and claims none.
    #[cfg(all(any(test, feature = "host-emu"), feature = "fault_injection"))]
    pub(crate) fn dense_claimed(&self) -> usize {
        let mut n = 0usize;
        for c in self.dense.iter().flatten() {
            n = n.saturating_add(c.0.iter().filter(|b| b.is_some()).count());
        }
        n
    }

    /// Whether a dense range exists (a host arena kernel without a window).
    pub(crate) fn has_dense(&self) -> bool {
        #[cfg(all(any(test, feature = "host-emu"), not(feature = "plant_dense_claim_under_window")))]
        return self.attached.is_none() && !self.dense.is_empty();
        // PLANT (feature `plant_dense_claim_under_window`): a window does not stop the dense backing
        #[cfg(all(any(test, feature = "host-emu"), feature = "plant_dense_claim_under_window"))]
        return !self.dense.is_empty();
        #[cfg(not(any(test, feature = "host-emu")))]
        return false;
    }

    /// Give a dense block back (its words are gone with it).
    #[cfg(any(test, feature = "host-emu"))]
    pub(crate) fn dense_release(&mut self, frame: u64) {
        if let Some((blk, _)) = self.dense_ix(frame) {
            if let Some(Some(chunk)) = self.dense.get_mut(blk / DENSE_CHUNK) {
                if let Some(slot) = chunk.0.get_mut(blk % DENSE_CHUNK) {
                    *slot = None;
                }
            }
        }
    }

    /// The word at `pa` when it lies in a claimed dense block.
    #[cfg(any(test, feature = "host-emu"))]
    pub(crate) fn dense_get(&self, pa: u64) -> Option<u64> {
        let (blk, w) = self.dense_ix(pa)?;
        self.dense.get(blk / DENSE_CHUNK)?.as_ref()?.0.get(blk % DENSE_CHUNK)?.as_ref()?.get(w).copied()
    }

    /// Store `v` at `pa` when it lies in a claimed dense block; `None` when it does not (the caller falls back).
    #[cfg(any(test, feature = "host-emu"))]
    pub(crate) fn dense_set(&mut self, pa: u64, v: u64) -> Option<bool> {
        let (blk, w) = self.dense_ix(pa)?;
        // only a CLAIMED block is a dense hit (anything else falls back to `write`, which counts the cut itself)
        self.dense.get(blk / DENSE_CHUNK)?.as_ref()?.0.get(blk % DENSE_CHUNK)?.as_ref()?;
        #[cfg(any(test, feature = "fault_injection"))]
        if self.denied(pa) {
            self.faults.set(self.faults.get().wrapping_add(1));
            return Some(false); // a refused region: the word is not stored (and counted)
        }
        // THE WRITE CUT COVERS THE DENSE PATH TOO (finding 2026-11-10: it used to bypass the cut, so production dense writes had no cut coverage): one mechanism for both paths.
        // PLANT (feature `plant_dense_ignores_cut`): the dense path ignores the cut again.
        #[cfg(all(any(test, feature = "fault_injection"), not(feature = "plant_dense_ignores_cut")))]
        if let Some(left) = self.cut.get() {
            if left == 0 {
                self.faults.set(self.faults.get().wrapping_add(1));
                return Some(false); // the cut: every write from here is refused (and counted)
            }
            self.cut.set(Some(left.saturating_sub(1))); // census R1: saturating (left > 0 here)
        }
        let slot = self.dense.get_mut(blk / DENSE_CHUNK)?.as_mut()?.0.get_mut(blk % DENSE_CHUNK)?.as_mut()?.get_mut(w)?;
        *slot = v;
        Some(true)
    }

    /// Whether a window is attached (the object memory is the machine's, not the emulation).
    pub(crate) fn has_window(&self) -> bool {
        self.attached.is_some()
    }

    /// WITHOUT the emulation: a kernel built over REAL memory regions keeps object state through an attached window, never in a 376 KB host stand-in. A nonzero write with no window
    /// attached is refused and counted.
    pub(crate) fn without_emulation() -> Self {
        ObjRam {
            attached: None,
            auto_window: false,
            leaked_windows: 0,
            #[cfg(any(test, feature = "host-emu"))]
            emu: Emu::empty(),
            faults: core::cell::Cell::new(0),
            #[cfg(any(test, feature = "fault_injection"))]
            cut: core::cell::Cell::new(None),
            #[cfg(any(test, feature = "fault_injection"))]
            deny: core::cell::Cell::new(None),
            #[cfg(any(test, feature = "host-emu"))]
            dense: Vec::new(),
            #[cfg(any(test, feature = "host-emu"))]
            dense_frames: 0,
            #[cfg(any(test, feature = "host-emu"))]
            dense_base: 0,
        }
    }

    /// Attach the window; one already attached: refused, and the window is handed back (never dropped here). The emulation holds nothing at this point (no notification exists,
    /// and a destroyed one scrubbed its words, which removes them).
    pub(crate) fn attach(&mut self, mem: Box<dyn PhysMem>) -> Result<(), Box<dyn PhysMem>> {
        if self.attached.is_some() {
            return Err(mem);
        }
        let _ = self.attached.insert(mem);
        // The window is the memory now. The emulation is NOT dropped here: a destructor in this function would make it a census BLOCKED row, and a machine's kernel is built
        // WITHOUT an emulation (`without_emulation`: the real-memory arena), so there is nothing to give back.
        Ok(())
    }

    /// Put `mem` in place of the auto window (the old window is LEAKED, not dropped: a destructor here would be a census BLOCKED row, and the window is a scene's heap buffer, never kernel state).
    pub(crate) fn replace_auto(&mut self, mem: Box<dyn PhysMem>) {
        if let Some(old) = self.attached.replace(mem) {
            core::mem::forget(old);
            self.leaked_windows = self.leaked_windows.saturating_add(1);
        }
        self.auto_window = false;
    }

    /// TEST HOOK: refuse every write after the next `n` (`None` lifts the cut). Returns how many were still allowed.
    #[cfg(test)]
    pub(crate) fn set_write_cut(&self, n: Option<usize>) -> Option<usize> {
        self.cut.replace(n)
    }

    /// TEST HOOK (test builds): refuse every write to the addresses `[lo, hi)` (`None` lifts it). Returns the previous range. With `None` the memory is exactly as without the hook.
    #[cfg(test)]
    pub(crate) fn set_deny_range(&self, r: Option<(u64, u64)>) -> Option<(u64, u64)> {
        self.deny.replace(r)
    }

    /// Whether `pa` lies in the refused region (always `false` while no range is set).
    #[cfg(any(test, feature = "fault_injection"))]
    fn denied(&self, pa: u64) -> bool {
        match self.deny.get() {
            Some((lo, hi)) => pa >= lo && pa < hi,
            None => false,
        }
    }

    /// TEST HOOK: the writes still allowed under the cut (`None` = no cut).
    #[cfg(test)]
    pub(crate) fn write_cut_left(&self) -> Option<usize> {
        self.cut.get()
    }

    pub(crate) fn faults(&self) -> u64 {
        self.faults.get()
    }

    /// Whether object state can be KEPT: a window is attached, or the host emulation exists. A kernel built over real memory without a window cannot keep any (every nonzero write is refused).
    pub(crate) fn usable(&self) -> bool {
        #[cfg(any(test, feature = "host-emu"))]
        return self.attached.is_some() || !self.emu.a.is_empty();
        #[cfg(not(any(test, feature = "host-emu")))]
        return self.attached.is_some();
    }

    pub(crate) fn fault(&mut self) {
        self.faults.set(self.faults.get().wrapping_add(1));
    }

    /// The word at physical `pa` (8-byte aligned by every caller).
    pub(crate) fn read(&mut self, pa: u64) -> u64 {
        match self.attached.as_ref() {
            Some(m) => match m.read_u64(pa) {
                Some(v) => v,
                None => {
                    self.faults.set(self.faults.get().wrapping_add(1)); // a counter of events: wrap is its defined meaning
                    0
                }
            },
            #[cfg(any(test, feature = "host-emu"))]
            None => self.emu.get(pa),
            // the machine build has no emulation: no window, no memory (reads as zero, counted by `peek_checked` callers)
            #[cfg(not(any(test, feature = "host-emu")))]
            None => 0,
        }
    }

    /// The word at physical `pa` without counting a fault (for `&self` readers); a refused access reads as zero.
    pub(crate) fn peek(&self, pa: u64) -> u64 {
        self.peek_checked(pa).unwrap_or(0)
    }

    /// The word at physical `pa` for a `&self` reader that must TELL a refused access from a zero word: `None` when the window refused it (no window on a real-memory kernel, or an
    /// address outside the window), `Some(0)` for an untouched word. A reader of a record store counts the `None` itself (the kernel's fault counter needs `&mut`).
    pub(crate) fn peek_checked(&self, pa: u64) -> Option<u64> {
        match self.attached.as_ref() {
            Some(m) => m.read_u64(pa),
            #[cfg(any(test, feature = "host-emu"))]
            None => {
                if self.emu.a.is_empty() {
                    return None; // no window and no emulation (the real-memory arena before the arch layer attached): nothing can be read
                }
                Some(self.emu.get(pa))
            }
            #[cfg(not(any(test, feature = "host-emu")))]
            None => None, // the machine build: no window, nothing can be read
        }
    }

    /// Count one fault from a `&self` reader that detected a bad record itself.
    pub(crate) fn note_fault_cell(&self) {
        self.faults.set(self.faults.get().wrapping_add(1));
    }

    /// [`ObjRam::peek_checked`] that COUNTS a refusal (HEADER-PLACEMENT-1 (d)): a `&self` reader of a record store that must not drop a refused read silently. The counter is a `Cell`, so
    /// the same fault count the scrubber and `Kernel::object_memory_faults` read goes up; never a panic.
    pub(crate) fn peek_counted(&self, pa: u64) -> Option<u64> {
        let r = self.peek_checked(pa);
        if r.is_none() {
            self.faults.set(self.faults.get().wrapping_add(1));
        }
        r
    }

    /// Write the word at physical `pa`. `false` when the write was REFUSED (the window refused it, the emulation is full, or there is neither): the word is not stored and the refusal is
    /// counted. A caller that keeps a record there must report the refusal itself, never a success.
    pub(crate) fn write(&mut self, pa: u64, v: u64) -> bool {
        #[cfg(any(test, feature = "fault_injection"))]
        if self.denied(pa) {
            self.faults.set(self.faults.get().wrapping_add(1));
            return false; // a refused region: the word is not stored (and counted)
        }
        #[cfg(any(test, feature = "fault_injection"))]
        if let Some(left) = self.cut.get() {
            if left == 0 {
                self.faults.set(self.faults.get().wrapping_add(1));
                return false; // the cut: every write from here is refused (and counted)
            }
            self.cut.set(Some(left - 1));
        }
        let stored = match self.attached.as_mut() {
            Some(m) => m.write(pa, &v.to_le_bytes()),
            #[cfg(any(test, feature = "host-emu"))]
            None => self.emu.set(pa, v),
            #[cfg(not(any(test, feature = "host-emu")))]
            None => false, // the machine build: no window, nothing can be kept
        };
        if !stored {
            // the window refused it, or the emulation is full or absent: the word is NOT stored, and the refusal is counted (never silent)
            self.faults.set(self.faults.get().wrapping_add(1));
        }
        stored
    }
}

impl crate::Kernel {
    /// **Attach the physical memory kernel objects keep their state in** (F6/F7-g): the arch layer's window onto the machine's memory, or a test's RAM. Only at boot: `false`
    /// (nothing changed, and the window is handed back) once object creation is sealed, once a window is attached, or once a notification exists (its state would be left behind
    /// in the emulation).
    pub fn attach_object_memory(&mut self, mem: Box<dyn PhysMem>) -> Result<(), Box<dyn PhysMem>> {
        if self.creation_sealed() || self.notification_count() != 0 || self.shares.len() != 0 {
            return Err(mem);
        }
        // a CNode or a capability record already exists: its header and records are in the PREVIOUS backing, and the window would read zeros there (review of sched_2b2d, finding 8)
        // PLANT (feature `plant_attach_after_records`): the guard is dropped, as before the review
        if (self.c_nodes_in_use() || self.c_cnodes_in_use()) && !cfg!(feature = "plant_attach_after_records") {
            return Err(mem);
        }
        // HEAPROW-INBOX-1c: a window the kernel gave its OWN boot-task reserve (a model kernel on the machine build) gives way to the scene's own, which covers the reserve too, while no boot task lives in it
        if self.spaces.obj_ram.auto_window && self.b.heap_rows == 0 {
            // (EPOCHS-WIRE-1: the epoch table keeps the mirror `attach_boot_reserve_model` gave it)
            self.spaces.obj_ram.replace_auto(mem);
            return Ok(());
        }
        // EPOCHS-WIRE-1: the capability authority's epoch table lives in the frames the kernel reserved right after the share table; the window hands out a second view of exactly those frames
        // (or, for a model-arena window, a mirror buffer) BEFORE it is moved into the object memory. `None` leaves the table where it is (a test's `Ram`: its own emulation).
        // A window already attached is refused FIRST (so the epoch table is never moved by an attach that then fails), and the view is taken straight from `&*mem` into the authority (no local holds it:
        // a local `Option<Box<..>>` would be a destructor in this function, a census BLOCKED row).
        if self.spaces.obj_ram.has_window() {
            return Err(mem);
        }
        let epoch_base = self.spaces.epoch_base();
        let moved = self.cap_authority.attach_epoch_window_from(&*mem, epoch_base, (crate::epochtab::EPOCH_TABLE_FRAMES as u64).saturating_mul(crate::space::FRAME_SIZE));
        self.spaces.obj_ram.attach(mem)?;
        if moved == Some(false) {
            // the window refused a word of the table's move: counted (the boot roots check the object-memory fault count)
            self.spaces.obj_ram.fault();
        }
        Ok(())
    }

    /// **A model kernel's boot-task reserve needs memory behind it** (HEAPROW-INBOX-1c): the machine build has no host emulation, so a kernel over the MODEL arena gets a heap-backed window over exactly its reserve.
    /// `false` when there is nothing to back (no reserve), a window is attached already, or the heap cannot give the buffer. The host builds have the emulation and need none.
    #[cfg(all(not(any(test, feature = "host-emu")), feature = "boot_reserve"))]
    pub fn attach_boot_reserve_model(&mut self) -> bool {
        let frames = crate::boot_reserve_frames(self.spaces.boot_task_capacity());
        if frames == 0 {
            return false;
        }
        let Some(w) = crate::ModelRam::try_new_at(self.spaces.boot_task_pa(0).unwrap_or(0), frames) else { return false };
        // a refused attach hands the window back: it is forgotten, never dropped (a destructor here is a census BLOCKED row; the window is a scene's heap buffer, one per construction at most)
        match self.spaces.obj_ram.attach(Box::new(w)) {
            Ok(()) => {}
            Err(back) => {
                core::mem::forget(back);
                return false;
            }
        }
        self.spaces.obj_ram.auto_window = true;
        // EPOCHS-WIRE-1: a model-arena kernel has no host emulation either, so the epoch table gets its MIRROR here: a separate zeroed buffer over exactly the epoch frames (328 KB of heap, in
        // model-arena images only; the release images run over real memory and ship none). A mirror the heap cannot give is counted as an object-memory fault and every mint is refused.
        let epoch_base = self.spaces.epoch_base();
        match crate::ModelRam::try_new_at(epoch_base, crate::epochtab::EPOCH_TABLE_FRAMES) {
            Some(m) => {
                if !self.cap_authority.attach_epoch_window(Box::new(m), epoch_base) {
                    self.spaces.obj_ram.fault();
                }
            }
            None => self.spaces.obj_ram.fault(),
        }
        true
    }

    /// TEST HOOK: how many dense host-emulation blocks are claimed (0 for any kernel with a window attached; the machine build has none at all).
    #[cfg(feature = "fault_injection")]
    pub fn object_dense_claimed(&self) -> usize {
        #[cfg(any(test, feature = "host-emu"))]
        return self.spaces.obj_ram.dense_claimed();
        #[cfg(not(any(test, feature = "host-emu")))]
        return 0;
    }

    /// How many object-memory accesses the attached window refused (each read as zero / was not written). Above zero: the window does not cover a region the kernel was given.
    pub fn object_memory_faults(&self) -> u64 {
        self.spaces.obj_ram.faults()
    }

    /// Word `off` (a byte offset, 8-aligned) of the object whose state starts at MODEL frame address `frame`.
    pub(crate) fn obj_word(&mut self, frame: u64, off: u64) -> u64 {
        let Some(a) = frame.checked_add(off) else {
            self.obj_fault();
            return 0;
        };
        let pa = self.spaces.real_phys(a);
        self.spaces.obj_ram.read(pa)
    }

    /// [`Kernel::obj_word`] for a `&self` reader (a refused access is not counted).
    pub(crate) fn obj_peek_word(&self, frame: u64, off: u64) -> u64 {
        let Some(a) = frame.checked_add(off) else { return 0 };
        self.spaces.obj_ram.peek(self.spaces.real_phys(a))
    }

    /// Write word `off` of the object whose state starts at MODEL frame address `frame`.
    pub(crate) fn obj_set_word(&mut self, frame: u64, off: u64, v: u64) {
        let Some(a) = frame.checked_add(off) else {
            self.obj_fault();
            return;
        };
        let pa = self.spaces.real_phys(a);
        self.spaces.obj_ram.write(pa, v);
    }


    /// [`Kernel::obj_set_word`], reporting whether the word was STORED: `false` when the memory refused it (the emulation was full, or the attached window rejected the write -- both counted as a fault).
    /// A caller that has already done something it must undo (an IOMMU mapping, a device binding) checks this (review F5).
    pub(crate) fn obj_set_word_ok(&mut self, frame: u64, off: u64, v: u64) -> bool {
        let before = self.spaces.obj_ram.faults();
        self.obj_set_word(frame, off, v);
        self.spaces.obj_ram.faults() == before
    }


    /// Count an object-memory fault found by a reader (a corrupted link), so it is never silent.
    pub(crate) fn obj_fault(&mut self) {
        self.spaces.obj_ram.fault();
    }
}

#[cfg(test)]
mod dense_tests {
    use super::*;
    use crate::objhdr::{HdrFrames, FRAME_BYTES};

    /// **Header frames of the host arena are held in dense blocks, NOT in the sorted emulation, so thousands of headers fit** (the emulation holds 25,600 words in all). 3,000 headers (about
    /// 54,000 nonzero words) are filed over 200 header frames and read back; the sorted emulation holds none of them; a released frame gives its block back; a claim outside the dense range or twice is refused and counted.
    /// Planted fault `plant_dense_claim_skipped` (nothing is claimed) -> the words fall to the bounded emulation, which refuses the overflow: RED.
    #[test]
    fn header_frames_live_in_dense_blocks_and_scale_past_the_emulation() {
        let base = 0x1000_0000u64;
        let mut r = ObjRam::with_dense(base, 256);
        let mut head = 0u64;
        let mut locs = alloc::vec::Vec::new();
        let mut d = [0u64; crate::objhdr::DATA_WORDS];
        for f in 0..200u64 {
            head = HdrFrames::init_frame(&mut r, base + f * FRAME_BYTES, head).expect("claimed");
            for k in 0..15u64 {
                let id = f * 15 + k + 1;
                d[0] = id;
                d[3] = id.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
                locs.push((id, HdrFrames::insert(&mut r, base + f * FRAME_BYTES, &d).expect("filed")));
            }
        }
        assert_eq!(locs.len(), 3_000);
        for (id, l) in &locs {
            assert_eq!(HdrFrames::get(&r, *l, *id).map(|v| v[0]), Ok(*id));
        }
        assert_eq!(r.faults(), 0, "no refusal was needed");
        assert_eq!(r.emu.n, 0, "the sorted emulation holds none of the header words");
        // a claim past the dense range and a double claim are refused
        assert!(!r.dense_claim(base + 300 * FRAME_BYTES));
        assert!(!r.dense_claim(base));
        assert_eq!(r.faults(), 2);
        // a frame that empties leaves the chain and gives its block back
        let first = locs.iter().filter(|(_, l)| crate::objhdr::loc_frame(*l) == base).copied().collect::<alloc::vec::Vec<_>>();
        let mut h = head;
        let mut freed = None;
        for (id, l) in first {
            let (_n, _) = (HdrFrames::remove(&mut r, l, id).expect("removed"), ());
            freed = Some(id);
        }
        assert!(freed.is_some());
        h = HdrFrames::unlink_frame(&mut r, base, h).expect("unlinked");
        assert_eq!(h, head, "the head did not change");
        assert_eq!(r.dense_get(base), None, "the block is given back");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;

    /// **The auto window is leaked AT MOST ONCE per kernel** (HEAPROW-INBOX-1c): a model kernel's own reserve window gives way to a scene's window exactly once; afterwards the flag is clear, so a further
    /// window is refused and nothing more is leaked. A bounded one-time cost, never a leak that grows with use.
    #[test]
    fn the_auto_window_is_leaked_at_most_once() {
        let mut r = ObjRam::with_dense(crate::space::FRAME_ARENA_BASE, 64);
        assert_eq!(r.leaked_windows, 0);
        let w = || -> Box<dyn PhysMem> { Box::new(crate::ModelRam::try_new(8).expect("window")) };
        assert!(r.attach(w()).is_ok());
        r.auto_window = true; // what `attach_boot_reserve_model` records on the machine build
        r.replace_auto(w());
        assert_eq!((r.leaked_windows, r.auto_window), (1, false), "one window leaked, the flag cleared");
        // a second scene window is REFUSED (a window is attached and it is no longer the auto one); the Kernel path never calls `replace_auto` without the flag
        assert!(r.attach(w()).is_err());
        assert_eq!(r.leaked_windows, 1, "still one");
        // and with no auto window there is nothing to leak: replacing nothing leaks nothing
        let mut empty = ObjRam::with_dense(crate::space::FRAME_ARENA_BASE, 64);
        empty.replace_auto(w());
        assert_eq!(empty.leaked_windows, 0);
    }

    /// The emulation's two derived constants, pinned to their formulas.
    #[test]
    fn the_emulation_capacity_is_the_sum_of_what_keeps_state_in_it() {
        assert_eq!(EMU_WORDS, NTFN_WORD_COUNT * crate::limits::MAX_NOTIFICATIONS + crate::objects::MAX_SCHED_CONTEXTS * crate::objects::SC_BLOCK_WORDS + crate::MAX_SHARES * crate::sharetab::SHARE_ENTRY_WORDS + crate::MAX_BADGED_ENDPOINTS * crate::pairrec::PAIR_BLOCK_WORDS + crate::MAX_SIGNAL_SLOTS * crate::pairrec::PAIR_BLOCK_WORDS + crate::MAX_VCPUS * crate::vcpu::VCPU_WORDS + crate::MAX_IO_MAPS + crate::MAX_IO_DEVICES + crate::MAX_IOSPACES + crate::mapchain::MAP_REC_EMU_WORDS + crate::ring::RING_WORD_COUNT * crate::ring::MAX_RINGS + crate::MAX_IOSPACES, "U-C mapping records (MAP_REC_EMU_FRAMES x 512 words) + notifications + the scheduling-context table + the share table + the VCPU records, the badged-endpoint and signal-slot tables + the IO spaces' leaves, device words and counts + the ring objects (5 words x MAX_RINGS) + the guest word of each IO space (MAX_IOSPACES)");
        assert_eq!(NTFN_WORD_COUNT, 4);
        assert_eq!(EMU_PROBES, (usize::BITS - EMU_WORDS.leading_zeros()) as usize, "floor(log2 EMU_WORDS) + 1 probes");
    }

    /// **DIFFERENTIAL: the sorted array answers exactly as the `BTreeMap` it replaced** over a long pseudo-random sequence of writes (including zeros, which remove) and reads, on a small
    /// address domain so that entries collide, shift and are removed constantly.
    #[test]
    fn the_sorted_array_agrees_with_a_btreemap_on_a_long_random_sequence() {
        let mut e = Emu::new();
        let mut m: BTreeMap<u64, u64> = BTreeMap::new();
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        for step in 0..60_000u32 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let pa = (x % 300) * 8;
            let v = if x % 5 == 0 { 0 } else { (x >> 20) | 1 };
            assert!(e.set(pa, v), "step {step}: far below capacity, a write is never refused");
            if v == 0 {
                m.remove(&pa);
            } else {
                m.insert(pa, v);
            }
            let probe = ((x >> 40) % 300) * 8;
            assert_eq!(e.get(probe), m.get(&probe).copied().unwrap_or(0), "step {step}: read of {probe:#x}");
            assert_eq!(e.n, m.len(), "step {step}: the entry count");
        }
        for (pa, v) in &m {
            assert_eq!(e.get(*pa), *v);
        }
    }

    /// **THE BOUND IS ENFORCED:** exactly `EMU_WORDS` distinct nonzero words are held; the next NEW one is refused (and a write through `ObjRam` counts a fault), an existing word can still be
    /// overwritten, and clearing one makes room. Planted fault (feature `plant_f29_emu_overflow`): the bound is off by one and the array accepts one word past its capacity -> this goes RED.
    #[test]
    fn a_new_word_past_the_capacity_is_refused_and_counted() {
        let mut r = ObjRam::new();
        for i in 0..EMU_WORDS as u64 {
            r.write(i * 8, i + 1);
        }
        assert_eq!(r.faults(), 0, "filling to capacity is not a refusal");
        assert_eq!(r.peek(8), 2);
        r.write(EMU_WORDS as u64 * 8, 99);
        assert_eq!(r.faults(), 1, "a new word past the capacity is refused and counted");
        assert_eq!(r.peek(EMU_WORDS as u64 * 8), 0, "and it was not stored");
        r.write(8, 77);
        assert_eq!(r.faults(), 1, "overwriting a held word needs no new slot");
        assert_eq!(r.peek(8), 77);
        r.write(16, 0);
        r.write(EMU_WORDS as u64 * 8, 99);
        assert_eq!(r.faults(), 1, "clearing a word made room");
        assert_eq!(r.peek(EMU_WORDS as u64 * 8), 99);
        // the last held word still reads back, and the array never grew
        assert_eq!(r.peek((EMU_WORDS as u64 - 1) * 8), EMU_WORDS as u64);
        assert_eq!(r.emu.a.len(), EMU_WORDS);
    }

    /// **A KERNEL WITHOUT THE EMULATION AND WITHOUT A WINDOW REFUSES EVERY NONZERO WRITE, SAYS SO AND COUNTS IT** (lane main_fix_arm_cnode_frames, 2026-11-05: the AArch64 root CNode read back
    /// empty). Before: `Emu::set` bounded itself by the literal `EMU_WORDS`, so on the EMPTY array (`Emu::empty`, the real-memory arena) a new word "succeeded" (`n` grew, nothing stored, no
    /// fault) and `write` had no return value: the drop of every capability record was silent. Now: `write` is `false` and counted, `peek_checked` is `None` (refused, not "zero"), `usable`
    /// is `false`, and `n` does not grow. Planted fault: the bound back to the literal -> `write` returns true, faults stay 0 -> RED.
    #[test]
    fn a_kernel_without_emulation_or_window_refuses_and_counts_every_write() {
        let mut r = ObjRam::without_emulation();
        assert!(!r.usable(), "nothing can keep object state yet");
        assert_eq!(r.peek_checked(0x4040_0000), None, "a read is REFUSED, not read as a zero word");
        assert_eq!(r.peek(0x4040_0000), 0, "the unchecked read is the zero it always was");
        for i in 0..4u64 {
            assert!(!r.write(0x4040_0000 + i * 8, 0x55), "write {i} is refused and says so");
            assert_eq!(r.faults(), i + 1, "and counted");
        }
        assert_eq!(r.emu.n, 0, "the empty array never grew");
        assert_eq!(r.peek_checked(0x4040_0000), None);
        assert!(r.write(0x4040_0000, 0), "a zero write (a removal) of a word that is not held is not a refusal");
        assert_eq!(r.faults(), 4);
        // the emulation keeps its word (the host arena): usable, stored, read back checked
        let mut e = ObjRam::new();
        assert!(e.usable());
        assert!(e.write(0x4040_0000, 0x55));
        assert_eq!(e.peek_checked(0x4040_0000), Some(0x55));
        assert_eq!(e.peek_checked(0x4040_0008), Some(0), "an untouched word of the emulation is a zero word, not a refusal");
        assert_eq!(e.faults(), 0);
    }
}

/// The deny-range hook's own check (F29-HEAL 2b-ii): with NO range the memory behaves exactly as before the hook (the same stores, no refusal, no fault counted), and with a range exactly the words inside it are
/// refused and counted while the words beside it are stored.
#[cfg(test)]
mod deny_range_hook {
    use super::*;

    #[test]
    fn with_no_range_the_memory_is_unchanged_and_with_a_range_exactly_its_words_are_refused() {
        // no range: every write of a run is stored and no fault is counted
        let mut a = ObjRam::new();
        for i in 0..64u64 {
            assert!(a.write(0x4000 + 8 * i, i + 1), "word {i} stores with no range set");
        }
        assert_eq!(a.faults(), 0, "no refusal, no fault counted, with no range");
        for i in 0..64u64 {
            assert_eq!(a.peek(0x4000 + 8 * i), i + 1);
        }
        // an EMPTY range (lo == hi) refuses nothing either
        let mut e = ObjRam::new();
        e.set_deny_range(Some((0x4100, 0x4100)));
        for i in 0..64u64 {
            assert!(e.write(0x4000 + 8 * i, i + 1), "an empty range refuses nothing");
        }
        assert_eq!(e.faults(), 0);
        // a range [0x4100, 0x4120): the four words inside refuse and are counted; the words either side store
        let mut d = ObjRam::new();
        d.set_deny_range(Some((0x4100, 0x4120)));
        let (mut refused, mut stored) = (0u64, 0u64);
        for i in 0..64u64 {
            let pa = 0x4000 + 8 * i;
            let inside = (0x4100..0x4120).contains(&pa);
            let ok = d.write(pa, i + 1);
            assert_eq!(ok, !inside, "word at {pa:#x}: refused exactly when inside the range");
            if ok {
                stored += 1;
                assert_eq!(d.peek(pa), i + 1);
            } else {
                refused += 1;
                assert_eq!(d.peek(pa), 0, "a refused word is not stored");
            }
        }
        assert_eq!((refused, stored), (4, 60));
        assert_eq!(d.faults(), 4, "each refusal is counted");
        // lifting the range restores the stores
        d.set_deny_range(None);
        assert!(d.write(0x4100, 7));
    }
}
