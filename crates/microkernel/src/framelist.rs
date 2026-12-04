// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FRAME LISTS OF A SPACE'S DISPOSAL** (DESTROY-HEAP-1 kind B, U-B3). `dispose_inner` used to build four `Vec<u64>` (the leaf frames of the dying tree, its table frames, the frames its tables released, the sidecars to
//! destroy). They are now four [`FrameList`]s, reserved ONCE when the kernel is built and reused by every disposal, so tearing a space down allocates nothing.
//!
//! **THE INVARIANT THAT MAKES A REFUSAL UNREACHABLE** (CAPACITY-FROM-BOUNDS-1). A list of a disposal never holds more entries than there are frames, because:
//!  * **I1 (distinct):** every entry of a list is a DISTINCT frame of this space. `leaf_frames_into` sorts and deduplicates (a frame mapped at two addresses is listed once); the table chain, the supplied chain and
//!    the waiting chain are linked lists through ONE link record per frame (`synthyrion_vmm::tablelink`), so a frame is on each chain at most once and the supplied and waiting chains are disjoint (a frame is waiting until
//!    it is taken, then it is supplied); a pair frame is the sidecar of ONE table frame (or the root table), and the sidecar of a frame is a frame of its own, never a table or a supply frame; so the `drained` list
//!    (supplied, waiting, pairs) has no frame twice. The sidecar list lists each sidecar once (a frame that is both a table and a supplied frame, and the root table, list theirs once: `dispose_inner` skips them by
//!    binary search on the ascending table list).
//!  * **I2 (a RAM frame of the arena):** a table, supply, sidecar or pair frame is a RAM arena frame (tables are never made in device memory: `create_device_untyped` frames are "never a table, a CNode or a kernel
//!    object"), and so is a LEAF: a device frame is refused as a leaf of a task's page table on every path (`Kernel::map_frame_inner`, `Err(MapError::Denied)` for `is_device(phys)`: a device frame is for GUEST spaces
//!    only, whose trees are not this walk). A RAM frame's model index is below `MEM_MAX_FRAMES`, a device frame's at `DEVICE_FIRST_FRAME` or above, and the assert below pins that they never meet.
//!  * **I3 (the arena is bounded):** the arena has `frames` frames, and `frames <= MEM_MAX_FRAMES` (`MEM_MAX_FRAMES` is the most a boot's memory map is accepted to have).
//!  Therefore `leaves <= frames`, `tables <= frames`, `drained <= frames`, `sides <= frames + 1` (the dead tree's root-table sidecar is read in the same pass), which are exactly the capacities below, tied to
//!  `MEM_MAX_FRAMES` by the compile-time asserts at the foot of this block. `tests/framelist_cap.rs` builds the LARGEST tree an arena allows (every frame mapped or used as a table or sidecar) and shows the
//!  disposal completes with zero faults.
//!
//! A walk that would not fit would REFUSE BY NAME (`synthyrion_vmm::FrameSink` answers `false` / the drain answers `None`, and nothing was unlinked) and `dispose_inner` would count a kernel fault. By I1-I3 that
//! cannot happen to a tree of this kernel: it is a defence-in-depth backstop, held in place by the capacity test and the plant `plant_framelist_cap_unchecked`.

use alloc::boxed::Box;

/// The probes of a binary search over a frame list: ceil(log2(MEM_MAX_FRAMES + 1)) = 21 (a LITERAL, the named capacity of `FrameList::contains_sorted`'s loop; the assert below pins it to the arena bound).
pub(crate) const FRAME_LIST_PROBES: usize = 21;
const _: () = assert!((1u64 << FRAME_LIST_PROBES) > crate::MEM_MAX_FRAMES, "2^FRAME_LIST_PROBES exceeds the longest list");

/// The most places one list of a disposal needs on a kernel over `frames` arena frames: one per distinct arena frame, never more than the arena can ever hold.
pub(crate) fn frame_list_capacity(frames: usize) -> usize {
    (crate::MEM_MAX_FRAMES as usize).min(frames)
}

/// **THE PROBES OF A SORTED-LIST SEARCH** (R8): a binary search of at most `MEM_MAX_FRAMES` entries (the most a frame list holds) takes at most `floor(log2 MEM_MAX_FRAMES) + 1` = 21 halvings. A LITERAL (the WCET
/// constants table checks it against the source); the assertion below keeps it the derived value.
pub(crate) const SORTED_PROBES: usize = 21;
const _: () = assert!(SORTED_PROBES == (u64::BITS - crate::MEM_MAX_FRAMES.leading_zeros()) as usize, "SORTED_PROBES halvings search MEM_MAX_FRAMES entries");

/// Whether the ascending, duplicate-free list `sorted` holds `x`: a COUNTED binary search (`core::slice::binary_search` is a std search whose cost depends on the length, which the WCET table does not declare), at most
/// [`SORTED_PROBES`] halvings, so at most 21 for any list a kernel builds (`frame_list_capacity <= MEM_MAX_FRAMES`). Answers exactly as `sorted.binary_search(&x).is_ok()` does.
pub(crate) fn sorted_contains(sorted: &[u64], x: u64) -> bool {
    let mut lo = 0usize;
    let mut hi = sorted.len();
    // PLANT `plant_sorted_probes_one_short`: one halving too few (a deep entry of a full list is reported absent)
    let probes = if cfg!(feature = "plant_sorted_probes_one_short") { SORTED_PROBES.saturating_sub(1) } else { SORTED_PROBES };
    for _ in 0..probes {
        if lo >= hi {
            return false;
        }
        let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
        match sorted.get(mid) {
            Some(&v) if v == x => return true,
            Some(&v) if v < x => lo = mid.saturating_add(1),
            Some(_) => hi = mid,
            None => return false,
        }
    }
    false
}

// the capacity is tied to the bounds it comes from, at compile time:
// - the default arena is within the arena bound (I3);
// - a RAM frame's model index (below `MEM_MAX_FRAMES`) never reaches the device range (from `DEVICE_FIRST_FRAME`), so "a frame of the arena" and "a device frame" never overlap and the refusal of a device leaf (I2) is exact.
const _: () = assert!(crate::space::FRAME_ARENA_FRAMES as u64 <= crate::MEM_MAX_FRAMES);
const _: () = assert!(crate::MEM_MAX_FRAMES < crate::space::DEVICE_FIRST_FRAME);

/// A list of frame addresses with a fixed capacity: a boxed slice reserved once, and a count. It never grows.
pub(crate) struct FrameList {
    buf: Box<[u64]>,
    n: usize,
}

impl FrameList {
    /// A list with room for `cap` frames, reserved now.
    pub(crate) fn with_capacity(cap: usize) -> Self {
        FrameList { buf: alloc::vec![0u64; cap].into_boxed_slice(), n: 0 }
    }

    /// The most frames this list holds.
    pub(crate) fn cap(&self) -> usize {
        self.buf.len()
    }

    /// The frames in use, in order.
    pub(crate) fn as_slice(&self) -> &[u64] {
        self.buf.get(..self.n).unwrap_or(&[])
    }

    /// Forget every frame (the places stay reserved).
    pub(crate) fn clear(&mut self) {
        self.n = 0;
    }

    /// Whether `f` is in the list, which must be ASCENDING (a `leaf_frames_into` walk lists its frames ascending and deduplicated): a binary search of at most FRAME_LIST_PROBES probes, a counted loop
    /// (F29-SYSCALL). A list longer than 2^FRAME_LIST_PROBES - 1 cannot exist: `frame_list_capacity` never exceeds MEM_MAX_FRAMES.
    pub(crate) fn contains_sorted(&self, f: u64) -> bool {
        let s = self.as_slice();
        let (mut lo, mut hi) = (0usize, s.len());
        for _ in 0..FRAME_LIST_PROBES {
            if lo >= hi {
                return false;
            }
            let mid = lo.saturating_add(hi.saturating_sub(lo) / 2);
            match s.get(mid) {
                Some(&v) if v == f => return true,
                Some(&v) if v < f => lo = mid.saturating_add(1),
                Some(_) => hi = mid,
                None => return false,
            }
        }
        false
    }

    /// Append `f`. `false` (nothing stored) when the list is full.
    pub(crate) fn push(&mut self, f: u64) -> bool {
        self.sink().push(f)
    }

    /// The list as the sink the `_into` walks of `synthyrion_vmm` write to.
    pub(crate) fn sink(&mut self) -> synthyrion_vmm::FrameSink<'_> {
        synthyrion_vmm::FrameSink::new(&mut self.buf, &mut self.n)
    }
}

/// **The four lists of one disposal**, reserved once in [`Spaces`](crate::space::Spaces).
pub(crate) struct DisposeScratch {
    /// The leaf frames of the dying tree (read before its tables are blanked).
    pub(crate) leaves: FrameList,
    /// Every frame its tables occupy, ascending.
    pub(crate) tables: FrameList,
    /// The frames the tree released when its links were unlinked (supplied, waiting, then the creator's pair frames).
    pub(crate) drained: FrameList,
    /// The sidecar frames of the tree's frames, to be destroyed (one more place: the root table's own sidecar).
    pub(crate) sides: FrameList,
}

impl DisposeScratch {
    /// The lists of a kernel over `frames` arena frames.
    pub(crate) fn for_frames(frames: usize) -> Self {
        let cap = frame_list_capacity(frames);
        DisposeScratch { leaves: FrameList::with_capacity(cap), tables: FrameList::with_capacity(cap), drained: FrameList::with_capacity(cap), sides: FrameList::with_capacity(cap.saturating_add(1)) }
    }

    /// The frames held across the four lists (0 at rest: every list is emptied before and after each kernel call that borrows them).
    pub(crate) fn used(&self) -> usize {
        self.leaves.as_slice().len().saturating_add(self.tables.as_slice().len()).saturating_add(self.drained.as_slice().len()).saturating_add(self.sides.as_slice().len())
    }

    /// Empty every list (the places stay).
    pub(crate) fn clear(&mut self) {
        self.leaves.clear();
        self.tables.clear();
        self.drained.clear();
        self.sides.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A list holds exactly its capacity, refuses the next frame by name, and keeps what it had; `clear` makes the places free again.
    #[test]
    fn a_frame_list_refuses_past_its_capacity_and_keeps_what_it_holds() {
        let mut l = FrameList::with_capacity(3);
        assert_eq!(l.cap(), 3);
        assert!(l.push(0x1000) && l.push(0x2000) && l.push(0x3000));
        assert!(!l.push(0x4000), "full: refused");
        assert_eq!(l.as_slice(), &[0x1000, 0x2000, 0x3000], "what it held is untouched");
        l.clear();
        assert!(l.as_slice().is_empty());
        assert!(l.push(0x4000));
        assert_eq!(l.as_slice(), &[0x4000]);
    }

    /// The capacity is one place per arena frame, never more than the arena bound; the sidecar list has one more.
    #[test]
    fn the_capacity_is_one_place_per_arena_frame_and_never_past_the_arena_bound() {
        assert_eq!(frame_list_capacity(0), 0);
        assert_eq!(frame_list_capacity(1024), 1024);
        assert_eq!(frame_list_capacity(crate::space::FRAME_ARENA_FRAMES), crate::space::FRAME_ARENA_FRAMES);
        assert_eq!(frame_list_capacity(usize::MAX), crate::MEM_MAX_FRAMES as usize, "past the arena bound the capacity stops");
        let d = DisposeScratch::for_frames(100);
        assert_eq!((d.leaves.cap(), d.tables.cap(), d.drained.cap(), d.sides.cap()), (100, 100, 100, 101));
    }

    /// A tiny deterministic generator (xorshift), so the inputs are the same on every run.
    fn next(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    /// **R8: `sorted_contains` answers exactly as `core::slice::binary_search(..).is_ok()` does**, on random ascending lists of every size 0..=70 (every key from below the list to above it, so every present key and every
    /// gap), and on the LARGEST list a kernel holds (`MEM_MAX_FRAMES` entries, every present key and the key after each). The full list is what needs all 21 probes: plant `plant_sorted_probes_one_short`
    /// stops one halving early and a deep key is reported absent: this test is then RED.
    #[test]
    fn sorted_contains_answers_exactly_as_the_core_binary_search_does() {
        let mut st = 0x9E37_79B9_7F4A_7C15u64;
        for n in 0..=70usize {
            for _ in 0..4 {
                let mut v = alloc::vec::Vec::with_capacity(n);
                let mut at = next(&mut st) % 5;
                for _ in 0..n {
                    at += 1 + next(&mut st) % 4;
                    v.push(at);
                }
                let top = v.last().copied().unwrap_or(0);
                for x in 0..top + 3 {
                    assert_eq!(sorted_contains(&v, x), v.binary_search(&x).is_ok(), "n={n} x={x}");
                }
            }
        }
        let n = crate::MEM_MAX_FRAMES as usize;
        let v: alloc::vec::Vec<u64> = (0..n as u64).map(|i| i * 3 + 7).collect();
        for (i, &x) in v.iter().enumerate() {
            assert!(sorted_contains(&v, x), "present key {i} of the full list");
            assert!(!sorted_contains(&v, x + 1), "the gap after key {i}");
        }
        assert!(!sorted_contains(&v, 0) && !sorted_contains(&v, u64::MAX));
    }
}
