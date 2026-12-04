// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE OBJECT HEADER TABLE, BY VALUE, IN HEADER FRAMES** (HEAP-C unit 4, rulings HEADER-PLACEMENT-1 and the LOCATOR ruling; decisions (a)(b)(c) of 2026-11-09). The `objs` map of `objects.rs` was a
//! `GMap<Obj>` in the kernel heap (653 B an object). Here a header is thirteen words in a sealed 256-byte slot of a HEADER FRAME (`objhdr.rs`): a read returns a COPY ([`ObjView`]) and a change is
//! written back by [`ObjHeaders::put_at`]; nothing is borrowed from memory that can change under the caller. The children of an untyped are the intrusive ring of `cspace/linktree.rs` (words parent,
//! first_child, next, prev of the header), never a `Vec`.
//!
//! **NO INDEX (HEAP-C unit 2a; the interim `ID_LOCATOR_MAP`, a heap `BTreeMap<u64, Loc>`, is GONE).** Every operation here takes the LOCATOR of the header (header frame + slot) and the id the
//! slot must hold. The caller finds the locator from the id itself, with no search and no heap:
//!
//! ```text
//!  a FRAME-window or UNTYPED-window id ([`hdr_id`]):
//!  63        56 55                    24 23                 4 3      0
//!  +-- base ---+------- seq 32 ----------+--- frame index 20 --+ slot 4 +
//! ```
//!
//! * **seq** is the kind's creation counter (never reused, never 0): two objects never share an id, so a slot that was freed and refilled holds ANOTHER id and the old id reads as an ordinary
//!   absence. Past `2^32 - 1` creations of a kind the id cannot be formed and the creation is refused (never truncated).
//! * **frame index** is the arena index of the header frame (below `MEM_MAX_FRAMES` = 2^20), **slot** its slot (1..=15).
//! * a CNode keeps its capability-space id (`cspace/nodeid.rs`: sequence above its table index); its header's locator sits in a fixed table by that index (`objects/objtab.rs`).
//!
//! The id is NOT trusted as an address: the caller reads the frame it names only when the kernel-held frame table says that frame is a header frame NOW (`frametab.rs`, `F_HDR`), and the slot's
//! stored id must equal the whole id ([`HdrFrames::probe`]).
//!
//! **Header frames are supplied by the caller** (the kernel carves one from the parent untyped like `carve_sidecar`, charged to it): [`ObjHeaders::slot_free`] answers [`StoreErr::NeedFrame`] when
//! the frame is full and the caller adds one with [`ObjHeaders::add_frame`]. A frame that empties stays in the chain until the caller takes it out ([`ObjHeaders::release_frame`]).
#![allow(dead_code)] // the budgeted chain walk serves the scrubber and the whole-table reads; not every accessor is called in every build
use crate::objhdr::{loc_of, Data, HdrFrames, HdrMem, Healed, Loc, LocErr, DATA_WORDS, FRAME_SLOTS};

/// Bits of the slot, the header frame's arena index and the creation sequence in an id that carries its header's place.
pub(crate) const HDR_SLOT_BITS: u32 = 4;
pub(crate) const HDR_FRAME_BITS: u32 = 20;
pub(crate) const HDR_SEQ_BITS: u32 = 32;
/// Bits below the sequence (the place), and bits below the range's base (the whole window). Named constants: no addition of constants is left in a function body.
const HDR_PLACE_BITS: u32 = HDR_SLOT_BITS + HDR_FRAME_BITS;
pub(crate) const HDR_ID_BITS: u32 = HDR_PLACE_BITS + HDR_SEQ_BITS;
/// The highest creation sequence an id can carry.
pub(crate) const HDR_SEQ_MAX: u64 = (1u64 << HDR_SEQ_BITS) - 1;
const HDR_FRAME_MASK: u64 = (1u64 << HDR_FRAME_BITS) - 1;
const HDR_SLOT_MASK: u64 = (1u64 << HDR_SLOT_BITS) - 1;
/// The bits of an id below its range's base.
pub(crate) const HDR_WINDOW_MASK: u64 = (1u64 << HDR_ID_BITS) - 1;

const _: () = assert!(FRAME_SLOTS == 1u64 << HDR_SLOT_BITS, "the slot field holds every slot number of a header frame");
const _: () = assert!(crate::MEM_MAX_FRAMES <= 1u64 << HDR_FRAME_BITS, "the frame field holds every arena frame index");
const _: () = assert!(HDR_ID_BITS == 56, "the place and the sequence stay below bit 56, where the object-id ranges put their tags (tests/object_ranges.rs)");
const _: () = assert!(HDR_PLACE_BITS < 64 && HDR_SLOT_BITS < 64, "the shifts below are in range");

/// The id of the object of range `base` created as number `seq` of its kind, whose header is slot `slot` of the header frame with arena index `frame_idx`. `None` (the creation is REFUSED,
/// nothing is truncated) for sequence 0 or past [`HDR_SEQ_MAX`], a frame index that does not fit, or a slot that is not 1..=15.
pub(crate) const fn hdr_id(base: u64, seq: u64, frame_idx: u64, slot: u64) -> Option<u64> {
    if seq == 0 || seq > HDR_SEQ_MAX || frame_idx > HDR_FRAME_MASK || slot == 0 || slot > HDR_SLOT_MASK || base & HDR_WINDOW_MASK != 0 {
        return None;
    }
    Some(base | seq.wrapping_shl(HDR_PLACE_BITS) | frame_idx.wrapping_shl(HDR_SLOT_BITS) | slot)
}

/// The range base of an id (its bits from 56 up).
pub(crate) const fn hdr_id_base(id: u64) -> u64 {
    id & !HDR_WINDOW_MASK
}

/// The plant's wrong shift (one bit past the slot field): a named constant, so no addition is left in a function body.
#[cfg(feature = "plant_objid_frame_shifted")]
const HDR_SLOT_BITS_OFF_BY_ONE: u32 = HDR_SLOT_BITS + 1;

/// The arena index of the header frame the id names: the id rotated right by the slot field's width (the slot bits go to the top and are masked off). A rotation has no overflow check
/// (a shift by a constant and a division by a constant each carry an assertion in MIR, which the kernel-math census counts as a panic site) and its cost row and twin exist
/// (`core::num::rotate_right`). PLANT (feature `plant_objid_frame_shifted`): the field is read one bit off, so an id is looked up in another frame.
pub(crate) const fn hdr_id_frame(id: u64) -> u64 {
    #[cfg(feature = "plant_objid_frame_shifted")]
    return id.rotate_right(HDR_SLOT_BITS_OFF_BY_ONE) & HDR_FRAME_MASK;
    #[cfg(not(feature = "plant_objid_frame_shifted"))]
    {
        id.rotate_right(HDR_SLOT_BITS) & HDR_FRAME_MASK
    }
}

/// The slot the id names.
pub(crate) const fn hdr_id_slot(id: u64) -> u64 {
    id & HDR_SLOT_MASK
}

/// An object header as plain words (the data words of its slot), `Copy`. `parent`, `first_child`, `next` and `prev` are object ids, 0 = none. `flags` are the four header flags, `tag`/`val` the payload.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ObjView {
    pub(crate) id: u64,
    pub(crate) parent: u64,
    pub(crate) flags: u64,
    pub(crate) tag: u64,
    pub(crate) val: u64,
    pub(crate) first: u64,
    pub(crate) frames: u64,
    pub(crate) pad: u64,
    pub(crate) mark: u64,
    pub(crate) first_child: u64,
    pub(crate) next: u64,
    pub(crate) prev: u64,
    /// Untyped only: header frames at the TOP of the region (HEADER-FRAMES-TOP-1).
    pub(crate) hdr: u64,
    /// Untyped only: the header frame (address) its children's headers are being filed in; 0 = none yet.
    pub(crate) hframe: u64,
    /// HEAP-C unit 2b: the place + 1 of the first member of the ring of the slots whose capabilities keep this object alive (`cspace/bornring.rs`); 0 = none. At most `BORN_BITS` bits.
    pub(crate) born: u64,
    /// WALK-RM-INTERLEAVE-1: data word 13: the node the budgeted REMOVAL of this object's subtree stopped at (0 = none), kept in the removed root's OWN header (per root: no other remover touches it).
    pub(crate) rm_cursor: u64,
    /// F29 U-B2b (PENDSTACK-INTRUSIVE-1): the place + 1 of the NEXT header in the destruction-root queue (`cspace.rs`); 0 = none / the end of the queue. Header word 2, bits `DQ_SHIFT..64`.
    pub(crate) dq: u64,
}

// HEADER WORD 2 (F29 U-B2b, PENDSTACK-INTRUSIVE-1): FOUR packed fields, each a named shift and width, laid end to end and filling the 64 bits exactly. The asserts below are the proof they do not
// overlap and fit; a field that grew would fail the build, not corrupt its neighbour. NOTE: `born` stays at 24 bits; widening it needs the destruction link (`dq`) moved first.
pub(crate) const FLAGS_SHIFT: u32 = 0;
pub(crate) const FLAGS_BITS: u32 = 12;
pub(crate) const TAG_SHIFT: u32 = FLAGS_SHIFT + FLAGS_BITS;
pub(crate) const TAG_BITS: u32 = 4;
/// The largest payload tag (`objguard::payload_words`): it must fit [`TAG_BITS`].
pub(crate) const PAYLOAD_TAG_MAX: u64 = 13;
const _: () = assert!(PAYLOAD_TAG_MAX < (1u64 << TAG_BITS), "every payload tag fits the tag field");
/// The queue generation lives in the flags field above the flag bits (bits 8..=11, `objtab::flags_of`): four bits, bit 7 stays unused and refused.
pub(crate) const GEN_SHIFT: u32 = 8;
pub(crate) const GEN_BITS: u32 = 4;
const _: () = assert!(GEN_SHIFT + GEN_BITS == FLAGS_BITS, "the generation fills the flags field above the seven flag bits and the unused bit 7");
pub(crate) const BORN_SHIFT: u32 = TAG_SHIFT + TAG_BITS;
pub(crate) const BORN_BITS: u32 = 24;
pub(crate) const DQ_SHIFT: u32 = BORN_SHIFT + BORN_BITS;
pub(crate) const DQ_BITS: u32 = 24;
const _: () = assert!(FLAGS_SHIFT == 0 && TAG_SHIFT == FLAGS_SHIFT + FLAGS_BITS && BORN_SHIFT == TAG_SHIFT + TAG_BITS && DQ_SHIFT == BORN_SHIFT + BORN_BITS, "the fields of header word 2 are laid end to end: none overlaps another");
const _: () = assert!(DQ_SHIFT + DQ_BITS == 64, "the four fields fill header word 2 exactly: they fit in 64 bits and nothing is left over");
/// The widest flag word a slot can hold (flags share word 2 with the payload tag in the high bits).
const FLAGS_MASK: u64 = (1u64 << FLAGS_BITS) - 1;
const BORN_MASK: u64 = (1u64 << BORN_BITS) - 1;
const DQ_MASK: u64 = (1u64 << DQ_BITS) - 1;
/// The payload tag shares word 2 above the flags (12 bits: seven flags, bit 7 unused, bits 8..=11 the queue generation), and the `born` word of unit 2b above the tag (24 bits, bits 16..40): the tag is 4 bits and the largest payload tag is 13 and a place + 1 fits 24 bits.
const TAG_MASK: u64 = (1u64 << TAG_BITS) - 1;
const _: () = assert!(crate::cspace::bornring::PLACE_BITS < BORN_BITS, "a place + 1 fits the born field");
/// The destruction link names a header by its PLACE: the arena index of its header frame (at most `MEM_MAX_FRAMES` = 2^20, so 20 bits) and its slot in that frame (1..=15, 4 bits; slot 0 is the frame meta), packed
/// `(frame << 4) | slot`. A slot is never 0, so a place is never 0 and 0 can mean "none"; no +1 is needed. The two parts fit the field exactly.
pub(crate) const DQ_SLOT_BITS: u32 = 4;
const _: () = assert!(((crate::MEM_MAX_FRAMES - 1) >> (DQ_BITS - DQ_SLOT_BITS)) == 0 && (crate::objhdr::FRAME_SLOTS as u64) <= (1u64 << DQ_SLOT_BITS), "a header frame index and a slot fit the destruction-link field");

/// A header PLACE that fits the destruction-link field: the arena index of a header frame (`frame < 2^20`) and its slot (`1..=15`), packed `(frame << 4) | slot`, never 0. The ONLY constructor checks both
/// widths and REFUSES BY NAME otherwise (coordinator ruling U-B2b: a too-wide link, masked, would name a DIFFERENT object, which is a corruption and not a safe truncation). Panic-free: a `Result`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DqPlace(u64);

/// Why a place was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DqRefused {
    /// The header frame index is 2^20 or more: it would not fit the link field.
    FrameTooWide,
    /// The slot is 0 (the frame meta, no header) or 16 and more.
    BadSlot,
}

impl DqPlace {
    pub(crate) const fn new(frame: u64, slot: u64) -> Result<DqPlace, DqRefused> {
        if frame >> (DQ_BITS - DQ_SLOT_BITS) != 0 {
            return Err(DqRefused::FrameTooWide);
        }
        if slot == 0 || slot >> DQ_SLOT_BITS != 0 {
            return Err(DqRefused::BadSlot);
        }
        Ok(DqPlace((frame << DQ_SLOT_BITS) | slot))
    }
    /// The place a stored link names; `None` for 0 (no link) and for a value that is no place (a slot of 0 or a value past the field: a header carrying one is refused by `from_view`).
    pub(crate) const fn from_raw(raw: u64) -> Option<DqPlace> {
        if raw == 0 || raw >> DQ_BITS != 0 || raw & ((1u64 << DQ_SLOT_BITS) - 1) == 0 {
            None
        } else {
            Some(DqPlace(raw))
        }
    }
    pub(crate) const fn raw(self) -> u64 {
        self.0
    }
    pub(crate) const fn frame(self) -> u64 {
        self.0 >> DQ_SLOT_BITS
    }
    pub(crate) const fn slot(self) -> u64 {
        self.0 & ((1u64 << DQ_SLOT_BITS) - 1)
    }
}

impl ObjView {
    /// Link (`Some`) or unlink (`None`) the destruction queue: the ONLY way to set `dq`, taking an already validated [`DqPlace`] (an over-wide place is refused when it is built, before any header changes).
    pub(crate) fn set_dq(&mut self, p: Option<DqPlace>) {
        self.dq = p.map_or(0, DqPlace::raw);
    }
    /// The place the link names, if any.
    pub(crate) fn dq_place(&self) -> Option<DqPlace> {
        DqPlace::from_raw(self.dq)
    }

    /// The slot's data words.
    pub(crate) fn to_data(&self) -> Data {
        let mut d = [0u64; DATA_WORDS];
        let w = [self.id, self.parent, (self.flags & FLAGS_MASK).wrapping_shl(FLAGS_SHIFT) | (self.tag & TAG_MASK).wrapping_shl(TAG_SHIFT) | (self.born & BORN_MASK).wrapping_shl(BORN_SHIFT) | (self.dq & DQ_MASK).wrapping_shl(DQ_SHIFT), self.val, self.first, self.frames, self.pad, self.mark, self.first_child, self.next, self.prev, self.hdr, self.hframe, self.rm_cursor];
        for i in 0..DATA_WORDS {
            if let (Some(dst), Some(src)) = (d.get_mut(i), w.get(i)) {
                *dst = *src;
            }
        }
        d
    }

    /// The header the data words describe.
    pub(crate) fn from_data(d: &Data) -> ObjView {
        // a plain function per word, no closure: every object lookup runs this, and the WCET analysis reads it call by call
        let w = data_word;
        ObjView { id: w(d, 0), parent: w(d, 1), flags: w(d, 2).wrapping_shr(FLAGS_SHIFT) & FLAGS_MASK, tag: w(d, 2).wrapping_shr(TAG_SHIFT) & TAG_MASK, born: w(d, 2).wrapping_shr(BORN_SHIFT) & BORN_MASK, dq: w(d, 2).wrapping_shr(DQ_SHIFT) & DQ_MASK, val: w(d, 3), first: w(d, 4), frames: w(d, 5), pad: w(d, 6), mark: w(d, 7), first_child: w(d, 8), next: w(d, 9), prev: w(d, 10), hdr: w(d, 11), hframe: w(d, 12), rm_cursor: w(d, 13) }
    }
}

/// Data word `i` of a slot (0 past the end): the one place that reads a data word.
fn data_word(d: &Data, i: usize) -> u64 {
    match d.get(i) {
        Some(w) => *w,
        None => 0,
    }
}

/// Why a header was not filed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StoreErr {
    /// The header frame is full (or there is none): carve a frame from the parent untyped and [`ObjHeaders::add_frame`] it.
    NeedFrame,
    /// The slot is taken.
    Dup,
    /// The id is 0, or the memory refused (counted).
    Refused,
}

/// The table: the head of the one chain of header frames and the number of headers filed. Two words; everything else is in the memory. NO index of any kind.
pub(crate) struct ObjHeaders {
    head: u64,
    n: usize,
}

/// The locators one header frame yields (the array `frame_step` reads them into): the slots of a header frame (a literal, so the WCET capacity row can be checked against it).
const LOCS_PER_FRAME: usize = 16;
const _: () = assert!(LOCS_PER_FRAME as u64 == crate::objhdr::FRAME_SLOTS);

impl ObjHeaders {
    pub(crate) fn new() -> Self {
        ObjHeaders { head: 0, n: 0 }
    }

    /// The first header frame of the chain (0 when none).
    pub(crate) fn head(&self) -> u64 {
        self.head
    }

    /// How many headers are filed.
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    /// Make the (zero) 4 KiB at `frame` a header frame and link it at the head of the chain.
    pub(crate) fn add_frame<M: HdrMem>(&mut self, m: &mut M, frame: u64) -> Result<(), LocErr> {
        self.head = HdrFrames::init_frame(m, frame, self.head)?;
        Ok(())
    }

    /// The locator of a FREE slot of the header frame `frame` (nothing changes): `NeedFrame` when it is full or there is none (0).
    pub(crate) fn slot_free<M: HdrMem>(&self, m: &M, frame: u64) -> Result<Loc, StoreErr> {
        if frame == 0 {
            return Err(StoreErr::NeedFrame);
        }
        match HdrFrames::free_slot(m, frame) {
            Ok(s) => Ok(loc_of(frame, s)),
            Err(LocErr::Full) => Err(StoreErr::NeedFrame),
            Err(_) => Err(StoreErr::Refused),
        }
    }

    /// The header of `id` at the locator its id names, as a copy. `Ok(None)`: the object is gone (its slot is free, or holds another id). `Err`: the slot is live and does not verify, or the frame
    /// meta does not (counted: FAIL CLOSED, never a wrong object).
    pub(crate) fn get_at<M: HdrMem>(&self, m: &M, loc: Loc, id: u64) -> Result<Option<ObjView>, LocErr> {
        match HdrFrames::probe(m, loc, id) {
            Ok(Some(d)) => Ok(Some(ObjView::from_data(&d))),
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        }
    }

    /// Write `v` back over the header at `loc` (the slot must hold `v.id`). `false` when it does not, or the memory refused.
    pub(crate) fn put_at<M: HdrMem>(&self, m: &mut M, loc: Loc, v: &ObjView) -> bool {
        HdrFrames::put(m, loc, &v.to_data()).is_ok()
    }

    /// File a new header at the free slot `loc` ([`ObjHeaders::slot_free`]).
    pub(crate) fn insert_at<M: HdrMem>(&mut self, m: &mut M, loc: Loc, v: &ObjView) -> Result<(), StoreErr> {
        if v.id == 0 {
            return Err(StoreErr::Refused);
        }
        match HdrFrames::insert_at(m, loc, &v.to_data()) {
            Ok(()) => {
                self.n = self.n.saturating_add(1);
                Ok(())
            }
            Err(LocErr::Full) => Err(StoreErr::Dup),
            Err(_) => Err(StoreErr::Refused),
        }
    }

    /// Take the header `id` at `loc` out: its slot is freed and zeroed. Returns the header and the header frame that EMPTIED, if any. An emptied frame STAYS in the chain (its untyped keeps it for
    /// reuse until the region empties: disclosed waste); [`ObjHeaders::release_frame`] takes it out.
    pub(crate) fn remove_at<M: HdrMem>(&mut self, m: &mut M, loc: Loc, id: u64) -> Option<(ObjView, Option<u64>)> {
        let v = ObjView::from_data(&HdrFrames::get(m, loc, id).ok()?);
        let left = HdrFrames::remove(m, loc, id).ok()?;
        self.n = self.n.saturating_sub(1);
        let frame = crate::objhdr::loc_frame(loc);
        Some((v, if left == 0 { Some(frame) } else { None }))
    }

    /// Take an EMPTY header frame out of the chain and give its backing back. `false` when it still holds headers or the memory refused.
    pub(crate) fn release_frame<M: HdrMem>(&mut self, m: &mut M, frame: u64) -> bool {
        match HdrFrames::unlink_frame(m, frame, self.head) {
            Ok(h) => {
                self.head = h;
                true
            }
            Err(_) => false,
        }
    }

    /// Free the USED slot at `loc` WITHOUT verifying its header (containment): zeroed, forgotten. `true` when a used slot was freed.
    pub(crate) fn force_remove_at<M: HdrMem>(&mut self, m: &mut M, loc: Loc) -> bool {
        if !HdrFrames::force_remove(m, loc) {
            return false;
        }
        self.n = self.n.saturating_sub(1);
        true
    }

    /// Headers the frame holds.
    pub(crate) fn frame_used<M: HdrMem>(&self, m: &M, frame: u64) -> Option<u32> {
        HdrFrames::used_count(m, frame).ok()
    }

    /// Repair the header at `loc` in place (one bad word only). `None` when the slot is not live or the memory refused.
    pub(crate) fn heal_at<M: HdrMem>(&self, m: &mut M, loc: Loc) -> Option<Healed> {
        HdrFrames::heal(m, loc).ok()
    }

    /// One budgeted step of the walk over EVERY header (`check_invariants`, the reverse queries): the headers of `frame` into `out`, and the next frame (0 at the end). Start at
    /// [`ObjHeaders::head`].
    pub(crate) fn frame_step<M: HdrMem>(&self, m: &M, frame: u64, out: &mut [ObjView]) -> Result<(usize, u64), LocErr> {
        let mut locs = [0u64; LOCS_PER_FRAME];
        let n = HdrFrames::locs_into(m, frame, &mut locs)?;
        let mut k = 0usize;
        // DESTROY-HEAP-1 kind B (R8): a constant range of LOCS_PER_FRAME that stops at `n` (the locators found)
        for i in 0..LOCS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(&loc) = locs.get(i) else { break };
            // the id comes from the slot itself; a slot that does not verify is skipped (the scrubber heals by locator)
            let Some(b) = HdrFrames::peek_data(m, loc) else { continue };
            if let Some(o) = out.get_mut(k) {
                *o = ObjView::from_data(&b);
                k = k.saturating_add(1);
            }
        }
        Ok((k, HdrFrames::next_frame(m, frame)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cspace::linktree::{LinkAccess, Links};
    // F29-CNODE (2026-11-21): the header table's link adapter is built by tests only (no kernel path constructs it), so it lives in the test module: the WCET table's
    // `<A as LinkAccess>::links` row then names exactly the four implementors the kernel image holds (Tree, TreeRo, RoLinks, RwLinks).
    /// The children ring of the header table, as the [`LinkAccess`] the linktree code runs over (header words parent, first_child, next, prev), for any way `loc` of finding an id's locator. A header
    /// that does not read has NO links.
    pub(crate) struct HeaderLinks<'a, M: HdrMem, R: Fn(u64) -> Option<Loc>> {
        pub(crate) t: &'a ObjHeaders,
        pub(crate) m: &'a mut M,
        pub(crate) loc: R,
    }

    impl<M: HdrMem, R: Fn(u64) -> Option<Loc>> LinkAccess for HeaderLinks<'_, M, R> {
        fn links(&self, id: u64) -> Option<Links> {
            let v = self.t.get_at(&*self.m, (self.loc)(id)?, id).ok()??;
            Some(Links { parent: v.parent, first: v.first_child, next: v.next, prev: v.prev })
        }
        fn set_links(&mut self, id: u64, l: Links) -> bool {
            let Some(loc) = (self.loc)(id) else { return false };
            let Ok(Some(mut v)) = self.t.get_at(&*self.m, loc, id) else { return false };
            v.parent = l.parent;
            v.first_child = l.first;
            v.next = l.next;
            v.prev = l.prev;
            self.t.put_at(self.m, loc, &v)
        }
    }

    use crate::cspace::linktree::{append_child, children_into, unlink};
    use crate::objhdr::{loc_frame, loc_slot, FRAME_BYTES};
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;
    use core::cell::Cell;

    const BASE: u64 = 0x20_0000;
    const POOL: usize = 8;
    /// The test's object range (any base with no bit below 56).
    const RANGE: u64 = 1 << 61;

    struct Mem {
        w: Vec<u64>,
        faults: Cell<u64>,
    }
    impl Mem {
        fn new() -> Self {
            Mem { w: alloc::vec![0u64; POOL * 512], faults: Cell::new(0) }
        }
        fn ix(a: u64) -> Option<usize> {
            a.checked_sub(BASE).filter(|d| d % 8 == 0).map(|d| (d / 8) as usize)
        }
    }
    impl HdrMem for Mem {
        fn rd(&self, a: u64) -> Option<u64> {
            self.w.get(Self::ix(a)?).copied()
        }
        fn wr(&mut self, a: u64, v: u64) -> bool {
            match Self::ix(a).and_then(|i| self.w.get_mut(i)) {
                Some(s) => {
                    *s = v;
                    true
                }
                None => false,
            }
        }
        fn note_fault(&self) {
            self.faults.set(self.faults.get() + 1);
        }
    }

    /// The locator an id of this test names: frame index `i` is the pool's frame `i`. NO table: the id alone.
    fn place(id: u64) -> Option<Loc> {
        if hdr_id_base(id) != RANGE || hdr_id_frame(id) >= POOL as u64 || hdr_id_slot(id) == 0 {
            return None;
        }
        Some(loc_of(BASE + hdr_id_frame(id) * FRAME_BYTES, hdr_id_slot(id)))
    }

    fn view(id: u64, tag: u64) -> ObjView {
        ObjView { id, parent: 0, flags: tag & 0xF, tag: tag % 14, val: tag * 7, first: tag * 3, frames: tag + 1, pad: 0, mark: tag, first_child: 0, next: 0, prev: 0, hdr: 0, hframe: 0, born: 0, dq: 0, rm_cursor: 0 }
    }

    /// **An id is its range, its sequence and its header's place, and nothing is ever truncated into it.**
    #[test]
    fn an_id_carries_its_place_and_refuses_what_does_not_fit() {
        let id = hdr_id(RANGE, 7, 0xF_FFFF, 15).expect("the largest place");
        assert_eq!((hdr_id_base(id), hdr_id_frame(id), hdr_id_slot(id)), (RANGE, 0xF_FFFF, 15));
        assert_eq!(id >> 24 & 0xFFFF_FFFF, 7, "the sequence sits above the place");
        let top = hdr_id(RANGE, HDR_SEQ_MAX, 0, 1).expect("the last sequence");
        assert_eq!(hdr_id_base(top), RANGE, "the last sequence stays inside the range's 2^56 window");
        assert_eq!(hdr_id(RANGE, HDR_SEQ_MAX + 1, 0, 1), None, "a sequence past the field is refused, never truncated");
        assert_eq!(hdr_id(RANGE, 0, 0, 1), None, "sequence 0 is no object");
        assert_eq!(hdr_id(RANGE, 1, 1 << 20, 1), None, "a frame index past the field is refused");
        assert_eq!(hdr_id(RANGE, 1, 0, 0), None, "slot 0 is the frame meta");
        assert_eq!(hdr_id(RANGE, 1, 0, 16), None, "a slot past the frame is refused");
        assert_eq!(hdr_id(RANGE | 1, 1, 0, 1), None, "a base with bits inside the window is refused");
        // two objects that ever sat in one slot differ by their sequence
        assert_ne!(hdr_id(RANGE, 1, 3, 4), hdr_id(RANGE, 2, 3, 4));
    }

    /// **The header table agrees with a plain model on a long random sequence** of inserts (with frames supplied on `NeedFrame`), writes back, leaf removals (frames given back when they empty), and
    /// child-ring appends and unlinks: every read, the child order of every parent, the count, and the frames handed back. Every lookup goes from the id alone to its slot (`place`): no index.
    #[test]
    fn the_header_table_agrees_with_a_model_on_a_long_random_sequence() {
        let mut m = Mem::new();
        let mut t = ObjHeaders::new();
        let mut free_frames: Vec<u64> = (0..POOL as u64).rev().map(|i| BASE + i * FRAME_BYTES).collect();
        // key: the test's small name of an object; value: its id (sequence + place), its view, its children
        let mut model: BTreeMap<u64, (u64, ObjView, Vec<u64>)> = BTreeMap::new();
        let mut gone: Vec<u64> = Vec::new();
        let mut seq = 0u64;
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        let (mut needed, mut returned) = (0u32, 0u32);
        for step in 0..40_000u32 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let name = (x % 60) + 1;
            match (x >> 8) % 5 {
                0 | 1 => {
                    if !model.contains_key(&name) {
                        let mut r = t.slot_free(&m, t.head());
                        if r == Err(StoreErr::NeedFrame) {
                            needed += 1;
                            if let Some(f) = free_frames.pop() {
                                t.add_frame(&mut m, f).unwrap();
                                r = t.slot_free(&m, t.head());
                            }
                        }
                        match r {
                            Ok(loc) => {
                                seq += 1;
                                let id = hdr_id(RANGE, seq, (loc_frame(loc) - BASE) / FRAME_BYTES, loc_slot(loc)).expect("fits");
                                assert_eq!(place(id), Some(loc), "step {step}: the id names its slot");
                                let v = view(id, x >> 20);
                                t.insert_at(&mut m, loc, &v).expect("a free slot");
                                assert_eq!(t.insert_at(&mut m, loc, &v), Err(StoreErr::Dup), "step {step}: a taken slot is refused");
                                model.insert(name, (id, v, Vec::new()));
                                // half the time hang it under an existing parent
                                let ps: Vec<u64> = model.keys().copied().filter(|p| *p != name).collect();
                                if !ps.is_empty() && (x >> 30) % 2 == 0 {
                                    let p = ps[((x >> 33) as usize) % ps.len()];
                                    let pid = model[&p].0;
                                    let mut l = HeaderLinks { t: &t, m: &mut m, loc: place };
                                    assert!(append_child(&mut l, pid, id), "step {step}");
                                    model.get_mut(&p).unwrap().2.push(id);
                                    model.get_mut(&name).unwrap().1.parent = pid;
                                }
                            }
                            Err(StoreErr::NeedFrame) => assert!(free_frames.is_empty(), "step {step}: out of test frames"),
                            Err(e) => panic!("step {step}: {e:?}"),
                        }
                    }
                }
                2 => {
                    // remove a childless object (unlink it from its parent first)
                    if let Some((id, v, ch)) = model.get(&name).cloned() {
                        if ch.is_empty() {
                            if v.parent != 0 {
                                let mut l = HeaderLinks { t: &t, m: &mut m, loc: place };
                                assert!(unlink(&mut l, id), "step {step}");
                                for e in model.values_mut() {
                                    e.2.retain(|c| *c != id);
                                }
                            }
                            let (_, frame) = t.remove_at(&mut m, place(id).unwrap(), id).expect("filed");
                            if let Some(f) = frame {
                                assert!(t.release_frame(&mut m, f), "step {step}");
                                free_frames.push(f);
                                returned += 1;
                            }
                            model.remove(&name);
                            gone.push(id);
                        }
                    }
                }
                3 => {
                    if let Some(e) = model.get_mut(&name) {
                        let loc = place(e.0).unwrap();
                        let mut v = t.get_at(&m, loc, e.0).unwrap().unwrap();
                        v.mark = x >> 22;
                        v.frames = (x >> 40) & 0xFFFF;
                        assert!(t.put_at(&mut m, loc, &v), "step {step}");
                        e.1.mark = v.mark;
                        e.1.frames = v.frames;
                    }
                }
                _ => {}
            }
            assert_eq!(t.len(), model.len(), "step {step}: the count");
            let probe = ((x >> 44) % 60) + 1;
            if let Some(e) = model.get(&probe) {
                assert_eq!(t.get_at(&m, place(e.0).unwrap(), e.0).map(|v| v.map(|v| (v.mark, v.frames, v.parent))), Ok(Some((e.1.mark, e.1.frames, e.1.parent))), "step {step}: read of {probe}");
            }
            // an id of an object that is gone never reads, whatever now sits in its slot (free, refilled, or a frame that left the chain: the kernel's frame-table flag guards that last case)
            if let Some(&old) = gone.get((x >> 50) as usize % gone.len().max(1)) {
                let loc = place(old).unwrap();
                if !free_frames.contains(&loc_frame(loc)) {
                    assert_eq!(t.get_at(&m, loc, old), Ok(None), "step {step}: a dead id reads as an ordinary absence");
                }
            }
        }
        assert!(needed > 0 && returned > 0, "frames were both needed ({needed}) and given back ({returned})");
        assert_eq!(m.faults.get(), 0, "no lookup of a live or a dead id was counted as a fault");
        for (pid, _, ch) in model.values() {
            let l = HeaderLinks { t: &t, m: &mut m, loc: place };
            let mut out = [0u64; 64];
            let n = children_into(&l, *pid, &mut out);
            assert_eq!(&out[..n], ch.as_slice(), "the children of {pid:#x}, in creation order");
        }
        // the budgeted walk finds every header exactly once
        let mut seen = Vec::new();
        let mut f = t.head();
        let mut out = [ObjView::default(); 16];
        while f != 0 {
            let (n, next) = t.frame_step(&m, f, &mut out).unwrap();
            seen.extend(out[..n].iter().map(|v| v.id));
            f = next;
        }
        seen.sort_unstable();
        let mut want: Vec<u64> = model.values().map(|e| e.0).collect();
        want.sort_unstable();
        assert_eq!(seen, want, "the chain walk finds every header");
    }

    /// **A slot refilled by a younger object never answers for the old id, and a damaged slot is a counted fault, never an absence.** Planted fault `plant_objhdr_loc_id_unchecked` (the stored
    /// id is not compared) -> the old id reads the NEW object: RED.
    #[test]
    fn a_refilled_slot_reads_absent_for_the_old_id_and_a_damaged_one_is_counted() {
        let mut m = Mem::new();
        let mut t = ObjHeaders::new();
        t.add_frame(&mut m, BASE).unwrap();
        let loc = t.slot_free(&m, BASE).unwrap();
        let old = hdr_id(RANGE, 1, 0, loc_slot(loc)).unwrap();
        t.insert_at(&mut m, loc, &view(old, 11)).unwrap();
        t.remove_at(&mut m, loc, old).expect("filed");
        assert_eq!(t.get_at(&m, loc, old), Ok(None), "a freed slot: absent");
        let new = hdr_id(RANGE, 2, 0, loc_slot(loc)).unwrap();
        assert_eq!(t.slot_free(&m, BASE), Ok(loc), "the same slot is handed out again");
        t.insert_at(&mut m, loc, &view(new, 22)).unwrap();
        let before = m.faults.get();
        assert_eq!(t.get_at(&m, loc, old), Ok(None), "the old id does not read the object that now sits in its slot");
        assert!(!t.put_at(&mut m, loc, &view(old, 5)), "and a write for the old id is refused");
        assert_eq!(t.get_at(&m, loc, new).map(|v| v.map(|v| v.mark)), Ok(Some(22)));
        assert_eq!(t.remove_at(&mut m, loc, old), None, "nor can the old id remove it");
        // a flipped bit in the stored id word is damage (counted), not "another object"
        let a = loc_frame(loc) + loc_slot(loc) * 256;
        let w = m.rd(a).unwrap();
        m.wr(a, w ^ (1 << 30));
        let before2 = m.faults.get();
        assert_eq!(t.get_at(&m, loc, new), Err(LocErr::Stale), "a slot that does not verify is a fault for whichever id asks");
        assert_eq!(t.get_at(&m, loc, old), Err(LocErr::Stale));
        assert!(m.faults.get() >= before2 + 2 && before2 > before, "each refusal is counted");
        assert_eq!(t.heal_at(&mut m, loc), Some(Healed::RepairedWord(0)), "and the scrubber repairs it by locator");
        assert_eq!(t.get_at(&m, loc, new).map(|v| v.map(|v| v.mark)), Ok(Some(22)));
    }
}

/// F29 U-B2b (PENDSTACK-INTRUSIVE-1): header word 2 packs flags, tag, born and the destruction link `dq` end to end. Setting and clearing the link changes NOTHING else, at every field's extremes, and a field
/// wider than its width is cut to it (it can never spill into a neighbour).
#[cfg(test)]
mod word2_tests {
    use super::*;

    fn all_extremes() -> Vec<(u64, u64, u64, u64)> {
        let (f, t, b, d) = (FLAGS_MASK, TAG_MASK, BORN_MASK, DQ_MASK);
        let mut v = Vec::new();
        for flags in [0, 1, 0x3F, f] {
            for tag in [0, 1, 13, t] {
                for born in [0, 1, 0x40_0001, b] {
                    for dq in [0, 1, 0x12_3456, d] {
                        v.push((flags, tag, born, dq));
                    }
                }
            }
        }
        v
    }

    fn mk(flags: u64, tag: u64, born: u64, dq: u64) -> ObjView {
        ObjView { id: 7, parent: 1, flags, tag, val: 2, first: 3, frames: 4, pad: 5, mark: 6, first_child: 8, next: 9, prev: 10, hdr: 11, hframe: 12, born, dq, rm_cursor: 0 }
    }

    #[test]
    fn the_four_fields_round_trip_at_every_extreme() {
        for (flags, tag, born, dq) in all_extremes() {
            let v = mk(flags, tag, born, dq);
            assert_eq!(ObjView::from_data(&v.to_data()), v, "flags {flags:#x} tag {tag:#x} born {born:#x} dq {dq:#x}");
        }
    }

    #[test]
    fn setting_and_clearing_the_link_changes_no_other_field() {
        for (flags, tag, born, _) in all_extremes() {
            let clear = mk(flags, tag, born, 0);
            for link in [1u64, 0xABCDE5, DQ_MASK] {
                let set = ObjView::from_data(&mk(flags, tag, born, link).to_data());
                assert_eq!((set.flags, set.tag, set.born, set.dq), (flags, tag, born, link), "setting {link:#x} moved a neighbour");
                let cleared = ObjView::from_data(&mk(set.flags, set.tag, set.born, 0).to_data());
                assert_eq!(cleared, clear, "clearing the link did not restore the header");
            }
        }
    }

    /// A place wider than the field is REFUSED BY NAME when it is built (masked it would name a different object); the header it was meant for is untouched. The mask in `to_data` is defence in depth only.
    #[test]
    fn an_over_wide_place_is_refused_by_name_and_the_header_is_unchanged() {
        let before = mk(0xFF, 0xFF, 5, 0x12_3455);
        let mut v = before;
        assert_eq!(DqPlace::new(1 << 20, 1), Err(DqRefused::FrameTooWide), "frame 2^20 does not fit 20 bits");
        assert_eq!(DqPlace::new(u64::MAX, 1), Err(DqRefused::FrameTooWide));
        assert_eq!(DqPlace::new(3, 0), Err(DqRefused::BadSlot), "slot 0 is the frame meta");
        assert_eq!(DqPlace::new(3, 16), Err(DqRefused::BadSlot), "slot 16 does not fit 4 bits");
        // nothing was built, so there is nothing to set: the header is exactly as it was, and the largest legal place round-trips to itself
        assert_eq!(v, before);
        let max = DqPlace::new((1 << 20) - 1, 15).expect("the largest place");
        v.set_dq(Some(max));
        assert_eq!(ObjView::from_data(&v.to_data()).dq_place(), Some(max));
        assert_eq!((max.frame(), max.slot()), ((1 << 20) - 1, 15));
        // a stored value that is no place (slot 0) is not read as one
        assert_eq!(DqPlace::from_raw(0x10), None);
        assert_eq!(DqPlace::from_raw(0), None);
    }

    #[test]
    fn a_neighbour_survives_the_masks_even_when_the_field_is_forced_wide() {
        // defence in depth: whatever is stored in a field's slot of the view, it can never reach the next field of the word
        let v = ObjView::from_data(&mk(0x1FF, 0x1FF, (1u64 << 30) | 5, (1u64 << 30) | 9).to_data());
        assert_eq!((v.flags, v.tag, v.born, v.dq), (0x1FF, 0xF, 5, 9));
    }

    #[test]
    fn the_packing_constants_are_what_the_comment_says() {
        assert_eq!((FLAGS_SHIFT, TAG_SHIFT, BORN_SHIFT, DQ_SHIFT), (0, 12, 16, 40));
        assert_eq!((FLAGS_BITS, TAG_BITS, BORN_BITS, DQ_BITS), (12, 4, 24, 24));
    }
}
