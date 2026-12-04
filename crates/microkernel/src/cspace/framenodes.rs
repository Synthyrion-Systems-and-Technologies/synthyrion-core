// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CAPABILITY RECORDS, IN THE CNODE'S OWN FRAMES** (HEAP-1 arena 2b+2d, ARENA-2B2D-MERGE-1; the slot array and the addressing facts in the same frames: unit 2c). The CNode's frames
//! start with ONE HEADER block (`caprec::REC_BYTES`, 128 B, the same codec: check words, parity) that holds the CNode's addressing facts (its radix, guard and guard bits) and its own id,
//! then one record per slot, `caprec::REC_BYTES` (128 B) at `base[cn_idx] + 128 + slot * 128`, where `base[cn_idx]` is the first byte of the frames the CNode was charged. THERE IS NO SLOT
//! ARRAY: a slot is occupied exactly when its record block is not all zero, and it names the capability whose id is word 8 of its block. A record's id says where it is ([`NodeId`]: the CNode's table index and the slot),
//! so it is found with no table to search; it is accepted only if the record there carries exactly that id (its stamp). Every read VERIFIES the record's check words and parity (`caprec`) and
//! reads as ABSENT when they fail (fail closed, counted); [`FrameNodes::heal`] repairs one bad word. Nothing here allocates after creation.
//!
//! The record's nine data words: 0 kind|rights<<8, 1 object, 2 badge, 3 parent, 4 first_child, 5 next_sibling, 6 prev_sibling, 7 obj+1, 8 its own id. An id is never 0, so 0 is "none"
//! for the four link words.
use super::caprec::{self, Block, Data, Healed, REC_BYTES, REC_WORDS};
use super::bornring::{self, BornCellState as BornCell, CELL_BYTES, CELL_WORDS};
use super::capguard::{kind_code, kind_of};
use super::nodeid::NodeId;
use super::CnMeta;
use crate::limits::MAX_CNODES;
use crate::objmem::ObjRam;
use crate::slotjrn::TargetWrite;
use synthyrion_caps::{ObjKind, Rights};
use alloc::vec::Vec;
use core::cell::Cell;

/// **The object-header LOCATOR packed into data word 0** (HEAP-C unit 4; HEADER-PLACEMENT-1 follow-up). Word 0 is `kind` (bits 0..8) | `rights << 8` (bits 8..16) | the locator (bits 16..64). The
/// locator is HEAP-C's packed form `(header frame number << 4) | slot` (`objhdr::loc_pack`), 0 = none; a 52-bit physical address has a 40-bit frame number, so it is at most `LOC_BITS` = 44 bits. The
/// whole of word 0 is covered by its check word and the parity, so a flip of any locator bit is detected and repaired like any other. These bits are SPARE: the const asserts below prove the kind
/// and the rights leave them free.
pub(crate) const LOC_BITS: u32 = 44;
/// Where the locator starts in word 0. PLANT (feature `plant_locator_overlaps_rights`): it starts inside the rights field.
#[cfg(not(feature = "plant_locator_overlaps_rights"))]
pub(crate) const LOC_SHIFT: u32 = 16;
#[cfg(feature = "plant_locator_overlaps_rights")]
pub(crate) const LOC_SHIFT: u32 = 12;
/// The low byte of a CNode's table entry holds its radix (its frames are 256-byte aligned, so the byte is free): the slot bound needs no header read.
const RDX_MASK: u64 = 0xFF;
/// The rights field of word 0: 8 bits.
const RIGHTS_MASK: u64 = 0xFF;
#[cfg(not(feature = "plant_locator_overlaps_rights"))]
const _: () = {
    assert!(Rights::ALL.bits() as u64 <= RIGHTS_MASK, "every right fits the 8-bit rights field of word 0");
    assert!(LOC_SHIFT >= 16, "the locator starts above kind (8 bits) and rights (8 bits)");
    assert!(LOC_SHIFT + LOC_BITS <= 64, "the locator fits in the high bits of word 0");
    assert!(52 - 12 + 4 <= LOC_BITS, "a locator for any 52-bit physical address (40-bit frame number + 4 slot bits) fits");
};

/// What a capability record holds besides its place (the CNode and the slot come from where it is).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CapRec {
    pub(crate) kind: ObjKind,
    pub(crate) object: u64,
    pub(crate) rights: Rights,
    pub(crate) badge: u64,
    /// The capability this one was derived from (0 = none), the oldest child, and this one's place in its parent's circular sibling ring.
    pub(crate) parent: u64,
    pub(crate) first: u64,
    pub(crate) next: u64,
    pub(crate) prev: u64,
    /// The object in the untyped tree this capability keeps alive, if any.
    pub(crate) obj: Option<u64>,
    /// The packed object-header locator (0 = none; at most `LOC_BITS` bits).
    pub(crate) loc: u64,
}

impl CapRec {
    /// The data words of this record under `id`.
    pub(crate) fn to_data(&self, id: u64) -> Data {
        let w: Data = [
            kind_code(self.kind) | (u64::from(self.rights.bits()) << 8) | self.loc.wrapping_shl(LOC_SHIFT), // wrapping: a shift by a named constant still carries a Lt-64 assert in MIR (census R2)
            self.object,
            self.badge,
            self.parent,
            self.first,
            self.next,
            self.prev,
            match self.obj {
                Some(o) => o.wrapping_add(1),
                None => 0,
            },
            id,
        ];
        w
    }

    /// The record the data words describe and the id they carry; `None` for a word that is no legal value (an unknown kind).
    pub(crate) fn from_data(d: &Data) -> Option<(CapRec, u64)> {
        let [w0, object, badge, parent, first, next, prev, o1, id] = *d;
        let kind = kind_of(w0 & 0xFF)?;
        let rights = Rights::from_bits_truncate(((w0 >> 8) & RIGHTS_MASK) as u32);
        let loc = w0.wrapping_shr(LOC_SHIFT);
        let obj = if o1 == 0 { None } else { Some(o1.wrapping_sub(1)) };
        Some((CapRec { kind, object, rights, badge, parent, first, next, prev, obj, loc }, id))
    }
}

/// Bytes of a CNode's header block (the first block of its frames), and of every slot's record block after it.
const HDR_BYTES: u64 = REC_BYTES as u64;
pub(crate) const SLOT_BYTES: usize = REC_BYTES;
/// The place constant of a header block is `HDR_LOC | cn_idx`: above every record's `(cn_idx << 8) | slot` (under 2^22), so a header and a record never share a place.
const HDR_LOC: u64 = 1 << 40;

fn hdr_loc(cn_idx: u16) -> u64 {
    HDR_LOC | u64::from(cn_idx)
}

/// The nine data words of a header: radix | guard_bits << 8, guard, six zero words, the CNode's own id (never 0, so a header is never all zero).
fn meta_data(m: &CnMeta, id: u64) -> Data {
    [u64::from(m.radix) | (u64::from(m.guard_bits) << 8), m.guard, 0, 0, 0, 0, 0, 0, id]
}

/// The record store: where each CNode's records start, how many records are live, and the fault counters a read keeps.
#[derive(Clone, Debug)]
pub(crate) struct FrameNodes {
    /// `base[cn_idx]` = the physical address of the CNode's header block (0 = no such CNode); its records follow. Allocated once at `MAX_CNODES`.
    base: Vec<u64>,
    len: usize,
    /// How many CNodes are registered.
    ncn: usize,
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
    /// The table index (+ 1) of the CNode whose header a read most recently found bad, once (0 when none).
    last_bad_cn: Cell<u64>,
    /// The place + 1 of the sidecar cell a read most recently found bad, once (0 when none): the scrubber heals that ring first.
    last_bad_cell: Cell<u64>,
}

// DESTROY-HEAP-1 kind B (R8): the most slots of one CNode (1 << CNODE_MAX_BITS), a literal so the WCET capacity row can be checked against it; the assertion pins the arithmetic.
const CNODE_MAX_SLOTS: usize = 256;
const _: () = assert!(CNODE_MAX_SLOTS == 1usize << super::CNODE_MAX_BITS);

impl FrameNodes {
    pub(crate) fn new() -> Self {
        FrameNodes { base: alloc::vec![0u64; MAX_CNODES], len: 0, ncn: 0, faults: Cell::new(0), suspect: Cell::new(false), last_bad: Cell::new(0), last_bad_cn: Cell::new(0), last_bad_cell: Cell::new(0) }
    }

    /// A CNode is registered: its frames start at `pa`, its header block is written there (sealed), its records (all empty: the frames were scrubbed) follow. `false` for a table index past the
    /// table or one already in use.
    pub(crate) fn register_cnode(&mut self, ram: &mut ObjRam, cn_idx: u16, pa: u64, id: u64, meta: &CnMeta) -> bool {
        let Some(b) = self.base.get_mut(usize::from(cn_idx)) else { return false };
        if *b != 0 || pa & RDX_MASK != 0 || pa == 0 {
            return false; // in use, or not 256-byte aligned (the low byte of the entry carries the radix), or no frames
        }
        // THE RECORD AREA STARTS EMPTY (review of sched_2b2d, finding 12): a slot is occupied exactly when its block is not zero, so a block left in the frames by anything that was there before (a refused
        // zeroing at a teardown, memory the machine handed over dirty) would read as a capability, or as a damaged one that blocks the slot. Every block that is not zero is zeroed now (at most
        // `1 << CNODE_MAX_BITS` blocks: bounded); a block that cannot be read or zeroed refuses the CNode. PLANT (feature `plant_cnode_dirty_kept`): the area is taken as found.
        #[cfg(not(feature = "plant_cnode_dirty_kept"))]
        {
            if meta.radix > super::CNODE_MAX_BITS {
                return false;
            }
            let Some(slots) = 1usize.checked_shl(u32::from(meta.radix)) else { return false };
            // DESTROY-HEAP-1 kind B (R8): constant ranges of CNODE_MAX_SLOTS (= 1 << CNODE_MAX_BITS, a compile-time assert) that stop at `slots`
            for slot in 0..CNODE_MAX_SLOTS {
                if slot >= slots {
                    break;
                }
                let Some(at) = pa.checked_add(HDR_BYTES).and_then(|a| a.checked_add((slot as u64).saturating_mul(REC_BYTES as u64))) else { return false };
                let Some(now) = Self::read_block(ram, at) else {
                    ram.fault(); // an unreachable record area is counted by the memory, never taken for empty
                    return false;
                };
                if !caprec::is_empty(&now) && !Self::write_block(ram, at, &[0u64; REC_WORDS]) {
                    return false;
                }
            }
            // the sidecar cells (HEAP-C unit 2b) start FREE too: a cell left by what was in the frames before would put a slot into a ring that does not exist
            for slot in 0..CNODE_MAX_SLOTS {
                if slot >= slots {
                    break;
                }
                let Some(at) = pa.checked_add(HDR_BYTES).and_then(|a| a.checked_add(((slots as u64).saturating_add(1)).saturating_mul(REC_BYTES as u64))).and_then(|a| a.checked_add((slot as u64).saturating_mul(CELL_BYTES as u64))) else { return false };
                let (Some(w0), Some(w1)) = (ram.peek_checked(at), ram.peek_checked(at.saturating_add(8))) else {
                    ram.fault();
                    return false;
                };
                if (w0 != 0 || w1 != 0) && !(ram.write(at, 0) && ram.write(at.saturating_add(8), 0)) {
                    return false;
                }
            }
        }
        let blk = caprec::seal(&meta_data(meta, id), hdr_loc(cn_idx));
        // the header must be KEPT: a write the object memory refuses (no window, a window over other memory) leaves no CNode, reported to the caller (never a CNode that reads as unreadable)
        if !Self::write_block(ram, pa, &blk) {
            return false;
        }
        *b = pa | u64::from(meta.radix);
        // the journal block starts EMPTY (its commit word is zero): memory that was dirty must not hold a journal that vouches for anything
        if let Some(j) = self.journal_addr(cn_idx) {
            if !ram.write(j.saturating_add((caprec::DATA_WORDS as u64).saturating_add(1).saturating_mul(8)), 0) {
                if let Some(b) = self.base.get_mut(usize::from(cn_idx)) {
                    *b = 0;
                }
                return false;
            }
        }
        self.ncn = self.ncn.saturating_add(1);
        true
    }

    /// A CNode leaves: its header is zeroed and its table index is free. (Its records were deleted first, so its frames hold nothing.) Unchecked: a damaged header must be removable.
    pub(crate) fn unregister_cnode(&mut self, ram: &mut ObjRam, cn_idx: u16) {
        let Some(b) = self.base.get_mut(usize::from(cn_idx)) else { return };
        let pa = *b & !RDX_MASK;
        if pa == 0 {
            return;
        }
        *b = 0;
        self.ncn = self.ncn.saturating_sub(1);
        let _ = Self::write_block(ram, pa, &[0u64; REC_WORDS]); // a refused zeroing is counted by the memory; the index is free either way
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// How many CNodes are registered.
    pub(crate) fn cn_count(&self) -> usize {
        self.ncn
    }

    pub(crate) fn cn_registered(&self, cn_idx: u16) -> bool {
        self.base.get(usize::from(cn_idx)).is_some_and(|b| *b != 0)
    }

    /// The next registered table index after `after` (`None` past the last): a COUNTED scan of the table.
    pub(crate) fn next_cn(&self, after: Option<u16>) -> Option<u16> {
        let start = match after {
            None => 0usize,
            Some(a) => usize::from(a).saturating_add(1),
        };
        for i in start..MAX_CNODES {
            if self.base.get(i).is_some_and(|b| *b != 0) {
                return Some(i as u16);
            }
        }
        None
    }

    /// CHECK ON READ: the addressing facts of CNode `cn_idx` (and the id its header carries), or `None` when it is not registered or its header fails its check words (fail closed, counted).
    pub(crate) fn cn_meta(&self, ram: &ObjRam, cn_idx: u16) -> Option<(CnMeta, u64)> {
        let pa = *self.base.get(usize::from(cn_idx))? & !RDX_MASK;
        if pa == 0 {
            return None;
        }
        let Some(b) = Self::read_block(ram, pa) else {
            self.faults.set(self.faults.get().saturating_add(1)); // the header is unreachable: counted and suspect, never "no CNode"
            self.suspect.set(true);
            self.last_bad_cn.set(u64::from(cn_idx).saturating_add(1));
            return None;
        };
        let Some(d) = caprec::data_of(&b, hdr_loc(cn_idx)) else {
            self.faults.set(self.faults.get().saturating_add(1));
            self.suspect.set(true);
            self.last_bad_cn.set(u64::from(cn_idx).saturating_add(1));
            return None;
        };
        let [w0, guard, _, _, _, _, _, _, id] = d;
        Some((CnMeta { radix: (w0 & 0xFF) as u8, guard, guard_bits: ((w0 >> 8) & 0xFF) as u8 }, id))
    }

    /// The number of slots of CNode `cn_idx` (`1 << radix`), from its verified header.
    pub(crate) fn cn_slots(&self, ram: &ObjRam, cn_idx: u16) -> Option<usize> {
        let (m, _) = self.cn_meta(ram, cn_idx)?;
        1usize.checked_shl(u32::from(m.radix))
    }

    /// Set the guard of a CNode (the header is read and verified first; one that does not verify is left for the heal). `false` when it does not verify or the CNode is not registered.
    pub(crate) fn cn_set_guard(&mut self, ram: &mut ObjRam, cn_idx: u16, guard: u64, guard_bits: u8) -> bool {
        let Some((mut m, id)) = self.cn_meta(ram, cn_idx) else { return false };
        let Some(pa) = self.base.get(usize::from(cn_idx)).map(|b| *b & !RDX_MASK) else { return false };
        m.guard = guard;
        m.guard_bits = guard_bits;
        self.write_atomic(ram, cn_idx, Self::HDR_TAG, pa, hdr_loc(cn_idx), &meta_data(&m, id))
    }

    /// Repair the header of CNode `cn_idx` in place (same rules as a record). `Unrepairable` leaves it as found (the caller contains the CNode).
    pub(crate) fn cn_heal(&self, ram: &mut ObjRam, cn_idx: u16) -> Healed {
        let _ = self.recover(ram, cn_idx); // finish an interrupted write of this CNode first
        let Some(pa) = self.base.get(usize::from(cn_idx)).map(|b| *b & !RDX_MASK) else { return Healed::Empty };
        if pa == 0 {
            return Healed::Empty;
        }
        let Some(mut b) = Self::read_block(ram, pa) else { return Healed::Empty };
        // a header is never all zero while the CNode is registered: all zero = wiped under us
        if caprec::is_empty(&b) {
            return Healed::Unrepairable;
        }
        let how = caprec::heal(&mut b, hdr_loc(cn_idx));
        if matches!(how, Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity) {
            let _ = Self::write_block(ram, pa, &b); // a refused write-back leaves the header as found: the next read detects it again (counted)
        }
        how
    }

    /// What slot `slot` of CNode `cn_idx` holds, WITHOUT verifying the record: `None` when the CNode is not registered, its header does not verify or the slot is past its size;
    /// `Some(None)` when the slot is empty (its block is all zero); `Some(Some(id))` when it is not, `id` being word 8 of the block (a record that does not verify is still an OCCUPIED slot:
    /// the scrubber heals or contains it, it is never taken for an empty one).
    pub(crate) fn slot_word(&self, ram: &ObjRam, cn_idx: u16, slot: usize) -> Option<Option<u64>> {
        let n = self.cn_slots(ram, cn_idx)?;
        if slot >= n {
            return None;
        }
        self.slot_word_in(ram, cn_idx, slot)
    }

    /// The same for a slot index the caller already bounded (a heal that cannot trust the header bounds the slots by the CNode's charged frames instead): `None` when the CNode is not registered.
    pub(crate) fn slot_word_in(&self, ram: &ObjRam, cn_idx: u16, slot: usize) -> Option<Option<u64>> {
        let pa = self.slot_addr(cn_idx, slot)?;
        let b = Self::read_block(ram, pa)?;
        if caprec::is_empty(&b) {
            return Some(None);
        }
        Some(Some(b.get(8).copied().unwrap_or(0)))
    }

    /// The address of slot `slot` of CNode `cn_idx`: after the header block.
    fn slot_addr(&self, cn_idx: u16, slot: usize) -> Option<u64> {
        let e = *self.base.get(usize::from(cn_idx))?;
        let b = e & !RDX_MASK;
        if b == 0 {
            return None;
        }
        // THE SLOT BOUND (review of sched_2b2d, finding 11): the CNode's frames hold `1 << radix` slots, the radix registered with the CNode (low byte of its table entry); an id whose slot is
        // past them would address the next object's memory. PLANT (feature `plant_slot_unbounded`): no bound.
        #[cfg(not(feature = "plant_slot_unbounded"))]
        if 1usize.checked_shl((e & RDX_MASK) as u32).is_none_or(|n| slot >= n) {
            return None;
        }
        b.checked_add(HDR_BYTES)?.checked_add((slot as u64).checked_mul(REC_BYTES as u64)?)
    }

    /// TEST HOOK: flip bit `bit` of word `w` (0..16) of the header block of CNode `cn_idx`.
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn flip_header(&self, ram: &mut ObjRam, cn_idx: u16, w: usize, bit: u32) -> bool {
        let Some(pa) = self.base.get(usize::from(cn_idx)).map(|b| *b & !RDX_MASK) else { return false };
        if pa == 0 {
            return false;
        }
        let a = pa + (w as u64) * 8;
        let v = ram.peek(a);
        ram.write(a, v ^ (1u64 << (bit % 64)));
        true
    }

    // ======================= the sidecar cells (HEAP-C unit 2b, `bornring.rs`) =======================
    // After the journal block, one 16-byte cell per slot: the slot's place in the ring of the slots that keep the same object alive. `cnode_frames` charges `CNODE_SLOT_BYTES` = 144 B a slot
    // (128 B record + 16 B cell) + `CNODE_OBJECT_BYTES` = 256 B (header + journal), which is exactly what the four areas take.

    /// The place constant of a cell's check words: `CELL_LOC | (cn_idx << 8) | slot`, above every record place and every header place.
    const CELL_LOC: u64 = 1 << 41;

    /// The address of the cell of slot `slot` of CNode `cn_idx` (the slot bound is the record's: a slot past the CNode has no cell).
    fn cell_addr(&self, cn_idx: u16, slot: usize) -> Option<u64> {
        self.slot_addr(cn_idx, slot)?;
        self.journal_addr(cn_idx)?.checked_add(REC_BYTES as u64)?.checked_add((slot as u64).checked_mul(CELL_BYTES as u64)?)
    }

    fn cell_place(cn_idx: u16, slot: usize) -> u64 {
        Self::CELL_LOC | (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF)
    }

    /// CHECK ON READ: what the sidecar cell of slot `slot` of CNode `cn_idx` says. A cell that fails its check words, or that the memory refused to read, is `Bad` (counted, suspect): a SEAL FAILURE.
    pub(crate) fn born_cell(&self, ram: &ObjRam, cn_idx: u16, slot: usize) -> BornCell {
        let Some(a) = self.cell_addr(cn_idx, slot) else { return BornCell::Bad };
        let (Some(w0), Some(w1)) = (ram.peek_checked(a), ram.peek_checked(a.saturating_add(8))) else {
            self.note((u64::from(cn_idx) << 8) | (slot as u64 & 0xFF));
            self.last_bad_cell.set(((u64::from(cn_idx) << 8) | (slot as u64 & 0xFF)).saturating_add(1));
            return BornCell::Bad;
        };
        let c = bornring::decode([w0, w1], Self::cell_place(cn_idx, slot));
        if c == BornCell::Bad {
            self.note((u64::from(cn_idx) << 8) | (slot as u64 & 0xFF));
        }
        c
    }

    /// Write the sidecar cell of a slot: `Member { next, prev }` (places), or free (`None`). `false` when the memory refused a word (counted by the memory): the caller reports it.
    pub(crate) fn born_set(&mut self, ram: &mut ObjRam, cn_idx: u16, slot: usize, c: Option<(u32, u32)>) -> bool {
        let Some(a) = self.cell_addr(cn_idx, slot) else { return false };
        let w: [u64; CELL_WORDS] = match c {
            Some((next, prev)) => bornring::encode(next, prev, Self::cell_place(cn_idx, slot)),
            None => [0; CELL_WORDS],
        };
        let [w0, w1] = w;
        ram.write(a, w0) & ram.write(a.saturating_add(8), w1)
    }

    /// The `obj + 1` word (word 7) of the record in a slot, read on ITS OWN check word, when the rest of the record may be beyond repair: the object that slot's capability keeps alive, so a
    /// contained capability still gives its object up. `None` when the slot is empty, past the CNode, or word 7 fails its own check.
    pub(crate) fn obj_word_at(&self, ram: &ObjRam, cn_idx: u16, slot: usize) -> Option<u64> {
        let pa = self.slot_addr(cn_idx, slot)?;
        let b = Self::read_block(ram, pa)?;
        let loc = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
        let o1 = caprec::word_checked(&b, loc, 7)?;
        if o1 == 0 {
            None
        } else {
            Some(o1.wrapping_sub(1))
        }
    }

    /// The place of the sidecar cell a read most recently found bad, once.
    pub(crate) fn take_last_bad_cell(&self) -> Option<u32> {
        let v = self.last_bad_cell.replace(0);
        if v == 0 {
            None
        } else {
            Some(v.saturating_sub(1) as u32)
        }
    }

    /// TEST HOOK: flip bit `bit` of word `w` (0..2) of the sidecar cell of a slot.
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn flip_cell(&self, ram: &mut ObjRam, cn_idx: u16, slot: usize, w: usize, bit: u32) -> bool {
        let Some(a) = self.cell_addr(cn_idx, slot) else { return false };
        let a = a + (w as u64 % 2) * 8;
        let v = ram.peek(a);
        ram.write(a, v ^ (1u64 << (bit % 64)))
    }

    /// The address of the record slot of `id`'s location, if its CNode is registered.
    fn addr_of(&self, id: NodeId) -> Option<u64> {
        self.slot_addr(id.cn_idx(), usize::from(id.slot_no()))
    }

    // ======================= the crash-consistent record write (SLOT-WRITE-ATOMIC-1, `slotjrn.rs`) =======================
    // The journal is the block right AFTER the CNode's last record: `cnode_frames` charges `(slots + 2) * 128 <= slots * CNODE_SLOT_BYTES + CNODE_OBJECT_BYTES` bytes, so the block is inside the
    // frames the CNode paid for and costs nothing more. It carries the 9 data words of the record being written, the slot (or `HDR_TAG` for the header block) and the commit word.

    /// The tag of an update of the HEADER block (a slot index is always below `1 << CNODE_MAX_BITS`).
    const HDR_TAG: u64 = 1 << 40;

    /// The address of CNode `cn_idx`'s journal block: after the header block and the `1 << radix` records.
    fn journal_addr(&self, cn_idx: u16) -> Option<u64> {
        let e = *self.base.get(usize::from(cn_idx))?;
        let b = e & !RDX_MASK;
        if b == 0 {
            return None;
        }
        let slots = 1usize.checked_shl((e & RDX_MASK) as u32)?;
        b.checked_add(HDR_BYTES)?.checked_add((slots as u64).checked_mul(REC_BYTES as u64)?)
    }

    /// Write `data` into the block at `pa` (a record, or the header when `tag` is `HDR_TAG`) through the CNode's journal: after it, or after a cut and [`FrameNodes::recover`], the block holds
    /// the OLD words or the NEW ones.
    fn write_atomic(&self, ram: &mut ObjRam, cn_idx: u16, tag: u64, pa: u64, place: u64, data: &Data) -> bool {
        let Some(j) = self.journal_addr(cn_idx) else { return false };
        crate::slotjrn::write_atomic(ram, j, tag, data, &mut BlockTarget { pa, data, place })
    }

    /// Finish an interrupted record (or header) write of CNode `cn_idx`: a committed journal is redone, one that does not vouch is cleared. Run first by every repair.
    pub(crate) fn recover(&self, ram: &mut ObjRam, cn_idx: u16) -> bool {
        let Some(j) = self.journal_addr(cn_idx) else { return false };
        let Some(entry) = self.base.get(usize::from(cn_idx)) else { return false };
        let base = *entry & !RDX_MASK;
        let Some((tag, d)) = crate::slotjrn::recover_begin(ram, j, caprec::DATA_WORDS) else { return false };
        let mut data: Data = [0u64; caprec::DATA_WORDS];
        const _: () = assert!(caprec::DATA_WORDS == 9, "the copy loop below is written with the literal 9");
        for i in 0..9 {
            if let (Some(s), Some(w)) = (data.get_mut(i), d.get(i)) {
                *s = *w;
            }
        }
        let redone = if tag == Self::HDR_TAG {
            Self::write_block(ram, base, &caprec::seal(&data, hdr_loc(cn_idx)))
        } else {
            let Ok(slot) = usize::try_from(tag) else { return false };
            let Some(pa) = self.slot_addr(cn_idx, slot) else { return false };
            Self::write_block(ram, pa, &caprec::seal(&data, (u64::from(cn_idx) << 8) | (tag & 0xFF)))
        };
        // the journal is cleared ONLY when the redo succeeded (PLANT `plant_recover_end_regardless`: cleared regardless)
        (redone || cfg!(feature = "plant_recover_end_regardless")) && crate::slotjrn::end(ram, j, caprec::DATA_WORDS)
    }

    /// The place constant of a slot: `(cn_idx << 8) | slot` (never read from the record).
    fn loc_of(id: NodeId) -> u64 {
        (u64::from(id.cn_idx()) << 8) | u64::from(id.slot_no())
    }

    /// The 16 words of the slot at `pa`, or `None` when the object memory REFUSED any of them (no window attached on a real-memory kernel, or an address outside the window): a refused
    /// read is told apart from an empty slot, which is all zero. (Before 2026-11-05 a refused word read as zero, so a whole CNode of unreachable records read as EMPTY, silently.)
    fn read_block(ram: &ObjRam, pa: u64) -> Option<Block> {
        let mut b = [0u64; REC_WORDS];
        for i in 0..REC_WORDS {
            let (Some(s), Some(a)) = (b.get_mut(i), pa.checked_add((i as u64).saturating_mul(8))) else { return None };
            *s = ram.peek_checked(a)?;
        }
        Some(b)
    }

    /// Write the 16 words of the slot at `pa`. `false` when the object memory REFUSED any of them (the refusal is counted by `ObjRam`); the caller reports it, never a success.
    fn write_block(ram: &mut ObjRam, pa: u64, b: &Block) -> bool {
        let mut all = true;
        for i in 0..REC_WORDS {
            let (Some(w), Some(a)) = (b.get(i), pa.checked_add((i as u64).saturating_mul(8))) else { return false };
            all &= ram.write(a, *w);
        }
        all
    }

    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1));
        self.suspect.set(true);
        self.last_bad.set(id);
    }

    /// The id of the most recent record a read found bad, once (0 when none).
    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    pub(crate) fn clear_suspect(&self) {
        self.suspect.set(false);
    }

    /// CHECK ON READ: the record `id` names, or `None` when its slot is empty, holds another id (a stale reference: another stamp), fails its check words, or could not be READ at all (the
    /// object memory refused the slot: no window on a real-memory kernel): fail closed, counted.
    pub(crate) fn get(&self, ram: &ObjRam, id: u64) -> Option<CapRec> {
        let nid = NodeId::from_raw(id)?;
        let pa = self.addr_of(nid)?;
        let Some(b) = Self::read_block(ram, pa) else {
            self.note(id); // the slot is unreachable: counted and suspect, never "empty"
            return None;
        };
        if caprec::is_empty(&b) {
            return None;
        }
        // PLANT (feature `plant_cap_read_unchecked`): the record is read WITHOUT verifying its check words, so a flipped record reads as a (wrong) capability
        #[cfg(not(feature = "plant_cap_read_unchecked"))]
        let Some(d) = caprec::data_of(&b, Self::loc_of(nid)) else {
            self.note(id);
            return None;
        };
        #[cfg(feature = "plant_cap_read_unchecked")]
        let d: caprec::Data = {
            let mut raw = [0u64; caprec::DATA_WORDS];
            for (i, w) in raw.iter_mut().enumerate() {
                *w = b.get(i).copied().unwrap_or(0);
            }
            raw
        };
        let (rec, own) = CapRec::from_data(&d)?;
        if own != id {
            return None; // another record's stamp: this reference is stale
        }
        Some(rec)
    }

    /// The table index of the CNode whose header a read most recently found bad, once.
    pub(crate) fn take_last_bad_cn(&self) -> Option<u16> {
        let v = self.last_bad_cn.replace(0);
        if v == 0 {
            None
        } else {
            Some(v.saturating_sub(1) as u16)
        }
    }

    /// CHECK ON READ, BY PLACE: the record in slot `slot` of CNode `cn_idx` and the id it carries, or `None` when the slot is empty, its check words fail (counted) or the id it carries does not
    /// decode to this very place (a record that was moved here).
    pub(crate) fn get_at(&self, ram: &ObjRam, cn_idx: u16, slot: usize) -> Option<(u64, CapRec)> {
        let pa = self.slot_addr(cn_idx, slot)?;
        let Some(b) = Self::read_block(ram, pa) else {
            self.note((u64::from(cn_idx) << 8) | (slot as u64 & 0xFF)); // unreachable: counted, never "empty"
            return None;
        };
        if caprec::is_empty(&b) {
            return None;
        }
        let loc = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
        let Some(d) = caprec::data_of(&b, loc) else {
            self.note((u64::from(cn_idx) << 8) | (slot as u64 & 0xFF));
            return None;
        };
        let (rec, own) = CapRec::from_data(&d)?;
        let nid = NodeId::from_raw(own)?;
        if nid.cn_idx() != cn_idx || usize::from(nid.slot_no()) != slot {
            return None;
        }
        Some((own, rec))
    }

    /// Repair the record in slot `slot` of CNode `cn_idx` in place, found by PLACE (a record whose own id word is the damaged one is still found). `Empty` for an empty slot.
    pub(crate) fn heal_at(&self, ram: &mut ObjRam, cn_idx: u16, slot: usize) -> Healed {
        let _ = self.recover(ram, cn_idx); // finish an interrupted write of this CNode first
        let Some(pa) = self.slot_addr(cn_idx, slot) else { return Healed::Empty };
        let Some(mut b) = Self::read_block(ram, pa) else { return Healed::Empty };
        let loc = (u64::from(cn_idx) << 8) | (slot as u64 & 0xFF);
        let how = caprec::heal(&mut b, loc);
        if matches!(how, Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity) {
            let _ = Self::write_block(ram, pa, &b); // a refused write-back leaves the record as found: the next read detects it again (counted)
        }
        how
    }

    /// Empty slot `slot` of CNode `cn_idx` WITHOUT looking at it (a damaged record must be removable by place). `false` when there was nothing there.
    pub(crate) fn wipe_slot(&mut self, ram: &mut ObjRam, cn_idx: u16, slot: usize) -> bool {
        let Some(pa) = self.slot_addr(cn_idx, slot) else { return false };
        let Some(before) = Self::read_block(ram, pa) else {
            ram.fault();
            return false;
        };
        if caprec::is_empty(&before) {
            return false;
        }
        let wiped = Self::write_block(ram, pa, &[0u64; REC_WORDS]);
        if !wiped {
            return false;
        }
        self.len = self.len.saturating_sub(1);
        true
    }

    /// Whether the slot of `id` holds a record carrying exactly this id (checked).
    pub(crate) fn contains(&self, ram: &ObjRam, id: u64) -> bool {
        self.get(ram, id).is_some()
    }

    /// Write `rec` as the record `id`, replacing what the slot held. `false` when nothing was kept: the id's CNode is not registered, or the object memory REFUSED the slot (no window on a
    /// real-memory kernel, or an address outside it; counted by `ObjRam`). A refused write is REPORTED, never a success: before 2026-11-05 this returned `true` whatever the memory did, so a
    /// kernel whose record frames were unreachable "installed" every capability and read them all back as absent (lane main_fix_arm_cnode_frames).
    /// PLANT (feature `plant_frame_put_silent`): the memory's answer is dropped and the write reports success.
    pub(crate) fn put(&mut self, ram: &mut ObjRam, id: u64, rec: &CapRec) -> bool {
        let Some(nid) = NodeId::from_raw(id) else { return false };
        if rec.loc.wrapping_shr(LOC_BITS) != 0 {
            return false; // a locator wider than the field is refused, never truncated
        }
        let Some(pa) = self.addr_of(nid) else { return false };
        let Some(before) = Self::read_block(ram, pa) else {
            ram.fault(); // the slot cannot even be read: counted by the memory (a window that does not cover the CNode's frames, or none), nothing written
            return false;
        };
        let had = !caprec::is_empty(&before);
        let data = rec.to_data(id);
        // PLANT (feature `plant_cap_put_plain`): the record is rewritten word by word, as before SLOT-WRITE-ATOMIC-1 (a cut leaves new data beside old check words)
        #[cfg(feature = "plant_cap_put_plain")]
        let kept = Self::write_block(ram, pa, &caprec::seal(&data, Self::loc_of(nid)));
        #[cfg(all(not(feature = "plant_frame_put_silent"), not(feature = "plant_cap_put_plain")))]
        let kept = self.write_atomic(ram, nid.cn_idx(), u64::from(nid.slot_no()), pa, Self::loc_of(nid), &data);
        #[cfg(all(feature = "plant_frame_put_silent", not(feature = "plant_cap_put_plain")))]
        let kept = {
            let _ = self.write_atomic(ram, nid.cn_idx(), u64::from(nid.slot_no()), pa, Self::loc_of(nid), &data);
            true
        };
        if !kept {
            return false;
        }
        if !had {
            self.len = self.len.saturating_add(1);
        }
        true
    }

    /// Remove the record `id` WITHOUT checking it (a damaged one must be removable): the slot is zeroed. `false` when there was no record there, or the slot could not be read or zeroed
    /// (the object memory refused it: counted).
    pub(crate) fn remove_unchecked(&mut self, ram: &mut ObjRam, id: u64) -> bool {
        let Some(nid) = NodeId::from_raw(id) else { return false };
        let Some(pa) = self.addr_of(nid) else { return false };
        let Some(before) = Self::read_block(ram, pa) else {
            ram.fault(); // unreachable slot: counted by the memory
            return false;
        };
        if caprec::is_empty(&before) {
            return false;
        }
        // a STALE reference (the place was emptied and refilled: another stamp lives there now) removes nothing (review of sched_2b2d, finding 10)
        #[cfg(not(feature = "plant_stamp_unchecked"))]
        if Self::names_another_stamp(&before, Self::loc_of(nid), id) {
            return false;
        }
        if !Self::write_block(ram, pa, &[0u64; REC_WORDS]) {
            return false;
        }
        self.len = self.len.saturating_sub(1);
        true
    }

    /// Whether the record in `blk` (a copy; repaired locally, never written) provably carries a DIFFERENT id than `id`: the place holds another stamp, so `id` is a stale reference. A record
    /// that cannot be repaired cannot say whose it is, so it is NOT called stale (a damaged record must stay removable). PLANT (feature `plant_stamp_unchecked`): never stale.
    #[cfg_attr(feature = "plant_stamp_unchecked", allow(dead_code))]
    fn names_another_stamp(blk: &Block, loc: u64, id: u64) -> bool {
        let mut c = *blk;
        if matches!(caprec::heal(&mut c, loc), Healed::Unrepairable | Healed::Empty) {
            return false;
        }
        c.get(8).is_some_and(|own| *own != id)
    }

    /// Repair the record `id` in place by its check words and parity. `Unrepairable` leaves it as found (the caller contains); `Empty` for a slot that cannot be read at all.
    pub(crate) fn heal(&self, ram: &mut ObjRam, id: u64) -> Healed {
        let Some(nid) = NodeId::from_raw(id) else { return Healed::Empty };
        let _ = self.recover(ram, nid.cn_idx()); // finish an interrupted write of this CNode first
        let Some(pa) = self.addr_of(nid) else { return Healed::Empty };
        let Some(mut b) = Self::read_block(ram, pa) else { return Healed::Empty };
        // a STALE reference is not a record: the live record at the place is not repaired in its name (finding 10)
        #[cfg(not(feature = "plant_stamp_unchecked"))]
        if Self::names_another_stamp(&b, Self::loc_of(nid), id) {
            return Healed::Empty;
        }
        let how = caprec::heal(&mut b, Self::loc_of(nid));
        if matches!(how, Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity) {
            let _ = Self::write_block(ram, pa, &b); // a refused write-back leaves the record as found: the next read detects it again (counted)
        }
        how
    }

    /// TEST HOOK: flip bit `bit` of word `w` of the record slot of `id` in the frame.
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn flip(&self, ram: &mut ObjRam, id: u64, w: usize, bit: u32) -> bool {
        let Some(nid) = NodeId::from_raw(id) else { return false };
        let Some(pa) = self.addr_of(nid) else { return false };
        let a = pa + (w as u64) * 8;
        let v = ram.peek(a);
        ram.write(a, v ^ (1u64 << (bit % 64)));
        true
    }
}

/// The target write of a capability-record (or header) journal: the sealed 16-word block at `pa` (F29-CNODE: a named implementor of `slotjrn::TargetWrite`, not a closure).
struct BlockTarget<'a> {
    pa: u64,
    data: &'a Data,
    place: u64,
}

impl TargetWrite for BlockTarget<'_> {
    type M = ObjRam;
    fn write_target(&mut self, r: &mut ObjRam) -> bool {
        FrameNodes::write_block(r, self.pa, &caprec::seal(self.data, self.place))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    const CN: u16 = 5;
    const BASE: u64 = 0x6000_0000;

    fn id_of(stamp: u64, slot: u8) -> u64 {
        NodeId::new(stamp, CN, slot).expect("fits").raw()
    }

    fn rec(seed: u64) -> CapRec {
        CapRec {
            kind: kind_of(seed % 6).unwrap(),
            object: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
            rights: Rights::from_bits_truncate((seed as u32) & 0xF),
            badge: seed ^ 0xABCD,
            parent: if seed % 3 == 0 { 0 } else { seed.wrapping_add(1) },
            first: if seed % 5 == 0 { 0 } else { seed.wrapping_add(2) },
            next: seed.wrapping_add(3),
            prev: seed.wrapping_add(4),
            obj: if seed % 2 == 0 { None } else { Some(seed) },
            loc: seed.wrapping_mul(0x2545_F491_4F6C_DD1D) >> (64 - LOC_BITS),
        }
    }

    /// The object id the test CNode carries in its header.
    const CN_ID: u64 = 0x6000_0000_0000_0000 | CN as u64;

    fn meta() -> CnMeta {
        CnMeta { radix: 4, guard: 0x5, guard_bits: 3 }
    }

    fn world() -> (FrameNodes, ObjRam) {
        let mut s = FrameNodes::new();
        let mut ram = ObjRam::new();
        assert!(s.register_cnode(&mut ram, CN, BASE, CN_ID, &meta()));
        (s, ram)
    }

    /// **The frame store answers exactly as a plain map does** over 3,000 random operations on 16 slots (insert over an empty slot, replace, remove, get by the right id and by a STALE id of
    /// the same slot): after every operation every slot's `get` equals the model's, and `len` is the number of live records.
    /// Planted fault: the record is written at another slot's address -> RED.
    #[test]
    fn the_frame_store_answers_exactly_as_a_plain_map_does() {
        let (mut s, mut ram) = world();
        let mut model: BTreeMap<u8, (u64, CapRec)> = BTreeMap::new();
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let mut stamp = 0u64;
        for _ in 0..3_000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let slot = (seed % 16) as u8;
            match (seed >> 8) % 3 {
                0 => {
                    stamp += 1;
                    let id = id_of(stamp, slot);
                    let r = rec(seed >> 16);
                    assert!(s.put(&mut ram, id, &r));
                    assert_eq!(ram.peek(BASE + 128 + u64::from(slot) * 128 + 8 * 8), id, "the record is AT base + 128 + slot * 128 (after the header block): its own id is word 8 of the slot");
                    model.insert(slot, (id, r));
                }
                1 => {
                    if let Some((id, _)) = model.remove(&slot) {
                        assert!(s.remove_unchecked(&mut ram, id));
                        assert_eq!((0..16u64).map(|w| ram.peek(BASE + 128 + u64::from(slot) * 128 + 8 * w)).sum::<u64>(), 0, "a removed record leaves its slot zero");
                    } else {
                        assert!(!s.remove_unchecked(&mut ram, id_of(stamp + 1, slot)));
                    }
                }
                _ => {}
            }
            for sl in 0..16u8 {
                match model.get(&sl) {
                    Some((id, r)) => {
                        assert_eq!(s.get(&ram, *id), Some(*r), "slot {sl}");
                        assert_eq!(s.get(&ram, id_of(id_stamp(*id) + 1, sl)), None, "a stale (other-stamp) id of slot {sl} finds nothing");
                    }
                    None => assert_eq!(s.get(&ram, id_of(1, sl)), None),
                }
            }
            assert_eq!(s.len(), model.len());
        }
        assert_eq!(s.faults.get(), 0, "no read found a bad record");
    }

    fn id_stamp(id: u64) -> u64 {
        NodeId::from_raw(id).unwrap().stamp()
    }

    /// **A record flipped IN THE FRAME is detected, repaired, and read again** (every bit of every word of the slot: 1,024 flips, three records); **a DOUBLE flip reads as absent, not
    /// as a wrong record, and `heal` leaves it as found** (Unrepairable).
    /// Planted faults: `get` that does not verify the check words -> the detection assertion fails; `heal` that repairs nothing -> the repair assertion fails.
    #[test]
    fn a_flipped_record_is_repaired_and_a_double_flip_reads_as_absent() {
        for seed in [7u64, 0xFEED_F00D, u64::MAX - 3] {
            let (mut s, mut ram) = world();
            let id = id_of(11, 9);
            let r = rec(seed);
            assert!(s.put(&mut ram, id, &r));
            for w in 0..REC_WORDS {
                for bit in 0..64 {
                    assert!(s.flip(&mut ram, id, w, bit));
                    assert_eq!(s.get(&ram, id), None, "a flip of word {w} bit {bit} is DETECTED (read as absent)");
                    let how = s.heal(&mut ram, id);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Clean | Healed::Empty), "word {w} bit {bit}: {how:?}");
                    assert_eq!(s.get(&ram, id), Some(r), "word {w} bit {bit} is REPAIRED and reads as the original record");
                }
            }
            assert!(s.faults.get() >= 1024, "every detected read was counted ({})", s.faults.get());
            // a double flip: two words of the record
            for (a, b) in [(0usize, 1usize), (3, 8), (2, 6), (4, 7)] {
                assert!(s.flip(&mut ram, id, a, 3) && s.flip(&mut ram, id, b, 40));
                assert_eq!(s.get(&ram, id), None, "a double flip ({a},{b}) reads as ABSENT, never as a wrong record");
                assert_eq!(s.heal(&mut ram, id), Healed::Unrepairable);
                assert_eq!(s.get(&ram, id), None, "and is left as found");
                // contain: remove it unchecked, the slot is empty again
                assert!(s.remove_unchecked(&mut ram, id));
                assert!(s.put(&mut ram, id, &r));
            }
            assert_eq!(s.len(), 1);
        }
    }

    /// **An unregistered CNode has no records**, a stale id names nothing, and an empty slot reads as absent.
    #[test]
    fn an_unregistered_cnode_has_no_records() {
        let (mut s, mut ram) = world();
        let other = NodeId::new(1, CN + 1, 0).unwrap().raw();
        assert!(!s.put(&mut ram, other, &rec(1)));
        assert_eq!(s.get(&ram, other), None);
        s.unregister_cnode(&mut ram, CN);
        assert_eq!(s.get(&ram, id_of(1, 0)), None);
    }

    /// **A RECORD THE OBJECT MEMORY REFUSES IS REPORTED, NEVER A SUCCESS** (lane main_fix_arm_cnode_frames, 2026-11-05: the AArch64 root CNode read back empty). The store over an `ObjRam`
    /// with neither a window nor the emulation (`without_emulation`: a real-memory kernel before the arch layer attaches): `put` is `false` and `len` stays 0, the refusal is COUNTED by the
    /// memory, `get` is `None` AND counted as a fault of the store (the slot is unreachable, not empty), `remove_unchecked` is `false`, `heal` is `Empty`. Before: `put` returned `true`
    /// whatever the memory did and `get` read sixteen zero words as an empty slot, so a whole root CNode of dropped records was "installed" and read back EMPTY with no fault anywhere.
    /// Second half: a window that READS (zeros) but REFUSES every write (a window over the wrong memory, or a read-only one): the slot reads empty, the write is refused, `put` is `false`, the
    /// memory counts it. Planted fault (feature `plant_frame_put_silent`): `put` reports success there -> RED.
    #[test]
    fn a_refused_record_write_is_reported_and_a_refused_read_is_counted_not_empty() {
        let mut s = FrameNodes::new();
        // the CNode is registered through a memory that keeps its header (a registration the memory refuses is refused: `register_cnode` is `false`); the RECORDS then go to the refusing memory
        let mut hdr_ram = ObjRam::new();
        assert!(s.register_cnode(&mut hdr_ram, CN, BASE, CN_ID, &meta()));
        assert!(!FrameNodes::new().register_cnode(&mut ObjRam::without_emulation(), CN, BASE, CN_ID, &meta()), "a header the memory refuses is not a CNode");
        let mut ram = ObjRam::without_emulation();
        let id = id_of(3, 7);
        assert!(!s.put(&mut ram, id, &rec(9)), "a write the memory refused is reported as NOT kept");
        assert_eq!(s.len(), 0, "and not counted as a live record");
        assert_eq!(ram.faults(), 1, "the unreachable slot is COUNTED by the memory at the write");
        assert_eq!(s.get(&ram, id), None, "nothing can be read back");
        assert_eq!(s.faults.get(), 1, "the unreachable slot is COUNTED by the store at the read (it is not an empty slot)");
        assert!(s.suspect.get());
        assert_eq!(s.take_last_bad(), id);
        assert!(!s.remove_unchecked(&mut ram, id));
        assert_eq!(ram.faults(), 2);
        assert_eq!(s.heal(&mut ram, id), Healed::Empty);
        // a window that reads but refuses writes: the slot IS readable (empty), the record is still not kept, and that is reported and counted
        let mut ro = ObjRam::without_emulation();
        assert!(ro.attach(alloc::boxed::Box::new(ReadOnlyZeros)).is_ok());
        let mut s2 = FrameNodes::new();
        assert!(s2.register_cnode(&mut hdr_ram, CN, BASE, CN_ID, &meta()));
        assert!(!s2.put(&mut ro, id, &rec(9)), "a write the window refused is reported as NOT kept (the slot itself was readable)");
        assert_eq!(s2.len(), 0);
        assert!(ro.faults() >= 1, "and counted by the memory: {}", ro.faults());
        assert_eq!(s2.get(&ro, id), None, "the slot reads empty");
        assert_eq!(s2.faults.get(), 0, "an empty, readable slot is not a fault of the store");
        // the same store over a memory that keeps its words: the record is kept and read back, nothing counted
        let mut ok = ObjRam::new();
        assert!(s.put(&mut ok, id, &rec(9)));
        assert_eq!(s.len(), 1);
        assert_eq!(s.get(&ok, id), Some(rec(9)));
        assert_eq!(ok.faults(), 0);
    }

    /// A window that reads every word as zero and refuses every write.
    struct ReadOnlyZeros;

    impl crate::PhysMem for ReadOnlyZeros {
        fn read_u64(&self, _pa: u64) -> Option<u64> {
            Some(0)
        }
        fn read(&self, _pa: u64, out: &mut [u8]) -> bool {
            out.fill(0);
            true
        }
        fn write(&mut self, _pa: u64, _data: &[u8]) -> bool {
            false
        }
    }

    /// **The CNode's header and its slots are in its frames and nowhere else** (unit 2c): the header block carries the radix, guard and guard bits and the CNode's id and reads back exactly; a slot is
    /// occupied exactly when its record block is not all zero and names the id in word 8; slots past `1 << radix` are not slots; a set guard round-trips; the CNode count and the table walk follow
    /// registration; a header written twice for one index is refused; an unregistered CNode reads as nothing.
    /// Planted fault: the header is written at the wrong place -> RED.
    #[test]
    fn a_cnode_header_and_its_slots_are_read_from_its_frames() {
        let (mut s, mut ram) = world();
        assert_eq!(s.cn_meta(&ram, CN).map(|(m, id)| (m.radix, m.guard, m.guard_bits, id)), Some((4, 5, 3, CN_ID)));
        assert_eq!(s.cn_slots(&ram, CN), Some(16));
        assert_eq!(s.cn_count(), 1);
        assert_eq!(s.next_cn(None), Some(CN));
        assert_eq!(s.next_cn(Some(CN)), None);
        assert!(!s.register_cnode(&mut ram, CN, BASE + 0x10_0000, CN_ID, &meta()), "an index already in use is refused");
        // the header is the first block of the frames: radix | guard_bits << 8 is word 0, the CNode's id is word 8
        assert_eq!(ram.peek(BASE), 4 | (3 << 8));
        assert_eq!(ram.peek(BASE + 8 * 8), CN_ID);
        // every slot is empty, then one fills
        for sl in 0..16 {
            assert_eq!(s.slot_word(&ram, CN, sl), Some(None), "slot {sl} starts empty");
        }
        assert_eq!(s.slot_word(&ram, CN, 16), None, "a slot past the CNode's size is no slot");
        let id = id_of(7, 3);
        assert!(s.put(&mut ram, id, &rec(9)));
        assert_eq!(s.slot_word(&ram, CN, 3), Some(Some(id)));
        assert_eq!(s.slot_word(&ram, CN, 2), Some(None));
        // a record that no longer verifies is still an OCCUPIED slot (never taken for an empty one)
        assert!(s.flip(&mut ram, id, 1, 6));
        assert_eq!(s.slot_word(&ram, CN, 3), Some(Some(id)));
        assert_eq!(s.get(&ram, id), None);
        assert_eq!(s.get_at(&ram, CN, 3), None);
        assert!(matches!(s.heal_at(&mut ram, CN, 3), Healed::RepairedWord(_) | Healed::RepairedSum(_)));
        assert_eq!(s.get_at(&ram, CN, 3), Some((id, rec(9))));
        // by place, a record whose OWN ID word is the damaged one is still reached and repaired
        assert!(s.flip(&mut ram, id, 8, 2));
        assert_eq!(s.get_at(&ram, CN, 3), None);
        assert!(matches!(s.heal_at(&mut ram, CN, 3), Healed::RepairedWord(_)));
        assert_eq!(s.get_at(&ram, CN, 3), Some((id, rec(9))));
        assert!(s.wipe_slot(&mut ram, CN, 3));
        assert_eq!(s.slot_word(&ram, CN, 3), Some(None));
        assert!(!s.wipe_slot(&mut ram, CN, 3));
        // the guard
        assert!(s.cn_set_guard(&mut ram, CN, 0x2, 2));
        assert_eq!(s.cn_meta(&ram, CN).map(|(m, id)| (m.radix, m.guard, m.guard_bits, id)), Some((4, 2, 2, CN_ID)));
        // another index, and the table walk
        let mut ram2 = ObjRam::new();
        assert!(s.register_cnode(&mut ram2, 9, 0x7000_0000, CN_ID + 4, &CnMeta { radix: 1, guard: 0, guard_bits: 0 }));
        assert_eq!(s.cn_count(), 2);
        assert_eq!((s.next_cn(None), s.next_cn(Some(CN)), s.next_cn(Some(9))), (Some(CN), Some(9), None));
        s.unregister_cnode(&mut ram, CN);
        assert_eq!((s.cn_count(), s.next_cn(None), s.cn_meta(&ram, CN).is_none()), (1, Some(9), true));
        assert_eq!(ram.peek(BASE), 0, "an unregistered CNode's header is zeroed");
    }

    /// **A header flipped IN THE FRAME is detected, repaired, and read again** (every bit of every word of the block: 1,024 flips); **a double flip reads as no CNode (fail closed) and `cn_heal` leaves it
    /// as found** (Unrepairable); a header wiped to zero is Unrepairable too (it is never zero while the CNode is registered).
    /// Planted faults: `cn_meta` that does not verify -> the detection assertion fails; a heal that repairs nothing -> the repair assertion fails.
    #[test]
    fn a_flipped_header_is_repaired_and_a_double_flip_reads_as_no_cnode() {
        let (s, mut ram) = world();
        for w in 0..REC_WORDS {
            for bit in 0..64 {
                assert!(s.flip_header(&mut ram, CN, w, bit));
                assert!(s.cn_meta(&ram, CN).is_none(), "a flip of word {w} bit {bit} is DETECTED (the CNode reads as unreadable)");
                let how = s.cn_heal(&mut ram, CN);
                assert!(!matches!(how, Healed::Unrepairable | Healed::Clean | Healed::Empty), "word {w} bit {bit}: {how:?}");
                assert_eq!(s.cn_meta(&ram, CN).map(|(m, id)| (m.radix, m.guard, m.guard_bits, id)), Some((4, 5, 3, CN_ID)), "word {w} bit {bit} is REPAIRED");
            }
        }
        assert!(s.faults.get() >= 1024);
        assert_eq!(s.take_last_bad_cn(), Some(CN), "the reader that found it bad names the CNode");
        for (a, b) in [(0usize, 1usize), (3, 8), (2, 6), (4, 7)] {
            assert!(s.flip_header(&mut ram, CN, a, 3) && s.flip_header(&mut ram, CN, b, 40));
            assert!(s.cn_meta(&ram, CN).is_none());
            assert_eq!(s.cn_heal(&mut ram, CN), Healed::Unrepairable);
            assert!(s.cn_meta(&ram, CN).is_none(), "and is left as found");
            assert!(s.flip_header(&mut ram, CN, a, 3) && s.flip_header(&mut ram, CN, b, 40), "flip them back");
            assert_eq!(s.cn_heal(&mut ram, CN), Healed::Clean);
        }
        for w in 0..REC_WORDS {
            ram.write(BASE + (w as u64) * 8, 0);
        }
        assert_eq!(s.cn_heal(&mut ram, CN), Healed::Unrepairable, "a registered CNode's header is never zero");
    }

    /// **The locator shares word 0 with kind and rights and changes neither** (HEAP-C unit 4; the decode masks): every kind x every rights value (0..0x80) x locators {none, 1, the slot bits only, the
    /// widest (2^44 - 1), a 40-bit frame number with slot 15} write and read back exactly; a different locator never changes the decoded kind or rights, and a different rights value never changes
    /// the decoded locator. Planted fault `plant_locator_overlaps_rights` (the locator starts inside the rights field) -> RED.
    #[test]
    fn the_locator_round_trips_and_shares_word_zero_with_kind_and_rights_without_changing_them() {
        let (mut s, mut ram) = world();
        let id = id_of(5, 4);
        let locs = [0u64, 1, 0xF, (1u64 << LOC_BITS) - 1, ((1u64 << 40) - 1) << 4 | 15, 0x1234_5678_9AB];
        let mut n = 0u32;
        for k in 0..6u64 {
            for rights in 0..0x80u32 {
                for &loc in &locs {
                    let r = CapRec { kind: kind_of(k).unwrap(), object: 9, rights: Rights::from_bits_truncate(rights), badge: 3, parent: 0, first: 0, next: 0, prev: 0, obj: None, loc };
                    assert!(s.put(&mut ram, id, &r));
                    let g = s.get(&ram, id).expect("reads");
                    assert_eq!((g.kind, g.rights.bits(), g.loc), (r.kind, r.rights.bits(), loc), "kind {k} rights {rights:#x} locator {loc:#x}");
                    n += 1;
                }
            }
        }
        assert_eq!(n, 6 * 0x80 * 6);
    }

    /// **A flip of ANY locator bit is detected and repaired** (the locator is inside word 0, which the check word and the parity cover): every bit 16..63 of word 0 of a record that carries the widest
    /// locator, flipped in the frame, reads as ABSENT, then `heal` restores the exact record. Planted fault `plant_locator_unchecked` (word 0's check ignores bits 16..63) -> RED (the flip is
    /// not detected).
    #[test]
    fn a_flip_of_any_locator_bit_is_detected_and_repaired() {
        let (mut s, mut ram) = world();
        let id = id_of(6, 2);
        let mut r = rec(77);
        r.loc = (1u64 << LOC_BITS) - 1;
        assert!(s.put(&mut ram, id, &r));
        for bit in LOC_SHIFT..64 {
            assert!(s.flip(&mut ram, id, 0, bit));
            assert_eq!(s.get(&ram, id), None, "a flip of word 0 bit {bit} (locator) is DETECTED");
            let how = s.heal(&mut ram, id);
            assert!(!matches!(how, Healed::Unrepairable | Healed::Clean | Healed::Empty), "bit {bit}: {how:?}");
            assert_eq!(s.get(&ram, id), Some(r), "bit {bit} is REPAIRED");
        }
    }

    /// **A locator wider than the field is REFUSED, never truncated** (`put` is `false`, nothing written), and the bits above `LOC_BITS` are never produced by a decode.
    #[test]
    fn a_locator_wider_than_the_field_is_refused() {
        let (mut s, mut ram) = world();
        let id = id_of(7, 1);
        let mut r = rec(5);
        r.loc = 1u64 << LOC_BITS;
        assert!(!s.put(&mut ram, id, &r));
        assert_eq!(s.get(&ram, id), None);
        r.loc = (1u64 << LOC_BITS) - 1;
        assert!(s.put(&mut ram, id, &r));
        assert_eq!(s.get(&ram, id).map(|g| g.loc >> LOC_BITS), Some(0));
    }

    /// **A SLOT PAST THE CNODE'S SIZE REACHES NOTHING** (review of sched_2b2d, finding 11): the test CNode has radix 4 (16 slots); an id whose slot byte is 16 (= 2^radix), 17 or 255 addresses
    /// memory past its frames. `put` writes nothing there, `get` and `remove_unchecked` find nothing even when a valid sealed record is sitting at that address, and `slot_word_in` refuses it.
    /// Planted fault (feature `plant_slot_unbounded`): no bound -> the write lands past the frames -> RED.
    #[test]
    fn a_slot_equal_to_two_to_the_radix_is_refused_and_touches_no_memory() {
        let (mut s, mut ram) = world();
        let slots = 1usize << meta().radix;
        for past in [slots, slots + 1, 255] {
            let at = BASE + HDR_BYTES + (past as u64) * (REC_BYTES as u64);
            let id = id_of(9, past as u8);
            assert!(!s.put(&mut ram, id, &rec(3)), "slot {past}: put is refused");
            for w in 0..REC_WORDS as u64 {
                assert_eq!(ram.peek_checked(at + 8 * w), Some(0), "slot {past}: nothing was written at {at:#x}");
            }
            // a sealed record that sits there anyway (a neighbour object's memory) is neither read nor removed through the CNode
            let blk = caprec::seal(&rec(4).to_data(id), FrameNodes::loc_of(NodeId::from_raw(id).unwrap()));
            assert!(FrameNodes::write_block(&mut ram, at, &blk));
            assert_eq!(s.get(&ram, id), None, "slot {past}: get finds nothing");
            assert!(!s.remove_unchecked(&mut ram, id), "slot {past}: remove is refused");
            assert_eq!(FrameNodes::read_block(&ram, at), Some(blk), "slot {past}: the neighbour's block is untouched");
            assert_eq!(s.slot_word_in(&ram, CN, past), None, "slot {past}: refused");
        }
        // the last real slot still works
        let last = id_of(10, (slots - 1) as u8);
        assert!(s.put(&mut ram, last, &rec(6)));
        assert!(s.get(&ram, last).is_some());
    }

    /// A CNode whose frames are not 256-byte aligned cannot be registered (the low byte of its table entry holds the radix).
    #[test]
    fn a_cnode_over_unaligned_frames_is_refused() {
        let mut s = FrameNodes::new();
        let mut ram = ObjRam::new();
        assert!(!s.register_cnode(&mut ram, CN, BASE + 8, CN_ID, &meta()));
        assert!(!s.cn_registered(CN));
    }

    /// **A STALE-STAMP REFERENCE IS NEVER THE LIVE RECORD** (review of sched_2b2d, finding 10): slot 3 was emptied and refilled, so it holds the record of stamp 7 and an old reference carries stamp 6
    /// (same place, another stamp). Even when the live record is damaged, `heal` through the stale id repairs nothing and answers `Empty` (the block is byte for byte as found), and
    /// `remove_unchecked` through it removes nothing (the contain of a subtree that still names an old id must not wipe whatever lives in the place now). The live id still heals and removes.
    /// Planted fault (feature `plant_stamp_unchecked`): the stamp is not compared -> RED.
    #[test]
    fn a_stale_stamp_reference_does_not_repair_or_remove_the_live_record() {
        let (mut s, mut ram) = world();
        let (stale, live) = (id_of(6, 3), id_of(7, 3));
        assert!(s.put(&mut ram, live, &rec(11)));
        let at = BASE + HDR_BYTES + 3 * (REC_BYTES as u64);
        let words = |ram: &ObjRam| (0..REC_WORDS as u64).map(|w| ram.peek(at + 8 * w)).collect::<Vec<u64>>();
        // intact: a stale reference neither removes nor "repairs" it
        let before = words(&ram);
        assert!(!s.remove_unchecked(&mut ram, stale), "a stale id removes nothing");
        assert_eq!(words(&ram), before, "the live record is untouched by a stale remove");
        assert_eq!(s.heal(&mut ram, stale), Healed::Empty, "a stale id is not a record");
        // damaged (one data word flipped): a stale heal must not repair it as if it were the one asked for
        assert!(s.flip(&mut ram, live, 2, 5));
        let damaged = words(&ram);
        assert_ne!(damaged, before);
        assert_eq!(s.heal(&mut ram, stale), Healed::Empty, "a stale id does not heal the live record");
        assert_eq!(words(&ram), damaged, "the stale heal wrote nothing back");
        assert!(!s.remove_unchecked(&mut ram, stale), "a stale id does not remove a damaged live record");
        assert_eq!(words(&ram), damaged, "the damaged live record is still there");
        // the live id still works
        assert!(matches!(s.heal(&mut ram, live), Healed::RepairedWord(_)));
        assert_eq!(words(&ram), before);
        assert!(s.remove_unchecked(&mut ram, live));
    }

    /// **A NEW CNODE'S RECORD AREA STARTS EMPTY** (review of sched_2b2d, finding 12): the frames it is built on hold a perfectly sealed record at slot 2 (what an earlier object or a refused
    /// zeroing left behind: a forged capability if it were read) and garbage at slot 5 (a damaged block that would block the slot). After `register_cnode` neither is there: slot 2 reads as
    /// absent and can be filled, slot 5 is empty, every record word is zero, and the CNode holds no record. Planted fault (feature `plant_cnode_dirty_kept`): the area is taken as found -> RED.
    #[test]
    fn a_new_cnode_over_dirty_frames_starts_with_every_slot_empty() {
        let mut s = FrameNodes::new();
        let mut ram = ObjRam::new();
        let area = |slot: u64| BASE + HDR_BYTES + slot * (REC_BYTES as u64);
        // a sealed record (the id names CN's slot 2) and a garbage block, written before the CNode exists
        let id = id_of(3, 2);
        let blk = caprec::seal(&rec(8).to_data(id), (u64::from(CN) << 8) | 2);
        assert!(FrameNodes::write_block(&mut ram, area(2), &blk));
        for w in 0..REC_WORDS as u64 {
            assert!(ram.write(area(5) + 8 * w, 0xDEAD_0000 + w + 1));
        }
        assert!(s.register_cnode(&mut ram, CN, BASE, CN_ID, &meta()));
        assert_eq!(s.get(&ram, id), None, "the left-behind sealed record is not a capability");
        assert!(!s.contains(&ram, id));
        for slot in 0..(1u64 << meta().radix) {
            for w in 0..REC_WORDS as u64 {
                assert_eq!(ram.peek(area(slot) + 8 * w), 0, "slot {slot} word {w} is zero");
            }
            assert_eq!(s.slot_word_in(&ram, CN, slot as usize), Some(None), "slot {slot} is empty");
        }
        assert_eq!(s.len, 0, "no record");
        assert!(s.put(&mut ram, id, &rec(9)), "the slot can be filled");
    }

    /// **SLOT-WRITE-ATOMIC-1 for CAPABILITY RECORDS: every prefix of a record update reads OLD or NEW after recovery** (the shared routine, `slotjrn.rs`, with the journal block after the CNode's last
    /// record). The object memory refuses every write after the k-th, for EVERY k from 0 to the number of writes the whole update makes; the repair (`recover`, then `heal`) runs on a memory that
    /// works again. Pairs: every field changed, one field, links only, nothing, and an INSERT into an empty slot (OLD = absent). Planted faults `plant_slot_write_reordered` and
    /// `plant_slot_recovery_skipped` -> RED.
    #[test]
    fn every_prefix_of_a_record_update_reads_old_or_new_after_recovery() {
        let id = id_of(1, 3);
        let mut one = rec(1);
        one.badge ^= 0xFFFF;
        let mut links = rec(1);
        links.parent ^= 4;
        links.first ^= 8;
        links.next ^= 16;
        links.prev ^= 32;
        let pairs: [(&str, Option<CapRec>, CapRec); 5] = [("every field", Some(rec(1)), rec(2)), ("one field", Some(rec(1)), one), ("links", Some(rec(1)), links), ("nothing", Some(rec(1)), rec(1)), ("insert", None, rec(5))];
        let mut prefixes = 0usize;
        for (name, old, new) in pairs {
            let make = || {
                let (mut s, mut ram) = world();
                if let Some(o) = &old {
                    assert!(s.put(&mut ram, id, o));
                }
                (s, ram)
            };
            let total = {
                let (mut s, mut ram) = make();
                ram.set_write_cut(Some(1_000_000));
                assert!(s.put(&mut ram, id, &new));
                1_000_000 - ram.write_cut_left().unwrap()
            };
            assert_eq!(total, caprec::DATA_WORDS + 1 + 1 + REC_WORDS + 1, "{name}: 9 journal data words + the tag + the commit + 16 record words + the clear");
            for k in 0..=total {
                let (mut s, mut ram) = make();
                ram.set_write_cut(Some(k));
                let _ = s.put(&mut ram, id, &new);
                ram.set_write_cut(None);
                let _ = s.recover(&mut ram, CN);
                let _ = s.heal(&mut ram, id);
                prefixes += 1;
                let got = s.get(&ram, id);
                let ok = got == old || got == Some(new);
                assert!(ok, "{name}: cut after {k} of {total} writes: the record reads neither OLD nor NEW ({got:?})");
            }
        }
        assert_eq!(prefixes, 5 * (caprec::DATA_WORDS + 1 + 1 + REC_WORDS + 1 + 1), "every prefix of every pair");
    }

    /// **A FAILED REDO NEVER CLEARS THE JOURNAL, for capability records too** (the order `redone && end` in `FrameNodes::recover`; the twin of the header test in objhdr.rs): a record update is cut right after its commit
    /// word; the recovery's redo is refused (the record's own 16 words are a refused region of the object memory, `ObjRam::set_deny_range`) while the journal's words still write. The commit must still stand,
    /// so a later recovery on a memory that works redoes the update and the record reads NEW. Planted fault `plant_recover_end_regardless` -> the update is lost for good (the record reads OLD): RED.
    #[test]
    fn a_failed_redo_never_clears_the_journal_so_the_next_recovery_redoes_the_update() {
        let id = id_of(1, 3);
        let (old, new) = (rec(1), rec(2));
        let (mut s, mut ram) = world();
        assert!(s.put(&mut ram, id, &old));
        // cut right after the commit word: the journal body words, the tag and the commit are written, the record is not
        ram.set_write_cut(Some(caprec::DATA_WORDS + 1 + 1));
        let _ = s.put(&mut ram, id, &new);
        ram.set_write_cut(None);
        // the record's 16 words are refused; the journal's words are not
        let pa = s.slot_addr(CN, 3).expect("the slot's address");
        ram.set_deny_range(Some((pa, pa + REC_BYTES as u64)));
        assert!(!s.recover(&mut ram, CN), "the redo into a refused record must report failure");
        ram.set_deny_range(None);
        // the commit still stands: the journal is still pending
        let j = s.journal_addr(CN).expect("the journal");
        let pending = crate::slotjrn::pending_n::<{ crate::slotjrn::MAX_DATA_WORDS }, _>(&mut ram, j, caprec::DATA_WORDS);
        assert!(matches!(pending, crate::slotjrn::Pending::Redo { .. }), "a failed redo cleared the journal: the update is lost for good");
        // and the next recovery, on a memory that works, finishes it
        assert!(s.recover(&mut ram, CN), "the next recovery redoes the update");
        assert_eq!(s.get(&ram, id), Some(new), "the record reads NEW after the second recovery");
    }

    /// **RECOVERY IS RESTARTABLE for capability records too:** for every prefix k of a record update and every prefix j of the recovery that follows, the memory refuses at j; recovery then runs
    /// again on a memory that works and the record reads OLD or NEW. Planted fault `plant_slot_recovery_skipped` -> RED.
    #[test]
    fn a_recovery_cut_at_every_point_is_finished_by_the_next_recovery() {
        let id = id_of(1, 3);
        let (old, new) = (rec(1), rec(2));
        let make = || {
            let (mut s, mut ram) = world();
            assert!(s.put(&mut ram, id, &old));
            (s, ram)
        };
        let total = caprec::DATA_WORDS + 1 + 1 + REC_WORDS + 1;
        let mut covered = 0usize;
        for k in 0..=total {
            let rec_writes = {
                let (mut s, mut ram) = make();
                ram.set_write_cut(Some(k));
                let _ = s.put(&mut ram, id, &new);
                ram.set_write_cut(Some(1_000_000));
                let _ = s.recover(&mut ram, CN);
                1_000_000 - ram.write_cut_left().unwrap()
            };
            for j in 0..=rec_writes {
                let (mut s, mut ram) = make();
                ram.set_write_cut(Some(k));
                let _ = s.put(&mut ram, id, &new);
                ram.set_write_cut(Some(j));
                let _ = s.recover(&mut ram, CN); // refused after j writes
                ram.set_write_cut(None);
                let _ = s.recover(&mut ram, CN); // again, on a memory that works
                let _ = s.heal(&mut ram, id);
                let got = s.get(&ram, id);
                assert!(got == Some(old) || got == Some(new), "update cut after {k}, recovery cut after {j} of {rec_writes}: reads neither OLD nor NEW ({got:?})");
                covered += 1;
            }
        }
        eprintln!("RECOVERY-CUT PAIRS (cap records): {covered}");
        assert!(covered >= total + 1, "the test covered {covered} (update prefix, recovery prefix) pairs");
    }
}
