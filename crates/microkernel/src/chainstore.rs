// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A FIXED-CAPACITY TABLE OF OBJECT RECORDS WHOSE EVERY WORD IS IN THE FRAME EACH OBJECT WAS CHARGED** (F6/F7 gaps U1 and U14, lane SCHED-U5, 2026-11-10). One body, written once, for the
//! scheduling contexts (`objects/scstore.rs`), the badged endpoints and the signal slots (`pairrec.rs`). The table the `FMap` it replaces kept in the kernel heap (two boxed index arrays and a
//! pool of guard records, one boxed child table each) is gone; what is left in the kernel is THREE SCALARS (head, tail, count) and three fault counters.
//!
//! * **The record is one sealed block** (`rowseal.rs`, the scheme the task row and the capability record use): `D` data words, a CRC-32C check word per data word bound to the block's PLACE (its own
//!   address), one XOR parity word and a 64-bit block check. One flipped word is rebuilt from the parity; a tear is detected, never laundered. The data words are the record's own `R::WORDS`
//!   words, then four link words (the record's id, the address of the previous and the next record in id order, and the allocator frame the record owns, 0 when a region was charged for its
//!   frame), then zeros. There is no second copy.
//! * **The index is intrusive**: a lookup is a COUNTED walk of at most `CAP` hops along the next links reading two words per hop; the record found is then verified as a whole and its stored id must be
//!   the one asked for, so a damaged link can only make a record read as ABSENT (fail closed), never as another record.
//! * **One unrepairable record never loses the others**: the chain is doubly linked and the kernel keeps both ends, so a record that cannot be read is unlinked by finding its predecessor from the
//!   head and its successor from the tail ([`ChainStore::contain_at`]); two unrepairable records in one chain orphan what lies between them (stated; the orphans stay charged to their region).
//! * **Nothing is allocated**: no `Box`, `Vec` or map. Every operation is a counted loop over at most `CAP` records and `B` words.
//!
//! The block is an error-detecting code with no secret: it guards against FAULTS (bit flips, torn or misplaced writes), not against a writer who can compute it (the same stated limit as the task
//! row and the capability record). Strength: HOST (the frame is the model's, or a test's attached RAM).
use crate::cspace::caprec::Healed;
use crate::framemap::{IdList, ListFull};
use crate::guardmap::RecHeal;
use crate::objmem::ObjRam;
use crate::rowseal::{block_words, Seal};
use core::cell::Cell;
use core::marker::PhantomData;

/// The widest data-word count of any sealed block in the tree (`Seal<D, B>` / `ChainStore<_, _, D, _>`): SCHED-STATE unit 1b's call block is D = 40. The WCET loop rows over the data words of a block (`wcet_loop_bounds.tsv`) are stated at it (`wcet_constants.tsv` row `SEAL_MAX_D`); an instantiation wider than this makes them UNDERSTATED, so `loop_capacity.rs` fails on it.
pub(crate) const SEAL_MAX_D: usize = 40;
/// The words of the widest sealed block: `block_words(SEAL_MAX_D)`, pinned by the assert below so the two cannot drift (`wcet_constants.tsv` row `SEAL_MAX_B`).
pub(crate) const SEAL_MAX_B: usize = 63;
const _: () = assert!(SEAL_MAX_B == block_words(SEAL_MAX_D), "SEAL_MAX_B is rowseal::block_words(SEAL_MAX_D)");

/// Link words after a record's own: its id, the previous and the next record's address, the allocator frame it owns.
pub(crate) const LINK_WORDS: usize = 4;

/// A record that lives in a chain-table block.
pub(crate) trait ChainRec: Copy {
    /// The `domain` of the block's check words.
    const DOM: u64;
    /// How many data words the record itself occupies (the links follow).
    const WORDS: usize;
    /// Write the record's `WORDS` words into `out` (exactly `WORDS` long).
    fn to_words(&self, out: &mut [u64]);
    /// The record `w` (`WORDS` long; an implementation reads with checked access and treats a short slice as illegal) describes, and whether the words are LEGAL (the value is usable either way, so the scrubber can repair from it).
    fn from_words(w: &[u64]) -> (Self, bool);
    /// Scalar word `k` of the record, for [`ChainStore::members_where_into`] (0 for a word the record has not).
    fn word(&self, k: usize) -> u64;
}

/// Why a record could not be placed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlaceErr {
    /// The table holds `CAP` records already.
    Full,
    /// The id is in the table, or the block would share a byte with another record's block.
    Overlap,
    /// A neighbour record in the chain does not read (it must be repaired or contained first); nothing was written.
    Damaged,
}

/// The identity and links of a record, the words after the record's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Links {
    id: u64,
    prev: u64,
    next: u64,
    owned: u64,
}

/// What a scrub of one record found.
pub(crate) struct Scrubbed {
    pub(crate) how: RecHeal,
    /// The record's id when its block (repaired or not) says one that checks.
    pub(crate) id: Option<u64>,
}

/// The table: `CAP` records at most, each a sealed block of `B` words holding `D` data words (`B == block_words(D)`, `D >= R::WORDS + LINK_WORDS`).
pub(crate) struct ChainStore<R: ChainRec, const CAP: usize, const D: usize, const B: usize> {
    head: u64,
    tail: u64,
    len: usize,
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
    _r: PhantomData<R>,
}

impl<R: ChainRec, const CAP: usize, const D: usize, const B: usize> Default for ChainStore<R, CAP, D, B> {
    fn default() -> Self {
        Self::new()
    }
}

fn chain_word_at<const B: usize>(addr: u64, w: usize) -> Option<u64> {
    if w >= B {
        return None;
    }
    addr.checked_add((w as u64).checked_mul(8)?)
}

impl<R: ChainRec, const CAP: usize, const D: usize, const B: usize> ChainStore<R, CAP, D, B> {
    /// The shape is checked for every instantiation (referenced by `new`).
    const SHAPE: () = {
        assert!(D <= SEAL_MAX_D && B <= SEAL_MAX_B, "a chain-table block wider than SEAL_MAX_D / SEAL_MAX_B: the WCET loop rows over its words would be understated");
        assert!(B == block_words(D), "a block is exactly block_words(D) words");
        assert!(D >= R::WORDS + LINK_WORDS, "the data words hold the record and its four link words");
        assert!(CAP <= crate::framemap::FMAP_MAX_CAP, "every chain table fits the bound its loop rows are stated at");
    };
    const SEAL: Seal<D, B> = Seal { dom: R::DOM };
    const W_ID: usize = R::WORDS;
    const W_PREV: usize = R::WORDS + 1;
    const W_NEXT: usize = R::WORDS + 2;
    const W_OWNED: usize = R::WORDS + 3;
    /// The first data word that must be zero.
    const W_AFTER: usize = R::WORDS + LINK_WORDS;
    /// Bytes of one block (two records closer than this overlap).
    const BLOCK_BYTES: u64 = (B as u64) * 8;

    pub(crate) const fn new() -> Self {
        let () = Self::SHAPE;
        ChainStore { head: 0, tail: 0, len: 0, faults: Cell::new(0), suspect: Cell::new(false), last_bad: Cell::new(0), _r: PhantomData }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1)); // a fault COUNTER read by the scrubber, not a permission or range path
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

    fn read_block(ram: &ObjRam, addr: u64) -> [u64; B] {
        let mut b = [0u64; B];
        for i in 0..B {
            if let (Some(pa), Some(d)) = (chain_word_at::<B>(addr, i), b.get_mut(i)) {
                *d = ram.peek(pa);
            }
        }
        b
    }

    fn write_block(ram: &mut ObjRam, addr: u64, b: &[u64; B]) {
        for i in 0..B {
            if let (Some(pa), Some(w)) = (chain_word_at::<B>(addr, i), b.get(i)) {
                ram.write(pa, *w);
            }
        }
    }

    fn zero_block(ram: &mut ObjRam, addr: u64) {
        for i in 0..B {
            if let Some(pa) = chain_word_at::<B>(addr, i) {
                ram.write(pa, 0);
            }
        }
    }

    /// One raw data word of the record at `addr` (no check): what a chain walk reads.
    fn raw_word(ram: &ObjRam, addr: u64, w: usize) -> u64 {
        match chain_word_at::<B>(addr, w) {
            Some(pa) => ram.peek(pa),
            None => 0,
        }
    }

    fn chain_pack(r: &R, l: &Links) -> [u64; D] {
        let mut d = [0u64; D];
        if let Some(s) = d.get_mut(..R::WORDS) {
            r.to_words(s);
        }
        if let Some(x) = d.get_mut(Self::W_ID) {
            *x = l.id;
        }
        if let Some(x) = d.get_mut(Self::W_PREV) {
            *x = l.prev;
        }
        if let Some(x) = d.get_mut(Self::W_NEXT) {
            *x = l.next;
        }
        if let Some(x) = d.get_mut(Self::W_OWNED) {
            *x = l.owned;
        }
        d
    }

    /// The record and links the data words describe, and whether they are LEGAL (the record's own legality, and every word after the links zero).
    fn chain_unpack(d: &[u64; D]) -> (R, Links, bool) {
        let mut legal = true;
        for i in Self::W_AFTER..D {
            if d.get(i).copied().unwrap_or(0) != 0 {
                legal = false;
            }
        }
        let (r, ok) = R::from_words(d.get(..R::WORDS).unwrap_or(&[]));
        let l = Links {
            id: d.get(Self::W_ID).copied().unwrap_or(0),
            prev: d.get(Self::W_PREV).copied().unwrap_or(0),
            next: d.get(Self::W_NEXT).copied().unwrap_or(0),
            owned: d.get(Self::W_OWNED).copied().unwrap_or(0),
        };
        (r, l, legal && ok)
    }

    /// The record at `addr`, if its block verifies at that place and its words are legal.
    fn load(&self, ram: &ObjRam, addr: u64) -> Option<(R, Links)> {
        let b = Self::read_block(ram, addr);
        let d = Self::SEAL.data_of(&b, addr)?;
        let (r, l, legal) = Self::chain_unpack(&d);
        if legal {
            Some((r, l))
        } else {
            None
        }
    }

    /// The record with id `id`, if it is present and its block verifies (a `match`, not a closure: the bound analysis costs a closure argument as unknown).
    fn load_by_id(&self, ram: &ObjRam, id: u64) -> Option<(R, Links)> {
        match self.find(ram, id) {
            Some(a) => self.load(ram, a),
            None => None,
        }
    }

    /// The record at `addr` as it would read after a repair: a block that verifies as it is, else a COPY repaired by parity (nothing is written). `None` when neither works.
    fn view(&self, ram: &ObjRam, addr: u64) -> Option<(R, Links)> {
        let mut b = Self::read_block(ram, addr);
        if !Self::SEAL.verifies(&b, addr) {
            match Self::SEAL.heal(&mut b, addr) {
                Healed::Clean | Healed::Empty | Healed::Unrepairable => return None,
                Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity => {}
            }
        }
        let d = Self::SEAL.data_of(&b, addr)?;
        let (r, l, legal) = Self::chain_unpack(&d);
        if legal {
            Some((r, l))
        } else {
            None
        }
    }

    /// The address of the record whose stored id is `id`: a COUNTED walk along the next links reading two words per hop (no check; the caller verifies the block).
    fn find(&self, ram: &ObjRam, id: u64) -> Option<u64> {
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 {
                return None;
            }
            if Self::raw_word(ram, a, Self::W_ID) == id {
                return Some(a);
            }
            a = Self::raw_word(ram, a, Self::W_NEXT);
        }
        None
    }

    /// Rewrite one data word of the record at `addr` (the block is repaired first if one word is bad). `false` when the block cannot be read or the word is outside the data.
    fn set_link(&self, ram: &mut ObjRam, addr: u64, w: usize, v: u64) -> bool {
        let mut b = Self::read_block(ram, addr);
        if !Self::SEAL.verifies(&b, addr) {
            match Self::SEAL.heal(&mut b, addr) {
                Healed::Unrepairable | Healed::Empty => return false,
                Healed::Clean | Healed::RepairedWord(_) | Healed::RepairedSum(_) | Healed::RepairedParity => {}
            }
        }
        let Some(mut d) = Self::SEAL.data_of(&b, addr) else { return false };
        match d.get_mut(w) {
            Some(x) => *x = v,
            None => return false,
        }
        Self::write_block(ram, addr, &Self::SEAL.seal(&d, addr));
        true
    }

    /// Whether `addr` shares a byte with the block of any record (a counted walk).
    fn overlaps_any(&self, ram: &ObjRam, addr: u64) -> bool {
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 {
                return false;
            }
            if a.abs_diff(addr) < Self::BLOCK_BYTES {
                return true;
            }
            a = Self::raw_word(ram, a, Self::W_NEXT);
        }
        false
    }

    /// **Insert a NEW record IN A FRAME**: its sealed block starts at `addr`, the first byte of that frame. `owned` is `Some(model frame address)` when the frame was taken from the allocator for
    /// this record (the caller gives it back when the record goes), `None` when a region was charged for it. The record goes into the chain in id order. Refused with nothing written:
    /// [`PlaceErr::Full`], [`PlaceErr::Overlap`] (an id already present, or a block sharing a byte with another's), [`PlaceErr::Damaged`] (a neighbour does not read).
    pub(crate) fn insert_at(&mut self, ram: &mut ObjRam, id: u64, node: R, addr: u64, owned: Option<u64>) -> Result<(), PlaceErr> {
        if id == 0 || addr == 0 || self.find(ram, id).is_some() || self.overlaps_any(ram, addr) {
            return Err(PlaceErr::Overlap);
        }
        if self.len >= CAP {
            return Err(PlaceErr::Full);
        }
        // the neighbours in id order: the last record below `id` and the first above it
        let (mut pred, mut succ) = (0u64, 0u64);
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 {
                break;
            }
            if Self::raw_word(ram, a, Self::W_ID) < id {
                pred = a;
                a = Self::raw_word(ram, a, Self::W_NEXT);
            } else {
                succ = a;
                break;
            }
        }
        if (pred != 0 && self.load(ram, pred).is_none()) || (succ != 0 && self.load(ram, succ).is_none()) {
            return Err(PlaceErr::Damaged);
        }
        let l = Links { id, prev: pred, next: succ, owned: owned.unwrap_or(0) };
        Self::write_block(ram, addr, &Self::SEAL.seal(&Self::chain_pack(&node, &l), addr));
        if pred != 0 {
            let _ = self.set_link(ram, pred, Self::W_NEXT, addr);
        } else {
            self.head = addr;
        }
        if succ != 0 {
            let _ = self.set_link(ram, succ, Self::W_PREV, addr);
        } else {
            self.tail = addr;
        }
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    /// Whether record `id` is in a frame a region was charged for (not one taken from the allocator).
    pub(crate) fn in_charged_frame(&self, ram: &ObjRam, id: u64) -> bool {
        match self.load_by_id(ram, id) {
            Some((_, l)) => l.owned == 0,
            None => false,
        }
    }

    /// The model address of the allocator frame record `id` owns, if it owns one (read BEFORE the record is removed, to give the frame back).
    pub(crate) fn owned_frame(&self, ram: &ObjRam, id: u64) -> Option<u64> {
        // a match, not `?`: no `Option` Try::branch callee for the WCET table (F29 #3)
        match self.load_by_id(ram, id) {
            Some((_, l)) if l.owned != 0 => Some(l.owned),
            _ => None,
        }
    }

    /// Where record `id`'s block is.
    pub(crate) fn addr_of(&self, ram: &ObjRam, id: u64) -> Option<u64> {
        self.find(ram, id)
    }

    pub(crate) fn contains_key(&self, ram: &ObjRam, id: &u64) -> bool {
        self.find(ram, *id).is_some()
    }

    /// CHECK ON READ: a copy of the record, or `None` when it is absent OR its block does not verify (fail closed, the table is marked suspect).
    pub(crate) fn get(&self, ram: &ObjRam, id: &u64) -> Option<R> {
        let a = self.find(ram, *id)?;
        match self.load(ram, a) {
            Some((r, l)) if l.id == *id => Some(r),
            _ => {
                self.note(*id);
                None
            }
        }
    }

    /// CHECK ON READ for a mutation: the record, sealed again and written back to its frame when the guard is dropped.
    pub(crate) fn get_mut<'a>(&self, ram: &'a mut ObjRam, id: &u64) -> Option<ChainMut<'a, R, CAP, D, B>> {
        let a = self.find(ram, *id)?;
        match self.load(ram, a) {
            Some((node, links)) if links.id == *id => Some(ChainMut { ram, node, links, addr: a }),
            _ => {
                self.note(*id);
                None
            }
        }
    }

    /// Take record `at` (whose neighbours are `prev` and `next`) out of the chain and zero its block.
    fn detach(&mut self, ram: &mut ObjRam, at: u64, prev: u64, next: u64) {
        if prev != 0 {
            let _ = self.set_link(ram, prev, Self::W_NEXT, next);
        } else {
            self.head = next;
        }
        if next != 0 {
            let _ = self.set_link(ram, next, Self::W_PREV, prev);
        } else {
            self.tail = prev;
        }
        Self::zero_block(ram, at);
        self.len = self.len.saturating_sub(1);
    }

    /// Remove and return a record that checks (its block is zeroed). One that does not stays, for the scrubber.
    pub(crate) fn remove(&mut self, ram: &mut ObjRam, id: &u64) -> Option<R> {
        let a = self.find(ram, *id)?;
        match self.load(ram, a) {
            Some((r, l)) if l.id == *id => {
                self.detach(ram, a, l.prev, l.next);
                Some(r)
            }
            _ => {
                self.note(*id);
                None
            }
        }
    }

    /// The predecessor of the record at `at`: found from the head by the next links (0 when `at` is the head, or is not reached).
    fn pred_by_walk(&self, ram: &ObjRam, at: u64) -> u64 {
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 || a == at {
                return 0;
            }
            let n = Self::raw_word(ram, a, Self::W_NEXT);
            if n == at {
                return a;
            }
            a = n;
        }
        0
    }

    /// The successor of the record at `at`: found from the tail by the previous links (0 when `at` is the tail, or is not reached).
    fn succ_by_walk(&self, ram: &ObjRam, at: u64) -> u64 {
        let mut a = self.tail;
        for _ in 0..CAP {
            if a == 0 || a == at {
                return 0;
            }
            let p = Self::raw_word(ram, a, Self::W_PREV);
            if p == at {
                return a;
            }
            a = p;
        }
        0
    }

    /// Remove the record at `at` WITHOUT trusting any word of it (containment): its neighbours are found by walking from both ends. Its block is zeroed.
    pub(crate) fn contain_at(&mut self, ram: &mut ObjRam, at: u64) {
        let prev = self.pred_by_walk(ram, at);
        let next = self.succ_by_walk(ram, at);
        self.detach(ram, at, prev, next);
    }

    /// Remove a record by id WITHOUT checking it (containment); `false` when no block carries that id.
    pub(crate) fn remove_unchecked(&mut self, ram: &mut ObjRam, id: &u64) -> bool {
        match self.find(ram, *id) {
            Some(a) => {
                self.contain_at(ram, a);
                true
            }
            None => false,
        }
    }

    /// The smallest id above `after` (a counted walk reading the stored ids).
    #[cfg(feature = "fault_injection")]
    pub(crate) fn next_id(&self, ram: &ObjRam, after: u64) -> Option<u64> {
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 {
                return None;
            }
            let id = Self::raw_word(ram, a, Self::W_ID);
            if id > after {
                return Some(id);
            }
            a = Self::raw_word(ram, a, Self::W_NEXT);
        }
        None
    }

    /// The address of the `pos`th record in chain order (a scrubber's cursor is a POSITION, so a block whose id word is bad is still reached), `None` past the end.
    pub(crate) fn addr_at(&self, ram: &ObjRam, pos: usize) -> Option<u64> {
        if pos >= self.len {
            return None;
        }
        let mut a = self.head;
        for i in 0..CAP {
            if a == 0 {
                return None;
            }
            if i == pos {
                return Some(a);
            }
            a = Self::raw_word(ram, a, Self::W_NEXT);
        }
        None
    }

    /// Every record whose scalar word `k` is `value`, ascending, into a list the caller owns: a COUNTED walk. A record that cannot be read is skipped.
    pub(crate) fn members_where_into(&self, ram: &ObjRam, k: usize, value: u64, out: &mut IdList<CAP>) -> Result<(), ListFull> {
        let mut a = self.head;
        for _ in 0..CAP {
            if a == 0 {
                break;
            }
            if let Some((r, l)) = self.view(ram, a) {
                if r.word(k) == value {
                    out.push(l.id)?;
                }
                a = l.next;
            } else {
                a = Self::raw_word(ram, a, Self::W_NEXT);
            }
        }
        Ok(())
    }

    pub(crate) fn members_where(&self, ram: &ObjRam, k: usize, value: u64) -> Result<IdList<CAP>, ListFull> {
        let mut out = IdList::new();
        self.members_where_into(ram, k, value, &mut out)?;
        Ok(out)
    }

    /// Verify and repair the record at `addr` in place. `Conflict` when it cannot be read (the caller contains it); the repaired block is written back.
    pub(crate) fn heal_at(&mut self, ram: &mut ObjRam, addr: u64) -> Scrubbed {
        let mut b = Self::read_block(ram, addr);
        let healed = Self::SEAL.heal(&mut b, addr);
        let how = match healed {
            Healed::Clean => RecHeal::Clean,
            Healed::Empty | Healed::Unrepairable => return Scrubbed { how: RecHeal::Conflict, id: None },
            Healed::RepairedWord(_) => RecHeal::RestoredWorking,
            Healed::RepairedSum(_) | Healed::RepairedParity => RecHeal::RepairedGuard,
        };
        let Some(d) = Self::SEAL.data_of(&b, addr) else { return Scrubbed { how: RecHeal::Conflict, id: None } };
        let (_, l, legal) = Self::chain_unpack(&d);
        if !legal {
            return Scrubbed { how: RecHeal::Conflict, id: Some(l.id) };
        }
        if !matches!(how, RecHeal::Clean) {
            Self::write_block(ram, addr, &b);
        }
        Scrubbed { how, id: Some(l.id) }
    }

    /// The RAW owned-frame word of the block at `addr` (no check): a containment whose block cannot be read uses it only if it names the frame the block itself sits in.
    pub(crate) fn raw_owned_at(&self, ram: &ObjRam, addr: u64) -> u64 {
        Self::raw_word(ram, addr, Self::W_OWNED)
    }

    /// The id and owned frame of the record at `addr` if it reads (used before a containment).
    pub(crate) fn identity_at(&self, ram: &ObjRam, addr: u64) -> Option<(u64, Option<u64>)> {
        let (_, l) = self.view(ram, addr)?;
        Some((l.id, if l.owned == 0 { None } else { Some(l.owned) }))
    }

    /// TEST HOOK: flip a bit of DATA word `word` (0..D) of record `id`'s block, behind the kernel's back.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_working(&mut self, ram: &mut ObjRam, id: u64, word: usize, bit: u32) -> bool {
        let Some(a) = self.find(ram, id) else { return false };
        Self::flip(ram, a, word, bit)
    }

    /// TEST HOOK: flip a bit of a stored check field of record `id`'s block: `Word(i)` data word i, `Sum(i)` the i-th 32-bit check value (data checks 0..D, then the parity's, then the
    /// block check's own), `Parity` the parity word, `ParitySum` the parity word's check value.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_guard(&mut self, ram: &mut ObjRam, id: u64, t: synthyrion_kheal::Target, bit: u32) -> bool {
        let Some(a) = self.find(ram, id) else { return false };
        match t {
            synthyrion_kheal::Target::Word(i) => i < D && Self::flip(ram, a, i, bit),
            synthyrion_kheal::Target::Sum(i) => i < D && Self::flip(ram, a, D + i / 2, (bit % 32) + if i % 2 == 1 { 32 } else { 0 }),
            synthyrion_kheal::Target::Parity => Self::flip(ram, a, B - 2, bit),
            synthyrion_kheal::Target::ParitySum => Self::flip(ram, a, D + D / 2, (bit % 32) + if D % 2 == 1 { 32 } else { 0 }),
        }
    }

    /// TEST HOOK: flip a bit of RAW block word `w` (any word of the block).
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn flip(ram: &mut ObjRam, addr: u64, w: usize, bit: u32) -> bool {
        let Some(pa) = chain_word_at::<B>(addr, w) else { return false };
        let v = ram.peek(pa);
        ram.write(pa, v ^ (1u64 << (bit % 64)));
        true
    }
}

/// A mutable copy of a record that checked: dropping it seals it again and writes the block back to its frame.
pub(crate) struct ChainMut<'a, R: ChainRec, const CAP: usize, const D: usize, const B: usize> {
    ram: &'a mut ObjRam,
    node: R,
    links: Links,
    addr: u64,
}

impl<R: ChainRec, const CAP: usize, const D: usize, const B: usize> core::ops::Deref for ChainMut<'_, R, CAP, D, B> {
    type Target = R;
    fn deref(&self) -> &R {
        &self.node
    }
}

impl<R: ChainRec, const CAP: usize, const D: usize, const B: usize> core::ops::DerefMut for ChainMut<'_, R, CAP, D, B> {
    fn deref_mut(&mut self) -> &mut R {
        &mut self.node
    }
}

impl<R: ChainRec, const CAP: usize, const D: usize, const B: usize> Drop for ChainMut<'_, R, CAP, D, B> {
    fn drop(&mut self) {
        let b = ChainStore::<R, CAP, D, B>::SEAL.seal(&ChainStore::<R, CAP, D, B>::chain_pack(&self.node, &self.links), self.addr);
        ChainStore::<R, CAP, D, B>::write_block(self.ram, self.addr, &b);
    }
}
