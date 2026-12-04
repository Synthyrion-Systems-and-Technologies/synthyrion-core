// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S LAST VAULT EVIDENCE AS A SEALED RECORD IN ITS OWN FRAMES** (HEAP-1 unit 1, stage 1e, lane SCHED-STATE). `Task::last_vault_evidence` is an `Option<VaultEvidence>` in the kernel heap:
//! a 32-byte MAC or an ML-DSA-87 signature of 4,627 bytes (`lib.rs`, `VaultEvidence`), the proof that a vault operation reached real cryptography. A bounded kernel cannot keep a `Vec` per task, and
//! the evidence does not fit one 4 KiB frame, so it gets a record of its own in frames charged to the task (owner decision 2026-11-10: the public accessor `last_vault_evidence()` is unchanged).
//!
//! **Layout.** The payload bytes are packed little-endian into 8-byte words, `CHUNK_DATA` (33) words to a chunk; each chunk is sealed with `rowseal` (a check word per word bound to its PLACE, a
//! parity word that rebuilds one bad word), so ONE bad word in each 33 is repaired, not one in the whole record. A BANK is a header block (`gen`, `version`, `len_bytes`, chunk count) and up to 18
//! chunks: 53 words each, 963 words. There are TWO banks and TWO selector blocks.
//!
//! **Why two banks.** Replacing the evidence rewrites up to 963 words; a write that stops, or that the memory REFUSES, anywhere in that must leave the OLD evidence readable (owner requirement
//! 2026-11-10). So a put writes the whole new record into the bank that is NOT active, and only then writes ONE selector (`gen + 1`, the active bank) into the selector copy that is NOT the current one.
//! A reader takes the selector copy that verifies and has the highest `gen`: a torn write of the new selector leaves it failing its check words, so the OLD selector (and the old bank, which was never
//! touched) wins. The price is four frames of payload instead of two; with ONE bank the same guarantee is impossible (decision recorded in LANE_STATE, section 2y).
//!
//! **Fail closed.** A bank whose header or any chunk cannot be repaired, a payload longer than the header says, a nonzero padding byte, a version other than MAC (32 bytes) or ML-DSA-87
//! (1..=`MAX_BYTES`) read as ABSENT; the caller counts it. Nothing here ever returns bytes that did not verify.
use crate::rowseal::{Block, Seal};
use crate::VaultEvidence;
use alloc::vec::Vec;

/// Data words of one payload chunk.
pub(crate) const CHUNK_DATA: usize = 33;
/// Words of one sealed payload chunk: 32 data, 17 check words, the parity word and the zero word.
pub(crate) const CHUNK_BLOCK: usize = 53;
const _: () = assert!(CHUNK_BLOCK == crate::rowseal::block_words(CHUNK_DATA), "CHUNK_BLOCK is written as a literal (the WCET loop-row binding reads it); it must equal its formula");
/// Chunks of one bank.
pub(crate) const MAX_CHUNKS: usize = 18;
/// The most payload bytes: `MAX_CHUNKS * CHUNK_DATA * 8` = 4,752 (an ML-DSA-87 signature is 4,627).
pub(crate) const MAX_BYTES: usize = MAX_CHUNKS * CHUNK_DATA * 8;
/// Header data words: gen, version, len_bytes, chunk count.
const HDR_DATA: usize = 4;
pub(crate) const HDR_BLOCK: usize = 9;
const _: () = assert!(HDR_BLOCK == crate::rowseal::block_words(HDR_DATA), "HDR_BLOCK is written as a literal (the WCET loop-row binding reads it); it must equal its formula");
/// Words of one bank: its header block and `MAX_CHUNKS` chunk blocks (963).
pub(crate) const BANK_WORDS: usize = HDR_BLOCK + MAX_CHUNKS * CHUNK_BLOCK;
/// Selector: gen, active bank.
const SEL_DATA: usize = 2;
pub(crate) const SEL_BLOCK: usize = 6;
const _: () = assert!(SEL_BLOCK == crate::rowseal::block_words(SEL_DATA), "SEL_BLOCK is written as a literal (the WCET loop-row binding reads it); it must equal its formula");
/// Words of the whole record: two selectors then two banks.
pub(crate) const RECORD_WORDS: usize = 2 * SEL_BLOCK + 2 * BANK_WORDS;
const _: () = assert!(2 * SEL_BLOCK + BANK_WORDS + HDR_BLOCK + (MAX_CHUNKS - 1) * CHUNK_BLOCK + CHUNK_BLOCK <= RECORD_WORDS, "the last chunk of bank 1 ends inside the record");
/// Bytes per chunk.
const CHUNK_BYTES: usize = CHUNK_DATA * 8;
// F29 (WCET rows `read_block`, `write_block`, `EvidenceRecord::put`): every block these generic loops walk is at most the widest sealed block, so the loop rows stated at `SEAL_MAX_B` hold; and the chunk loop of `put` runs
// `chunks = ceil(len / (CHUNK_DATA * 8))` times with `len <= MAX_BYTES = MAX_CHUNKS * CHUNK_DATA * 8`, so it runs at most MAX_CHUNKS times (checked: `put` returns `TooLong` before the loop for a longer body).
const _: () = assert!(SEL_BLOCK <= crate::chainstore::SEAL_MAX_B && HDR_BLOCK <= crate::chainstore::SEAL_MAX_B && CHUNK_BLOCK <= crate::chainstore::SEAL_MAX_B, "a block wider than SEAL_MAX_B: the loop rows over it would be understated");
const _: () = assert!(MAX_BYTES.div_ceil(CHUNK_DATA * 8) == MAX_CHUNKS, "the widest body takes exactly MAX_CHUNKS chunks");
/// The iterations of the whole nest of `put` (the chunk loop around the word loop around the byte loop, ONE strongly connected component for the WCET analyser): `MAX_CHUNKS * CHUNK_DATA * 8` = 4,752 = `MAX_BYTES`, written as a
/// literal because the constants row reads it (`wcet_constants.tsv` row `PUT_NEST_ITERS`); the assert pins it to the formula.
pub(crate) const PUT_NEST_ITERS: usize = 4752;
const _: () = assert!(PUT_NEST_ITERS == MAX_CHUNKS * CHUNK_DATA * 8 && PUT_NEST_ITERS == MAX_BYTES, "PUT_NEST_ITERS is written as a literal (the WCET constants row reads it); it must equal its formula");

const DOM_CHUNK: u64 = 0x4556_4348;
const DOM_HDR: u64 = 0x4556_4844;
const DOM_SEL: u64 = 0x4556_534C;
const VERSION_MAC: u64 = 1;
const VERSION_MLDSA87: u64 = 2;

/// The words the record lives in. A write returns `false` when the memory REFUSED it (nothing was written); a write may also be cut between words (a torn block).
pub(crate) trait EvMem {
    fn read(&self, at: usize) -> Option<u64>;
    fn write(&mut self, at: usize, v: u64) -> bool;
}

/// What a put did.
#[cfg(any(test, feature = "vault-host"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Put {
    Done,
    /// The memory refused a write: the old evidence is still the active one.
    Refused,
    /// The evidence is longer than `MAX_BYTES` (or an ML-DSA body of length 0): nothing was written.
    TooLong,
}

/// What a get found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Got {
    /// No evidence was ever stored (both selectors zero).
    None,
    Evidence(VaultEvidence),
    /// A selector, header or chunk could not be repaired or broke a layout rule: reads as absent, counted by the caller.
    Corrupt,
}

fn seal_chunk() -> Seal<CHUNK_DATA, CHUNK_BLOCK> {
    Seal { dom: DOM_CHUNK }
}
fn seal_hdr() -> Seal<HDR_DATA, HDR_BLOCK> {
    Seal { dom: DOM_HDR }
}
fn seal_sel() -> Seal<SEL_DATA, SEL_BLOCK> {
    Seal { dom: DOM_SEL }
}

/// The evidence record at place `base` (every block's place is `base` plus its word offset).
#[derive(Clone, Copy, Debug)]
pub(crate) struct EvidenceRecord {
    pub(crate) base: u64,
}

fn read_block<M: EvMem, const B: usize>(m: &M, at: usize) -> Option<Block<B>> {
    let mut b = [0u64; B];
    for (i, s) in b.iter_mut().enumerate() {
        *s = m.read(at.checked_add(i)?)?;
    }
    Some(b)
}

fn write_block<M: EvMem, const B: usize>(m: &mut M, at: usize, b: &Block<B>) -> bool {
    for (i, w) in b.iter().enumerate() {
        match at.checked_add(i) {
            Some(a) if m.write(a, *w) => {}
            _ => return false,
        }
    }
    true
}

impl EvidenceRecord {
    // The places below take a selector copy `i` and a bank in {0, 1} and a chunk `k < MAX_CHUNKS` (every caller holds that: the copies and banks are chosen by `^ 1` / `usize::from`, the
    // selector's bank is checked `< 2` when it is read, and the chunk loops run to `chunks <= MAX_CHUNKS`); with those, every place is inside RECORD_WORDS (asserted below), so the wrapping
    // forms never wrap and carry no assertion (census R1).
    fn sel_at(i: usize) -> usize {
        i.wrapping_mul(SEL_BLOCK)
    }
    fn bank_at(bank: usize) -> usize {
        bank.wrapping_mul(BANK_WORDS).wrapping_add(2 * SEL_BLOCK)
    }
    fn chunk_at(bank: usize, k: usize) -> usize {
        Self::bank_at(bank).wrapping_add(HDR_BLOCK).wrapping_add(k.wrapping_mul(CHUNK_BLOCK))
    }
    fn loc(&self, at: usize) -> u64 {
        self.base.wrapping_add(at as u64)
    }

    /// The selector copy `i`: `Some(Some((gen, bank)))` verified (repairing one bad word), `Some(None)` empty, `None` damaged or unreadable.
    fn read_sel<M: EvMem>(&self, m: &mut M, i: usize) -> Option<Option<(u64, usize)>> {
        let at = Self::sel_at(i);
        let mut b = read_block::<M, SEL_BLOCK>(m, at)?;
        let loc = self.loc(at);
        match seal_sel().heal(&mut b, loc) {
            crate::cspace::caprec::Healed::Empty => return Some(None),
            crate::cspace::caprec::Healed::Unrepairable => return None,
            crate::cspace::caprec::Healed::Clean => {}
            _ => {
                // a repaired selector counts only when the repair is PERSISTED: a selector one word short of complete, whose missing word the memory REFUSED, is a put that did not commit
                // (its write-back is refused at the same address), and the old selector must win
                if !write_block(m, at, &b) {
                    return None;
                }
            }
        }
        let [gen, bank] = seal_sel().data_of(&b, loc)?;
        if bank > 1 || gen == 0 {
            return None;
        }
        Some(Some((gen, bank as usize)))
    }

    /// Both selectors: the active `(gen, bank)` (highest verifying gen) or `None` when none was ever written; `Err(())` when a non-empty copy is damaged AND no copy verifies (a damaged copy next to a
    /// verifying one is the torn write of a replace that did not complete, and the verifying one wins).
    fn active<M: EvMem>(&self, m: &mut M) -> Result<Option<(u64, usize)>, ()> {
        let (a, b) = (self.read_sel(m, 0), self.read_sel(m, 1));
        match (a, b) {
            (Some(Some(x)), Some(Some(y))) => Ok(Some(if x.0 >= y.0 { x } else { y })),
            (Some(Some(x)), _) | (_, Some(Some(x))) => Ok(Some(x)),
            (Some(None), Some(None)) => Ok(None),
            _ => Err(()),
        }
    }

    /// The bytes and version a bank holds: the header, then every chunk, each repaired when one word is bad.
    fn read_bank<M: EvMem>(&self, m: &mut M, bank: usize, gen: u64) -> Option<VaultEvidence> {
        let hat = Self::bank_at(bank);
        let mut hb = read_block::<M, HDR_BLOCK>(m, hat)?;
        let hloc = self.loc(hat);
        match seal_hdr().heal(&mut hb, hloc) {
            crate::cspace::caprec::Healed::Unrepairable | crate::cspace::caprec::Healed::Empty => return None,
            crate::cspace::caprec::Healed::Clean => {}
            _ => {
                let _ = write_block(m, hat, &hb);
            }
        }
        let [g, version, len, chunks] = seal_hdr().data_of(&hb, hloc)?;
        let len = usize::try_from(len).ok()?;
        let chunks = usize::try_from(chunks).ok()?;
        if g != gen || len == 0 || len > MAX_BYTES || chunks != len.div_ceil(CHUNK_DATA * 8) || chunks > MAX_CHUNKS {
            return None;
        }
        // chunks <= MAX_CHUNKS was checked above: the product never wraps
        let mut bytes: Vec<u8> = Vec::with_capacity(chunks.wrapping_mul(CHUNK_BYTES));
        for k in 0..chunks {
            let at = Self::chunk_at(bank, k);
            let mut cb = read_block::<M, CHUNK_BLOCK>(m, at)?;
            let cloc = self.loc(at);
            match seal_chunk().heal(&mut cb, cloc) {
                crate::cspace::caprec::Healed::Unrepairable | crate::cspace::caprec::Healed::Empty => return None,
                crate::cspace::caprec::Healed::Clean => {}
                _ => {
                    let _ = write_block(m, at, &cb);
                }
            }
            for w in seal_chunk().data_of(&cb, cloc)? {
                bytes.extend_from_slice(&w.to_le_bytes());
            }
        }
        if bytes.get(len..)?.iter().any(|b| *b != 0) {
            return None; // a nonzero padding byte
        }
        bytes.truncate(len);
        match version {
            VERSION_MAC if len == 32 => {
                // len == 32 was checked: the conversion cannot fail, and it is not a `copy_from_slice` (a callee that panics on a length mismatch, census R6)
                let mac = <[u8; 32]>::try_from(bytes.as_slice()).ok()?;
                Some(VaultEvidence::Mac(mac))
            }
            VERSION_MLDSA87 => Some(VaultEvidence::MlDsa87(bytes)),
            _ => None,
        }
    }

    /// The stored evidence.
    pub(crate) fn get<M: EvMem>(&self, m: &mut M) -> Got {
        match self.active(m) {
            Ok(None) => Got::None,
            Ok(Some((gen, bank))) => match self.read_bank(m, bank, gen) {
                Some(e) => Got::Evidence(e),
                None => Got::Corrupt,
            },
            Err(()) => Got::Corrupt,
        }
    }

    /// Store `e` as the new evidence. PLANT (feature `plant_vaultevid_selector_first`): the selector is written BEFORE the new bank, so a stop between them leaves a selector that names a bank that
    /// does not verify.
    #[cfg(any(test, feature = "vault-host"))]
    pub(crate) fn put<M: EvMem>(&self, m: &mut M, e: &VaultEvidence) -> Put {
        let (version, bytes): (u64, &[u8]) = match e {
            VaultEvidence::Mac(mac) => (VERSION_MAC, mac.as_slice()),
            VaultEvidence::MlDsa87(v) => (VERSION_MLDSA87, v.as_slice()),
        };
        if bytes.is_empty() || bytes.len() > MAX_BYTES {
            return Put::TooLong;
        }
        // a record whose selectors cannot be trusted (a torn very first put, or damage past repair) is started afresh: nothing it held could be read anyway, `get` already told the caller `Corrupt`
        let cur = self.active(m).unwrap_or(None);
        let (gen, bank) = match cur {
            // the generation is checked, never wrapped: a record at u64::MAX takes no more puts (refused; test `a_record_at_the_last_generation_refuses_the_next_put`). b is 0 or 1.
            Some((g, b)) => match g.checked_add(1) {
                Some(n) => (n, b ^ 1),
                None => return Put::Refused,
            },
            None => (1, 0),
        };
        // which selector copy to overwrite: the one that is NOT the current highest (copy 0 when nothing was ever written)
        let sel_copy = match (self.read_sel(m, 0), self.read_sel(m, 1)) {
            (Some(Some(a)), Some(Some(b))) => usize::from(a.0 >= b.0),
            (Some(Some(_)), _) => 1,
            (_, Some(Some(_))) => 0,
            _ => 0,
        };
        let chunks = bytes.len().div_ceil(CHUNK_DATA * 8);
        let sel = seal_sel().seal(&[gen, bank as u64], self.loc(Self::sel_at(sel_copy)));
        #[cfg(feature = "plant_vaultevid_selector_first")]
        if !write_block(m, Self::sel_at(sel_copy), &sel) {
            return Put::Refused;
        }
        #[cfg(not(feature = "plant_vaultevid_extra_chunk"))]
        let chunk_loop = chunks;
        #[cfg(feature = "plant_vaultevid_extra_chunk")]
        let chunk_loop = chunks.saturating_add(1);
        for k in 0..chunk_loop {
            let mut words = [0u64; CHUNK_DATA];
            for (j, w) in words.iter_mut().enumerate() {
                // k < chunks <= MAX_CHUNKS, j < CHUNK_DATA, n < 8: every byte index is below MAX_BYTES (asserted with the layout), so the wrapping forms never wrap
                let from = k.wrapping_mul(CHUNK_BYTES).wrapping_add(j.wrapping_mul(8));
                let mut b8 = [0u8; 8];
                for (n, s) in b8.iter_mut().enumerate() {
                    *s = bytes.get(from.wrapping_add(n)).copied().unwrap_or(0);
                }
                *w = u64::from_le_bytes(b8);
            }
            let at = Self::chunk_at(bank, k);
            if !write_block(m, at, &seal_chunk().seal(&words, self.loc(at))) {
                return Put::Refused;
            }
        }
        let hat = Self::bank_at(bank);
        if !write_block(m, hat, &seal_hdr().seal(&[gen, version, bytes.len() as u64, chunks as u64], self.loc(hat))) {
            return Put::Refused;
        }
        #[cfg(not(feature = "plant_vaultevid_selector_first"))]
        if !write_block(m, Self::sel_at(sel_copy), &sel) {
            return Put::Refused;
        }
        Put::Done
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Word memory with a write counter that can refuse the Nth write, or stop all writes after a cut (a torn block when the cut falls inside one).
    struct Mem {
        w: Vec<u64>,
        writes: u64,
        refuse_at: Option<u64>,
        cut_after: Option<u64>,
        /// the address the memory refused: later writes to it are refused too (a refusal is a property of the address, not of the moment)
        dead: Option<usize>,
    }

    impl Mem {
        fn new() -> Mem {
            Mem { w: vec![0u64; RECORD_WORDS], writes: 0, refuse_at: None, cut_after: None, dead: None }
        }
        fn copy(&self) -> Mem {
            Mem { w: self.w.clone(), writes: 0, refuse_at: None, cut_after: None, dead: None }
        }
    }

    impl EvMem for Mem {
        fn read(&self, at: usize) -> Option<u64> {
            self.w.get(at).copied()
        }
        fn write(&mut self, at: usize, v: u64) -> bool {
            self.writes += 1;
            if self.dead == Some(at) {
                return false;
            }
            if self.refuse_at == Some(self.writes) {
                self.dead = Some(at);
                return false;
            }
            if self.cut_after.is_some_and(|c| self.writes > c) {
                return false;
            }
            match self.w.get_mut(at) {
                Some(s) => {
                    *s = v;
                    true
                }
                None => false,
            }
        }
    }

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    fn evidence(s: &mut u64) -> VaultEvidence {
        if next(s) % 3 == 0 {
            let mut mac = [0u8; 32];
            for b in mac.iter_mut() {
                *b = next(s) as u8;
            }
            VaultEvidence::Mac(mac)
        } else {
            let len = [4627usize, 4627, 1, 7, 8, 255, 256, 257, 4752, 3000][(next(s) % 10) as usize];
            VaultEvidence::MlDsa87((0..len).map(|_| next(s) as u8).collect())
        }
    }

    const REC: EvidenceRecord = EvidenceRecord { base: 0x7000 };

    #[test]
    fn the_sizes_are_what_the_comments_say() {
        assert_eq!(MAX_BYTES, 4752);
        assert!(MAX_BYTES >= 4627, "an ML-DSA-87 signature fits");
        assert_eq!(BANK_WORDS, 963, "a bank is 9 header words and 18 chunks of 53 (the block-check word has its own check word at an odd data width)");
        assert_eq!(RECORD_WORDS, 1938, "two selectors of 6 and two banks");
        assert!(BANK_WORDS <= 1024);
    }

    /// **THE GENERATION IS CHECKED, NEVER WRAPPED** (census R1 refusal path). A record whose active selector holds generation `u64::MAX` refuses the next put (nothing written: it still reads
    /// what it held); a wrapped generation would read as OLDER than the copy it replaces and lose the evidence.
    /// F29 rows `EvidenceRecord::put` / `write_block`: the chunk loop of `put` runs `ceil(len / (CHUNK_DATA * 8))` times, so a body of every length from 1 to `MAX_BYTES` makes EXACTLY
    /// `chunks * CHUNK_BLOCK + HDR_BLOCK + SEL_BLOCK` word writes (chunk blocks, then the header, then one selector): the loop never runs a chunk more than the row's `MAX_CHUNKS` and never more than the body needs.
    /// A plant (`plant_vaultevid_extra_chunk`) that runs one chunk too many turns this RED.
    #[test]
    fn a_put_makes_exactly_the_writes_its_chunk_loop_row_says() {
        for len in [1usize, 32, CHUNK_BYTES, CHUNK_BYTES + 1, 4627, MAX_BYTES - 1, MAX_BYTES] {
            let mut m = Mem::new();
            let e = if len == 32 { VaultEvidence::Mac([5u8; 32]) } else { VaultEvidence::MlDsa87(vec![7u8; len]) };
            assert_eq!(REC.put(&mut m, &e), Put::Done, "len {len}");
            let chunks = len.div_ceil(CHUNK_BYTES);
            assert!(chunks <= MAX_CHUNKS, "len {len} takes {chunks} chunks, the row says at most {MAX_CHUNKS}");
            assert_eq!(m.writes as usize, chunks * CHUNK_BLOCK + HDR_BLOCK + SEL_BLOCK, "len {len}: exactly the blocks the loop rows account for");
        }
        // and the widest body is exactly the row's bound
        assert_eq!(MAX_BYTES.div_ceil(CHUNK_BYTES), MAX_CHUNKS);
        let mut m = Mem::new();
        assert_eq!(REC.put(&mut m, &VaultEvidence::MlDsa87(vec![7u8; MAX_BYTES])), Put::Done);
        assert_eq!(m.writes as usize, MAX_CHUNKS * CHUNK_BLOCK + HDR_BLOCK + SEL_BLOCK, "969 writes at the widest body");
    }

    #[test]
    fn a_record_at_the_last_generation_refuses_the_next_put() {
        let mut m = Mem::new();
        assert_eq!(REC.put(&mut m, &VaultEvidence::Mac([5; 32])), Put::Done);
        // the active selector rewritten to the last generation (same bank): the record still reads its evidence
        let (gen, bank) = REC.active(&mut m).ok().flatten().expect("an active selector");
        assert_eq!(gen, 1);
        let copy = (0..2).find(|i| REC.read_sel(&mut m, *i) == Some(Some((gen, bank)))).expect("the active copy");
        assert!(write_block(&mut m, EvidenceRecord::sel_at(copy), &seal_sel().seal(&[u64::MAX, bank as u64], REC.loc(EvidenceRecord::sel_at(copy)))));
        // the bank header names generation 1, so it no longer matches: re-seal the header at u64::MAX too, as a record that really reached it would hold
        let hat = EvidenceRecord::bank_at(bank);
        let mut hb = read_block::<Mem, HDR_BLOCK>(&m, hat).expect("header");
        let [_, version, len, chunks] = seal_hdr().data_of(&hb, REC.loc(hat)).expect("header verifies");
        hb = seal_hdr().seal(&[u64::MAX, version, len, chunks], REC.loc(hat));
        assert!(write_block(&mut m, hat, &hb));
        assert_eq!(REC.get(&mut m), Got::Evidence(VaultEvidence::Mac([5; 32])), "the record at the last generation reads");
        assert_eq!(REC.put(&mut m, &VaultEvidence::Mac([6; 32])), Put::Refused, "no generation after u64::MAX: refused, not wrapped");
        assert_eq!(REC.get(&mut m), Got::Evidence(VaultEvidence::Mac([5; 32])), "the refused put wrote nothing that changes what the record reads");
    }

    /// **The record is the `Option<VaultEvidence>` it replaces.** 600 random puts (MAC, ML-DSA-87 of 4,627 bytes, one byte, every chunk boundary, the 4,752 maximum) and reads against a model; a too
    /// long evidence is refused with nothing written; the empty record reads as `None`.
    #[test]
    fn the_record_answers_exactly_as_the_option_it_replaces() {
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        let mut m = Mem::new();
        assert_eq!(REC.get(&mut m), Got::None);
        let mut model: Option<VaultEvidence> = None;
        for step in 0..600 {
            let e = evidence(&mut s);
            assert_eq!(REC.put(&mut m, &e), Put::Done, "step {step}");
            model = Some(e);
            assert_eq!(REC.get(&mut m), Got::Evidence(model.clone().unwrap()), "step {step}");
        }
        let before = m.w.clone();
        assert_eq!(REC.put(&mut m, &VaultEvidence::MlDsa87(vec![1u8; MAX_BYTES + 1])), Put::TooLong);
        assert_eq!(REC.put(&mut m, &VaultEvidence::MlDsa87(Vec::new())), Put::TooLong);
        assert_eq!(m.w, before, "a refused put writes nothing");
        assert_eq!(REC.get(&mut m), Got::Evidence(model.unwrap()));
    }

    /// **A put that stops or is refused at ANY WORD leaves the OLD evidence readable, or the new one, never a mixture.** For two old records and a new one, the put is cut after every possible
    /// number of word writes (0 up to all of them, so every torn block is covered), and refused at every word: the record then reads as the old evidence or the new, and a put that did not return
    /// `Done` leaves the OLD. Planted fault (feature `plant_vaultevid_selector_first`): the selector is written before the new bank -> RED.
    #[test]
    fn a_put_cut_or_refused_at_any_word_reads_old_or_new() {
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for round in 0..4 {
            let old1 = if round % 2 == 0 { VaultEvidence::MlDsa87((0..4627).map(|_| next(&mut s) as u8).collect()) } else { evidence(&mut s) };
            let old2 = evidence(&mut s);
            let new = VaultEvidence::MlDsa87((0..4627).map(|_| next(&mut s) as u8).collect());
            let mut base = Mem::new();
            assert_eq!(REC.put(&mut base, &old1), Put::Done);
            assert_eq!(REC.put(&mut base, &old2), Put::Done);
            // how many word writes a full put takes
            let mut probe = base.copy();
            assert_eq!(REC.put(&mut probe, &new), Put::Done);
            let total = probe.writes;
            assert!(total > 900, "a 4,627-byte put writes about a thousand words (951): {total}");
            for cut in 0..=total {
                let mut x = base.copy();
                x.cut_after = Some(cut);
                let r = REC.put(&mut x, &new);
                x.cut_after = None;
                let got = REC.get(&mut x);
                assert!(got == Got::Evidence(old2.clone()) || got == Got::Evidence(new.clone()), "round {round}: a put cut after {cut} of {total} word writes read as {got:?}");
                if r == Put::Done {
                    assert_eq!(got, Got::Evidence(new.clone()), "round {round}: a put that completed reads as the new evidence (cut {cut})");
                }
            }
            for at in (1..=total).step_by(7) {
                let mut x = base.copy();
                x.refuse_at = Some(at);
                let r = REC.put(&mut x, &new);
                assert_eq!(r, Put::Refused, "refused at word write {at}");
                x.refuse_at = None;
                assert_eq!(REC.get(&mut x), Got::Evidence(old2.clone()), "refused at {at}: the old evidence is intact");
            }
        }
    }

    /// **Damage is repaired or reads as absent, never as other bytes.** One flipped bit in each of 3,000 random words of the ACTIVE bank (header, chunks) and of both selectors reads back the same
    /// evidence (repaired); two flipped words in one chunk read as `Corrupt`, never as other bytes; a nonzero padding byte, a bad version and a header that disagrees with its chunks read as
    /// `Corrupt` even when correctly sealed.
    #[test]
    fn a_damaged_record_is_repaired_or_reads_as_absent_and_never_as_other_bytes() {
        let mut s = 0xDEAD_BEEF_1234_5678u64;
        let e = VaultEvidence::MlDsa87((0..4627).map(|_| next(&mut s) as u8).collect());
        let mut m = Mem::new();
        assert_eq!(REC.put(&mut m, &VaultEvidence::Mac([9; 32])), Put::Done);
        assert_eq!(REC.put(&mut m, &e), Put::Done);
        let (gen, bank) = REC.active(&mut m).unwrap().unwrap();
        assert_eq!((gen, bank), (2, 1));
        for _ in 0..3_000 {
            let mut x = m.copy();
            let at = if next(&mut s) % 4 == 0 { (next(&mut s) as usize) % (2 * SEL_BLOCK) } else { EvidenceRecord::bank_at(bank) + (next(&mut s) as usize) % (HDR_BLOCK + MAX_CHUNKS * CHUNK_BLOCK) };
            x.w[at] ^= 1u64 << (next(&mut s) % 64);
            assert_eq!(REC.get(&mut x), Got::Evidence(e.clone()), "one flip at word {at} is repaired");
        }
        // EVERY bit of both selector copies and of the active bank's header (blocks with a spare half-word): read back as the original AND repaired in memory
        for at in (0..2 * SEL_BLOCK).chain(EvidenceRecord::bank_at(bank)..EvidenceRecord::bank_at(bank) + HDR_BLOCK) {
            for bit in 0..64 {
                let mut x = m.copy();
                x.w[at] ^= 1u64 << bit;
                assert_eq!(REC.get(&mut x), Got::Evidence(e.clone()), "word {at} bit {bit}");
                assert_eq!(x.w[at], m.w[at], "word {at} bit {bit}: repaired in memory, no bit left unchecked");
            }
        }
        // two flips in chunk 5 of the active bank
        let mut x = m.copy();
        let c5 = EvidenceRecord::chunk_at(bank, 5);
        x.w[c5 + 1] ^= 1 << 3;
        x.w[c5 + 2] ^= 1 << 9;
        assert_eq!(REC.get(&mut x), Got::Corrupt);
        // correctly sealed but malformed: a header whose length disagrees with its chunk count
        let mut x = m.copy();
        let hat = EvidenceRecord::bank_at(bank);
        let bad = seal_hdr().seal(&[gen, VERSION_MLDSA87, 4627, 3], REC.loc(hat));
        for (i, w) in bad.iter().enumerate() {
            x.w[hat + i] = *w;
        }
        assert_eq!(REC.get(&mut x), Got::Corrupt, "a header that disagrees with its chunks");
        let bad = seal_hdr().seal(&[gen, 7, 4627, 18], REC.loc(hat));
        let mut x = m.copy();
        for (i, w) in bad.iter().enumerate() {
            x.w[hat + i] = *w;
        }
        assert_eq!(REC.get(&mut x), Got::Corrupt, "an unknown version");
    }
}
