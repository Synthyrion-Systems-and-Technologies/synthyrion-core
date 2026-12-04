// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — copy-on-write versioned block store (`synthyrion_cowstore`).
//!
//! The crash-safe, snapshot-capable **core of the SYNTHYRION-native filesystem**. A write NEVER mutates a block in
//! place: [`CowStore::overwrite`] produces a *new* [`Version`] that **shares every untouched block** with its
//! parent (structural sharing) and allocates fresh blocks ONLY for the changed region. The parent version is
//! left completely intact — that is a free snapshot. Blocks are reference-counted, so a shared block is freed
//! exactly when its last version is released.
//!
//! This is **filesystem copy-on-write** (as in ZFS/btrfs/APFS) — the storage technique — *not* Rust's `Cow`
//! smart pointer (clone-on-write), which is an unrelated language feature. Pure, safe Rust
//! (`#![forbid(unsafe_code)]`); no hardware, no I/O — the block *placement* on a device is the driver's job,
//! and physical migration by access pattern is the storage-refinery's; this crate is the versioning core.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::boxed::Box;

pub use synthyrion_caps::{AllowAll, DenyAll, GateOp, RightsGate, WriteGate};

/// Maximum materialized file size — bounds a sparse write at an absurd offset (OOM defence).
pub const MAX_FILE_BYTES: usize = 256 * 1024 * 1024;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// Bytes per block. Small so tests exercise multi-block files; a real volume uses 4 KiB.
pub const BLOCK_SIZE: usize = 8;

/// A block's stable identity within one store.
pub type BlockId = u64;

/// A stored block: its bytes and how many versions currently reference it.
struct Block {
    data: Vec<u8>,
    refs: u32,
}

/// A point-in-time version of a file: the ordered block ids that make it up, plus the logical byte length
/// (the last block may be partial). A `Version` is just names — it holds no bytes and copying it copies no
/// data; every block it names is owned (ref-counted) in the [`CowStore`] until [`CowStore::release`]d.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Version {
    blocks: Vec<BlockId>,
    len: u64,
}

impl Version {
    /// Logical length in bytes.
    pub fn len(&self) -> u64 {
        self.len
    }
    /// Whether the file is empty.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    /// The block ids backing this version (in order) — for inspection/tests.
    pub fn block_ids(&self) -> &[BlockId] {
        &self.blocks
    }
}

/// Why a write was refused. Returned by [`CowStore::try_overwrite`], which is the shape that can say so;
/// [`CowStore::overwrite`] can only hand back a version and so cannot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CowRefused {
    /// `offset + len` overflowed `usize`, or ran past [`MAX_FILE_BYTES`]. Materializing the write would
    /// have demanded a multi-gigabyte sparse allocation.
    WriteTooLarge { offset: usize, len: usize },
    /// The store's [`WriteGate`] refused the overwrite (P1431).
    Denied,
}

/// A copy-on-write block store: a ref-counted pool of content blocks plus the operations that build new
/// versions from old ones by sharing.
pub struct CowStore {
    blocks: BTreeMap<BlockId, Block>,
    next: BlockId,
    /// Consulted before every overwrite. `None` = the unprotected in-memory store.
    gate: Option<Box<dyn WriteGate>>,
}

impl Default for CowStore {
    fn default() -> Self {
        Self::new()
    }
}

impl CowStore {
    /// An empty store.
    pub fn new() -> Self {
        Self { blocks: BTreeMap::new(), next: 1, gate: None }
    }

    /// A store whose every overwrite asks `gate` first; there is no overwrite that skips it.
    pub fn with_gate(gate: Box<dyn WriteGate>) -> Self {
        Self { blocks: BTreeMap::new(), next: 1, gate: Some(gate) }
    }

    /// Number of distinct blocks currently live — the sharing metric (fewer than the naive sum of all
    /// versions' block counts exactly because unchanged blocks are shared).
    pub fn live_blocks(&self) -> usize {
        self.blocks.len()
    }

    fn alloc(&mut self, data: Vec<u8>) -> BlockId {
        let id = self.next;
        self.next += 1;
        self.blocks.insert(id, Block { data, refs: 1 });
        id
    }

    fn incref(&mut self, id: BlockId) {
        if let Some(b) = self.blocks.get_mut(&id) {
            b.refs += 1;
        }
    }

    fn decref(&mut self, id: BlockId) {
        if let Some(b) = self.blocks.get_mut(&id) {
            b.refs -= 1;
            if b.refs == 0 {
                self.blocks.remove(&id);
            }
        }
    }

    /// Store `data` as a brand-new version with no parent. Each `BLOCK_SIZE` chunk becomes one fresh block.
    pub fn create(&mut self, data: &[u8]) -> Version {
        let mut blocks = Vec::new();
        for chunk in data.chunks(BLOCK_SIZE) {
            blocks.push(self.alloc(chunk.to_vec()));
        }
        Version { blocks, len: data.len() as u64 }
    }

    /// Reassemble a version's bytes.
    pub fn read(&self, v: &Version) -> Vec<u8> {
        let mut out = Vec::new();
        for &id in &v.blocks {
            if let Some(b) = self.blocks.get(&id) {
                out.extend_from_slice(&b.data);
            }
        }
        out.truncate(v.len as usize);
        out
    }

    /// **Copy-on-write overwrite.** Produce a NEW version of `parent` with `data` written at `offset`,
    /// extending the file if the write runs past the end. Every block whose bytes are unchanged from the
    /// parent is SHARED (ref-counted, never copied); only blocks that actually differ are allocated fresh.
    /// `parent` is untouched — it remains a valid, independent snapshot.
    ///
    /// **On a refused write this returns a fresh, fully-owned hold on the parent's content** — the
    /// caller may [`release`](Self::release) what it gets back exactly as it would release a successful
    /// result, because the returned handle carries its own reference to every block. Callers that need to
    /// know a write was refused rather than performed must use [`try_overwrite`](Self::try_overwrite):
    /// this signature has no way to say it, and a refusal indistinguishable from success is a state
    /// nothing downstream can act on.
    pub fn overwrite(&mut self, parent: &Version, offset: usize, data: &[u8]) -> Version {
        self.try_overwrite(parent, offset, data).unwrap_or_else(|_| {
            // THE BUG THIS REPLACES: the refusal used to `return parent.clone()` — the parent's block ids
            // with NO reference taken on them. The caller then held a version it did not own, and one
            // `release` on it freed blocks the parent still named. `synthyrion_fs::write` does exactly that
            // sequence (overwrite, then release the old handle), so a single oversized write emptied the
            // file it refused to change. `retain` takes the references the clone always implied.
            self.retain(parent);
            parent.clone()
        })
    }

    /// [`overwrite`](Self::overwrite), but the refusal is a value rather than a look-alike version.
    ///
    /// `Err` means **nothing happened at all**: no block was allocated, no reference taken, no handle
    /// produced. There is therefore no unowned version in existence to mis-release — the refusal path
    /// cannot leak or over-free because it does not hand anything back.
    pub fn try_overwrite(
        &mut self,
        parent: &Version,
        offset: usize,
        data: &[u8],
    ) -> Result<Version, CowRefused> {
        if let Some(g) = &self.gate {
            if !g.permit(GateOp::CowOverwrite) {
                return Err(CowRefused::Denied);
            }
        }
        // Materialize the new content (parent bytes with the write applied), then rebuild block-by-block,
        // sharing any block byte-identical to the parent's block at the same index. Sharing by content
        // equality is sound (the blocks *are* identical) and naturally handles partial tail blocks.
        let mut bytes = self.read(parent);
        // Guard the caller-supplied offset: a huge value would overflow the add or force a multi-GB/TB
        // sparse allocation (OOM). Reject such a write rather than crash.
        let end = match offset.checked_add(data.len()) {
            Some(e) if e <= MAX_FILE_BYTES => e,
            _ => return Err(CowRefused::WriteTooLarge { offset, len: data.len() }),
        };
        if bytes.len() < end {
            bytes.resize(end, 0);
        }
        bytes[offset..end].copy_from_slice(data);

        let mut blocks = Vec::new();
        for (i, chunk) in bytes.chunks(BLOCK_SIZE).enumerate() {
            let shareable = parent.blocks.get(i).copied().filter(|pid| {
                self.blocks.get(pid).map(|b| b.data.as_slice() == chunk).unwrap_or(false)
            });
            match shareable {
                Some(pid) => {
                    self.incref(pid);
                    blocks.push(pid);
                }
                None => blocks.push(self.alloc(chunk.to_vec())),
            }
        }
        Ok(Version { blocks, len: bytes.len() as u64 })
    }

    /// Add a reference to every block of `v` — call when a second holder starts using the same version.
    pub fn retain(&mut self, v: &Version) {
        for &id in &v.blocks {
            self.incref(id);
        }
    }

    /// Drop a version: release its hold on each block, freeing any block whose last reference this was.
    /// Shared blocks survive as long as another live version still names them.
    ///
    /// Takes the `Version` **by value** (move-once): a released handle is consumed, so the same handle cannot
    /// be released twice — the double-`release` that would over-decref a *shared* block (silently corrupting
    /// another live version's data) is now a compile error. A second, independent hold on the same version
    /// must be obtained explicitly via [`retain`](Self::retain), and each such hold is released separately.
    pub fn release(&mut self, v: Version) {
        for &id in &v.blocks {
            self.decref(id);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cow_shares_unchanged_blocks_and_snapshots_isolate() {
        let mut s = CowStore::new();
        // 32 bytes at BLOCK_SIZE 8 => 4 blocks
        let base = s.create(b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD");
        assert_eq!(s.live_blocks(), 4);
        assert_eq!(s.read(&base), b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD");

        // overwrite ONLY the 2nd block (offset 8, 8 bytes)
        let v2 = s.overwrite(&base, 8, b"XXXXXXXX");
        // blocks 0,2,3 are shared with base; only block 1 is new => 4 + 1 = 5 live blocks (not 8)
        assert_eq!(s.live_blocks(), 5);
        // snapshot isolation: base is untouched
        assert_eq!(s.read(&base), b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD");
        // the new version has the edit, everything else identical
        assert_eq!(s.read(&v2), b"AAAAAAAAXXXXXXXXCCCCCCCCDDDDDDDD");

        // releasing v2 frees ONLY its unique block; the shared ones stay (base still holds them)
        s.release(v2);
        assert_eq!(s.live_blocks(), 4);
        assert_eq!(s.read(&base), b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD");
        // releasing base frees the rest — every block freed exactly once
        s.release(base);
        assert_eq!(s.live_blocks(), 0);
    }

    #[test]
    fn rewriting_identical_content_allocates_nothing_new() {
        let mut s = CowStore::new();
        let base = s.create(b"HELLOWORLD"); // 10 bytes -> 2 blocks (8 + 2)
        assert_eq!(s.live_blocks(), 2);
        // overwrite with the SAME bytes -> every block shareable -> no new allocation
        let v2 = s.overwrite(&base, 0, b"HELLOWORLD");
        assert_eq!(s.live_blocks(), 2);
        assert_eq!(s.read(&v2), b"HELLOWORLD");
        assert_eq!(s.read(&base), b"HELLOWORLD");
    }

    #[test]
    fn overwrite_past_end_extends_and_shares_the_prefix() {
        let mut s = CowStore::new();
        let base = s.create(b"AAAAAAAA"); // 1 block
        assert_eq!(s.live_blocks(), 1);
        // append past the end: prefix block 0 stays identical (shared), a new tail block is allocated
        let v2 = s.overwrite(&base, 8, b"BBBB");
        assert_eq!(s.live_blocks(), 2); // shared block 0 + new block 1
        assert_eq!(s.read(&v2), b"AAAAAAAABBBB");
        assert_eq!(s.read(&base), b"AAAAAAAA"); // parent length + content unchanged
    }

    /// WD-24.2. The refusal was already asserted elsewhere; what was never asserted is that the handle
    /// it hands back is one the caller may actually RELEASE. It was not: `overwrite` returned
    /// `parent.clone()` — the parent's block ids with no reference taken — so one `release` on the
    /// refused handle freed blocks the parent still named.
    ///
    /// Every assertion below is on `CowStore`, which owns the ref counts, and the mutation under test is
    /// `release(&mut self, ..)`. Nothing here is discharged for free by the borrow checker: `release`
    /// really can free the parent's blocks, and before the fix it did.
    #[test]
    fn releasing_a_refused_handle_leaves_the_parent_whole() {
        const BASE: &[u8] = b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD"; // 4 blocks at BLOCK_SIZE 8
        let mut s = CowStore::new();
        let parent = s.create(BASE);
        let live_before = s.live_blocks();
        let refs_before: Vec<u32> =
            parent.block_ids().iter().map(|id| s.blocks[id].refs).collect();
        assert_eq!(refs_before, vec![1, 1, 1, 1], "the fixture: the parent is the sole holder");

        let refused = s.overwrite(&parent, usize::MAX, b"x");

        // CLAIM 1 — it refused: the write did not land.
        assert_eq!(s.read(&refused), BASE, "the refused write must not have changed the content");

        // ...and the handle it gave back is OWNED, which is the thing that was missing. A clone of the
        // parent's names with no reference behind them is not a handle, it is a dangling one.
        let refs_after: Vec<u32> = parent.block_ids().iter().map(|id| s.blocks[id].refs).collect();
        assert_eq!(
            refs_after,
            vec![2, 2, 2, 2],
            "the refusal handed back a version without taking a reference for it"
        );

        // CLAIM 2 — and it is SAFE. Releasing what the refusal returned must leave the parent whole.
        s.release(refused);
        assert_eq!(s.live_blocks(), live_before, "releasing a refused handle freed live blocks");
        assert_eq!(s.read(&parent), BASE, "the parent's bytes did not survive the refusal");
        let refs_end: Vec<u32> = parent.block_ids().iter().map(|id| s.blocks[id].refs).collect();
        assert_eq!(refs_end, refs_before, "the refusal + release was not reference-neutral");

        // NON-VACUITY: the parent is still a working handle afterwards, not merely present.
        s.release(parent);
        assert_eq!(s.live_blocks(), 0, "and every block is still freed exactly once at the end");
    }

    /// The sequence `synthyrion_fs::write` actually performs — overwrite, then release the OLD handle — is the
    /// one that lost the file. It is pinned here, in the crate that owns the ref counts, so a future
    /// change to `overwrite`'s refusal path fails at this crate rather than at its consumer.
    #[test]
    fn the_overwrite_then_release_old_sequence_survives_a_refused_write() {
        const BASE: &[u8] = b"AAAAAAAABBBBBBBBCCCCCCCCDDDDDDDD";
        let mut s = CowStore::new();
        let old = s.create(BASE);

        let new = s.overwrite(&old, usize::MAX, b"x"); // refused
        s.release(old); // the caller drops its hold on the previous version, as synthyrion_fs does
        assert_eq!(s.read(&new), BASE, "a refused write emptied the file it refused to change");
        assert_eq!(s.live_blocks(), 4, "the file's blocks were freed out from under it");

        s.release(new);
        assert_eq!(s.live_blocks(), 0);
    }

    /// `try_overwrite` is the shape that can SAY it refused. `overwrite` cannot — a caller reading only
    /// its return value sees a version whose bytes are the parent's, which is also what a successful
    /// no-op write returns.
    #[test]
    fn try_overwrite_names_the_refusal_and_hands_back_nothing_to_mis_release() {
        let mut s = CowStore::new();
        let parent = s.create(b"AAAAAAAA");
        let live = s.live_blocks();
        let refs = s.blocks[&parent.block_ids()[0]].refs;

        assert_eq!(
            s.try_overwrite(&parent, usize::MAX, b"x"),
            Err(CowRefused::WriteTooLarge { offset: usize::MAX, len: 1 }),
            "the refusal must be a value, not a look-alike version"
        );
        assert_eq!(
            s.try_overwrite(&parent, MAX_FILE_BYTES, b"x"),
            Err(CowRefused::WriteTooLarge { offset: MAX_FILE_BYTES, len: 1 }),
            "one byte past the cap is past the cap"
        );

        // Err means NOTHING happened: no allocation, and no reference taken that anyone must give back.
        assert_eq!(s.live_blocks(), live, "a refused write allocated a block");
        assert_eq!(s.blocks[&parent.block_ids()[0]].refs, refs, "a refused write took a reference");

        // NON-VACUITY: a write that fits still succeeds through the same door.
        let ok = s.try_overwrite(&parent, 0, b"B").expect("an in-bounds write must not be refused");
        assert_eq!(s.read(&ok), b"BAAAAAAA");
    }

    #[test]
    fn empty_and_single_version_lifecycle() {
        let mut s = CowStore::new();
        let empty = s.create(b"");
        assert!(empty.is_empty());
        assert_eq!(s.read(&empty), b"");
        assert_eq!(s.live_blocks(), 0);
        let v = s.create(b"data");
        assert_eq!(v.len(), 4);
        assert_eq!(v.block_ids().len(), 1);
        s.release(v);
        assert_eq!(s.live_blocks(), 0);
    }

    /// P1431: a gated store refuses the overwrite, allocates nothing, and hands back an OWNED hold on the
    /// parent (the same refusal contract as an oversized write), so the caller can release it safely.
    #[test]
    fn a_gated_store_refuses_overwrite_and_stays_reference_neutral() {
        let mut open = CowStore::new();
        let p = open.create(b"AAAAAAAA");
        assert!(open.try_overwrite(&p, 0, b"B").is_ok(), "control: the same write passes an open store");

        let mut s = CowStore::with_gate(Box::new(DenyAll));
        let parent = s.create(b"AAAAAAAABBBBBBBB");
        let live = s.live_blocks();
        assert_eq!(s.try_overwrite(&parent, 0, b"X"), Err(CowRefused::Denied));
        assert_eq!(s.live_blocks(), live, "a refused overwrite allocated");
        let handed_back = s.overwrite(&parent, 0, b"X");
        assert_eq!(s.read(&handed_back), b"AAAAAAAABBBBBBBB");
        s.release(handed_back);
        assert_eq!(s.read(&parent), b"AAAAAAAABBBBBBBB", "releasing the refusal handle freed the parent's blocks");
    }
}
