// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRIONFS on-disk format v1 -- constants, byte codecs, the superblock. Specification:
//! `docs/SYNTHYRIONFS_ONDISK_FORMAT.md` (this file is its executable form; the doc and the code are checked
//! against each other by the tests at the bottom of this file).
//!
//! Everything here is pure byte shuffling with explicit little-endian offsets: no `unsafe`, no `repr(C)`
//! casts, no device access. A block that fails to decode is `Corrupt`, never a panic.

use alloc::vec::Vec;

use synthyrion_crypto::sha512::sha512;

/// Bytes per filesystem block (8 sectors of 512 or 1 sector of 4096).
pub const BLOCK_SIZE: usize = 4096;
/// Filesystem magic, first 8 bytes of a superblock.
pub const MAGIC: [u8; 8] = *b"SYNTFS\0\x01";
/// On-disk format version.
pub const VERSION: u32 = 1;
/// Integrity algorithm tag stored in the superblock. SHA-512 is the project crypto floor (a post-quantum
/// preimage level: Grover leaves ~256 bits). The same digest is the block's IDENTITY (the pointer to it)
/// and its INTEGRITY check, so there is no separate non-cryptographic checksum anywhere on disk.
pub const HASH_TAG: [u8; 8] = *b"SHA512\0\0";
/// The two superblock slots are blocks 0 and 1; the commit generation's parity chooses the slot.
pub const SB_SLOTS: u64 = 2;
/// Domain separator for the superblock seal (so a seal cannot be replayed as any other SHA-512 use).
pub const SB_DOMAIN: &[u8] = b"SYNTFS-SB-v1\0";
/// Domain separator for the free-space-map hash.
pub const BITMAP_DOMAIN: &[u8] = b"SYNTFS-BM-v1\0";
/// Bytes of the superblock that are sealed (the seal is the 64 bytes that follow).
pub const SB_SEALED: usize = 448;
/// A superblock occupies exactly one 512-byte sector (the unit a disk writes atomically).
pub const SB_BYTES: usize = 512;
/// Reserved object ids.
pub const OBJ_ROOT_DIR: u64 = 1;
/// The bad-block list file (little-endian u64 block numbers, back to back).
pub const OBJ_BADBLOCKS: u64 = 2;
/// First id handed to ordinary objects.
pub const OBJ_FIRST_USER: u64 = 16;
/// Key index of an object's inode record (data blocks use their block index, so this sorts last).
pub const IDX_INODE: u64 = u64::MAX;
/// Maximum number of snapshots (one table block).
pub const MAX_SNAPSHOTS: usize = 32;
/// Bytes in a snapshot label.
pub const LABEL_BYTES: usize = 16;

/// Leaf node capacity: (4096 - 16) / 112.
pub const LEAF_CAP: usize = 36;
/// Internal node capacity: (4096 - 16) / 96.
pub const INT_CAP: usize = 42;

/// Why an operation failed. Deliberately one small enum: every failure is a NAMED, auditable outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsErr {
    /// The device refused a read or write at this block.
    Io(u64),
    /// A block read back does not match the SHA-512 its parent (or the superblock) recorded for it, or does
    /// not decode. The block number is reported so a scrub can retire / heal it.
    Corrupt(u64),
    /// No free block.
    NoSpace,
    /// Object, name or snapshot does not exist.
    NotFound,
    /// The name already exists.
    Exists,
    /// Operation needs a directory and the object is not one.
    NotDir,
    /// Operation needs a regular file and the object is a directory.
    IsDir,
    /// Name is empty, contains `/` or NUL, or is longer than 255 bytes.
    BadName,
    /// Directory is not empty.
    NotEmpty,
    /// The device is too small, the sector size does not divide the block size, or similar.
    BadGeometry,
    /// Neither superblock slot holds a valid, sealed superblock.
    NoSuperblock,
    /// A snapshot table is full ([`MAX_SNAPSHOTS`]).
    TooManySnapshots,
    /// The presented capability does not carry the required right (or is forged / revoked).
    Denied,
    /// File offset / length arithmetic overflowed the supported range.
    TooLarge,
}

/// Pointer to a block: where it is, which transaction generation wrote it, and the SHA-512 of its 4096
/// bytes. A pointer is how every on-disk structure names another, so integrity is verified top-down from
/// the superblock: a flipped bit anywhere changes a hash the parent holds. `lba == 0` is the null pointer
/// (block 0 is a superblock slot, never data).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlockPtr {
    pub lba: u64,
    pub birth: u64,
    pub hash: [u8; 64],
}

/// Bytes a pointer occupies on disk.
pub const PTR_BYTES: usize = 80;

impl BlockPtr {
    pub const NULL: BlockPtr = BlockPtr { lba: 0, birth: 0, hash: [0; 64] };
    pub fn is_null(&self) -> bool {
        self.lba == 0
    }
    pub fn put(&self, out: &mut [u8]) {
        out[0..8].copy_from_slice(&self.lba.to_le_bytes());
        out[8..16].copy_from_slice(&self.birth.to_le_bytes());
        out[16..80].copy_from_slice(&self.hash);
    }
    pub fn get(b: &[u8]) -> BlockPtr {
        let mut hash = [0u8; 64];
        hash.copy_from_slice(&b[16..80]);
        BlockPtr { lba: rd_u64(b, 0), birth: rd_u64(b, 8), hash }
    }
}

pub fn rd_u64(b: &[u8], at: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(a)
}
pub fn rd_u32(b: &[u8], at: usize) -> u32 {
    let mut a = [0u8; 4];
    a.copy_from_slice(&b[at..at + 4]);
    u32::from_le_bytes(a)
}
pub fn rd_u16(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

/// Object kinds stored in an inode record.
pub const KIND_FILE: u8 = 1;
pub const KIND_DIR: u8 = 2;

/// A tree key: `(object id, block index)`; the inode record uses `(object id, IDX_INODE)`.
pub type Key = (u64, u64);

/// A leaf value (96 bytes on disk): an inode record or a pointer to one 4096-byte data block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Val {
    Inode { kind: u8, size: u64, mgen: u64 },
    Data(BlockPtr),
}

const VAL_BYTES: usize = 96;
const TAG_INODE: u8 = 1;
const TAG_DATA: u8 = 2;

/// A decoded tree node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Leaf { birth: u64, ents: Vec<(Key, Val)> },
    Int { level: u8, birth: u64, ents: Vec<(Key, BlockPtr)> },
}

const NODE_MAGIC: [u8; 4] = *b"ANOD";
const KIND_LEAF: u8 = 1;
const KIND_INT: u8 = 2;

impl Node {
    pub fn encode(&self) -> [u8; BLOCK_SIZE] {
        let mut b = [0u8; BLOCK_SIZE];
        b[0..4].copy_from_slice(&NODE_MAGIC);
        match self {
            Node::Leaf { birth, ents } => {
                b[4] = KIND_LEAF;
                b[5] = 0;
                b[6..8].copy_from_slice(&(ents.len() as u16).to_le_bytes());
                b[8..16].copy_from_slice(&birth.to_le_bytes());
                for (i, (k, v)) in ents.iter().enumerate() {
                    let o = 16 + i * (16 + VAL_BYTES);
                    b[o..o + 8].copy_from_slice(&k.0.to_le_bytes());
                    b[o + 8..o + 16].copy_from_slice(&k.1.to_le_bytes());
                    let vb = &mut b[o + 16..o + 16 + VAL_BYTES];
                    match v {
                        Val::Inode { kind, size, mgen } => {
                            vb[0] = TAG_INODE;
                            vb[1] = *kind;
                            vb[8..16].copy_from_slice(&size.to_le_bytes());
                            vb[16..24].copy_from_slice(&mgen.to_le_bytes());
                        }
                        Val::Data(p) => {
                            vb[0] = TAG_DATA;
                            p.put(&mut vb[8..8 + PTR_BYTES]);
                        }
                    }
                }
            }
            Node::Int { level, birth, ents } => {
                b[4] = KIND_INT;
                b[5] = *level;
                b[6..8].copy_from_slice(&(ents.len() as u16).to_le_bytes());
                b[8..16].copy_from_slice(&birth.to_le_bytes());
                for (i, (k, p)) in ents.iter().enumerate() {
                    let o = 16 + i * (16 + PTR_BYTES);
                    b[o..o + 8].copy_from_slice(&k.0.to_le_bytes());
                    b[o + 8..o + 16].copy_from_slice(&k.1.to_le_bytes());
                    p.put(&mut b[o + 16..o + 16 + PTR_BYTES]);
                }
            }
        }
        b
    }

    /// Decode a node; `None` for anything malformed (wrong magic, count over capacity, unknown tag,
    /// entries out of key order). The ordering check matters: routing assumes sorted keys.
    pub fn decode(b: &[u8; BLOCK_SIZE]) -> Option<Node> {
        if b[0..4] != NODE_MAGIC {
            return None;
        }
        let count = rd_u16(b, 6) as usize;
        let birth = rd_u64(b, 8);
        match b[4] {
            KIND_LEAF => {
                if count > LEAF_CAP || b[5] != 0 {
                    return None;
                }
                let mut ents = Vec::with_capacity(count);
                for i in 0..count {
                    let o = 16 + i * (16 + VAL_BYTES);
                    let k = (rd_u64(b, o), rd_u64(b, o + 8));
                    let vb = &b[o + 16..o + 16 + VAL_BYTES];
                    let v = match vb[0] {
                        TAG_INODE => Val::Inode {
                            kind: vb[1],
                            size: rd_u64(vb, 8),
                            mgen: rd_u64(vb, 16),
                        },
                        TAG_DATA => Val::Data(BlockPtr::get(&vb[8..8 + PTR_BYTES])),
                        _ => return None,
                    };
                    if let Some(last) = ents.last() {
                        let l: &(Key, Val) = last;
                        if l.0 >= k {
                            return None;
                        }
                    }
                    ents.push((k, v));
                }
                Some(Node::Leaf { birth, ents })
            }
            KIND_INT => {
                if count > INT_CAP || count == 0 {
                    return None;
                }
                let mut ents = Vec::with_capacity(count);
                for i in 0..count {
                    let o = 16 + i * (16 + PTR_BYTES);
                    let k = (rd_u64(b, o), rd_u64(b, o + 8));
                    let p = BlockPtr::get(&b[o + 16..o + 16 + PTR_BYTES]);
                    if p.is_null() {
                        return None;
                    }
                    if let Some(last) = ents.last() {
                        let l: &(Key, BlockPtr) = last;
                        if l.0 >= k {
                            return None;
                        }
                    }
                    ents.push((k, p));
                }
                Some(Node::Int { level: b[5], birth, ents })
            }
            _ => None,
        }
    }
}

/// A snapshot-table entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapEntry {
    pub id: u64,
    /// The committed generation the snapshot captured. Any block with `birth <= gen` may belong to it; any
    /// block born later cannot, which is what lets an overwritten block be freed at once when no snapshot
    /// could hold it (see `store.rs`, `retire`).
    pub gen: u64,
    pub label: [u8; LABEL_BYTES],
    pub root: BlockPtr,
}

const SNAP_MAGIC: [u8; 4] = *b"ASNP";
const SNAP_ENT: usize = 8 + 8 + LABEL_BYTES + PTR_BYTES; // 112

pub fn encode_snaps(s: &[SnapEntry]) -> [u8; BLOCK_SIZE] {
    let mut b = [0u8; BLOCK_SIZE];
    b[0..4].copy_from_slice(&SNAP_MAGIC);
    b[6..8].copy_from_slice(&(s.len() as u16).to_le_bytes());
    for (i, e) in s.iter().enumerate() {
        let o = 16 + i * SNAP_ENT;
        b[o..o + 8].copy_from_slice(&e.id.to_le_bytes());
        b[o + 8..o + 16].copy_from_slice(&e.gen.to_le_bytes());
        b[o + 16..o + 16 + LABEL_BYTES].copy_from_slice(&e.label);
        e.root.put(&mut b[o + 16 + LABEL_BYTES..o + SNAP_ENT]);
    }
    b
}

pub fn decode_snaps(b: &[u8; BLOCK_SIZE]) -> Option<Vec<SnapEntry>> {
    if b[0..4] != SNAP_MAGIC {
        return None;
    }
    let n = rd_u16(b, 6) as usize;
    if n > MAX_SNAPSHOTS {
        return None;
    }
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        let o = 16 + i * SNAP_ENT;
        let mut label = [0u8; LABEL_BYTES];
        label.copy_from_slice(&b[o + 16..o + 16 + LABEL_BYTES]);
        v.push(SnapEntry {
            id: rd_u64(b, o),
            gen: rd_u64(b, o + 8),
            label,
            root: BlockPtr::get(&b[o + 16 + LABEL_BYTES..o + SNAP_ENT]),
        });
    }
    Some(v)
}

/// The superblock: the root of everything. Two slots (blocks 0 and 1) alternate by generation parity; the
/// commit point of a transaction is the single-sector write of the new generation's superblock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Superblock {
    pub block_size: u32,
    pub total_blocks: u64,
    pub generation: u64,
    pub next_obj: u64,
    pub bitmap_blocks: u64,
    pub data_start: u64,
    pub tree_root: BlockPtr,
    pub snap_table: BlockPtr,
    pub bitmap_hash: [u8; 64],
}

impl Superblock {
    /// Serialise and seal: the last 64 bytes are SHA-512 over `SB_DOMAIN || bytes[0..448]`.
    pub fn encode(&self) -> [u8; SB_BYTES] {
        let mut b = [0u8; SB_BYTES];
        b[0..8].copy_from_slice(&MAGIC);
        b[8..12].copy_from_slice(&VERSION.to_le_bytes());
        b[12..16].copy_from_slice(&self.block_size.to_le_bytes());
        b[16..24].copy_from_slice(&self.total_blocks.to_le_bytes());
        b[24..32].copy_from_slice(&self.generation.to_le_bytes());
        b[32..40].copy_from_slice(&self.next_obj.to_le_bytes());
        b[40..48].copy_from_slice(&self.bitmap_blocks.to_le_bytes());
        b[48..56].copy_from_slice(&self.data_start.to_le_bytes());
        self.tree_root.put(&mut b[56..136]);
        self.snap_table.put(&mut b[136..216]);
        b[216..280].copy_from_slice(&self.bitmap_hash);
        b[280..288].copy_from_slice(&HASH_TAG);
        let seal = sb_seal(&b[0..SB_SEALED]);
        b[SB_SEALED..SB_BYTES].copy_from_slice(&seal);
        b
    }

    /// Decode and VERIFY the seal. `None` for a torn, zeroed, foreign or tampered sector.
    pub fn decode(b: &[u8]) -> Option<Superblock> {
        if b.len() < SB_BYTES || b[0..8] != MAGIC || rd_u32(b, 8) != VERSION || b[280..288] != HASH_TAG {
            return None;
        }
        let seal = sb_seal(&b[0..SB_SEALED]);
        if b[SB_SEALED..SB_BYTES] != seal {
            return None;
        }
        let mut bitmap_hash = [0u8; 64];
        bitmap_hash.copy_from_slice(&b[216..280]);
        let sb = Superblock {
            block_size: rd_u32(b, 12),
            total_blocks: rd_u64(b, 16),
            generation: rd_u64(b, 24),
            next_obj: rd_u64(b, 32),
            bitmap_blocks: rd_u64(b, 40),
            data_start: rd_u64(b, 48),
            tree_root: BlockPtr::get(&b[56..136]),
            snap_table: BlockPtr::get(&b[136..216]),
            bitmap_hash,
        };
        // Geometry sanity: a sealed-but-nonsense superblock must still be refused.
        if sb.block_size as usize != BLOCK_SIZE
            || sb.generation == 0
            || sb.data_start != SB_SLOTS + 2 * sb.bitmap_blocks
            || sb.bitmap_blocks != bitmap_blocks_for(sb.total_blocks)
            || sb.total_blocks <= sb.data_start
        {
            return None;
        }
        Some(sb)
    }
}

fn sb_seal(sealed: &[u8]) -> [u8; 64] {
    let mut m = Vec::with_capacity(SB_DOMAIN.len() + sealed.len());
    m.extend_from_slice(SB_DOMAIN);
    m.extend_from_slice(sealed);
    sha512(&m)
}

/// Bitmap blocks needed for `total` blocks (one bit each).
pub fn bitmap_blocks_for(total: u64) -> u64 {
    let per = (BLOCK_SIZE * 8) as u64;
    total.div_ceil(per)
}

/// Hash of the whole free-space map, domain separated.
pub fn bitmap_hash(bits: &[u8]) -> [u8; 64] {
    let mut m = Vec::with_capacity(BITMAP_DOMAIN.len() + bits.len());
    m.extend_from_slice(BITMAP_DOMAIN);
    m.extend_from_slice(bits);
    sha512(&m)
}

/// SHA-512 of a block (the identity and integrity digest recorded in its parent pointer).
pub fn block_hash(b: &[u8; BLOCK_SIZE]) -> [u8; 64] {
    sha512(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_sb() -> Superblock {
        let total = 1024;
        let nb = bitmap_blocks_for(total);
        Superblock {
            block_size: BLOCK_SIZE as u32,
            total_blocks: total,
            generation: 7,
            next_obj: 99,
            bitmap_blocks: nb,
            data_start: SB_SLOTS + 2 * nb,
            tree_root: BlockPtr { lba: 10, birth: 7, hash: [3; 64] },
            snap_table: BlockPtr::NULL,
            bitmap_hash: [9; 64],
        }
    }

    #[test]
    fn superblock_roundtrips_and_is_exactly_one_sector() {
        let sb = sample_sb();
        let e = sb.encode();
        assert_eq!(e.len(), 512);
        assert_eq!(Superblock::decode(&e), Some(sb));
    }

    /// A seal that cannot fail is no seal: flip EVERY single bit of the sector, one at a time, and every
    /// flip must be refused.
    #[test]
    fn every_single_bit_flip_in_a_superblock_is_refused() {
        let e = sample_sb().encode();
        for byte in 0..SB_BYTES {
            for bit in 0..8 {
                let mut m = e;
                m[byte] ^= 1 << bit;
                assert_eq!(Superblock::decode(&m), None, "flip byte {byte} bit {bit} accepted");
            }
        }
    }

    #[test]
    fn a_zeroed_or_torn_superblock_is_refused() {
        let e = sample_sb().encode();
        assert_eq!(Superblock::decode(&[0u8; 512]), None);
        for n in 1..SB_BYTES {
            let mut torn = [0u8; SB_BYTES];
            torn[..n].copy_from_slice(&e[..n]); // prefix written, rest still old (zero) media
            assert_eq!(Superblock::decode(&torn), None, "torn after {n} bytes accepted");
        }
    }

    #[test]
    fn sealed_but_nonsense_geometry_is_refused() {
        let mut sb = sample_sb();
        sb.data_start += 1; // re-sealed by encode(): the seal is VALID, the geometry is not
        assert_eq!(Superblock::decode(&sb.encode()), None);
        let mut sb = sample_sb();
        sb.generation = 0;
        assert_eq!(Superblock::decode(&sb.encode()), None);
    }

    #[test]
    fn node_codecs_roundtrip_at_full_capacity() {
        let mut ents = Vec::new();
        for i in 0..LEAF_CAP as u64 {
            let v = if i % 2 == 0 {
                Val::Inode { kind: KIND_FILE, size: i * 1000, mgen: i }
            } else {
                Val::Data(BlockPtr { lba: 100 + i, birth: i, hash: [i as u8; 64] })
            };
            ents.push(((5, i), v));
        }
        let n = Node::Leaf { birth: 4, ents };
        assert_eq!(Node::decode(&n.encode()), Some(n));
        let ents: Vec<_> = (0..INT_CAP as u64)
            .map(|i| ((i, 0), BlockPtr { lba: 50 + i, birth: 2, hash: [i as u8; 64] }))
            .collect();
        let n = Node::Int { level: 2, birth: 9, ents };
        assert_eq!(Node::decode(&n.encode()), Some(n));
    }

    // A layout assertion over constants: it is a test on purpose, so a changed constant fails the tests.
    #[allow(clippy::assertions_on_constants)]
    #[test]
    fn capacities_fit_the_block_exactly_as_the_spec_states() {
        assert!(16 + LEAF_CAP * 112 <= BLOCK_SIZE && 16 + (LEAF_CAP + 1) * 112 > BLOCK_SIZE);
        assert!(16 + INT_CAP * 96 <= BLOCK_SIZE && 16 + (INT_CAP + 1) * 96 > BLOCK_SIZE);
        assert!(MAX_SNAPSHOTS * 112 + 16 <= BLOCK_SIZE);
    }

    #[test]
    fn malformed_nodes_are_refused_not_panicked_on() {
        let n = Node::Leaf {
            birth: 1,
            ents: alloc::vec![((1, 5), Val::Inode { kind: 1, size: 0, mgen: 0 }), ((1, 2), Val::Inode { kind: 1, size: 0, mgen: 0 })],
        };
        assert_eq!(Node::decode(&n.encode()), None, "out-of-order keys must be refused");
        let mut b = [0u8; BLOCK_SIZE];
        assert_eq!(Node::decode(&b), None);
        b[0..4].copy_from_slice(&NODE_MAGIC);
        b[4] = KIND_LEAF;
        b[6] = 0xFF;
        b[7] = 0xFF;
        assert_eq!(Node::decode(&b), None, "count over capacity");
    }

    #[test]
    fn snapshot_table_roundtrips() {
        let s: Vec<SnapEntry> = (0..MAX_SNAPSHOTS as u64)
            .map(|i| SnapEntry { id: i + 1, gen: i * 3, label: [b'a' + i as u8 % 26; LABEL_BYTES], root: BlockPtr { lba: i + 9, birth: i, hash: [i as u8; 64] } })
            .collect();
        assert_eq!(decode_snaps(&encode_snaps(&s)).unwrap(), s);
    }
}
