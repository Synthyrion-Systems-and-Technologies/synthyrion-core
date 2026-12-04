// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the SYNTHYRION-native filesystem (`synthyrion_fs`).
//!
//! Files are **capability-addressed**, not path+ACL addressed: a file is named by an [`synthyrion_caps::Cap`], and
//! every read/write goes through the *same* capability authority gate the kernel enforces on ring-3 code — no
//! ambient authority, no confused deputy. Content lives in the copy-on-write [`synthyrion_cowstore`], so a write
//! never mutates in place (crash-safe) and a [`Snapshot`] is a free, immutable view of a past version. This is
//! SYNTHYRION's answer to NTFS ACLs/EFS: capabilities beat ACLs, and CoW + the keyvault beat journaling + EFS.
//! Pure, safe Rust (`#![forbid(unsafe_code)]`); the namespace ([`synthyrion_vfs`]) and physical placement (the
//! storage-refinery) layer around this — this crate is the authority + versioning core.
//!
//! ## SYNTHYRIONFS: the on-disk filesystem (lane FILESYSTEM, 2026-10-08)
//!
//! The in-memory [`Volume`] below is the original authority + versioning core. The modules [`format`],
//! [`store`], [`volume`], [`mount`] and [`mirror`] are the same model on a real disk: a copy-on-write B-tree
//! of SHA-512-addressed blocks with atomic A/B commits, snapshots, scrub, a persistent bad-block list, a
//! mirror with self-heal, and a capability-gated [`volume::DiskVolume`] as the ONLY public way to touch it.
//! The format is specified in `docs/SYNTHYRIONFS_ONDISK_FORMAT.md`; FAT remains only on the UEFI boot partition.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub use synthyrion_capauth::SealedCap;

pub mod format;
pub mod mirror;
pub mod mount;
pub mod store;
pub mod volume;
#[cfg(test)]
mod store_tests;
#[cfg(test)]
mod crash_tests;
#[cfg(test)]
mod volume_tests;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::CapAuthority;
use synthyrion_cowstore::{CowStore, Version};

/// A file's stable object id within a volume (what a file [`Cap`] names).
pub type FileId = u64;

/// Filesystem operation failures — deliberately the two auditable outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsError {
    /// The presented capability lacks the required right (the single authority-violation failure mode).
    Denied,
    /// The capability names an object that does not exist in this volume.
    NotFound,
}

/// An immutable snapshot: a retained past [`Version`] whose bytes stay readable even after the file is
/// overwritten. Must be returned to the volume via [`Volume::drop_snapshot`] to release its blocks.
pub struct Snapshot {
    version: Version,
}

/// A capability-addressed, copy-on-write filesystem volume: an object table mapping each file id to its
/// current CoW version, plus the authority-checked operations. Files are reached ONLY through a [`Cap`].
pub struct Volume {
    store: CowStore,
    files: BTreeMap<FileId, Version>,
    next_id: FileId,
    /// Mints and verifies this volume's file capabilities (HMAC-sealed). A forged `SealedCap`, or one sealed
    /// by any other authority, fails `authorize` — closing the capability-forgery finding. Production seeds
    /// the secret from the kernel CSPRNG.
    authority: CapAuthority,
}

impl Volume {
    /// An empty volume whose capabilities are sealed under `secret` (the kernel supplies an unpredictable
    /// value; tests may use a fixed one).
    pub fn new(secret: [u8; 64]) -> Self {
        Self {
            store: CowStore::new(),
            files: BTreeMap::new(),
            next_id: 1,
            authority: CapAuthority::new512(secret),
        }
    }

    /// The single authority gate every operation funnels through: the cap must VERIFY under this volume's
    /// authority (unforgeable), name a file object (`ObjKind::Memory`), carry the required right, and
    /// reference a live file. Authenticity is checked FIRST, before any field is trusted.
    fn authorize(&self, cap: &SealedCap, need: Rights) -> Result<FileId, FsError> {
        if !self.authority.verify(cap) {
            return Err(FsError::Denied); // forged or foreign-authority cap
        }
        if cap.kind() != ObjKind::Memory || !cap.allows(need) {
            return Err(FsError::Denied);
        }
        let id = cap.object();
        if !self.files.contains_key(&id) {
            return Err(FsError::NotFound);
        }
        Ok(id)
    }

    /// Create an empty file; returns its id and an OWNER capability (READ+WRITE) over it. Attenuate with
    /// [`cap_for`](Self::cap_for) to hand a weaker cap to another holder.
    pub fn create(&mut self) -> (FileId, SealedCap) {
        let id = self.next_id;
        self.next_id += 1;
        self.files.insert(id, self.store.create(b""));
        (id, self.authority.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE)))
    }

    /// Mint a capability for an existing file with exactly `rights` — used to hand out an attenuated
    /// (e.g. read-only) cap. Only the volume (which holds the authority) can mint; the result can never
    /// exceed the rights the minter chooses, and cannot be forged by a holder.
    pub fn cap_for(&self, file: FileId, rights: Rights) -> SealedCap {
        self.authority.mint(ObjKind::Memory, file, rights)
    }

    /// Read the whole file named by `cap`. Requires the READ right.
    pub fn read(&self, cap: &SealedCap) -> Result<Vec<u8>, FsError> {
        let id = self.authorize(cap, Rights::READ)?;
        Ok(self.store.read(&self.files[&id]))
    }

    /// Write `data` at `offset` into the file named by `cap`, extending it if needed. Requires the WRITE
    /// right. Copy-on-write: a new version is produced sharing untouched blocks; any live [`Snapshot`] of
    /// the prior version keeps reading the old bytes.
    pub fn write(&mut self, cap: &SealedCap, offset: usize, data: &[u8]) -> Result<(), FsError> {
        let id = self.authorize(cap, Rights::WRITE)?;
        let old = self.files[&id].clone();
        let new = self.store.overwrite(&old, offset, data);
        self.store.release(old); // drop the map's hold on the previous version (snapshots keep their own)
        self.files.insert(id, new);
        Ok(())
    }

    /// Capture an immutable snapshot of the file's CURRENT contents. Requires READ. The snapshot stays
    /// readable through any later writes; release it with [`drop_snapshot`](Self::drop_snapshot).
    pub fn snapshot(&mut self, cap: &SealedCap) -> Result<Snapshot, FsError> {
        let id = self.authorize(cap, Rights::READ)?;
        let version = self.files[&id].clone();
        self.store.retain(&version); // independent hold, so future writes can't free these blocks
        Ok(Snapshot { version })
    }

    /// Read a previously-captured snapshot's bytes.
    pub fn read_snapshot(&self, snap: &Snapshot) -> Vec<u8> {
        self.store.read(&snap.version)
    }

    /// Release a snapshot, freeing any blocks it alone still held.
    pub fn drop_snapshot(&mut self, snap: Snapshot) {
        self.store.release(snap.version);
    }

    /// Live block count in the backing store — the CoW sharing metric (for tests/introspection).
    pub fn live_blocks(&self) -> usize {
        self.store.live_blocks()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capability_gate_allows_owner_denies_readonly_write() {
        let mut vol = Volume::new([0x5A; 64]);
        let (id, owner) = vol.create();
        // owner (READ+WRITE) can write and read
        vol.write(&owner, 0, b"secret-data").unwrap();
        assert_eq!(vol.read(&owner).unwrap(), b"secret-data");
        // an attenuated READ-only cap can read but NOT write — the authority gate denies it
        let ro = vol.cap_for(id, Rights::READ);
        assert_eq!(vol.read(&ro).unwrap(), b"secret-data");
        assert_eq!(vol.write(&ro, 0, b"tampered"), Err(FsError::Denied));
        // the file is unchanged after the denied write
        assert_eq!(vol.read(&owner).unwrap(), b"secret-data");
    }

    #[test]
    fn missing_file_is_reported_for_a_genuine_cap() {
        let vol = Volume::new([0x5A; 64]);
        // a genuinely-sealed cap (minted by this volume) naming a nonexistent file is NotFound
        let ghost = vol.cap_for(999, Rights::READ);
        assert_eq!(vol.read(&ghost), Err(FsError::NotFound));
    }

    #[test]
    fn a_forged_or_foreign_cap_cannot_read_a_file() {
        // Regression for the capability-forgery finding (F19): an attacker cannot fabricate a SealedCap for
        // a victim's file. A cap minted under a DIFFERENT authority fails verification -> Denied.
        let mut vol = Volume::new([0x5A; 64]);
        let (id, _owner) = vol.create();
        let attacker = CapAuthority::new([0xEE; 32]);
        let forged = attacker.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE));
        assert_eq!(vol.read(&forged), Err(FsError::Denied), "forged cap must be denied");
        assert_eq!(vol.write(&forged, 0, b"x"), Err(FsError::Denied));
    }

    #[test]
    fn snapshot_survives_overwrite_via_cow() {
        let mut vol = Volume::new([0x5A; 64]);
        let (_id, cap) = vol.create();
        vol.write(&cap, 0, b"AAAAAAAABBBBBBBBCCCCCCCC").unwrap(); // 3 blocks
        // snapshot the current contents, then overwrite the middle block
        let snap = vol.snapshot(&cap).unwrap();
        vol.write(&cap, 8, b"XXXXXXXX").unwrap();
        // the file now reads the new bytes; the snapshot still reads the OLD bytes (CoW isolation)
        assert_eq!(vol.read(&cap).unwrap(), b"AAAAAAAAXXXXXXXXCCCCCCCC");
        assert_eq!(vol.read_snapshot(&snap), b"AAAAAAAABBBBBBBBCCCCCCCC");
        // only the changed block was copied: 3 shared + 1 new = 4 live blocks
        assert_eq!(vol.live_blocks(), 4);
        vol.drop_snapshot(snap);
    }
}
