// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The capability-gated SYNTHYRIONFS volume: the ONLY public way to read or change a mounted SYNTHYRIONFS.
//!
//! Every operation names its target by a [`SealedCap`] minted by this volume's [`CapAuthority`] and funnels
//! through one gate (`authorize`): the cap must verify (unforgeable, not revoked), name a filesystem object
//! (`ObjKind::Memory`), carry the right the operation needs, and reference a live object. There is no
//! ambient authority and no path walk that starts from nothing: a path is resolved FROM a directory
//! capability, so a holder of `/apps/editor/data` cannot name `/apps/other`, and child capabilities are
//! intersected with the parent's rights so authority only ever narrows going down.
//!
//! This closes the P1431 "ungated sibling" hole for the on-disk store: `Store`'s mutators are crate-private,
//! so nothing outside this module can write, unlink, snapshot, roll back, retire a block or commit without a
//! capability that says so.
//!
//! Rights used: READ (read, list, lookup, stat), WRITE (modify contents, create/unlink/rename entries in a
//! directory, commit), GRANT (volume administration: mint caps for any object, snapshots, rollback, bad
//! blocks, reclaim). The root capability returned by [`DiskVolume::format`] / [`DiskVolume::mount`] holds all
//! three; the kernel keeps it and hands attenuated children to apps.

use alloc::string::String;
use alloc::vec::Vec;

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::{CapAuthority, SealedCap};
use synthyrion_storage::BlockDevice;

use crate::format::*;
use crate::store::{ScrubReport, Store};

/// One directory entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirEntry {
    pub name: String,
    pub id: u64,
    pub kind: u8,
}

/// File metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stat {
    pub id: u64,
    pub kind: u8,
    pub size: u64,
}

fn valid_name(n: &str) -> bool {
    !n.is_empty() && n.len() <= 255 && n != "." && n != ".." && !n.bytes().any(|b| b == b'/' || b == 0)
}

fn encode_dir(ents: &[DirEntry]) -> Vec<u8> {
    let mut v = Vec::new();
    for e in ents {
        v.push(e.kind);
        v.extend_from_slice(&e.id.to_le_bytes());
        v.push(e.name.len() as u8);
        v.extend_from_slice(e.name.as_bytes());
    }
    v
}

fn decode_dir(b: &[u8]) -> Option<Vec<DirEntry>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if i + 10 > b.len() {
            return None;
        }
        let kind = b[i];
        let id = rd_u64(b, i + 1);
        let n = b[i + 9] as usize;
        if i + 10 + n > b.len() || n == 0 {
            return None;
        }
        let name = core::str::from_utf8(&b[i + 10..i + 10 + n]).ok()?;
        out.push(DirEntry { name: String::from(name), id, kind });
        i += 10 + n;
    }
    Some(out)
}

/// A mounted, capability-gated SYNTHYRIONFS.
pub struct DiskVolume<D: BlockDevice> {
    store: Store<D>,
    authority: CapAuthority,
    autocommit: bool,
}

impl<D: BlockDevice> DiskVolume<D> {
    /// Format `dev` (destroying its contents) and mount it. Returns the volume and its ROOT capability.
    /// `secret` seals every capability this volume mints; the kernel supplies it from its CSPRNG (and keeps
    /// the same value across boots if capabilities are to survive a reboot).
    pub fn format(dev: D, secret: [u8; 64]) -> Result<(Self, SealedCap), FsErr> {
        let store = Store::format(dev)?;
        Ok(Self::wrap(store, secret))
    }

    /// Mount an existing SYNTHYRIONFS (the last committed state) and return the volume and its ROOT capability.
    pub fn mount(dev: D, secret: [u8; 64]) -> Result<(Self, SealedCap), FsErr> {
        let store = Store::mount(dev)?;
        Ok(Self::wrap(store, secret))
    }

    fn wrap(store: Store<D>, secret: [u8; 64]) -> (Self, SealedCap) {
        let authority = CapAuthority::new512(secret);
        let root = authority.mint(ObjKind::Memory, OBJ_ROOT_DIR, Rights::READ.union(Rights::WRITE).union(Rights::GRANT));
        (DiskVolume { store, authority, autocommit: true }, root)
    }

    /// Commit and give the device back.
    pub fn unmount(self, cap: &SealedCap) -> Result<D, FsErr> {
        self.authorize(cap, Rights::WRITE)?;
        self.store.unmount()
    }

    /// With autocommit on (the default) every mutation is durable before it returns, and a capability for a
    /// new object is never handed out before the object exists on the media. Turn it off to batch, then call
    /// [`sync`](Self::sync).
    pub fn set_autocommit(&mut self, on: bool) {
        self.autocommit = on;
    }

    /// Make everything durable (the commit point). Needs WRITE on `cap`.
    pub fn sync(&mut self, cap: &SealedCap) -> Result<(), FsErr> {
        self.authorize(cap, Rights::WRITE)?;
        self.store.commit()
    }

    fn done(&mut self) -> Result<(), FsErr> {
        if self.autocommit {
            self.store.commit()
        } else {
            Ok(())
        }
    }

    /// THE gate. Authenticity first, before any field of the cap is believed.
    fn authorize(&self, cap: &SealedCap, need: Rights) -> Result<u64, FsErr> {
        if !self.authority.verify(cap) || cap.kind() != ObjKind::Memory || !cap.allows(need) {
            return Err(FsErr::Denied);
        }
        let id = cap.object();
        self.store.stat(id)?;
        Ok(id)
    }

    fn admin(&self, cap: &SealedCap, need: Rights) -> Result<(), FsErr> {
        let id = self.authorize(cap, need.union(Rights::GRANT))?;
        if id != OBJ_ROOT_DIR {
            return Err(FsErr::Denied); // GRANT on some other object is delegation, not administration
        }
        Ok(())
    }

    fn child_cap(&self, parent: &SealedCap, id: u64) -> SealedCap {
        // Authority only narrows going down: never GRANT, never more than the parent held.
        let rights = parent.rights().intersection(Rights::READ.union(Rights::WRITE).union(Rights::EXECUTE));
        self.authority.mint(ObjKind::Memory, id, rights)
    }

    /// Mint a capability for any object with exactly `rights`. Volume administration only (GRANT on root).
    pub fn mint(&self, admin: &SealedCap, obj: u64, rights: Rights) -> Result<SealedCap, FsErr> {
        self.admin(admin, Rights::READ)?;
        self.store.stat(obj)?;
        Ok(self.authority.mint(ObjKind::Memory, obj, rights))
    }

    // ------------------------------------------------------------------ directories

    fn load_dir(&self, id: u64) -> Result<Vec<DirEntry>, FsErr> {
        let (kind, _) = self.store.stat(id)?;
        if kind != KIND_DIR {
            return Err(FsErr::NotDir);
        }
        decode_dir(&self.store.read_all(id)?).ok_or(FsErr::Corrupt(id))
    }

    fn store_dir(&mut self, id: u64, ents: &[DirEntry]) -> Result<(), FsErr> {
        let bytes = encode_dir(ents);
        self.store.atomic(|s| {
            s.truncate(id, 0)?;
            if !bytes.is_empty() {
                s.write_at(id, 0, &bytes)?;
            }
            Ok(())
        })
    }

    /// List a directory. Needs READ.
    pub fn list(&self, dir: &SealedCap) -> Result<Vec<DirEntry>, FsErr> {
        let id = self.authorize(dir, Rights::READ)?;
        self.load_dir(id)
    }

    /// Look a name up in a directory; the result's capability carries at most the directory cap's rights.
    pub fn lookup(&self, dir: &SealedCap, name: &str) -> Result<(SealedCap, u8), FsErr> {
        let id = self.authorize(dir, Rights::READ)?;
        let e = self.load_dir(id)?.into_iter().find(|e| e.name == name).ok_or(FsErr::NotFound)?;
        Ok((self.child_cap(dir, e.id), e.kind))
    }

    /// Resolve `a/b/c` FROM `dir`. There is no `..` and no absolute form: a path can only go down from the
    /// directory the caller already holds a capability for.
    pub fn resolve(&self, dir: &SealedCap, path: &str) -> Result<(SealedCap, u8), FsErr> {
        let mut cur = *dir;
        let mut kind = KIND_DIR;
        for comp in path.split('/').filter(|c| !c.is_empty()) {
            let (c, k) = self.lookup(&cur, comp)?;
            cur = c;
            kind = k;
        }
        self.authorize(&cur, Rights::READ)?;
        Ok((cur, kind))
    }

    /// Create `name` (a file or directory) in `dir`. Needs WRITE on the directory.
    pub fn create(&mut self, dir: &SealedCap, name: &str, kind: u8) -> Result<SealedCap, FsErr> {
        let did = self.authorize(dir, Rights::WRITE)?;
        if !valid_name(name) {
            return Err(FsErr::BadName);
        }
        if kind != KIND_FILE && kind != KIND_DIR {
            return Err(FsErr::BadName);
        }
        let mut ents = self.load_dir(did)?;
        if ents.iter().any(|e| e.name == name) {
            return Err(FsErr::Exists);
        }
        let id = self.store.create_obj(kind)?;
        ents.push(DirEntry { name: String::from(name), id, kind });
        ents.sort_by(|a, b| a.name.cmp(&b.name));
        self.store_dir(did, &ents)?;
        self.done()?;
        Ok(self.child_cap(dir, id))
    }

    /// Create `path` below `dir`, making missing intermediate directories. Needs WRITE on each directory
    /// it creates into.
    pub fn create_path(&mut self, dir: &SealedCap, path: &str, kind: u8) -> Result<SealedCap, FsErr> {
        let comps: Vec<&str> = path.split('/').filter(|c| !c.is_empty()).collect();
        let (last, mids) = comps.split_last().ok_or(FsErr::BadName)?;
        let mut cur = *dir;
        for m in mids {
            cur = match self.lookup(&cur, m) {
                Ok((c, KIND_DIR)) => c,
                Ok(_) => return Err(FsErr::NotDir),
                Err(FsErr::NotFound) => self.create(&cur, m, KIND_DIR)?,
                Err(e) => return Err(e),
            };
        }
        self.create(&cur, last, kind)
    }

    /// Remove `name` from `dir` and free the object (a directory must be empty). Needs WRITE on `dir`.
    /// Existing capabilities for the object are revoked.
    pub fn unlink(&mut self, dir: &SealedCap, name: &str) -> Result<(), FsErr> {
        let did = self.authorize(dir, Rights::WRITE)?;
        let mut ents = self.load_dir(did)?;
        let i = ents.iter().position(|e| e.name == name).ok_or(FsErr::NotFound)?;
        let victim = ents[i].clone();
        if victim.kind == KIND_DIR && !self.load_dir(victim.id)?.is_empty() {
            return Err(FsErr::NotEmpty);
        }
        ents.remove(i);
        self.store.atomic(|s| {
            s.remove_obj(victim.id)?;
            Ok(())
        })?;
        self.store_dir(did, &ents)?;
        self.authority.revoke_object(victim.id);
        self.done()
    }

    /// Rename within one directory. Needs WRITE on `dir`.
    pub fn rename(&mut self, dir: &SealedCap, from: &str, to: &str) -> Result<(), FsErr> {
        let did = self.authorize(dir, Rights::WRITE)?;
        if !valid_name(to) {
            return Err(FsErr::BadName);
        }
        let mut ents = self.load_dir(did)?;
        if ents.iter().any(|e| e.name == to) {
            return Err(FsErr::Exists);
        }
        let e = ents.iter_mut().find(|e| e.name == from).ok_or(FsErr::NotFound)?;
        e.name = String::from(to);
        ents.sort_by(|a, b| a.name.cmp(&b.name));
        self.store_dir(did, &ents)?;
        self.done()
    }

    // ------------------------------------------------------------------ file contents

    /// Metadata. Needs READ.
    pub fn stat(&self, cap: &SealedCap) -> Result<Stat, FsErr> {
        let id = self.authorize(cap, Rights::READ)?;
        let (kind, size) = self.store.stat(id)?;
        Ok(Stat { id, kind, size })
    }

    /// Read up to `len` bytes at `off`. Needs READ. Every block is verified against its SHA-512.
    pub fn read(&self, cap: &SealedCap, off: u64, len: u64) -> Result<Vec<u8>, FsErr> {
        let id = self.authorize(cap, Rights::READ)?;
        if self.store.stat(id)?.0 != KIND_FILE {
            return Err(FsErr::IsDir);
        }
        self.store.read_range(&self.store.root_ptr(), id, off, len)
    }

    pub fn read_all(&self, cap: &SealedCap) -> Result<Vec<u8>, FsErr> {
        self.read(cap, 0, u64::MAX)
    }

    /// Write `data` at `off`, extending the file. Needs WRITE.
    pub fn write(&mut self, cap: &SealedCap, off: u64, data: &[u8]) -> Result<(), FsErr> {
        let id = self.authorize(cap, Rights::WRITE)?;
        if self.store.stat(id)?.0 != KIND_FILE {
            return Err(FsErr::IsDir);
        }
        self.store.write_at(id, off, data)?;
        self.done()
    }

    /// Replace the whole content atomically: after a cut the file holds all the old bytes or all the new,
    /// never a mix (the old content and the new live in different blocks until the commit point).
    pub fn replace(&mut self, cap: &SealedCap, data: &[u8]) -> Result<(), FsErr> {
        let id = self.authorize(cap, Rights::WRITE)?;
        if self.store.stat(id)?.0 != KIND_FILE {
            return Err(FsErr::IsDir);
        }
        self.store.atomic(|s| {
            s.truncate(id, 0)?;
            s.write_at(id, 0, data)
        })?;
        self.done()
    }

    pub fn truncate(&mut self, cap: &SealedCap, size: u64) -> Result<(), FsErr> {
        let id = self.authorize(cap, Rights::WRITE)?;
        if self.store.stat(id)?.0 != KIND_FILE {
            return Err(FsErr::IsDir);
        }
        self.store.truncate(id, size)?;
        self.done()
    }

    // ------------------------------------------------------------------ snapshots (self-heal feed)

    /// Capture the whole volume as it is now. Volume administration.
    pub fn snapshot_create(&mut self, admin: &SealedCap, label: &[u8]) -> Result<u64, FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.snapshot_create(label)
    }

    pub fn snapshot_delete(&mut self, admin: &SealedCap, id: u64) -> Result<(), FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.snapshot_delete(id)
    }

    /// Make the whole volume exactly as it was at snapshot `id` (re-copy from the master, volume scope).
    pub fn snapshot_rollback(&mut self, admin: &SealedCap, id: u64) -> Result<(), FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.snapshot_rollback(id)
    }

    /// Restore ONE file from snapshot `id` over the live file (re-copy, file scope). Needs WRITE on the
    /// file; the snapshot must contain it.
    pub fn snapshot_restore(&mut self, cap: &SealedCap, id: u64) -> Result<(), FsErr> {
        let obj = self.authorize(cap, Rights::WRITE)?;
        self.store.snapshot_restore_obj(id, obj)?;
        self.done()
    }

    /// Read a file as it was in snapshot `id`. Needs READ.
    pub fn snapshot_read(&self, cap: &SealedCap, id: u64, off: u64, len: u64) -> Result<Vec<u8>, FsErr> {
        let obj = self.authorize(cap, Rights::READ)?;
        let root = self.store.snap_root(id)?;
        self.store.read_range(&root, obj, off, len)
    }

    /// Diagnostic: the device block number that holds data block `index` of the file (None-mapped holes are
    /// `NotFound`). Needs READ. Used by `synthyrionfsctl flipbyte` to aim a deliberate on-disk corruption.
    pub fn data_block_of(&self, cap: &SealedCap, index: u64) -> Result<u64, FsErr> {
        let obj = self.authorize(cap, Rights::READ)?;
        match self.store.get_at(&self.store.root_ptr(), (obj, index))? {
            Some(Val::Data(p)) => Ok(p.lba),
            _ => Err(FsErr::NotFound),
        }
    }

    pub fn snapshots(&self) -> Vec<(u64, u64)> {
        self.store.snapshots().iter().map(|s| (s.id, s.gen)).collect()
    }

    // ------------------------------------------------------------------ integrity + bad blocks (HW-FAILOVER-1)

    /// Verify every reachable block against its SHA-512. Needs READ on the root with GRANT.
    pub fn scrub(&self, admin: &SealedCap) -> Result<ScrubReport, FsErr> {
        self.admin(admin, Rights::READ)?;
        self.store.scrub()
    }

    /// Retire a block: it is never allocated again. The caller re-homes its data (restore from a snapshot
    /// or mirror). Volume administration.
    pub fn retire_bad_block(&mut self, admin: &SealedCap, lba: u64) -> Result<(), FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.retire_bad_block(lba)?;
        self.done()
    }

    /// The storage self-heal: repair from the mirror where one exists, retire blocks with no good copy,
    /// re-copy affected files from the newest readable snapshot (HW-FAILOVER-1). Volume administration.
    pub fn heal(&mut self, admin: &SealedCap) -> Result<crate::store::HealReport, FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.heal()
    }

    pub fn bad_blocks(&self) -> Vec<u64> {
        self.store.bad_blocks()
    }

    /// Return every block nothing references (after snapshots were deleted or rolled back).
    pub fn reclaim(&mut self, admin: &SealedCap) -> Result<(), FsErr> {
        self.admin(admin, Rights::WRITE)?;
        self.store.reclaim()
    }

    pub fn free_blocks(&self) -> u64 {
        self.store.free_blocks()
    }
    pub fn generation(&self) -> u64 {
        self.store.generation()
    }
    pub fn device(&self) -> &D {
        self.store.device()
    }

    #[cfg(test)]
    pub(crate) fn device_mut_for_test(&mut self) -> &mut D {
        self.store.device_mut()
    }
    #[cfg(test)]
    pub(crate) fn into_device_for_test(self) -> D {
        self.store.dev
    }
}
