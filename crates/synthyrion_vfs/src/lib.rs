// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — virtual filesystem model (`synthyrion_vfs`).
//!
//! The **VFS is the shape** every concrete filesystem is poured into (SYNTHYRION_KERNEL_BOM.md §storage /
//! build-order): a single namespace of [`Inode`]s (the file objects) threaded together by [`Dentry`]s (the
//! named directory edges), with `/`-separated **path resolution** from a single root. This crate is that
//! model and *only* that model — the pure, testable data structures and the resolver — deliberately kept
//! above the hardware: no blocks, no disk, no caches keyed to sectors. The block/request layer arrives in
//! `synthyrion_blockio`, and a concrete on-disk format (FAT32 first) in `synthyrion_fs_fat`; both hang *under* this
//! namespace. Pure **safe Rust** — `#![forbid(unsafe_code)]`; nothing here pokes hardware.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

pub use synthyrion_caps::{AllowAll, DenyAll, GateOp, RightsGate, WriteGate};

/// An inode number — the stable identity of a file object, independent of any name pointing at it.
pub type InodeId = u64;

/// The root directory's inode id. Every absolute path resolves from here.
pub const ROOT_ID: InodeId = 1;

/// What an [`Inode`] *is*. The VFS treats all three uniformly for naming/resolution; only directories may
/// hold children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InodeKind {
    File,
    Dir,
    Symlink,
}

/// A file object. Names ([`Dentry`]s) point *at* an inode; the inode owns the metadata. `link_count` is how
/// many names currently reference it — the last `unlink` (count -> 0) is what actually frees it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inode {
    pub id: InodeId,
    pub kind: InodeKind,
    pub size: u64,
    pub link_count: u32,
}

/// A directory entry: one *named edge* from a parent directory to an inode. The same inode can be reachable
/// through several dentries (hard links); the root's dentry names `""` and is its own parent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dentry {
    pub name: String,
    pub inode: InodeId,
    pub parent: InodeId,
}

/// Path-resolution / mutation failures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VfsError {
    /// A path component (or the target) does not exist.
    NotFound,
    /// The name already exists in the target directory.
    Exists,
    /// A component that had to be a directory (to descend through, or to create into) is not one.
    NotADir,
    /// A read/write targeted something that is not a regular file (e.g. a directory).
    NotAFile,
    /// The store's [`WriteGate`] refused the mutation (P1431).
    Denied,
}

/// An in-memory VFS: the inode table, the dentry table, and a per-directory name index driving resolution.
pub struct Vfs {
    inodes: BTreeMap<InodeId, Inode>,
    dentries: BTreeMap<InodeId, Dentry>,
    /// For each directory inode: child name -> child inode id. Absent for non-directories.
    children: BTreeMap<InodeId, BTreeMap<String, InodeId>>,
    /// For each *file* inode: its byte content. Absent for directories/empty files.
    content: BTreeMap<InodeId, Vec<u8>>,
    next_id: InodeId,
    /// Consulted before every create/mkdir/unlink/write/append. `None` = the unprotected in-memory VFS.
    gate: Option<Box<dyn WriteGate>>,
}

impl Default for Vfs {
    fn default() -> Self {
        Self::new()
    }
}

impl Vfs {
    /// A fresh VFS containing just the root directory (`/`).
    pub fn new() -> Self {
        let mut inodes = BTreeMap::new();
        inodes.insert(
            ROOT_ID,
            Inode { id: ROOT_ID, kind: InodeKind::Dir, size: 0, link_count: 1 },
        );
        let mut dentries = BTreeMap::new();
        dentries.insert(
            ROOT_ID,
            Dentry { name: String::new(), inode: ROOT_ID, parent: ROOT_ID },
        );
        let mut children = BTreeMap::new();
        children.insert(ROOT_ID, BTreeMap::new());
        Vfs { inodes, dentries, children, content: BTreeMap::new(), next_id: ROOT_ID + 1, gate: None }
    }

    /// A VFS whose every mutation asks `gate` first. There is no mutator that skips it.
    pub fn with_gate(gate: Box<dyn WriteGate>) -> Self {
        let mut v = Self::new();
        v.gate = Some(gate);
        v
    }

    fn permit(&self, op: GateOp) -> Result<(), VfsError> {
        match &self.gate {
            Some(g) if !g.permit(op) => Err(VfsError::Denied),
            _ => Ok(()),
        }
    }

    fn alloc_id(&mut self) -> InodeId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    /// Split a `/`-separated path into its non-empty components. Leading/duplicate/trailing slashes collapse,
    /// so `"/"`, `""` and `"//"` all yield no components (i.e. the root).
    fn components(path: &str) -> Vec<&str> {
        path.split('/').filter(|s| !s.is_empty()).collect()
    }

    /// Resolve a component slice to an inode id, descending from the root. Fails `NotADir` if a component to
    /// descend through is not a directory, `NotFound` if a component is missing.
    fn resolve_components(&self, comps: &[&str]) -> Result<InodeId, VfsError> {
        let mut cur = ROOT_ID;
        for comp in comps {
            let dir = self.children.get(&cur).ok_or(VfsError::NotADir)?;
            cur = *dir.get(*comp).ok_or(VfsError::NotFound)?;
        }
        Ok(cur)
    }

    /// Look up a full path, returning a copy of the target [`Inode`]. `"/"` returns the root.
    pub fn lookup(&self, path: &str) -> Result<Inode, VfsError> {
        let comps = Self::components(path);
        let id = self.resolve_components(&comps)?;
        Ok(self.inodes[&id])
    }

    /// The inode behind an id, if it exists.
    pub fn inode(&self, id: InodeId) -> Option<Inode> {
        self.inodes.get(&id).copied()
    }

    /// The dentry naming an inode, if it exists.
    pub fn dentry(&self, id: InodeId) -> Option<&Dentry> {
        self.dentries.get(&id)
    }

    /// Common path for `mkdir`/`create`: resolve the parent directory, reject a duplicate name, and insert a
    /// new inode of `kind` linked under the final component.
    fn make(&mut self, path: &str, kind: InodeKind) -> Result<Inode, VfsError> {
        self.permit(GateOp::VfsCreate)?;
        let comps = Self::components(path);
        // Splitting off the last component gives (name, parent-path). No components == the root itself.
        let (name, parent_comps) = comps.split_last().ok_or(VfsError::Exists)?;
        let parent = self.resolve_components(parent_comps)?;
        if self.inodes[&parent].kind != InodeKind::Dir {
            return Err(VfsError::NotADir);
        }
        // Parent is a directory, so its child index is present.
        if self.children[&parent].contains_key(*name) {
            return Err(VfsError::Exists);
        }
        let id = self.alloc_id();
        let inode = Inode { id, kind, size: 0, link_count: 1 };
        self.inodes.insert(id, inode);
        self.dentries
            .insert(id, Dentry { name: String::from(*name), inode: id, parent });
        self.children
            .get_mut(&parent)
            .expect("parent is a directory")
            .insert(String::from(*name), id);
        if kind == InodeKind::Dir {
            self.children.insert(id, BTreeMap::new());
        }
        Ok(inode)
    }

    /// Create a directory at `path`. Errors: `NotFound`/`NotADir` on the parent path, `Exists` if taken.
    pub fn mkdir(&mut self, path: &str) -> Result<Inode, VfsError> {
        self.make(path, InodeKind::Dir)
    }

    /// Create a regular file at `path`. Same error surface as [`mkdir`](Self::mkdir).
    pub fn create(&mut self, path: &str) -> Result<Inode, VfsError> {
        self.make(path, InodeKind::File)
    }

    /// Remove the name at `path` from its parent directory. Decrements the target's `link_count`; when it hits
    /// zero the inode (and, for a directory, its child index) is freed. The root cannot be unlinked.
    pub fn unlink(&mut self, path: &str) -> Result<(), VfsError> {
        self.permit(GateOp::VfsUnlink)?;
        let comps = Self::components(path);
        let (name, parent_comps) = comps.split_last().ok_or(VfsError::NotFound)?;
        let parent = self.resolve_components(parent_comps)?;
        let dir = self.children.get_mut(&parent).ok_or(VfsError::NotADir)?;
        let id = *dir.get(*name).ok_or(VfsError::NotFound)?;
        dir.remove(*name);
        self.dentries.remove(&id);
        if let Some(ino) = self.inodes.get_mut(&id) {
            ino.link_count = ino.link_count.saturating_sub(1);
            if ino.link_count == 0 {
                self.inodes.remove(&id);
                self.children.remove(&id);
                self.content.remove(&id); // free the file's bytes with its last name
            }
        }
        Ok(())
    }

    /// Resolve `path` to a regular-file inode id, or an error (`NotFound` / `NotAFile`).
    fn file_id(&self, path: &str) -> Result<InodeId, VfsError> {
        let id = self.resolve_components(&Self::components(path))?;
        if self.inodes[&id].kind != InodeKind::File {
            return Err(VfsError::NotAFile);
        }
        Ok(id)
    }

    /// Overwrite a regular file's contents with `data`, updating its size. The file must already exist
    /// ([`create`](Self::create)). Errors `NotAFile` if the path is a directory/symlink.
    pub fn write(&mut self, path: &str, data: &[u8]) -> Result<(), VfsError> {
        self.permit(GateOp::VfsWrite)?;
        let id = self.file_id(path)?;
        self.content.insert(id, data.to_vec());
        self.inodes.get_mut(&id).expect("resolved file inode").size = data.len() as u64;
        Ok(())
    }

    /// Append `data` to a regular file, updating its size. Creates the backing buffer if empty.
    pub fn append(&mut self, path: &str, data: &[u8]) -> Result<(), VfsError> {
        self.permit(GateOp::VfsWrite)?;
        let id = self.file_id(path)?;
        let buf = self.content.entry(id).or_default();
        buf.extend_from_slice(data);
        let len = buf.len() as u64;
        self.inodes.get_mut(&id).expect("resolved file inode").size = len;
        Ok(())
    }

    /// Read a regular file's contents. An empty (never-written) file reads as an empty slice.
    pub fn read(&self, path: &str) -> Result<Vec<u8>, VfsError> {
        let id = self.file_id(path)?;
        Ok(self.content.get(&id).cloned().unwrap_or_default())
    }

    /// List a directory's entries by name (sorted, BTreeMap order). Errors `NotADir` if `path` is a file.
    pub fn list(&self, path: &str) -> Result<Vec<String>, VfsError> {
        let id = self.resolve_components(&Self::components(path))?;
        let kids = self.children.get(&id).ok_or(VfsError::NotADir)?;
        Ok(kids.keys().cloned().collect())
    }

    /// Total inodes currently live (including the root).
    pub fn inode_count(&self) -> usize {
        self.inodes.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_exists_and_is_a_dir() {
        let vfs = Vfs::new();
        let root = vfs.lookup("/").unwrap();
        assert_eq!(root.id, ROOT_ID);
        assert_eq!(root.kind, InodeKind::Dir);
        assert_eq!(vfs.inode_count(), 1);
    }

    #[test]
    fn write_read_roundtrip_and_size() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/etc").unwrap();
        vfs.create("/etc/hosts").unwrap();
        // a fresh file is empty
        assert_eq!(vfs.read("/etc/hosts").unwrap(), Vec::<u8>::new());
        vfs.write("/etc/hosts", b"127.0.0.1 localhost").unwrap();
        assert_eq!(vfs.read("/etc/hosts").unwrap(), b"127.0.0.1 localhost");
        assert_eq!(vfs.lookup("/etc/hosts").unwrap().size, 19);
        // append grows it
        vfs.append("/etc/hosts", b"\n::1 ip6").unwrap();
        assert_eq!(vfs.read("/etc/hosts").unwrap(), b"127.0.0.1 localhost\n::1 ip6");
        assert_eq!(vfs.lookup("/etc/hosts").unwrap().size, 27);
        // overwrite replaces
        vfs.write("/etc/hosts", b"x").unwrap();
        assert_eq!(vfs.read("/etc/hosts").unwrap(), b"x");
        assert_eq!(vfs.lookup("/etc/hosts").unwrap().size, 1);
    }

    #[test]
    fn content_ops_reject_non_files_and_list_dirs() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/d").unwrap();
        vfs.create("/d/a").unwrap();
        vfs.create("/d/b").unwrap();
        // reading/writing a directory is NotAFile
        assert_eq!(vfs.read("/d"), Err(VfsError::NotAFile));
        assert_eq!(vfs.write("/d", b"x"), Err(VfsError::NotAFile));
        // listing a directory returns its children, sorted
        assert_eq!(vfs.list("/d").unwrap(), alloc::vec![String::from("a"), String::from("b")]);
        // listing a file is NotADir
        assert_eq!(vfs.list("/d/a"), Err(VfsError::NotADir));
    }

    #[test]
    fn unlink_frees_content() {
        let mut vfs = Vfs::new();
        vfs.create("/f").unwrap();
        vfs.write("/f", b"bytes").unwrap();
        vfs.unlink("/f").unwrap();
        assert_eq!(vfs.lookup("/f"), Err(VfsError::NotFound));
        // recreating the same path starts empty (content was freed, not leaked)
        vfs.create("/f").unwrap();
        assert_eq!(vfs.read("/f").unwrap(), Vec::<u8>::new());
    }

    #[test]
    fn mkdir_then_lookup() {
        let mut vfs = Vfs::new();
        let made = vfs.mkdir("/etc").unwrap();
        assert_eq!(made.kind, InodeKind::Dir);
        let found = vfs.lookup("/etc").unwrap();
        assert_eq!(found.id, made.id);
        assert_eq!(found.kind, InodeKind::Dir);
        // The dentry records the name and parent edge.
        let d = vfs.dentry(found.id).unwrap();
        assert_eq!(d.name, "etc");
        assert_eq!(d.parent, ROOT_ID);
    }

    #[test]
    fn nested_path_resolution() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/usr").unwrap();
        vfs.mkdir("/usr/local").unwrap();
        vfs.mkdir("/usr/local/bin").unwrap();
        let bin = vfs.lookup("/usr/local/bin").unwrap();
        assert_eq!(bin.kind, InodeKind::Dir);
        // Deep resolution reaches distinct inodes at each level.
        let usr = vfs.lookup("/usr").unwrap();
        let local = vfs.lookup("/usr/local").unwrap();
        assert_ne!(usr.id, local.id);
        assert_ne!(local.id, bin.id);
        assert_eq!(vfs.dentry(bin.id).unwrap().parent, local.id);
    }

    #[test]
    fn create_and_lookup_a_file() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/home").unwrap();
        let f = vfs.create("/home/notes.txt").unwrap();
        assert_eq!(f.kind, InodeKind::File);
        assert_eq!(f.link_count, 1);
        let found = vfs.lookup("/home/notes.txt").unwrap();
        assert_eq!(found.id, f.id);
        assert_eq!(found.kind, InodeKind::File);
    }

    #[test]
    fn missing_path_is_not_found() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/a").unwrap();
        assert_eq!(vfs.lookup("/a/nope"), Err(VfsError::NotFound));
        assert_eq!(vfs.lookup("/does/not/exist"), Err(VfsError::NotFound));
    }

    #[test]
    fn duplicate_create_is_exists() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/x").unwrap();
        assert_eq!(vfs.mkdir("/x"), Err(VfsError::Exists));
        vfs.create("/x/f").unwrap();
        assert_eq!(vfs.create("/x/f"), Err(VfsError::Exists));
    }

    #[test]
    fn create_under_a_file_is_not_a_dir() {
        let mut vfs = Vfs::new();
        vfs.create("/file").unwrap();
        // "/file" is not a directory, so nothing can be created beneath it.
        assert_eq!(vfs.create("/file/child"), Err(VfsError::NotADir));
        assert_eq!(vfs.lookup("/file/child"), Err(VfsError::NotADir));
    }

    #[test]
    fn unlink_removes() {
        let mut vfs = Vfs::new();
        vfs.mkdir("/tmp").unwrap();
        let f = vfs.create("/tmp/scratch").unwrap();
        assert_eq!(vfs.lookup("/tmp/scratch").unwrap().id, f.id);
        vfs.unlink("/tmp/scratch").unwrap();
        // Gone from the namespace, and the inode (link_count 1 -> 0) was freed.
        assert_eq!(vfs.lookup("/tmp/scratch"), Err(VfsError::NotFound));
        assert_eq!(vfs.inode(f.id), None);
        // The parent directory still resolves.
        assert_eq!(vfs.lookup("/tmp").unwrap().kind, InodeKind::Dir);
    }

    #[test]
    fn unlink_missing_and_root() {
        let mut vfs = Vfs::new();
        assert_eq!(vfs.unlink("/ghost"), Err(VfsError::NotFound));
        // Root has no trailing component to unlink.
        assert_eq!(vfs.unlink("/"), Err(VfsError::NotFound));
    }

    /// P1431: a gated VFS refuses every mutator, leaves the tree byte-identical, and still reads.
    #[test]
    fn a_gated_vfs_refuses_every_mutation_and_still_reads() {
        let mut g = Vfs::with_gate(Box::new(DenyAll));
        assert_eq!(g.mkdir("/x"), Err(VfsError::Denied));
        assert_eq!(g.create("/f"), Err(VfsError::Denied));
        assert_eq!(g.unlink("/f"), Err(VfsError::Denied));
        assert_eq!(g.write("/f", b"x"), Err(VfsError::Denied));
        assert_eq!(g.append("/f", b"x"), Err(VfsError::Denied));
        assert_eq!(g.inode_count(), 1, "nothing was created");
        // Control: the same operations succeed behind a gate that permits WRITE, so it is the gate
        // (not the operations) that refused above.
        let mut ro = Vfs::with_gate(Box::new(RightsGate(synthyrion_caps::Rights::READ)));
        assert_eq!(ro.create("/f"), Err(VfsError::Denied));
        let mut w = Vfs::with_gate(Box::new(RightsGate(synthyrion_caps::Rights::READ.union(synthyrion_caps::Rights::WRITE))));
        w.create("/f").unwrap();
        w.write("/f", b"ok").unwrap();
        w.append("/f", b"!").unwrap();
        assert_eq!(w.read("/f").unwrap(), b"ok!");
        w.unlink("/f").unwrap();
    }
}
