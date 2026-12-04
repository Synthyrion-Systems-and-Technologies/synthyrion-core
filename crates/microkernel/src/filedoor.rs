// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FILE DOOR** -- `MapMemory` mode [`MAP_MODE_FILE`](crate::MAP_MODE_FILE), and nothing of a filesystem.
//!
//! B0-4 (lane B0-FS, 2026-10-20; KERNEL-CORE-1: the released kernel has no filesystem). The kernel used to
//! depend on `synthyrion_fs` and, through it, on `synthyrion_storage`, `synthyrion_vfs`, `synthyrion_blockio`, `synthyrion_cowstore` and
//! `synthyrion_fs_fat` (about 9,500 lines) only to do three things with a volume: mint a capability for a file,
//! read the file's bytes to page them in, and write a dirty page's word back. Those three things are now
//! the whole of [`FileBacking`], a trait the KERNEL defines and a lower-OS crate implements
//! (`synthyrion_kfile::VolumeBacking` wraps an `synthyrion_fs::Volume`). The dependency now points from the filesystem
//! side to the kernel, never the other way.
//!
//! What stays here is what is genuinely the kernel's: the **door**. A file can be mapped only by a task the
//! trusted bootstrap granted a capability for that file ([`Kernel::install_file_grant`]); the capability is
//! verified by the BACKING under its own authority before any field of it is trusted, and a mapping is
//! writable only if the capability carries WRITE. The page cache -- which arena frame backs which file
//! page, and whether a write landed in it -- is frame bookkeeping tied to the reference-counted frame
//! arena, so it stays beside [`Spaces`](crate::space::Spaces) (its removal is the user-level pager of
//! blocker B1, which this unit does not pretend to do). The refusal order and every observable are
//! unchanged from the pre-B0 kernel: no backing -> `Invalid`; no grant -> `Denied`; a capability the
//! backing refuses -> `Denied` (rightless or forged) or `Invalid` (no such file).
//!
//! The doc of the page cache, its sharing rule and its writeback ordering lives with the code that does
//! them, in `space.rs` (`map_file`, `release_frame_kernel`); this file holds the seam.

#[cfg(any(test, feature = "file-host"))]
use alloc::boxed::Box;
#[cfg(any(test, feature = "file-host"))]
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;

#[cfg(any(test, feature = "file-host"))]
use crate::Kernel;

/// A file's stable object id within its backing store (what a file capability names). The same width as
/// `MapMemory`'s `args[3]`.
pub type FileId = u64;

/// Why a backing store refused. Deliberately the two auditable outcomes the volume had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackingError {
    /// The capability is forged, foreign, of the wrong kind or lacks the required right.
    Denied,
    /// The capability is genuine but names a file that does not exist.
    NotFound,
}

/// **THE PORT the file door pages through.** Everything the kernel needs from a store, and nothing the store
/// is: the store MINTS the capability for a file (so the kernel cannot forge one and neither can a task),
/// VERIFIES it on every read and write before trusting any field, and holds the bytes. Implemented outside
/// the kernel; the kernel owns only this definition.
pub trait FileBacking: core::any::Any {
    /// Mint a capability for `file` with exactly `rights`, under the store's own authority.
    fn cap_for(&self, file: FileId, rights: Rights) -> SealedCap;
    /// Read the whole file the capability names. Needs READ.
    fn read(&self, cap: &SealedCap) -> Result<Vec<u8>, BackingError>;
    /// Write `data` at `offset` into the file the capability names. Needs WRITE. CONTRACT: a file that has had a page
    /// mapped is never deleted while that page is resident (the writeback at the last release `expect`s success).
    fn write(&mut self, cap: &SealedCap, offset: usize, data: &[u8]) -> Result<(), BackingError>;
    /// Downcast hook, so the lower-OS extension trait can reach the concrete store it attached
    /// (to create a file, count blocks) without the kernel naming that type.
    fn as_any(&self) -> &dyn core::any::Any;
    /// Mutable form of [`as_any`](Self::as_any).
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any;
}

/// One resident file page: which arena frame currently backs it, and whether a write has landed in
/// that frame since it was paged in. `dirty` is set only by [`Kernel::write_frame_word`] writing
/// through a WRITABLE mapping, and read only at the final release -- a clean page is evicted without
/// touching the store, so a read-only mapping can never alter the file it mapped.
#[cfg(any(test, feature = "file-host"))]
pub(crate) struct FilePage {
    pub(crate) phys: u64,
    pub(crate) dirty: bool,
}

/// **THE FILE SEAM** (file-backed mappings, 2026-08-06; port form B0-4, 2026-10-20). The store is attached
/// by the trusted bootstrap, a `MapMemory` mode-3 call with no store attached is `Invalid` (never `Ok` --
/// "there was nowhere to send it" must not be reported as "it was done"), and a task with no grant is
/// `Denied` before the store is asked. Sharing and writeback are as documented on `Spaces::map_file` and
/// `Kernel::release_frame_kernel`.
#[cfg(any(test, feature = "file-host"))]
/// **THE MARKER OF THE FILE DOOR (FILE-BACKING-SHIPPED-NONE-1).** Exists only when the door is compiled (`file-host`); `#[inline(never)]` and re-exported from the crate root so link-time optimisation can neither inline nor drop it:
/// `tests/host_emu_split.rs` looks for this symbol in the machine library (it must be ABSENT) and in the `file-host` library (it must be PRESENT).
#[cfg(any(test, feature = "file-host"))]
#[inline(never)]
pub fn file_door_marker() -> u32 {
    0x4649_4C45
}

#[cfg(any(test, feature = "file-host"))]
pub(crate) struct FsBinding {
    pub(crate) backing: Box<dyn FileBacking>,
    // (retired 2026-11-21, FILE-GRANTS-STATE-1: the per-(task, file) grants, minted by the store's own authority ([`FileBacking::cap_for`]) and handed in by the bootstrap, are a bounded
    // list in the granting task's own sealed frame piece (`ipcx/taskxgrants.rs`); they leave with the task. A task with no entry holds nothing the store will honour.)
    /// Resident file pages, keyed `(file, page index)`.
    pub(crate) pages: BTreeMap<(FileId, u64), FilePage>,
    /// Writebacks the store refused at a last release (a broken backing contract); the dirty word is lost and this counts it.
    pub(crate) lost_writebacks: u64,
}

#[cfg(any(test, feature = "file-host"))]
impl Kernel {
    /// **Attach the backing store `MapMemory` mode [`MAP_MODE_FILE`](crate::MAP_MODE_FILE) reaches.**
    /// Trusted-bootstrap only: the store is decided before any task runs. Until this is called, a file
    /// map returns `Invalid`. (The lower-OS `synthyrion_kfile::KernelFiles::attach_volume` calls this.)
    pub fn attach_file_backing(&mut self, backing: Box<dyn FileBacking>) {
        self.fs = Some(FsBinding { backing, pages: BTreeMap::new(), lost_writebacks: 0 });
    }

    /// Whether a backing store is attached -- observable, so "refused because there is no store" and
    /// "refused because the task holds no grant" are distinguishable from outside.
    pub fn file_backing_attached(&self) -> bool {
        self.fs.is_some()
    }

    /// Whether `task` holds a file grant over `file` -- observable (FILE-GRANTS-STATE-1), so "the install was refused or lost" and "the install was kept" are distinguishable from outside.
    pub fn file_grant_held(&self, task: u64, file: FileId) -> bool {
        self.file_grant_of(task, file).is_some()
    }

    /// The attached store, for the lower-OS extension that created it (trusted-bootstrap/test surface).
    pub fn file_backing(&self) -> Option<&dyn FileBacking> {
        self.fs.as_ref().map(|b| &*b.backing)
    }

    /// Mutable form of [`file_backing`](Self::file_backing).
    pub fn file_backing_mut(&mut self) -> Option<&mut (dyn FileBacking + 'static)> {
        self.fs.as_mut().map(|b| &mut *b.backing)
    }

    /// **Give `task` the capability `cap` over `file`.** The capability must have been minted by the attached
    /// store ([`FileBacking::cap_for`]); this kernel cannot forge one and neither can a task, and the store
    /// verifies it at every use, so a cap it did not mint is refused when the file is mapped, not here.
    /// The trusted bootstrap's decision. Returns false with no store attached, for a task that does not exist, and when the task already holds grants over
    /// [`MAX_FILE_GRANTS`](crate::ipcx::taskxgrants::MAX_FILE_GRANTS) OTHER files (the list is bounded; nothing changes). A second grant over a file the task holds replaces the first.
    /// Existence of `file` is deliberately NOT checked: the store answers that at use time (`NotFound` -> `Invalid`).
    pub fn install_file_grant(&mut self, task: u64, file: FileId, cap: SealedCap) -> bool {
        if self.fs.is_none() {
            return false;
        }
        self.file_grant_put(task, file, cap)
    }

    /// Writebacks the backing store refused (0 for a store that keeps its contract) -- the observable that a lost dirty word is counted.
    pub fn lost_writebacks(&self) -> u64 {
        self.fs.as_ref().map(|b| b.lost_writebacks).unwrap_or(0)
    }

    /// How many file pages are currently resident in the kernel's page cache -- the observable that
    /// makes eviction (and its absence, the survivor half) measurable: a refused map must leave it
    /// unchanged, a shared page must stay resident while ANY mapper remains, and the last release
    /// must drop it.
    pub fn resident_file_pages(&self) -> usize {
        self.fs.as_ref().map(|b| b.pages.len()).unwrap_or(0)
    }
}
