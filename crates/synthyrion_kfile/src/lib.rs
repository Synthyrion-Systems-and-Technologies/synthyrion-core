// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS lower OS (L2) -- **the file service over the kernel's file door** (B0-4, lane B0-FS, 2026-10-20).
//!
//! KERNEL-CORE-1 says the released kernel has no filesystem. `microkernel` therefore defines only a port
//! ([`microkernel::FileBacking`]: mint a capability for a file, read it, write it) and the capability-gated
//! door that pages through it (`MapMemory` mode 3). This crate is the other side: [`VolumeBacking`] makes an
//! [`synthyrion_fs::Volume`] that port, and [`KernelFiles`] puts the old `Kernel` names back
//! (`attach_volume`, `grant_file`, `fs_create`, `fs_write`, `fs_read`, `fs_live_blocks`, `volume_attached`)
//! for a caller that holds a volume. Import the trait to use the methods. This is the same shape as
//! `synthyrion_appreg::KernelAdmit` (B0-1).
//!
//! Dependency direction: this crate depends on `microkernel` and `synthyrion_fs`; **`microkernel` depends on
//! neither** (`cargo tree -p microkernel -e normal` shows none of `synthyrion_fs`, `synthyrion_fs_fat`, `synthyrion_vfs`,
//! `synthyrion_storage`, `synthyrion_blockio`, `synthyrion_cowstore`).
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::vec::Vec;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use synthyrion_fs::{FileId, FsError, Volume};
use microkernel::{BackingError, FileBacking, Kernel};

/// An [`synthyrion_fs::Volume`] as the kernel's file backing. A transparent wrapper: every call is the volume's own
/// call, so its authority gate (the capability is verified under the volume's secret before any field is
/// trusted) is exactly the gate the kernel's file door relied on before the filesystem left the kernel.
pub struct VolumeBacking {
    volume: Volume,
}

impl VolumeBacking {
    /// Wrap a volume.
    pub fn new(volume: Volume) -> Self {
        Self { volume }
    }

    /// The volume, for inspection.
    pub fn volume(&self) -> &Volume {
        &self.volume
    }

    /// The volume, for the trusted bootstrap to create and seed files.
    pub fn volume_mut(&mut self) -> &mut Volume {
        &mut self.volume
    }
}

fn map_err(e: FsError) -> BackingError {
    match e {
        FsError::Denied => BackingError::Denied,
        FsError::NotFound => BackingError::NotFound,
    }
}

impl FileBacking for VolumeBacking {
    fn cap_for(&self, file: FileId, rights: Rights) -> SealedCap {
        self.volume.cap_for(file, rights)
    }

    fn read(&self, cap: &SealedCap) -> Result<Vec<u8>, BackingError> {
        self.volume.read(cap).map_err(map_err)
    }

    fn write(&mut self, cap: &SealedCap, offset: usize, data: &[u8]) -> Result<(), BackingError> {
        self.volume.write(cap, offset, data).map_err(map_err)
    }

    fn as_any(&self) -> &dyn core::any::Any {
        self
    }

    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

/// The kernel's file calls for a caller that holds a volume (B0-4). `microkernel::Kernel` no longer contains
/// any of this; it keeps the capability-gated door and the port.
pub trait KernelFiles {
    /// **Attach the volume `MapMemory` mode 3 reaches.** Trusted-bootstrap only. Until called, a file map is `Invalid`.
    fn attach_volume(&mut self, volume: Volume);
    /// Whether a volume is attached (so "no volume" and "no grant" are distinguishable from outside).
    fn volume_attached(&self) -> bool;
    /// Create an empty file on the attached volume; `None` with no volume. The owner capability is dropped:
    /// tasks get authority through [`grant_file`](Self::grant_file), never ambiently.
    fn fs_create(&mut self) -> Option<FileId>;
    /// Seed `data` into a file's BACKING STORE at `offset` (a resident page keeps precedence until evicted).
    /// False with no volume or no such file.
    fn fs_write(&mut self, file: FileId, offset: usize, data: &[u8]) -> bool;
    /// A file's bytes from the backing store (the VOLUME's view; a dirty resident page arrives at its final release).
    fn fs_read(&self, file: FileId) -> Option<Vec<u8>>;
    /// Live blocks in the volume's CoW store: distinguishes "no writeback happened" from "wrote the same bytes".
    fn fs_live_blocks(&self) -> Option<usize>;
    /// Grant `task` authority over `file` with exactly `rights`; the capability is minted BY THE VOLUME. False with no volume.
    fn grant_file(&mut self, task: u64, file: FileId, rights: Rights) -> bool;
}

fn volume_of(k: &Kernel) -> Option<&VolumeBacking> {
    k.file_backing()?.as_any().downcast_ref::<VolumeBacking>()
}

impl KernelFiles for Kernel {
    fn attach_volume(&mut self, volume: Volume) {
        self.attach_file_backing(Box::new(VolumeBacking::new(volume)));
    }

    fn volume_attached(&self) -> bool {
        self.file_backing_attached()
    }

    fn fs_create(&mut self) -> Option<FileId> {
        let b = self.file_backing_mut()?.as_any_mut().downcast_mut::<VolumeBacking>()?;
        Some(b.volume_mut().create().0)
    }

    fn fs_write(&mut self, file: FileId, offset: usize, data: &[u8]) -> bool {
        let Some(b) = self.file_backing_mut() else { return false };
        let cap = b.cap_for(file, Rights::WRITE);
        b.write(&cap, offset, data).is_ok()
    }

    fn fs_read(&self, file: FileId) -> Option<Vec<u8>> {
        let b = self.file_backing()?;
        let cap = b.cap_for(file, Rights::READ);
        b.read(&cap).ok()
    }

    fn fs_live_blocks(&self) -> Option<usize> {
        volume_of(self).map(|b| b.volume().live_blocks())
    }

    fn grant_file(&mut self, task: u64, file: FileId, rights: Rights) -> bool {
        let Some(b) = self.file_backing() else { return false };
        let cap = b.cap_for(file, rights);
        self.install_file_grant(task, file, cap)
    }
}
