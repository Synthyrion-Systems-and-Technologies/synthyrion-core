// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FILE DOOR NEEDS ITS CAPABILITY** (B0-4, lane B0-FS, 2026-10-20; KERNEL-CORE-1).
//!
//! The filesystem left the kernel: `microkernel` defines the `FileBacking` port and the capability-gated door
//! (`MapMemory` mode 3), and `synthyrion_kfile` (lower OS) implements the port over an `synthyrion_fs::Volume`. These tests
//! hold the door itself to account through a SPY that wraps the real backing and counts what the kernel asks of
//! it, so a refusal is shown to happen BEFORE the store is read, and a writeback is shown to be the kernel's
//! own act at the last release, not something the store did by itself.
//!
//! Each test names the planted fault that turns it RED; `90_support/parity/sel4test/plants_b0fs.py` runs every
//! plant, requires a real panic (not a compile error) and restores the exact bytes, checked by SHA-512.
//! The older, broader proofs of the same feature (`file_mappings.rs` F-1..F-n, `kernel_math_sep.rs`, and V-561 in
//! `synthyrion_kmath::sep`) run unchanged through the same port.

#![allow(deprecated)] // drives the file door through the unsealed `Kernel::syscall` exactly as file_mappings.rs does; the door under test is the file grant, not the syscall authority.

use std::cell::Cell;
use std::rc::Rc;

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_capauth::SealedCap;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_fs::Volume;
use synthyrion_kfile::{KernelFiles, VolumeBacking};
use microkernel::{BackingError, FileBacking, FileId, Kernel, MAP_MODE_FILE};

const PAGE: u64 = 4096;

/// A real `VolumeBacking` that counts the calls the kernel makes through the port.
struct Spy {
    inner: VolumeBacking,
    reads: Rc<Cell<usize>>,
    writes: Rc<Cell<usize>>,
    /// When set, every write is refused (a store breaking the backing contract).
    fail: Rc<Cell<bool>>,
}

impl FileBacking for Spy {
    fn cap_for(&self, file: FileId, rights: Rights) -> SealedCap {
        self.inner.cap_for(file, rights)
    }
    fn read(&self, cap: &SealedCap) -> Result<Vec<u8>, BackingError> {
        self.reads.set(self.reads.get() + 1);
        self.inner.read(cap)
    }
    fn write(&mut self, cap: &SealedCap, offset: usize, data: &[u8]) -> Result<(), BackingError> {
        self.writes.set(self.writes.get() + 1);
        if self.fail.get() {
            return Err(BackingError::NotFound);
        }
        self.inner.write(cap, offset, data)
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

struct Fix {
    k: Kernel,
    reads: Rc<Cell<usize>>,
    writes: Rc<Cell<usize>>,
    fail: Rc<Cell<bool>>,
    /// An unconfined task (maps into the kernel's own tree).
    task: u64,
    /// A one-page file seeded with a known word.
    file: FileId,
    /// A second one-page file.
    other: FileId,
}

fn fixture() -> Fix {
    let mut k = Kernel::with_secret(*b"synt.microkernel.filedoor.test.1synt.microkernel.filedoor.test.1");
    let mut vol = Volume::new([0x51; 64]);
    let (file, _) = vol.create();
    let (other, _) = vol.create();
    let wc = vol.cap_for(file, Rights::WRITE);
    vol.write(&wc, 0, &0x0123_4567_89AB_CDEFu64.to_le_bytes()).unwrap();
    let wo = vol.cap_for(other, Rights::WRITE);
    vol.write(&wo, 0, &0x1111_2222_3333_4444u64.to_le_bytes()).unwrap();
    let (reads, writes, fail) = (Rc::new(Cell::new(0)), Rc::new(Cell::new(0)), Rc::new(Cell::new(false)));
    k.attach_file_backing(Box::new(Spy { inner: VolumeBacking::new(vol), reads: reads.clone(), writes: writes.clone(), fail: fail.clone() }));
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    let task = k.spawn_authorized(&auth, false, 1).expect("an unconfined task");
    Fix { k, reads, writes, fail, task, file, other }
}

fn fmap(k: &mut Kernel, id: u64, virt: u64, file: FileId) -> SysResult {
    k.syscall(
        id,
        Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, PAGE, MAP_MODE_FILE, file] },
    )
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, 0, 0, 0] })
}

/// **The door opens only for a task holding a capability the backing verifies, for THAT file, with READ.**
/// Six refusals, each leaving nothing mapped and nothing resident, and the backing is not even READ for the
/// first (no grant) -- then the two genuine grants: READ maps read-only, READ+WRITE maps writable.
/// Planted faults (each one boundary): the grant lookup replaced by a mint; the file-name check dropped;
/// the `WRITABLE` flag forced on.
#[test]
fn the_file_door_opens_only_for_a_capability_the_backing_verifies_for_that_file() {
    let mut f = fixture();
    let (t, file, other) = (f.task, f.file, f.other);
    let snap = |k: &Kernel| (k.translate(t, 0x4000).0, k.resident_file_pages(), k.frames_in_use());
    let before = snap(&f.k);

    // 1. no grant: Denied, and the store was never asked
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Denied, "no grant");
    assert_eq!(f.reads.get(), 0, "refused before the backing was read");
    assert_eq!(snap(&f.k), before);

    // 2. a capability from ANOTHER store's authority: forged as far as this store is concerned
    let foreign = Volume::new([0x99; 64]).cap_for(file, Rights::READ);
    assert!(f.k.install_file_grant(t, file, foreign));
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Denied, "a capability the backing did not mint");
    assert_eq!(snap(&f.k), before);

    // 3. a genuine capability for a DIFFERENT file, installed under this file's name (confused deputy)
    let wrong = f.k.file_backing().unwrap().cap_for(other, Rights::READ);
    assert!(f.k.install_file_grant(t, file, wrong));
    let reads_before = f.reads.get();
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Denied, "a grant names one file");
    assert_eq!(f.reads.get(), reads_before, "refused before the backing was read");
    assert_eq!(snap(&f.k), before);

    // 4. a genuine capability without READ (WRITE only)
    let wonly = f.k.file_backing().unwrap().cap_for(file, Rights::WRITE);
    assert!(f.k.install_file_grant(t, file, wonly));
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Denied, "WRITE alone cannot page a file in");
    assert_eq!(snap(&f.k), before);

    // 5. a genuine capability for a file that does not exist: the store's fact, Invalid
    assert!(f.k.grant_file(t, 777, Rights::READ));
    assert_eq!(fmap(&mut f.k, t, 0x4000, 777), SysResult::Invalid, "no such file");
    assert_eq!(snap(&f.k), before);

    // 6. READ only: maps, the page holds the file's word, and it is NOT writable
    assert!(f.k.grant_file(t, file, Rights::READ));
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Ok(0x4000));
    assert_eq!(f.k.frame_word(t, 0x4000).0, Some(0x0123_4567_89AB_CDEF), "paged in from the backing");
    assert!(!f.k.is_writable(t, 0x4000).0, "a READ grant yields a read-only mapping");
    assert!(!f.k.write_frame_word(t, 0x4000, 0xBAD), "and the write is refused");
    assert_eq!(unmap(&mut f.k, t, 0x4000), SysResult::Ok(PAGE));

    // 7. READ+WRITE: writable
    assert!(f.k.grant_file(t, file, Rights::READ.union(Rights::WRITE)));
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Ok(0x4000));
    assert!(f.k.is_writable(t, 0x4000).0, "a READ+WRITE grant yields a writable mapping");
}

/// **Writeback is the kernel's own act, at the last release, and only for a dirty page.** A clean mapping's
/// teardown writes nothing through the port; a dirty one writes exactly once, with the word the task stored.
/// Planted faults: the dirty test inverted each way (a dirty page lost; a clean page written).
#[test]
fn a_dirty_page_is_written_back_through_the_port_once_at_the_last_release_and_a_clean_one_never() {
    let mut f = fixture();
    let (t, file) = (f.task, f.file);
    assert!(f.k.grant_file(t, file, Rights::READ.union(Rights::WRITE)));

    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Ok(0x4000));
    assert_eq!(unmap(&mut f.k, t, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(f.writes.get(), 0, "a clean page is evicted without touching the store");
    assert_eq!(f.k.resident_file_pages(), 0);

    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Ok(0x4000));
    assert!(f.k.write_frame_word(t, 0x4000, 0xFEED_FACE_CAFE_BEEF));
    assert_eq!(f.writes.get(), 0, "while resident the frame is authoritative; nothing written yet");
    assert_eq!(unmap(&mut f.k, t, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(f.writes.get(), 1, "the dirty page is written back exactly once, at the last release");
    assert_eq!(&f.k.fs_read(file).expect("file")[..8], &0xFEED_FACE_CAFE_BEEFu64.to_le_bytes()[..], "the file holds the stored word");
    assert_eq!(f.k.resident_file_pages(), 0);
}

/// **A store that refuses a writeback is COUNTED, never swallowed and never a ring-0 panic.** The dirty word is lost (the frame is scrubbed), the
/// failure counter moves exactly once, and the kernel carries on. Planted fault: the counter is not advanced -> this goes RED.
#[test]
fn a_refused_writeback_is_counted_and_does_not_panic_the_kernel() {
    let mut f = fixture();
    let (t, file) = (f.task, f.file);
    assert!(f.k.grant_file(t, file, Rights::READ.union(Rights::WRITE)));
    assert_eq!(f.k.lost_writebacks(), 0);
    assert_eq!(fmap(&mut f.k, t, 0x4000, file), SysResult::Ok(0x4000));
    assert!(f.k.write_frame_word(t, 0x4000, 0xDEAD_BEEF));
    f.fail.set(true);
    assert_eq!(unmap(&mut f.k, t, 0x4000), SysResult::Ok(PAGE), "the unmap itself succeeds");
    assert_eq!(f.k.lost_writebacks(), 1, "the refused writeback is counted");
    assert_eq!(f.k.resident_file_pages(), 0, "and the page left the cache");
}

/// **With nothing attached the door is closed, and says so.** `Invalid`, never `Ok` and never an anonymous
/// fallthrough; and a grant cannot be installed. Planted fault: the no-backing refusal removed.
#[test]
fn with_no_backing_attached_the_file_door_is_invalid_and_grants_are_refused() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.filedoor.test.2synt.microkernel.filedoor.test.2");
    let auth = k.sealed_spawn_cap(Rights::WRITE);
    let t = k.spawn_authorized(&auth, false, 1).expect("task");
    assert!(!k.file_backing_attached() && !k.volume_attached());
    let donor = Volume::new([1; 64]).cap_for(1, Rights::READ);
    assert!(!k.install_file_grant(t, 1, donor), "no store, no grant");
    assert!(!k.grant_file(t, 1, Rights::READ));
    assert_eq!(fmap(&mut k, t, 0x4000, 1), SysResult::Invalid, "nowhere to send it");
    assert_eq!(k.translate(t, 0x4000).0, None, "and not a silent anonymous map");
    assert_eq!(k.resident_file_pages(), 0);
}
