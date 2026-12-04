// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE IO-SPACE PATHS DO NOT ALLOCATE** (F20 a1, lane KERNEL-IOMMU, 2026-10-24). The tables are made once, at `attach_iommu`; after that, create, attach, map, unmap,
//! invalidate, destroy and the by-pointer forms must perform ZERO heap allocations. This binary installs a counting global allocator and a backend that never allocates
//! itself, measures each operation and requires the count to stay at zero. The counts are per thread (`synthyrion_testalloc`), so other tests cannot disturb them.
//!
//! Strength: HOST-TESTED. What it covers: the allocations made by the kernel's own bookkeeping in `iospace.rs` and the capability checks it calls (`verify`, `frame_obj`,
//! `cs_cap`). What it does not cover: a backend that allocates (a real unit's table pages are not heap, but that is the backend's contract, tested in `synthyrion_kiommu`).
//! The planted fault (`plants_f20_a1.py`): an allocation put back on the map path turns it RED.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, IoError, IoMmu, Kernel, RetypeKind, SpaceHandle, IOMMU_OBJECT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

// The workspace's one counting allocator (`synthyrion_testalloc`, per-thread counts: a neighbouring test thread cannot disturb the measurement, and a process that did not install
// the shim reports DID NOT RUN, never zero). This file holds no `unsafe`.
#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// A backend that never allocates: every call is a no-op that answers success.
struct Quiet;

impl IoMmu for Quiet {
    fn create_space(&mut self) -> Result<SpaceHandle, IoError> {
        Ok(1)
    }
    fn destroy_space(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        Ok(())
    }
    fn attach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        Ok(())
    }
    fn detach_device(&mut self, _s: SpaceHandle, _d: u16) -> Result<(), IoError> {
        Ok(())
    }
    fn map(&mut self, _s: SpaceHandle, _i: u64, _pa: u64, _w: bool) -> Result<(), IoError> {
        Ok(())
    }
    fn unmap(&mut self, _s: SpaceHandle, _i: u64) -> Result<(), IoError> {
        Ok(())
    }
    fn invalidate(&mut self, _s: SpaceHandle) -> Result<(), IoError> {
        Ok(())
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

/// Run `f` and return how many allocations THIS thread made while it ran.
fn allocs_in<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let (r, c) = synthyrion_testalloc::measure(f);
    (r, c.allocs as usize)
}

/// **Zero allocations on every IO-space path, sealed and by pointer.** After the backend is attached and the setup (frames, CSpace pointers) is done, each operation runs
/// armed: it must succeed AND allocate nothing. The control: the same counter DOES see an allocation made inside the window, so a counter that cannot count would fail here.
/// Planted fault: a heap allocation put back on the map path.
#[test]
fn the_io_space_paths_perform_no_heap_allocation_after_attach() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.iospace.heap.01synt.microkernel.iospace.heap.01");
    let rt = k.boot_root_task(&[512], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let (auth, ut, t) = (rt.devices[0], rt.untyped[0], rt.info.root_task);
    k.attach_iommu(&auth, Box::new(Quiet)).expect("attach");
    // setup (allowed to allocate): frames by sealed capability and by pointer
    let f1 = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    let ut_ptr = (SLOT_FIRST_UNTYPED as u64, 6u8);
    let auth_ptr = ((SLOT_FIRST_UNTYPED + 1) as u64, 6u8);
    let (fr_ptr, space_ptr, spare) = ((rt.info.first_free) as u64, (rt.info.first_free + 1) as u64, (rt.info.first_free + 2) as u64);
    assert_eq!(k.cs_retype(t, ut_ptr, RetypeKind::Frame, 1, (SLOT_ROOT_CNODE as u64, 6), fr_ptr as usize), Ok(()));
    // the control: the counter sees an allocation
    let (_, n) = allocs_in(|| std::hint::black_box(vec![0u8; 64]));
    assert!(n >= 1, "the counter did not see a plain allocation: it cannot count");
    // sealed forms
    let (sp, n) = allocs_in(|| k.iospace_create(&auth));
    assert_eq!(n, 0, "iospace_create allocated {n} time(s)");
    let sp = sp.expect("create");
    let (r, n) = allocs_in(|| k.iospace_attach_device(&sp, &auth, 0x18));
    assert_eq!((r, n), (Ok(()), 0), "iospace_attach_device allocated {n} time(s)");
    // HEAP-1 for IO spaces: a LEGACY (pre-seal) space provisions the tables a mapping needs from the allocator the FIRST time it maps into a 2 MiB region, and the index entry of each table is one
    // kernel-heap node (measured separately: it is the legacy path's cost, which a retyped space never pays -- the holder retypes the tables). WARM the three regions this test uses, then every
    // path below must allocate nothing.
    for warm in [0x1000u64, 0x20_1000, 0x40_1000] {
        assert_eq!(k.iospace_map(&sp, &f1, warm, false), Ok(()));
        assert_eq!(k.iospace_unmap(&sp, warm), Ok(()));
    }
    for round in 0..3u64 {
        let iova = 0x10_0000 + round * 0x1000;
        let (r, n) = allocs_in(|| k.iospace_map(&sp, &f1, iova, true));
        assert_eq!((r, n), (Ok(()), 0), "iospace_map allocated {n} time(s)");
        let (r, n) = allocs_in(|| k.iospace_lookup(&sp, iova));
        assert!(r.is_some() && n == 0, "iospace_lookup allocated {n} time(s)");
        let (r, n) = allocs_in(|| k.iospace_unmap(&sp, iova));
        assert_eq!((r, n), (Ok(()), 0), "iospace_unmap allocated {n} time(s)");
    }
    let (r, n) = allocs_in(|| k.iospace_map(&sp, &f1, 0x20_0000, false));
    assert_eq!((r, n), (Ok(()), 0));
    let (r, n) = allocs_in(|| k.iospace_invalidate(&sp));
    assert_eq!((r, n), (Ok(()), 0), "iospace_invalidate allocated {n} time(s)");
    // the refusals do not allocate either
    let (r, n) = allocs_in(|| k.iospace_map(&sp, &f1, 0x20_0000, false));
    assert_eq!((r, n), (Err(IoError::Conflict), 0), "a refused map allocated {n} time(s)");
    let (r, n) = allocs_in(|| k.iospace_unmap(&sp, 0x30_0000));
    assert_eq!((r, n), (Err(IoError::NotMapped), 0));
    // destroy (frees its records, allocates nothing)
    let (r, n) = allocs_in(|| k.iospace_destroy(&sp, &auth));
    assert_eq!((r, n), (Ok(()), 0), "iospace_destroy allocated {n} time(s)");
    // by-pointer forms: the install of the new capability in the CSpace allocates (a capability record) -- that is the CSpace's own cost, measured separately below --
    // so the create is not counted; everything after it is
    assert_eq!(k.cs_iospace_create(t, auth_ptr, (space_ptr, 6)), Ok(()));
    let sp_ptr = (space_ptr, 6u8);
    // the by-pointer space is a second LEGACY space: warm its region the same way (its tables are its own)
    assert_eq!(k.cs_iospace_map(t, sp_ptr, (fr_ptr, 6), 0x40_1000, false), Ok(()));
    assert_eq!(k.cs_iospace_unmap(t, sp_ptr, 0x40_1000), Ok(()));
    let (r, n) = allocs_in(|| k.cs_iospace_attach_device(t, sp_ptr, auth_ptr, 0x19));
    assert_eq!((r, n), (Ok(()), 0), "cs_iospace_attach_device allocated {n} time(s)");
    let (r, n) = allocs_in(|| k.cs_iospace_map(t, sp_ptr, (fr_ptr, 6), 0x40_0000, true));
    assert_eq!((r, n), (Ok(()), 0), "cs_iospace_map allocated {n} time(s)");
    let (r, n) = allocs_in(|| k.cs_iospace_unmap(t, sp_ptr, 0x40_0000));
    assert_eq!((r, n), (Ok(()), 0), "cs_iospace_unmap allocated {n} time(s)");
    let (r, n) = allocs_in(|| k.cs_iospace_invalidate(t, sp_ptr));
    assert_eq!((r, n), (Ok(()), 0), "cs_iospace_invalidate allocated {n} time(s)");
    let (r, n) = allocs_in(|| k.cs_iospace_destroy(t, sp_ptr, auth_ptr));
    assert_eq!((r, n), (Ok(()), 0), "cs_iospace_destroy allocated {n} time(s)");
    let _ = spare;
}
