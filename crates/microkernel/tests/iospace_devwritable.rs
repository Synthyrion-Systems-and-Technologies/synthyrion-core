// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F28d map_frame M4: **"can a device write this frame?" is a counter read, not a scan of every I/O space's mappings.** The kernel asks it when a frame is deleted, frozen, retyped or converted. It used to read
//! one leaf record per mapping of every space (up to `MAX_IO_MAPS`); it is now a per-frame count of writable I/O mappings, kept at the two places a mapping is made and removed. Each test names the cargo
//! feature (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test iospace_devwritable --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, IoError, IoMmu, Kernel, RetypeKind, SpaceHandle, IOMMU_OBJECT};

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

fn world() -> (Kernel, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.iospace.devw.01synt.microkernel.iospace.devw.01");
    let rt = k.boot_root_task(&[512], &[BootDevice { object: IOMMU_OBJECT, rights: Rights::WRITE }], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let (auth, ut) = (rt.devices[0], rt.untyped[0]);
    k.attach_iommu(&auth, Box::new(Quiet)).expect("attach");
    (k, auth, ut)
}

/// **The answer is right, and asking it reads NO mapping record.** Thirty read-only mappings of thirty frames and one writable mapping of a thirty-first (twice, at two addresses): the question about the
/// writable frame is true, about a read-only frame false, about an unmapped frame false; unmapping one of the two writable mappings leaves it true, unmapping the other makes it false; and destroying
/// the space makes every answer false. Over the whole sequence the scan counter (`io_scan_steps`, leaf records read by the physical-page scan) does not move. Planted fault `plant_f28d_devw_scan` (the
/// question scans again) -> RED on the step count. `plant_f28d_devw_not_dropped` (an unmap does not lower the count) -> RED on the answer after the unmap.
#[test]
fn the_device_writable_question_reads_a_counter_and_stays_right() {
    let (mut k, auth, ut) = world();
    let sp = k.iospace_create(&auth).expect("create");
    let mut frames = Vec::new();
    for _ in 0..4 {
        frames.extend(k.retype(&ut, RetypeKind::Frame, 8).expect("frames"));
    }
    let writable = frames.remove(0);
    let unmapped = frames.pop().expect("a spare frame");
    for warm in [0x1000u64, 0x20_1000] {
        assert_eq!(k.iospace_map(&sp, &writable, warm, false), Ok(()));
        assert_eq!(k.iospace_unmap(&sp, warm), Ok(()));
    }
    for (i, f) in frames.iter().enumerate() {
        assert_eq!(k.iospace_map(&sp, f, 0x30_0000 + (i as u64) * 0x1000, false), Ok(()));
    }
    assert_eq!(k.iospace_map(&sp, &writable, 0x40_0000, true), Ok(()));
    assert_eq!(k.iospace_map(&sp, &writable, 0x40_1000, true), Ok(()));
    let before = microkernel::io_scan_steps();
    assert_eq!(k.device_writable_probe(&writable), Some(true), "a frame with a writable I/O mapping");
    assert_eq!(k.device_writable_probe(&frames[3]), Some(false), "a frame mapped read-only only");
    assert_eq!(k.device_writable_probe(&unmapped), Some(false), "a frame no space maps");
    assert_eq!(k.iospace_unmap(&sp, 0x40_0000), Ok(()));
    assert_eq!(k.device_writable_probe(&writable), Some(true), "one writable mapping is left");
    assert_eq!(k.iospace_unmap(&sp, 0x40_1000), Ok(()));
    assert_eq!(k.device_writable_probe(&writable), Some(false), "no writable mapping is left");
    assert_eq!(k.iospace_map(&sp, &writable, 0x50_0000, true), Ok(()));
    assert_eq!(k.device_writable_probe(&writable), Some(true), "mapped writable again");
    assert_eq!(k.iospace_destroy(&sp, &auth), Ok(()));
    assert_eq!(k.device_writable_probe(&writable), Some(false), "the space is gone: no device can write it");
    let steps = microkernel::io_scan_steps() - before;
    assert_eq!(steps, 0, "the question read {steps} leaf records; it must read none");
}
