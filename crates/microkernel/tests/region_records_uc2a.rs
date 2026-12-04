// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! **HEAP-UC unit 2a (RED-first tests, written before the code): a task's mapped REGIONS are records in the mapper's charged frames, not a per-task heap `Vec`** (`Task.maps`).
//! Rulings (coordinator 2026-11-12): F1 a region record is `r0` task id, `r1` virt | REGION flag, `r2` per-task chain, `r3` LIVE | len, and a length that does not fit 32 bits is REFUSED (never
//! truncated); F2 a charged `map_frame` takes a SECOND record, refused BEFORE any table or record is built when the donated frames cannot cover it; F3 kernel paths walk the chain, `mappings()` is a
//! host / test accessor (the tests below read it only through `.to_vec()`, which compiles against the slice it returns today and the `Vec` it returns after).
//! RED on main (before 2a): `a_regions_bookkeeping_is_not_a_kernel_heap_entry` and `legacy_regions_keep_no_heap_vec` fail (the per-task `Vec` doubles to 4 KiB / 8 KiB); the behavioural tests pass on both.
//! Strength: HOST-TESTED.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::{Kernel, RetypeKind};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const BOX: u64 = 0xA000_0000;
const VA: u64 = 0x5000_0000;
const PAGE: u64 = 4096;

fn kernel(tag: &[u8; 64]) -> Kernel {
    Kernel::with_secret(*tag)
}

fn task_in_box(k: &mut Kernel, root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, root), Ok(true));
    t
}

fn map_anon(k: &mut Kernel, t: u64, v: u64, len: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, len, 0, 0] })
}

fn unmap(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}

/// F28d unit A: the bytes the HOST EMULATION of the table window holds for `frames` window frames (a table frame of 512 words and a sidecar of 1024 `u32`s, boxed: 4096 + 4096). On the machine the window is the
/// arch layer's reserved memory, not heap; on the host the emulation is heap by construction, so a measure of "kernel heap kept" subtracts exactly what the window itself holds and nothing else.
const EMU_FRAME_BYTES: i64 = 512 * 8 + 1024 * 4;

fn emu(k: &Kernel) -> i64 {
    k.space_heap_census().0.window_table_pages as i64 * EMU_FRAME_BYTES
}

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// **RED on main: 200 frame-object mappings of one task keep no per-task region `Vec` on the kernel heap.** Main keeps them in `Task.maps`, which doubles to capacity 256 (4,096 B); after 2a they are
/// region records in frames, so the kept heap is below one small allocation. (The mapping records of HEAP-UC piece 1 are already in frames; this isolates the regions.)
#[test]
fn a_regions_bookkeeping_is_not_a_kernel_heap_entry() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.regn1synt.microkernel.heap.uc2a.regn1");
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, BOX);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(t, &f, VA, false, false, None), Ok(()));
    let n = 200u64;
    let e0 = emu(&k);
    let (ok, c) = synthyrion_testalloc::measure(|| (1..=n).all(|i| k.map_frame(t, &f, VA + i * PAGE, false, false, None).is_ok()));
    assert!(ok, "every mapping succeeded");
    let c = synthyrion_testalloc::Counts { bytes_allocated: (live(&c) - (emu(&k) - e0)).max(0) as u64, bytes_deallocated: 0, ..c.clone() };
    assert!(live(&c) <= 512, "{} heap bytes kept for {n} regions: the task's region list is a heap Vec", live(&c));
    assert_eq!(k.mappings(t).0.map(|m| m.to_vec()).map(|v| v.len()), Some(n as usize + 1), "and every region is still listed");
}

/// **RED on main: 300 legacy anonymous regions of one task keep no heap `Vec`** (the legacy path of an uncharged box; its record frames come from the arena by HEAP-BORN-EXCEPTION-1).
#[test]
fn legacy_regions_keep_no_heap_vec() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.regn2synt.microkernel.heap.uc2a.regn2");
    let t = task_in_box(&mut k, BOX);
    assert!(matches!(map_anon(&mut k, t, VA, PAGE), SysResult::Ok(_)));
    let n = 300u64;
    // adjacent pages: all 300 stay inside the ONE page table the first map built (a second page table is a heap allocation of the legacy tree itself, measured in step 5 of a probe: 6,176 B, not a region)
    let e0 = emu(&k);
    let (ok, c) = synthyrion_testalloc::measure(|| (1..=n).all(|i| matches!(map_anon(&mut k, t, VA + i * PAGE, PAGE), SysResult::Ok(_))));
    assert!(ok);
    let c = synthyrion_testalloc::Counts { bytes_allocated: (live(&c) - (emu(&k) - e0)).max(0) as u64, bytes_deallocated: 0, ..c.clone() };
    assert!(live(&c) <= 1024, "{} heap bytes kept for {n} legacy regions: the task's region list is a heap Vec", live(&c));
    assert_eq!(k.mappings(t).0.map(|m| m.to_vec()).map(|v| v.len()), Some(n as usize + 1));
}

/// **Behaviour kept (passes before and after): `mappings` lists regions in map order, `Unmap` removes exactly the named region, an address that is not a region start is `Invalid`, and the freed
/// page is gone.** A removal in the middle keeps the order of the rest.
#[test]
fn regions_keep_map_order_and_unmap_removes_exactly_one() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.ordr1synt.microkernel.heap.uc2a.ordr1");
    let t = task_in_box(&mut k, BOX);
    for (i, len) in [PAGE, 2 * PAGE, PAGE].into_iter().enumerate() {
        assert!(matches!(map_anon(&mut k, t, VA + i as u64 * 0x10_0000, len), SysResult::Ok(_)));
    }
    let want = vec![(VA, PAGE), (VA + 0x10_0000, 2 * PAGE), (VA + 0x20_0000, PAGE)];
    assert_eq!(k.mappings(t).0.map(|m| m.to_vec()), Some(want.clone()), "map order");
    assert_eq!(unmap(&mut k, t, VA + 0x10_0000 + PAGE), SysResult::Invalid, "inside a region is not its start");
    assert_eq!(unmap(&mut k, t, VA + 0x10_0000), SysResult::Ok(2 * PAGE));
    assert_eq!(k.mappings(t).0.map(|m| m.to_vec()), Some(vec![want[0], want[2]]), "the others keep their order");
    assert_eq!(unmap(&mut k, t, VA + 0x10_0000), SysResult::Invalid, "already gone");
}

/// **Behaviour kept: a frame object's mapping is a region of the mapping task, `frame_unmap` removes it, and a region of a task is not listed under another task of the same space.**
#[test]
fn a_frame_mapping_is_a_region_of_its_task_and_frame_unmap_removes_it() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.frmr1synt.microkernel.heap.uc2a.frmr1");
    let root = k.create_root_untyped(2048).expect("region");
    let t1 = task_in_box(&mut k, BOX);
    let t2 = task_in_box(&mut k, BOX);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(t1, &f, VA, true, false, None), Ok(()));
    assert_eq!(k.mappings(t1).0.map(|m| m.to_vec()), Some(vec![(VA, PAGE)]));
    assert_eq!(k.mappings(t2).0.map(|m| m.to_vec()), Some(vec![]), "a region belongs to the task that mapped it");
    k.frame_unmap(&f, t1, VA).expect("unmap");
    assert_eq!(k.mappings(t1).0.map(|m| m.to_vec()), Some(vec![]));
}

/// **A length that does not fit the region record is REFUSED, never truncated** (F1): a legacy map of 4 GiB (`1 << 32` bytes, the first length a 32-bit field cannot hold) is `Invalid` and lists nothing.
#[test]
fn a_length_past_the_record_field_is_refused_not_truncated() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.lenr1synt.microkernel.heap.uc2a.lenr1");
    let t = task_in_box(&mut k, BOX);
    assert_eq!(map_anon(&mut k, t, VA, 1u64 << 32), SysResult::Invalid);
    assert_eq!(map_anon(&mut k, t, VA, (1u64 << 32) + PAGE), SysResult::Invalid);
    assert_eq!(k.mappings(t).0.map(|m| m.to_vec()), Some(vec![]), "a refused map lists nothing");
}

/// **A task's regions leave with its space (disposal), and the frames the records used come back.**
#[test]
fn disposing_the_space_returns_the_region_record_frames() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.disp1synt.microkernel.heap.uc2a.disp1");
    let t = task_in_box(&mut k, BOX);
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    let free0 = k.frames_free();
    for i in 0..300u64 {
        assert!(matches!(map_anon(&mut k, t, VA + i * PAGE * 2, PAGE), SysResult::Ok(_)));
    }
    assert!(k.frames_free() < free0 - 300, "the pages, the tables and the record frames are charged to the mapper");
    assert_eq!(k.dispose_authorized(&sb, BOX), Ok(true));
    assert_eq!(k.frames_free(), free0, "every page, table and record frame is back");
}

/// **Kernel paths read the chain, not a Vec** (F3): the IPC-buffer check walks a task's 60 regions 200 times and allocates NOTHING. PLANT `plant_uc2a_kernel_path_vec` (the walk builds the host
/// accessor's `Vec`) turns it RED.
#[test]
fn the_ipc_buffer_check_walks_the_chain_and_allocates_nothing() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.ipcb1synt.microkernel.heap.uc2a.ipcb1");
    let t = task_in_box(&mut k, BOX);
    for i in 0..60u64 {
        assert!(matches!(map_anon(&mut k, t, VA + i * PAGE * 2, PAGE), SysResult::Ok(_)));
    }
    let c = k.sealed_task_cap(t, Rights::WRITE);
    let buf = VA + 3 * PAGE * 2;
    assert_eq!(k.tcb_set_ipc_buffer(&c, buf), SysResult::Ok(0));
    let (n, counts) = synthyrion_testalloc::measure(|| (0..200).filter(|_| k.ipc_buffer_of(t) == Some(buf)).count());
    assert_eq!(n, 200);
    assert_eq!(counts.bytes_allocated, 0, "the walk allocated {} bytes: a kernel path built a Vec", counts.bytes_allocated);
}

/// **A task that exits returns its region records to the mapper** (retire): task 1 maps 300 regions (3 record frames) and exits; task 2 of the same box maps 300 regions elsewhere (same page directory, the
/// same two page tables) and costs exactly its 300 pages (a heap-born tree keeps its tables off the arena): its records are the departed task's, reused from the mapper's free list, with no new record frame. PLANT
/// `plant_uc2a_retire_keeps_regions` (the exit leaves the chain in place) turns it RED: 3 more frames.
#[test]
fn a_task_that_exits_returns_its_region_records_to_the_mapper() {
    let mut k = kernel(b"synt.microkernel.heap.uc2a.exit1synt.microkernel.heap.uc2a.exit1");
    let t1 = task_in_box(&mut k, BOX);
    for i in 0..300u64 {
        assert!(matches!(map_anon(&mut k, t1, VA + i * PAGE * 2, PAGE), SysResult::Ok(_)));
    }
    assert_eq!(k.syscall(t1, Request { call: Syscall::Exit, cap: Cap::new(ObjKind::Task, t1, Rights::EMPTY), args: [0; 4] }), SysResult::Ok(0), "the task exits");
    let t2 = task_in_box(&mut k, BOX);
    let free1 = k.frames_free();
    for i in 0..300u64 {
        assert!(matches!(map_anon(&mut k, t2, VA + 0x100_0000 + i * PAGE * 2, PAGE), SysResult::Ok(_)));
    }
    let cost = free1 - k.frames_free();
    // F28d unit A: the 300 pages (stride 8 KiB, 2.4 MB from 16 MiB) need TWO new page tables in this tree, each a table frame and its sidecar (`TABLE_COST_FRAMES` = 2), supplied from the arena (MEASURED: cost 304). No record frame.
    const NEW_TABLES: u64 = 2;
    assert_eq!(cost as u64, 300 + NEW_TABLES * microkernel::TABLE_COST_FRAMES as u64, "exactly its 300 pages and its two new tables' pairs: the regions' records are reused, no record frame is drawn (cost {cost})");
}
