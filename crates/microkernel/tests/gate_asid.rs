// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F21 U3 (lane KERNEL-VSPACE), the ASID and VSpace rows of the kernel gate (`gate/asid_rows.rs`): 89 `asid_assign`, 90 `frame_flush`, 91 `frame_unify`, 92 `frame_unmap`, 106 `asid_pool_make`. A trap
//! carries a selector, a capability ADDRESS (`cptr` + `depth`) resolved in the CALLER'S OWN CSpace, and register arguments. Host tests of the model kernel through `Kernel::kernel_gate`, NOT a hardware
//! run. Each test names the cargo feature (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test gate_asid --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::{RETYPE_KIND_ASID_CONTROL_FLAG, RETYPE_KIND_ASID_POOL_FLAG, RETYPE_KIND_TASK_FLAG};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, RootTask, SpaceSwitch, UserMem, SLOT_ROOT_CNODE, SLOT_FIRST_UNTYPED, WIRED};

const ROWS: [u32; 5] = [89, 90, 91, 92, 106];
const S_ROOT_CNODE: u64 = SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = SLOT_FIRST_UNTYPED as u64;
const S_CTL: u64 = 10;
const S_POOL: u64 = 11;
const S_POOL2: u64 = 12;
const S_TASK_A: u64 = 20; // placed in its own address space, Task cap READ | WRITE | GRANT
const S_TASK_B: u64 = 21; // placed in its own address space
const S_TASK_C: u64 = 22; // NOT placed (born parked)
const S_TASK_A_RO: u64 = 23; // task A again, READ only
const S_FRAME: u64 = 30; // a 4 KiB frame mapped in A at VA, READ | WRITE | MAP
const S_FRAME_RO: u64 = 31; // the same frame, READ only
const S_FRAME_NOMAP: u64 = 32; // the same frame, READ | WRITE
const S_CTL_RO: u64 = 13; // the control again, READ only
const VA: u64 = 0x5000_0000;
const DEPTH: u64 = 6;

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

struct World {
    k: Kernel,
    root: u64,
    rt: RootTask,
    a: u64,
    b: u64,
    frame: synthyrion_capauth::SealedCap,
}

fn call(selector: u64, cptr: u64, args: [u64; 4]) -> GateCall {
    GateCall { selector, cptr, depth: DEPTH, args }
}

fn g(w: &mut World, sel: u64, cptr: u64, args: [u64; 4]) -> microkernel::GateReturn {
    let root = w.root;
    w.k.kernel_gate(root, call(sel, cptr, args), &mut NoMem)
}

/// The task id behind a Task capability slot (`cap_inspect`, row 67, needs memory: read it through the host-side CSpace view instead).
fn task_of(k: &Kernel, root: u64, slot: u64) -> u64 {
    let v = k.cs_lookup(root, slot, DEPTH as u8).expect("the slot resolves").expect("the slot holds a capability");
    v.object
}

/// A boot world: the root task holds its boot capabilities; three Task objects are retyped out of its untyped THROUGH THE GATE (slots 20..22), A and B are placed in their own address spaces with an
/// anchor page each (so the spaces exist), a frame is mapped in A at `VA`, the frame sits in three slots (full, READ only, no MAP).
fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.asid.0001.synt.microkernel.gate.asid.0001.");
    let rt = k.boot_root_task(&[64], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let root = rt.info.root_task;
    let r = k.kernel_gate(root, call(48, S_UNTYPED, [RETYPE_KIND_TASK_FLAG, 3, S_ROOT_CNODE, S_TASK_A]), &mut NoMem);
    assert_eq!((r.status, r.value), (st::OK, 3));
    let (a, b) = (task_of(&k, root, S_TASK_A), task_of(&k, root, S_TASK_B));
    // two address spaces besides the kernel's are two partitions: a partition schedule must exist before the second is placed (SCHED-DOMAIN-1)
    let win = |p: u64| microkernel::Window { partition: p, ticks: 1 };
    assert_eq!(k.set_partition_schedule_sealed(&rt.schedule, vec![win(0x1000), win(0xA000_0000), win(0xB000_0000)]), synthyrion_abi::SysResult::Ok(3));
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.place_authorized(&sb, a, 0xA000_0000), Ok(true));
    assert_eq!(k.place_authorized(&sb, b, 0xB000_0000), Ok(true));
    let ut = rt.untyped[0];
    for (t, v) in [(a, 0x7FFF_0000u64), (b, 0x7FFF_0000u64)] {
        let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0];
        assert_eq!(k.map_frame(t, &anchor, v, true, false, None), Ok(()));
    }
    let frame = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(a, &frame, VA, true, false, None), Ok(()));
    let rw = Rights::READ.union(Rights::WRITE).union(Rights::MAP);
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_FRAME as usize, ObjKind::Memory, frame.object(), rw, 0).expect("frame slot");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_FRAME_RO as usize, ObjKind::Memory, frame.object(), Rights::READ, 0).expect("read-only frame slot");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_FRAME_NOMAP as usize, ObjKind::Memory, frame.object(), Rights::READ.union(Rights::WRITE), 0).expect("no-MAP frame slot");
    let mut w = World { k, root, rt, a, b, frame };
    // the ASID control, retyped through the gate; a READ-only copy of it
    let r = g(&mut w, 48, S_UNTYPED, [RETYPE_KIND_ASID_CONTROL_FLAG, 1, S_ROOT_CNODE, S_CTL]);
    assert_eq!((r.status, r.value), (st::OK, 1), "the ASID control");
    let r = g(&mut w, 61, S_CTL_RO, [S_CTL, u64::from(Rights::READ.bits()), 0, 0]);
    assert_eq!(r.status, st::OK, "a READ-only copy of the control");
    let r = g(&mut w, 61, S_TASK_A_RO, [S_TASK_A, u64::from(Rights::READ.bits()), 0, 0]);
    assert_eq!(r.status, st::OK, "a READ-only copy of task A");
    w
}

/// **Every ASID / VSpace row is wired and none answers NOT_WIRED; a selector no row defines does.** Planted fault `plant_gate_asid_dropped` (the rows fall through to NOT_WIRED) -> RED, naming the
/// selector. The unserved selector is OUT OF THE TABLE (4001): a row number that might be wired later would make this test lie.
#[test]
fn every_asid_row_is_wired_and_an_out_of_table_selector_is_not() {
    let mut w = world();
    for sel in ROWS {
        assert!(WIRED.contains(&sel), "row {sel} must be in WIRED");
        let r = g(&mut w, u64::from(sel), S_CTL, [0, 0, 0, 0]);
        assert_ne!(r.status, st::NOT_WIRED, "row {sel} answered NOT_WIRED: the selector is not served");
    }
    assert_eq!(g(&mut w, 4001, S_CTL, [0; 4]).status, st::NOT_WIRED, "a selector no row defines is NOT_WIRED, never another call");
}

/// **The ASID control is made by retype (one per kernel) and only it mints pools; a bare pool retype is refused.** Success: the pool lands in the named slot and the call answers the PCID count. Refusals,
/// each with its exact status: a second control `INVALID`; the RETYPE_KIND_ASID_POOL_FLAG retype `INVALID`; a frame / the untyped in the control's place `INVALID`; a READ-only control copy `DENIED`; an
/// empty slot `LOOKUP`; depth 0 `INVALID`; 0, 4096 and 70,000 PCIDs `INVALID`; an occupied destination `ALREADY_MAPPED`; a request past the last free PCID `EXHAUSTED`, leaving the budget intact.
/// Planted faults: `plant_vs_pool_make_nocontrol` (any WRITE Memory capability mints) -> RED (the depth check is layered with the CSpace lookup's own, so no plant can convict it alone).
#[test]
fn only_the_asid_control_mints_pools_through_the_gate() {
    let mut w = world();
    assert_eq!(g(&mut w, 48, S_UNTYPED, [RETYPE_KIND_ASID_CONTROL_FLAG, 1, S_ROOT_CNODE, 40]).status, st::INVALID, "a second control");
    assert_eq!(g(&mut w, 48, S_UNTYPED, [RETYPE_KIND_ASID_POOL_FLAG | 4, 1, S_ROOT_CNODE, 41]).status, st::INVALID, "a bare pool retype names no PCID range");
    let r = g(&mut w, 106, S_CTL, [S_UNTYPED, 4, S_ROOT_CNODE, S_POOL]);
    assert_eq!((r.status, r.value), (st::OK, 4), "the pool: its PCID count comes back");
    let v = w.k.cs_lookup(w.root, S_POOL, DEPTH as u8).expect("the slot resolves").expect("the pool capability is in its slot");
    assert_eq!(v.kind, ObjKind::Memory);
    assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, 4, S_ROOT_CNODE, S_POOL]).status, st::ALREADY_MAPPED, "the destination slot is occupied");
    assert_eq!(g(&mut w, 106, S_FRAME, [S_UNTYPED, 4, S_ROOT_CNODE, 42]).status, st::INVALID, "a frame is not the control");
    assert_eq!(g(&mut w, 106, S_UNTYPED, [S_UNTYPED, 4, S_ROOT_CNODE, 42]).status, st::INVALID, "an untyped is not the control");
    assert_eq!(g(&mut w, 106, S_CTL_RO, [S_UNTYPED, 4, S_ROOT_CNODE, 42]).status, st::DENIED, "no WRITE on the control");
    assert_eq!(g(&mut w, 106, 33, [S_UNTYPED, 4, S_ROOT_CNODE, 42]).status, st::LOOKUP, "an empty slot");
    let root = w.root;
    assert_eq!(w.k.kernel_gate(root, GateCall { selector: 106, cptr: S_CTL, depth: 0, args: [S_UNTYPED, 4, S_ROOT_CNODE, 42] }, &mut NoMem).status, st::INVALID, "depth 0");
    for bad in [0u64, 4096, 70_000] {
        assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, bad, S_ROOT_CNODE, 42]).status, st::INVALID, "{bad} PCIDs");
    }
    // 4 PCIDs are taken; the rest is 4,091: one more than that is EXHAUSTED and takes nothing, the exact remainder fits
    assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, 4092, S_ROOT_CNODE, 42]).status, st::EXHAUSTED);
    let r = g(&mut w, 106, S_CTL, [S_UNTYPED, 4091, S_ROOT_CNODE, S_POOL2]);
    assert_eq!((r.status, r.value), (st::OK, 4091), "a refused request left the budget intact");
}

/// **`asid_assign` binds a TASK's address space to a pool: it needs WRITE on the pool AND WRITE on the Task capability, and never the kernel's own space.** Success then `space_switch` answers a PCID of the
/// pool's range; refusals: assigned twice `INVALID`; a Task capability that is READ only `DENIED`; a pool slot that holds a task `DENIED`; a frame in the pool's place `INVALID`; an unplaced task `INVALID`;
/// the root task (the kernel's address space) `INVALID`. Planted fault `plant_vs_assign_kernel_root` (the kernel's own space may be assigned) -> RED.
#[test]
fn asid_assign_needs_the_pool_and_the_task_and_never_binds_the_kernels_own_space() {
    let mut w = world();
    assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, 4, S_ROOT_CNODE, S_POOL]).status, st::OK);
    assert_eq!(g(&mut w, 89, S_POOL, [S_TASK_A_RO, 0, 0, 0]).status, st::DENIED, "the task capability is READ only");
    assert_eq!(g(&mut w, 89, S_TASK_A, [S_TASK_A, 0, 0, 0]).status, st::DENIED, "a task capability in the pool's place");
    assert_eq!(g(&mut w, 89, S_POOL, [S_FRAME, 0, 0, 0]).status, st::DENIED, "a frame in the task's place");
    assert_eq!(g(&mut w, 89, S_FRAME, [S_TASK_A, 0, 0, 0]).status, st::INVALID, "a frame is not a pool");
    assert_eq!(g(&mut w, 89, S_POOL, [S_TASK_C, 0, 0, 0]).status, st::INVALID, "an unplaced task has no address space");
    // give the kernel's own space a mapping so it EXISTS (a space that does not exist is refused for that reason alone)
    let kframe = w.k.retype(&w.rt.untyped[0], RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(w.k.map_frame(w.root, &kframe, 0x6000_0000, true, false, None), Ok(()));
    assert_eq!(g(&mut w, 89, S_POOL, [1, 0, 0, 0]).status, st::INVALID, "the root task runs in the kernel's own space: never assigned");
    assert_eq!(g(&mut w, 89, S_POOL, [S_TASK_A, 0, 0, 0]).status, st::OK);
    assert_eq!(g(&mut w, 89, S_POOL, [S_TASK_A, 0, 0, 0]).status, st::INVALID, "a space belongs to one pool");
    match w.k.space_switch(w.a) {
        Ok(SpaceSwitch::Pcid { pcid, .. }) => assert!((1..=4).contains(&pcid), "task A's space holds a PCID of the pool's range, got {pcid}"),
        other => panic!("task A's space must hold a PCID: {other:?}"),
    }
    assert!(matches!(w.k.space_switch(w.b), Ok(SpaceSwitch::Pcid0 { flush: true, .. })), "task B was not assigned: PCID 0, flushed");
}

/// **`frame_flush` and `frame_unify` answer the NUMBER of lines inside the frame, never an address,** and refuse what the plan refuses: a range past the frame `OUT_OF_FRAME` (13), a zero length `EMPTY` (12),
/// a capability without READ `DENIED`, a pool in the frame's place `INVALID`. Planted fault `plant_cache_range_unchecked` (synthyrion_vmm; the range is not checked) -> RED.
#[test]
fn cache_maintenance_answers_a_line_count_inside_the_frame_and_nothing_else() {
    let mut w = world();
    assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, 4, S_ROOT_CNODE, S_POOL]).status, st::OK);
    for sel in [90u64, 91] {
        let r = g(&mut w, sel, S_FRAME_RO, [0, 4096, 0, 0]);
        assert_eq!((r.status, r.value), (st::OK, 64), "row {sel}: the whole frame is 64 lines (READ is enough)");
        let r = g(&mut w, sel, S_FRAME, [63, 2, 0, 0]);
        assert_eq!((r.status, r.value), (st::OK, 2), "row {sel}: a range straddling a line boundary needs both lines");
        assert_eq!(g(&mut w, sel, S_FRAME, [4096, 1, 0, 0]).status, 13, "row {sel}: one byte past the frame");
        assert_eq!(g(&mut w, sel, S_FRAME, [4088, 16, 0, 0]).status, 13, "row {sel}: starts inside, ends outside");
        assert_eq!(g(&mut w, sel, S_FRAME, [8, u64::MAX, 0, 0]).status, 13, "row {sel}: a wrapping range");
        assert_eq!(g(&mut w, sel, S_FRAME, [0, 0, 0, 0]).status, 12, "row {sel}: empty");
        assert_eq!(g(&mut w, sel, S_POOL, [0, 64, 0, 0]).status, st::INVALID, "row {sel}: a pool is not a frame");
        assert_eq!(g(&mut w, sel, S_TASK_A, [0, 64, 0, 0]).status, st::DENIED, "row {sel}: a task capability is not a Memory capability");
        assert_eq!(g(&mut w, sel, 33, [0, 64, 0, 0]).status, st::LOOKUP, "row {sel}: an empty slot");
    }
    // a capability that can write but not read is refused
    w.k.cnode_install_initial(&w.rt.schedule, &w.rt.cnode, 34, ObjKind::Memory, w.frame.object(), Rights::WRITE, 0).expect("write-only slot");
    assert_eq!(g(&mut w, 90, 34, [0, 64, 0, 0]).status, st::DENIED, "no READ");
}

/// **`frame_unmap` removes the frame's own mapping from the named task's address space and queues the TLB invalidation.** It needs MAP on the frame and WRITE on the Task capability: a frame without MAP
/// is `DENIED`, a READ-only task capability `DENIED`, an address the frame is not mapped at `INVALID`, and a second unmap `INVALID`; after success the page is gone from the page table and the arch layer
/// finds the invalidation in `take_tlb_invalidations`. Planted fault `plant_tlb_frame_unmap_unrecorded` (U2: nothing is queued) -> RED.
#[test]
fn frame_unmap_through_the_gate_removes_the_mapping_and_queues_the_invalidation() {
    let mut w = world();
    assert_eq!(g(&mut w, 106, S_CTL, [S_UNTYPED, 4, S_ROOT_CNODE, S_POOL]).status, st::OK);
    assert_eq!(g(&mut w, 89, S_POOL, [S_TASK_A, 0, 0, 0]).status, st::OK);
    assert_eq!(w.k.space_switch(w.a).map(|_| ()), Ok(()), "A runs once: its PCID is live, so an unmap names it");
    assert_eq!(g(&mut w, 92, S_FRAME_NOMAP, [S_TASK_A, VA, 0, 0]).status, st::DENIED, "no MAP on the frame");
    assert_eq!(g(&mut w, 92, S_FRAME, [S_TASK_A_RO, VA, 0, 0]).status, st::DENIED, "the task capability is READ only");
    assert_eq!(g(&mut w, 92, S_FRAME, [S_TASK_A, VA + 4096, 0, 0]).status, st::INVALID, "an address this frame is not mapped at");
    assert_eq!(g(&mut w, 92, S_FRAME, [S_TASK_B, VA, 0, 0]).status, st::INVALID, "the frame is not mapped in B's space");
    assert!(w.k.translate(w.a, VA).0.is_some(), "every refusal left the mapping alone");
    let mut buf = [microkernel::TlbInval::default(); 4];
    let _ = w.k.take_tlb_invalidations(&mut buf); // drop what the setup queued
    assert_eq!(g(&mut w, 92, S_FRAME, [S_TASK_A, VA, 0, 0]).status, st::OK);
    assert!(w.k.translate(w.a, VA).0.is_none(), "the page is gone");
    let d = w.k.take_tlb_invalidations(&mut buf);
    assert!(d.flush_all || buf[..d.n].iter().any(|e| e.vaddr == VA), "the arch layer finds the invalidation of VA: {d:?} {buf:?}");
    assert_eq!(g(&mut w, 92, S_FRAME, [S_TASK_A, VA, 0, 0]).status, st::INVALID, "a second unmap");
}
