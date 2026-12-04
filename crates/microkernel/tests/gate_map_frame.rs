// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F27a U8-2: a ring-3 VMM maps guest frames into its OWN address space through the gate** (row 87 `map_frame`, ABI 2.0, DATA mappings; `gate/asid_rows.rs`, `asidcs::cs_frame_map`). The VMM holds the frame
//! capabilities and a Task capability for its own space in its own CSpace; it writes the guest's RAM (loader, device models) through this mapping while the SAME frame is also mapped into the guest's EPT.
//! Every refusal is a status word and changes nothing. Planted faults: `plant_gate_mapframe_dropped` (the row falls through to NOT_WIRED) and `plant_gate_mapframe_wx` (write + execute is not refused by name)
//! -> RED, naming the tests below: `cargo test -p microkernel --test gate_map_frame --features <plant>`.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::{ObjKind, Rights};
use hypervisor::Perms;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, RootTask, UserMem, EXEC_MAP_OBJECT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, WIRED};

const S_ROOT_CNODE: u64 = SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = SLOT_FIRST_UNTYPED as u64;
const S_VMM: u64 = 20; // the VMM's own Task capability (placed in its own address space), READ | WRITE | GRANT
const S_VMM_RO: u64 = 21; // the same task, READ only
const S_FRAME: u64 = 30; // a guest-RAM frame, READ | WRITE | MAP
const S_FRAME_RO: u64 = 31; // the same frame, READ | MAP (a read-only view)
const S_FRAME_NOMAP: u64 = 32; // the same frame, READ | WRITE (no MAP)
const S_FRAME2: u64 = 33; // a second frame, READ | WRITE | MAP
const S_EMPTY: u64 = 40;
const S_EXEC: u64 = 41; // the map-exec authority: a Task capability on EXEC_MAP_OBJECT, MAP | EXECUTE
const S_EXEC_WEAK: u64 = 42; // the same object, MAP only
const VA: u64 = 0x5000_0000;
const DEPTH: u64 = 6;
const WRITE: u64 = 1;
const EXEC: u64 = 2;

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
    vmm: u64,
    frame: synthyrion_capauth::SealedCap,
    frame2: synthyrion_capauth::SealedCap,
}

fn g(w: &mut World, sel: u64, cptr: u64, args: [u64; 4]) -> u64 {
    let root = w.root;
    w.k.kernel_gate(root, GateCall { selector: sel, cptr, depth: DEPTH, args }, &mut NoMem).status
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.mapfr.0001synt.microkernel.gate.mapfr.0001");
    let rt = k.boot_root_task(&[64], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let root = rt.info.root_task;
    let r = k.kernel_gate(root, GateCall { selector: 48, cptr: S_UNTYPED, depth: DEPTH, args: [RETYPE_KIND_TASK_FLAG, 1, S_ROOT_CNODE, S_VMM] }, &mut NoMem);
    assert_eq!((r.status, r.value), (st::OK, 1));
    let vmm = k.cs_lookup(root, S_VMM, DEPTH as u8).expect("resolves").expect("holds the task").object;
    let win = |p: u64| microkernel::Window { partition: p, ticks: 1 };
    assert_eq!(k.set_partition_schedule_sealed(&rt.schedule, vec![win(0x1000), win(0xA000_0000)]), synthyrion_abi::SysResult::Ok(2));
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.place_authorized(&sb, vmm, 0xA000_0000), Ok(true));
    let ut = rt.untyped[0];
    // an anchor page so the VMM's space exists
    let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0];
    assert_eq!(k.map_frame(vmm, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    let frame = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    let frame2 = k.retype(&ut, RetypeKind::Frame, 1).expect("frame 2")[0];
    let rwm = Rights::READ.union(Rights::WRITE).union(Rights::MAP);
    let inst = |k: &mut Kernel, slot: u64, f: &synthyrion_capauth::SealedCap, r: Rights| {
        k.cnode_install_initial(&rt.schedule, &rt.cnode, slot as usize, ObjKind::Memory, f.object(), r, 0).expect("install");
    };
    inst(&mut k, S_FRAME, &frame, rwm);
    inst(&mut k, S_FRAME_RO, &frame, Rights::READ.union(Rights::MAP));
    inst(&mut k, S_FRAME_NOMAP, &frame, Rights::READ.union(Rights::WRITE));
    inst(&mut k, S_FRAME2, &frame2, rwm);
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_EXEC as usize, ObjKind::Task, EXEC_MAP_OBJECT, Rights::MAP.union(Rights::EXECUTE), 0).expect("exec authority");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_EXEC_WEAK as usize, ObjKind::Task, EXEC_MAP_OBJECT, Rights::MAP, 0).expect("weak authority");
    let mut w = World { k, root, rt, vmm, frame, frame2 };
    assert_eq!(g(&mut w, 61, S_VMM_RO, [S_VMM, u64::from(Rights::READ.bits()), 0, 0]), st::OK, "a READ-only copy of the VMM's task capability");
    w
}

/// **Row 87 is wired.** The selector is in `WIRED` and answers something other than NOT_WIRED. Planted fault `plant_gate_mapframe_dropped` -> RED.
#[test]
fn row_87_is_wired() {
    let mut w = world();
    assert!(WIRED.contains(&87), "row 87 must be in WIRED");
    assert_ne!(g(&mut w, 87, S_FRAME, [S_VMM, VA, 0, 0]), st::NOT_WIRED);
}

/// **A VMM maps a frame it holds, read-write and read-only, into its own space; the same frame is also the guest's page.** The page is installed once per address; a second map of the same address is
/// ALREADY_MAPPED; the frame mapped here is the frame mapped into the guest EPT (both views live at once).
#[test]
fn the_vmm_maps_a_guest_frame_into_its_own_space_while_the_guest_ept_maps_it_too() {
    let mut w = world();
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, WRITE, 0]), st::OK, "read-write");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, 0, 0]), st::ALREADY_MAPPED, "the address holds a page");
    assert_eq!(g(&mut w, 87, S_FRAME2, [S_VMM, VA + 0x1000, 0, 0]), st::OK, "read-only through a read-write capability");
    // the guest's EPT maps the very same frame
    let hv = w.k.sealed_hv_cap(Rights::WRITE);
    let ept = w.k.ept_create(&hv).expect("an EPT");
    assert_eq!(w.k.ept_map(&ept, 0x20_0000, &w.frame, Perms::rw()), Ok(()), "the guest page is the frame the VMM holds mapped");
    assert_eq!(w.k.ept_access(&ept, 0x20_0000, hypervisor::Access::Write).is_ok(), true);
    let _ = &w.frame2;
}

/// **Rights are by capability.** A frame capability without MAP is DENIED; without WRITE it maps read-only and a write asks for more than it holds (DENIED); a READ-only Task capability cannot name the space
/// (DENIED); an empty slot is LOOKUP; a slot holding a Task in the frame's place is not a frame (DENIED); a frozen frame is never writable (FROZEN 10) but maps read-only. Nothing changes on a refusal.
#[test]
fn mapping_needs_map_on_the_frame_write_for_a_writable_page_and_write_on_the_space() {
    let mut w = world();
    assert_eq!(g(&mut w, 87, S_FRAME_NOMAP, [S_VMM, VA, 0, 0]), st::DENIED, "no MAP on the frame capability");
    assert_eq!(g(&mut w, 87, S_FRAME_RO, [S_VMM, VA, WRITE, 0]), st::DENIED, "a writable mapping through a capability without WRITE");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM_RO, VA, 0, 0]), st::DENIED, "a Task capability with READ only cannot name the space");
    assert_eq!(g(&mut w, 87, S_EMPTY, [S_VMM, VA, 0, 0]), st::LOOKUP, "an empty slot: a frame the VMM does not hold");
    assert_eq!(g(&mut w, 87, S_VMM, [S_VMM, VA, 0, 0]), st::DENIED, "a Task capability is not a frame");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_FRAME, VA, 0, 0]), st::DENIED, "a frame is not a Task capability");
    assert_eq!(g(&mut w, 87, S_FRAME_RO, [S_VMM, VA, 0, 0]), st::OK, "none of that changed the address: a read-only mapping goes in");
    // a frozen frame: never writable again, still readable
    w.k.freeze_frame(&w.frame2).expect("freeze");
    assert_eq!(g(&mut w, 87, S_FRAME2, [S_VMM, VA + 0x2000, WRITE, 0]), 10, "FROZEN");
    assert_eq!(g(&mut w, 87, S_FRAME2, [S_VMM, VA + 0x2000, 0, 0]), st::OK, "read-only still fine");
}

/// **Write + execute is refused by name; an executable mapping alone is not served at the gate; the flags word names nothing above bit 1; the address is checked.** Planted fault
/// `plant_gate_mapframe_wx` (W+X is not refused by name) -> RED.
#[test]
fn write_plus_execute_is_refused_and_so_is_everything_the_flags_word_does_not_name() {
    let mut w = world();
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, WRITE | EXEC, 0]), 7, "WRITE_XOR_EXECUTE");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, EXEC, 0]), st::DENIED, "an executable mapping needs the map-exec authority, which the gate does not present");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, 4, 0]), st::INVALID, "bit 2 names nothing");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA + 1, 0, 0]), st::INVALID, "unaligned");
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, 0x8000_0000_0000, 0, 0]), st::INVALID, "not canonical");
    // after all those refusals the address is still free
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, WRITE, 0]), st::OK);
    let _ = &w.rt;
}

/// **A task that holds nothing maps nothing.** The VMM's own task, before the boot authority has given it a CSpace, presenting the root task's slot numbers gets LOOKUP: it cannot map those frames anywhere.
#[test]
fn a_task_without_the_capabilities_cannot_map_the_vmms_frames() {
    let mut w = world();
    let vmm = w.vmm;
    let r = w.k.kernel_gate(vmm, GateCall { selector: 87, cptr: S_FRAME, depth: DEPTH, args: [S_VMM, VA, 0, 0] }, &mut NoMem);
    assert_eq!(r.status, st::LOOKUP);
    // and the holder is unaffected: the same call by the root task, which holds the frame, maps it
    assert_eq!(g(&mut w, 87, S_FRAME, [S_VMM, VA, 0, 0]), st::OK);
}

/// **The executable path (F27a, with F24's `exec_auth_at`): an executable mapping presents the map-exec authority at `args[3]` and maps a FROZEN frame.** Nothing presented (0) is DENIED; a weak
/// authority (MAP only) and a capability of the wrong kind in its place are DENIED; with the authority an unfrozen frame is NOT_FROZEN (9); frozen through the gate (146) it maps executable;
/// a frozen frame is never writable again (FROZEN, 10); write + execute is WRITE_XOR_EXECUTE (7) even with the authority. Planted fault `plant_vspace_exec_noauth` (any capability passes as the
/// authority) -> the weak-authority line goes RED.
#[test]
fn an_executable_mapping_needs_the_authority_at_args3_and_a_frozen_frame() {
    let mut w = world();
    let x = |w: &mut World, frame: u64, va: u64, flags: u64, auth: u64| g(w, 87, frame, [S_VMM, va, flags, auth]);
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, 0), st::DENIED, "nothing presented");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_EXEC_WEAK), st::DENIED, "MAP without EXECUTE is no authority");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_FRAME), st::DENIED, "a frame capability is not the authority");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_EMPTY), st::LOOKUP, "an empty slot");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_EXEC), 9, "NOT_FROZEN: the authority is right, the frame is still writable");
    assert_eq!(g(&mut w, 146, S_FRAME2, [0; 4]), st::OK, "freeze through the gate");
    assert_eq!(x(&mut w, S_FRAME2, VA, WRITE | EXEC, S_EXEC), 7, "write + execute, even with the authority");
    assert_eq!(x(&mut w, S_FRAME2, VA, WRITE, 0), 10, "a frozen frame is never writable");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_EXEC), st::OK, "frozen + authority: executable");
    assert_eq!(x(&mut w, S_FRAME2, VA, EXEC, S_EXEC), st::ALREADY_MAPPED, "the address holds a page now");
}
