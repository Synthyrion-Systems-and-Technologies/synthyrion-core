// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F8 remainder (CAPS-SEL4-MODEL-1, "build seL4's model"): the VSpace bind of a TCB BY CAPABILITY (`Kernel::cs_tcb_bind_vspace`, `src/tcb_vspace.rs`). The caller names the target Task (WRITE) and the donor Task
//! (WRITE) whose address space the target will run in, both as pointers in its OWN CSpace. HOST strength (the model kernel, no hardware, no gate selector yet).
//! Each test names the plant (cargo feature, never shipped) that turns it RED: `cargo test -p microkernel --test tcb_vspace --features <plant>`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the retained boot `spawn` makes the one UNRETYPED task a refusal needs

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_abi::SysResult;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, RootTask, UserMem, Window, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

const DEPTH: u8 = 6;
const S_ROOT_CNODE: u64 = SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = SLOT_FIRST_UNTYPED as u64;
// retyped Task objects (Task cap READ | WRITE): 20 A, 21 B, 22 C, 23 D, 24 F, 25 G
const S_A: u64 = 20; // placed in box 0xA000_0000 (a tree exists)
const S_C: u64 = 22; // fresh, parked: a target
const S_D: u64 = 23; // fresh, parked: a target
const S_BOOT: u64 = 26; // a boot-spawned task (never retyped), kernel space
const S_A_NOGRANT: u64 = 27; // A again, READ only
const S_C_RO: u64 = 28; // C again, READ only
const S_A_GRANT_ONLY: u64 = 29; // A again, GRANT | READ (no WRITE)
const A_G: u64 = 30; // A, READ | WRITE | GRANT
const B_G: u64 = 31;
const F_G: u64 = 32; // F: placed at a root nothing built a tree for
const G_G: u64 = 33; // G: placed in box C, then moved by the scheduler into B's partition
const BOX_A: u64 = 0xA000_0000;
const BOX_B: u64 = 0xB000_0000;
const BOX_C: u64 = 0xC000_0000;
const FORGED: u64 = 0xDEAD_0000;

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
    ids: [u64; 6],
}

fn id_of(k: &Kernel, root: u64, slot: u64) -> u64 {
    k.cs_lookup(root, slot, DEPTH).expect("the slot resolves").expect("the slot holds a capability").object
}

fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.f8.vspace.test.synt.microkernel.f8.vspace.test.");
    let rt = k.boot_root_task(&[128], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let root = rt.info.root_task;
    let r = k.kernel_gate(root, GateCall { selector: 48, cptr: S_UNTYPED, depth: u64::from(DEPTH), args: [RETYPE_KIND_TASK_FLAG, 6, S_ROOT_CNODE, S_A] }, &mut NoMem);
    assert_eq!((r.status, r.value), (st::OK, 6));
    let ids = [20u64, 21, 22, 23, 24, 25].map(|s| id_of(&k, root, s));
    let win = |p: u64| Window { partition: p, ticks: 1 };
    assert_eq!(k.set_partition_schedule_sealed(&rt.schedule, vec![win(0x1000), win(BOX_A), win(BOX_B), win(BOX_C), win(FORGED)]), SysResult::Ok(5));
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    let ut = rt.untyped[0];
    for (t, b) in [(ids[0], BOX_A), (ids[1], BOX_B), (ids[5], BOX_C)] {
        assert_eq!(k.place_authorized(&sb, t, b), Ok(true));
        let anchor = k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0];
        assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()), "fixture: the tree of {b:#x} exists");
    }
    assert_eq!(k.place_authorized(&sb, ids[4], FORGED), Ok(true));
    assert!(!k.has_address_space(FORGED), "fixture: no tree was built for the forged root");
    assert_eq!(k.move_task_partition_sealed(&rt.schedule, ids[5], BOX_B), SysResult::Ok(BOX_C), "G now runs in B's partition");
    let boot = k.spawn();
    let rw = Rights::READ.union(Rights::WRITE);
    let rwg = rw.union(Rights::GRANT);
    let mut put = |slot: u64, id: u64, r: Rights| k.cnode_install_initial(&rt.schedule, &rt.cnode, slot as usize, ObjKind::Task, id, r, 0).expect("slot");
    put(S_BOOT, boot, rwg);
    put(S_A_NOGRANT, ids[0], Rights::READ);
    put(S_C_RO, ids[2], Rights::READ);
    put(S_A_GRANT_ONLY, ids[0], Rights::READ.union(Rights::GRANT));
    put(A_G, ids[0], rwg);
    put(B_G, ids[1], rwg);
    put(F_G, ids[4], rwg);
    put(G_G, ids[5], rwg);
    World { k, root, rt, ids }
}

fn bind(w: &mut World, target: u64, donor: u64) -> SysResult {
    let root = w.root;
    w.k.cs_tcb_bind_vspace(root, (target, DEPTH), (donor, DEPTH))
}

/// **The success: C runs in A's address space.** C was parked; after the bind it is placed, its address space is A's box root, and a second bind is `Invalid` (the bind configures a fresh TCB; it is not a move).
#[test]
fn a_fresh_task_is_bound_to_the_address_space_of_a_donor_the_caller_holds() {
    let mut w = world();
    let c = w.ids[2];
    assert!(w.k.awaiting_placement(c));
    assert_eq!(bind(&mut w, S_C, A_G), SysResult::Ok(0));
    assert!(!w.k.awaiting_placement(c));
    assert_eq!(w.k.aspace_root(c), Some(BOX_A));
    assert_eq!(bind(&mut w, S_C, A_G), SysResult::Invalid, "a bound task is not fresh");
    assert_eq!(w.k.aspace_root(c), Some(BOX_A), "the refusal changed nothing");
    // D joins the same space: two threads of one VSpace, as in seL4
    assert_eq!(bind(&mut w, S_D, A_G), SysResult::Ok(0));
    assert_eq!(w.k.aspace_root(w.ids[3]), Some(BOX_A));
}

/// **A VSpace the caller does not HOLD cannot be named.** A raw task id as a pointer, an empty slot, a capability of another kind, a READ-only donor, one with GRANT but no WRITE, and a READ-only
/// target are each `Denied`; the target stays parked. Planted `plant_vsbind_not_held` (a pointer that resolves to nothing is read as a raw task id) -> RED.
#[test]
fn a_vspace_the_caller_does_not_hold_cannot_be_bound() {
    let mut w = world();
    let c = w.ids[2];
    let a = w.ids[0];
    let root = w.root;
    assert_eq!(w.k.cs_tcb_bind_vspace(root, (S_C, DEPTH), (a, DEPTH)), SysResult::Denied, "a raw task id as a pointer");
    assert_eq!(bind(&mut w, S_C, 50), SysResult::Denied, "an empty slot");
    assert_eq!(bind(&mut w, S_C, S_UNTYPED), SysResult::Denied, "a Memory capability is not a VSpace");
    assert_eq!(bind(&mut w, S_C, S_A_NOGRANT), SysResult::Denied, "a READ-only donor");
    assert_eq!(bind(&mut w, S_C, S_A_GRANT_ONLY), SysResult::Denied, "GRANT without WRITE");
    assert_eq!(bind(&mut w, S_C_RO, A_G), SysResult::Denied, "a READ-only target capability");
    assert!(w.k.awaiting_placement(c), "every refusal left the target parked");
}

/// **A forged or unretyped root is refused.** A boot-spawned task (never retyped, the kernel's space) and a retyped task placed at a root for which no page-table tree exists are `Invalid`; so is binding a task to
/// itself. Planted `plant_vsbind_forged_root` -> RED.
#[test]
fn an_unretyped_or_forged_root_is_refused() {
    let mut w = world();
    let c = w.ids[2];
    assert_eq!(bind(&mut w, S_C, S_BOOT), SysResult::Invalid, "a boot task is not a retyped VSpace, and its space is the kernel's");
    assert_eq!(bind(&mut w, S_C, F_G), SysResult::Invalid, "a root that names no tree this kernel holds");
    assert!(w.k.awaiting_placement(c));
    assert_eq!(w.k.aspace_root(c), Some(0));
}

/// **A space bound to ANOTHER partition cannot be joined, and a target already in another partition cannot be moved by the bind.** G owns box C's space but the scheduler runs it in B's partition: binding to
/// it is `Denied`. A target carrying a partition override for B is `Denied` when bound to A. Planted `plant_vsbind_cross_partition` -> RED.
#[test]
fn a_vspace_bound_to_another_partition_is_refused() {
    let mut w = world();
    let (c, d) = (w.ids[2], w.ids[3]);
    assert_eq!(bind(&mut w, S_C, G_G), SysResult::Denied, "G's space is run in another partition");
    assert!(w.k.awaiting_placement(c));
    assert_eq!(w.k.move_task_partition_sealed(&w.rt.schedule, d, BOX_B), SysResult::Ok(0x1000), "D is scheduled in B's partition");
    assert_eq!(bind(&mut w, S_D, A_G), SysResult::Denied, "D's override names another partition than A's space");
    assert!(w.k.awaiting_placement(d));
    assert_eq!(bind(&mut w, S_C, B_G), SysResult::Ok(0), "a donor that runs in its own space's partition is fine");
    assert_eq!(w.k.aspace_root(c), Some(BOX_B));
}
