// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ISABELLE-AUDIT-RULINGS-1 probes, driven through the USER-INVOKABLE gate (`Kernel::kernel_gate`), not the sealed host API:
//!
//! (A) can a ring-3 caller copy through `cs_copy` (gate 61) without the CNode rights the sealed `cnode_copy` requires (READ on the source CNode capability, WRITE on the destination one)?
//! (B) can it set another task's priority (gate 56 -> `cs_tcb_set_priority`) without holding its own Task capability (which the sealed `mcp_gate` requires)?
//! (C) can an untyped capability that already has children be copied (gate 61), minted (gate 62) or delivered by a capability transfer (`install_xfer`)? seL4 refuses.
//!
//! Each refusal test names the PLANT (a cargo feature, never shipped) that re-opens the hole and turns it RED: `cargo test -p microkernel --test cspace_authority --features <plant>`.
//! Rule (ISABELLE-AUDIT-RULINGS-1): every gate CNode operation enforces exactly what its SEALED counterpart enforces: copy and mint WRITE on the destination CNode capability and READ on the source,
//! move and mutate WRITE on both, delete and revoke WRITE.
#![forbid(unsafe_code)]

use synthyrion_abi::def::{RETYPE_KIND_CNODE_FLAG, RETYPE_KIND_TASK_FLAG};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_ROOT_TASK};

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6; // the root CNode: 64 slots, no guard
const TASK_SLOT: u64 = 20; // a Task capability retyped out of the boot untyped
const CHILD_FULL: u64 = 21; // a CNode (8 slots) retyped out of the boot untyped: READ|WRITE|... through its own retype capability
const CHILD_READ: u64 = 22; // an alias of the same CNode with READ only
const CHILD_WRITE: u64 = 23; // an alias of the same CNode with WRITE only
const SECOND_UNTYPED: u64 = 6; // a boot untyped nobody retyped from: no children
const FREE: u64 = 40;

struct World {
    k: Kernel,
    root: u64,
}

fn all() -> u64 {
    u64::from(Rights::ALL.bits())
}

fn call(w: &mut World, depth: u64, selector: u64, cptr: u64, args: [u64; 4]) -> u64 {
    w.k.kernel_gate(w.root, GateCall { selector, cptr, depth, args }, &mut NoMem).status
}

/// A booted root task (CSpace installed) holding two untyped regions; a Task and a CNode retyped through the gate; the CNode's slot 0 holds a Task capability (retyped through the gate by the FULL capability);
/// READ-only and WRITE-only aliases of that CNode sit in the root CNode.
fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.cs.authority.01synt.microkernel.cs.authority.01");
    let rt = k.boot_root_task(&[64, 8], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let mut w = World { k, root: rt.info.root_task };
    assert_eq!(call(&mut w, D, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]), st::OK, "retype a Task");
    assert_eq!(call(&mut w, D, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_CNODE_FLAG | 3, 1, SLOT_ROOT_CNODE as u64, CHILD_FULL]), st::OK, "retype a CNode");
    assert_eq!(call(&mut w, D, 48, SLOT_FIRST_UNTYPED as u64, [RETYPE_KIND_TASK_FLAG, 1, CHILD_FULL, 0]), st::OK, "a Task capability in the child's slot 0");
    let v = w.k.cs_lookup(w.root, CHILD_FULL, D as u8).expect("lookup").expect("the child CNode capability");
    w.k.cnode_install_initial(&rt.schedule, &rt.cnode, CHILD_READ as usize, v.kind, v.object, Rights::READ, 0).expect("read-only alias");
    w.k.cnode_install_initial(&rt.schedule, &rt.cnode, CHILD_WRITE as usize, v.kind, v.object, Rights::WRITE, 0).expect("write-only alias");
    w
}

/// A pointer to slot `i` of the 8-slot child, through the root slot `via` (depth 6 + 3).
fn through(via: u64, i: u64) -> u64 {
    (via << 3) | i
}

/// The destination CNode capability is the one the sealed `cnode_copy` needs WRITE on; the source one needs READ. Control: both with sufficient rights work.
/// PLANT `plant_cs_path_rights_unchecked`: the rights of the CNode capability on the path are not looked at -> the refusal tests of copy, move, mutate, delete and revoke turn RED.
#[test]
fn a_copy_through_cnode_capabilities_with_enough_rights_works() {
    let mut w = world();
    // source through the READ alias, destination through the FULL capability
    assert_eq!(call(&mut w, D + 3, 61, through(CHILD_FULL, 1), [through(CHILD_READ, 0), all(), 0, 0]), st::OK);
}

#[test]
fn a_copy_into_a_cnode_named_only_by_a_read_only_capability_is_refused() {
    let mut w = world();
    let r = call(&mut w, D + 3, 61, through(CHILD_READ, 1), [through(CHILD_FULL, 0), all(), 0, 0]);
    assert_eq!(r, st::DENIED, "the destination CNode capability has READ but not WRITE (the sealed cnode_copy answers Denied)");
    assert_eq!(w.k.cs_lookup(w.root, through(CHILD_FULL, 1), (D + 3) as u8).expect("lookup"), None, "and nothing was written");
}

#[test]
fn a_copy_out_of_a_cnode_named_only_by_a_write_only_capability_is_refused() {
    let mut w = world();
    let r = call(&mut w, D + 3, 61, through(CHILD_FULL, 1), [through(CHILD_WRITE, 0), all(), 0, 0]);
    assert_eq!(r, st::DENIED, "the source CNode capability has WRITE but not READ (the sealed cnode_copy answers Denied)");
    assert_eq!(w.k.cs_lookup(w.root, through(CHILD_FULL, 1), (D + 3) as u8).expect("lookup"), None, "and nothing was written");
}

/// (B) PROBE. The gate takes the AUTHORITY from the trapping task itself (`caller`, set by the kernel from the trap, not by an argument), so its maximum controlled priority is the bound; the sealed `mcp_gate`
/// takes `authority_task` as a PARAMETER and so needs the authority's own Task capability to prove who is asking. The gate has no such parameter: the caller needs no capability of its own.
/// WHY IT DIFFERS FROM mcp_gate (ISABELLE-AUDIT-RULINGS-1, accepted as designed): there the authority is a forgeable ARGUMENT, so it must prove who it is with its own Task capability; here it is the
/// trap identity, which no argument can forge, so there is nothing to prove. This test pins what the kernel does: the Task capability for the target (WRITE) is still required, and the value is still bounded by the caller's own maximum controlled priority.
#[test]
fn set_priority_through_the_gate_needs_the_target_capability_and_the_callers_own_mcp_but_no_own_task_capability() {
    let mut w = world();
    // the caller deletes its own Task capability (slot 1)
    assert_eq!(call(&mut w, D, 65, SLOT_ROOT_TASK as u64, [0; 4]), st::OK, "delete the caller's own Task capability");
    assert!(w.k.cs_lookup(w.root, SLOT_ROOT_TASK as u64, D as u8).expect("lookup").is_none(), "gone");
    assert_eq!(call(&mut w, D, 56, TASK_SLOT, [4, 0, 0, 0]), st::OK, "it can still set the target's priority: the authority is the trapping task");
    let target = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).expect("lookup").expect("task cap").object;
    assert_eq!(w.k.task_priority(target), Some(4));
    // the target capability is still required: an empty slot is not a target
    assert_eq!(call(&mut w, D, 56, 33, [4, 0, 0, 0]), st::LOOKUP, "an empty slot names no target");
    // and the bound is still the caller's OWN maximum controlled priority (no borrowing): above it is refused
    assert!(matches!(w.k.set_task_mcp_sealed(&w.k.sealed_schedule_cap(Rights::WRITE), w.root, 5), synthyrion_abi::SysResult::Ok(_)));
    assert_eq!(call(&mut w, D, 56, TASK_SLOT, [6, 0, 0, 0]), st::DENIED);
    assert_eq!(w.k.task_priority(target), Some(4), "nothing changed");
}

/// (C) An untyped capability that already has children is not copied, minted or delivered (seL4: `ensureNoChildren`). One with no children may be copied (control).
/// PLANT `plant_cs_untyped_copy_with_children`: the refusal in derive_ids is removed -> the copy and the transfer tests turn RED.
#[test]
fn an_untyped_capability_without_children_may_be_copied() {
    let mut w = world();
    assert_eq!(call(&mut w, D, 61, FREE, [SECOND_UNTYPED, all(), 0, 0]), st::OK, "the second boot untyped has no children");
}

#[test]
fn an_untyped_capability_with_children_is_not_copied() {
    let mut w = world();
    // slot 5 (SLOT_FIRST_UNTYPED) already has children: the Task, the CNode and the Task in the child were retyped out of it
    assert_eq!(call(&mut w, D, 61, FREE, [SLOT_FIRST_UNTYPED as u64, all(), 0, 0]), st::INVALID, "copy of an untyped with children");
    assert_eq!(w.k.cs_lookup(w.root, FREE, D as u8).expect("lookup"), None, "and nothing was written");
}

#[test]
fn an_untyped_capability_with_children_is_not_minted() {
    let mut w = world();
    // a mint of an untyped is refused anyway (badges are for endpoints and notifications): the refusal must stay, with or without children
    assert_eq!(call(&mut w, D, 62, FREE, [SLOT_FIRST_UNTYPED as u64, all(), 7, 0]), st::INVALID);
    assert_eq!(call(&mut w, D, 62, FREE, [SECOND_UNTYPED, all(), 7, 0]), st::INVALID);
    assert_eq!(w.k.cs_lookup(w.root, FREE, D as u8).expect("lookup"), None);
}

// ---- the transfer path (install_xfer) ----

struct Mem {
    bytes: Vec<u8>,
}
const BASE: u64 = 0x1000;
const REC: u64 = 0x1000;
const LIST: u64 = 0x1100;
impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(BASE) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(BASE) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

fn xfer_world() -> (Kernel, u64, u64, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.cs.xfer.auth.01synt.microkernel.cs.xfer.auth.01");
    #[allow(deprecated)]
    let (t, srv) = (k.spawn(), k.spawn());
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t root").remove(0); // a child of `ut`
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let rw = Rights::READ.union(Rights::WRITE);
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Endpoint, srv, rw.union(Rights::GRANT), 0).expect("grant endpoint");
    k.cnode_install_initial(&auth, &root, 7, ObjKind::Memory, ut.object(), rw, 0).expect("the untyped WITH a child, in the sender's slot 7");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    let ut2 = k.create_root_untyped(8).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("srv root").remove(0);
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv endpoint");
    k.cnode_install_initial(&auth, &root2, 2, ObjKind::Memory, root2.object(), rw, 0).expect("receive CNode");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    (k, t, srv, ut.object())
}

/// A message that carries the sender's untyped capability (which has a child) is delivered WITHOUT the copy of it. The control carries a notification-free message and is not needed: the other xfer tests cover delivery.
#[test]
fn a_capability_transfer_does_not_deliver_an_untyped_with_children() {
    let (mut k, t, srv, _ut_obj) = xfer_world();
    let mut m = Mem { bytes: vec![0; 4096] };
    m.bytes[(LIST - BASE) as usize..(LIST - BASE) as usize + 8].copy_from_slice(&7u64.to_le_bytes());
    let r = k.kernel_gate(t, GateCall { selector: 36, cptr: 1, depth: 3, args: [1, LIST, 1, 0] }, &mut m);
    assert_eq!(r.status, st::OK, "send_caps with one carried capability");
    let mut m2 = Mem { bytes: vec![0; 4096] };
    let r = k.kernel_gate(srv, GateCall { selector: 37, cptr: 1, depth: 3, args: [REC, 2, 4, 0] }, &mut m2);
    assert_eq!(r.status, st::OK, "the receive itself succeeds");
    let installed = u64::from_le_bytes(m2.bytes[(REC - BASE) as usize + 32..(REC - BASE) as usize + 40].try_into().unwrap());
    assert_eq!(installed, 0, "but the untyped capability with a child was NOT installed in the receiver's slot 4");
    assert_eq!(k.cs_lookup(srv, 4, 3).expect("lookup"), None, "the receiver's slot 4 is empty");
}

// ---- move, mutate, delete, revoke: the same rule as the sealed calls (WRITE on every CNode capability on the path) ----

#[test]
fn move_and_mutate_need_write_on_both_cnode_capabilities() {
    for sel in [63u64, 64] {
        let mut w = world();
        let args = |src: u64| if sel == 63 { [src, 0, 0, 0] } else { [src, all(), 0, 0] };
        // destination through the READ-only alias
        assert_eq!(call(&mut w, D + 3, sel, through(CHILD_READ, 1), args(through(CHILD_FULL, 0))), st::DENIED, "selector {sel}: destination without WRITE");
        // source through the READ-only alias
        assert_eq!(call(&mut w, D + 3, sel, through(CHILD_FULL, 1), args(through(CHILD_READ, 0))), st::DENIED, "selector {sel}: source without WRITE");
        // source through the WRITE-only alias and destination through the FULL capability: allowed (WRITE is what the sealed move needs)
        assert_eq!(call(&mut w, D + 3, sel, through(CHILD_FULL, 1), args(through(CHILD_WRITE, 0))), st::OK, "selector {sel}: control");
    }
}

#[test]
fn delete_needs_write_on_the_cnode_capability() {
    let mut w = world();
    assert_eq!(call(&mut w, D + 3, 65, through(CHILD_READ, 0), [0; 4]), st::DENIED, "READ-only path");
    assert!(w.k.cs_lookup(w.root, through(CHILD_FULL, 0), (D + 3) as u8).expect("lookup").is_some(), "and nothing was deleted");
    assert_eq!(call(&mut w, D + 3, 65, through(CHILD_WRITE, 0), [0; 4]), st::OK, "control: a WRITE-only path deletes");
}

#[test]
fn revoke_needs_write_on_the_cnode_capability() {
    let mut w = world();
    assert_eq!(call(&mut w, D + 3, 66, through(CHILD_READ, 0), [8, 0, 0, 0]), st::DENIED, "READ-only path");
    assert_eq!(call(&mut w, D + 3, 66, through(CHILD_WRITE, 0), [8, 0, 0, 0]), st::OK, "control: a WRITE-only path revokes");
}
