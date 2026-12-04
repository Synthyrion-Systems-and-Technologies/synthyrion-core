// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **KERNEL-VIRT: the VCPU and EPT / NPT objects over the capability gate** (selectors 69, 72, 73, 75 ..= 81, 128 ..= 133 and 136; `microkernel/src/gate_virt.rs`). A ring-3 VMM holds capabilities in its OWN CSpace
//! and calls the gate with a cptr and a depth; every refusal here is a status word, changes nothing, and is shown by a test that can fail. Host evidence for the gate's decisions (the arch layer's
//! `int 0x80` decode and the page walk behind `UserMem` are the arch crate's; the object behaviour behind them is `tests/vcpu_retype.rs`, `vcpu_inject.rs`, `vcpu.rs`).
//! Each test names the planted fault that turns it RED:
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_nokind    (the slot's capability KIND is not compared)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_norights  (the right a call needs is not required, by the gate AND by the kernel: the PAIR)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_norights_gate (ONLY the gate's right check is dropped: `the_gate_refuses_a_weak_capability_before_the_kernel_is_entered` goes RED, nothing else)
//!   cargo test -p microkernel --test gate_virt --features plant_hv_kernel_norights  (ONLY the kernel's right check is dropped: `the_kernel_refuses_a_weak_capability_when_called_directly_without_the_gate` goes RED, nothing else)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_truncate  (an injected vector is cut to 8 bits)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virq_truncate  (F22 ARM, selector 134: the INTID / priority are cut to 32 / 8 bits)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_vcpu_family_any (F22 ARM: every retype family from 2 up names ARM)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_ept_noauth      (F22a/F22b: `ept_retype` makes a space without the hypervisor authority)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_family_masked   (F22a/F22b: the `ept_retype` family word is cut to its low bit)
//!   cargo test -p microkernel --test gate_virt --features plant_gate_virt_family_arm_is_vmx (F22b: family 2 makes an Intel space instead of an ARM stage-2 space)
//!   cargo test -p microkernel --test gate_virt --features plant_hv_arm_anyperm            (F22b: an ARM space accepts an execute-only page)
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_abi::def::{RETYPE_KIND_EPT_TABLE_FLAG, RETYPE_KIND_VCPU_FLAG};
use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, HV_OBJECT};

struct Mem {
    base: u64,
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const D: u64 = 4; // the root CNode has 16 slots: a cptr is resolved at depth 4
const U_UT: u64 = 0; // untyped, WRITE
const U_DEST: u64 = 1; // the CNode as a Memory capability, WRITE
const S_VCPU: u64 = 4; // the VCPU capability (made by the gate's retype)
const S_TASK: u64 = 5; // a Task capability, WRITE, for the guest's task
const S_EPT: u64 = 6; // an EPT capability, READ | WRITE | MAP
const S_FRAME: u64 = 7; // a frame capability (made by the gate's retype), READ | WRITE | MAP
const S_HV: u64 = 8; // the hypervisor authority, WRITE
const S_COPY: u64 = 9; // scratch for attenuated copies
const S_EP: u64 = 10; // an endpoint capability (the wrong kind)
const S_TASK_RO: u64 = 11; // the same task, READ only
const S_EPT_RO: u64 = 12; // the same EPT, READ | WRITE (no MAP)
const IN: u64 = 0x1000;
const OUT: u64 = 0x1800;

struct W {
    auth: synthyrion_capauth::SealedCap,
    root: synthyrion_capauth::SealedCap,
    k: Kernel,
    t: u64,
    other: u64,
    guest_task: u64,
    mem: Mem,
}

fn rw() -> Rights {
    Rights::READ.union(Rights::WRITE)
}

fn world() -> W {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.virt.00001synt.microkernel.gate.virt.00001");
    let (t, other, guest_task, srv) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(32).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).expect("root cnode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let region = k.create_root_untyped(16).expect("the untyped the VMM holds");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("an EPT");
    let inst = |k: &mut Kernel, idx: u64, kind: ObjKind, object: u64, rights: Rights| {
        k.cnode_install_initial(&auth, &root, idx as usize, kind, object, rights, 0).expect("install");
    };
    inst(&mut k, U_UT, ObjKind::Memory, region.object(), rw().union(Rights::MAP).union(Rights::GRANT)); // RETYPE-RIGHTS-CEILING-1: what is retyped out of the region is capped by this capability, so it holds MAP and GRANT
    inst(&mut k, U_DEST, ObjKind::Memory, root.object(), rw());
    inst(&mut k, S_TASK, ObjKind::Task, guest_task, Rights::WRITE);
    inst(&mut k, S_TASK_RO, ObjKind::Task, guest_task, Rights::READ);
    inst(&mut k, S_EPT, ObjKind::Memory, ept.object(), rw().union(Rights::MAP));
    inst(&mut k, S_EPT_RO, ObjKind::Memory, ept.object(), rw());
    inst(&mut k, S_HV, ObjKind::Device, HV_OBJECT, Rights::WRITE);
    inst(&mut k, S_EP, ObjKind::Endpoint, srv, rw());
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    // `other` has a CSpace of its own with nothing in it
    let ut2 = k.create_root_untyped(4).expect("region");
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 4 }, 1).expect("other's cnode").remove(0);
    assert_eq!(k.set_task_cspace(&auth, other, &root2), Ok(()));
    W { auth, root, k, t, other, guest_task, mem: Mem { base: 0x1000, bytes: vec![0; 4096] } }
}

fn gate(w: &mut W, who: u64, sel: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(who, GateCall { selector: sel, cptr, depth, args }, &mut w.mem);
    (r.status, r.value)
}

fn g(w: &mut W, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let t = w.t;
    gate(w, t, sel, cptr, D, args)
}

/// Make a VCPU and a frame through the gate's `retype` (selector 48): the capabilities land in the named slots.
fn made(w: &mut W) {
    assert_eq!(g(w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG, 1, U_DEST, S_VCPU]), (st::OK, 1));
    assert_eq!(g(w, 48, U_UT, [0, 1, U_DEST, S_FRAME]), (st::OK, 1));
}

fn put_words(w: &mut W, at: u64, words: &[u64]) {
    for (i, x) in words.iter().enumerate() {
        let off = (at - w.mem.base) as usize + i * 8;
        w.mem.bytes[off..off + 8].copy_from_slice(&x.to_le_bytes());
    }
}

fn get_words(w: &W, at: u64, n: usize) -> Vec<u64> {
    (0..n)
        .map(|i| {
            let off = (at - w.mem.base) as usize + i * 8;
            u64::from_le_bytes(w.mem.bytes[off..off + 8].try_into().unwrap())
        })
        .collect()
}

fn lookup(w: &mut W, slot: u64) -> [u64; 5] {
    assert_eq!(g(w, 67, slot, [OUT, 0, 0, 0]).0, st::OK);
    let v = get_words(w, OUT, 5);
    [v[0], v[1], v[2], v[3], v[4]]
}

/// **The gate's retype makes a VCPU directly into a slot, as the VCPU capability.** Kind Task (5), READ | WRITE; the family is named exactly (0 Intel, 1 AMD) and any other word names nothing; the EPT
/// kind word is reserved (F22b) and also names nothing yet. Nothing is made by a refusal.
#[test]
fn retype_makes_a_vcpu_capability_in_the_named_slot_and_the_family_word_is_exact() {
    let mut w = world();
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG, 1, U_DEST, S_VCPU]), (st::OK, 1));
    let rec = lookup(&mut w, S_VCPU);
    assert_eq!((rec[0], rec[1], rec[3]), (0, 5, u64::from((Rights::READ.union(Rights::WRITE)).bits())), "a Task-kind capability, READ | WRITE");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 1, 1, U_DEST, S_COPY]), (st::OK, 1), "family 1 (AMD)");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 4, 1, U_DEST, 15]).0, st::INVALID, "family 4 names nothing (2 is ARM since F22, 3 is RISC-V since F25d)");
    // F25d: family 3 is a RISC-V VCPU -- the same capability shape, made in the named slot
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 3, 1, U_DEST, 14]), (st::OK, 1), "family 3 (RISC-V)");
    assert_eq!(lookup(&mut w, 14)[1], 5, "a Task-kind VCPU capability");
    assert_eq!(g(&mut w, 48, U_UT, [synthyrion_abi::def::RETYPE_KIND_EPT_FLAG, 1, U_DEST, 13]).0, st::INVALID, "the EPT kind word is reserved until F22b");
    assert_eq!(lookup(&mut w, 13)[0], 1, "slot 13 is still empty");
}

/// **Binding through the gate needs the right capability of the right kind at every end; every refusal changes nothing.** WRITE on the VCPU (a READ-only copy is DENIED), a Task capability with WRITE (a
/// READ-only one is DENIED), an EPT capability with MAP (one without is DENIED); an endpoint in the VCPU slot, an empty slot, a bad depth, and another task's CSpace each answer by name. Planted faults:
/// `plant_gate_virt_nokind` (an endpoint binds as a VCPU) and `plant_gate_virt_norights` (a read-only copy binds) -> RED.
#[test]
fn binding_checks_kind_and_right_at_every_end_and_a_refusal_changes_nothing() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 61, S_COPY, [S_VCPU, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK, "an attenuated READ-only copy of the VCPU capability");
    assert_eq!(g(&mut w, 128, S_COPY, [S_TASK, S_EPT, 0, 0]).0, st::DENIED, "READ on the VCPU is not authority to bind");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK_RO, S_EPT, 0, 0]).0, st::DENIED, "READ on the task is not authority to bind");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT_RO, 0, 0]).0, st::DENIED, "an EPT capability without MAP");
    assert_eq!(g(&mut w, 128, S_EP, [S_TASK, S_EPT, 0, 0]).0, st::DENIED, "an endpoint capability is not a VCPU");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_EP, S_EPT, 0, 0]).0, st::DENIED, "an endpoint capability is not a task");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EP, 0, 0]).0, st::DENIED, "an endpoint capability is not an EPT");
    assert_eq!(g(&mut w, 128, 14, [S_TASK, S_EPT, 0, 0]).0, st::LOOKUP, "an empty slot");
    let t = w.t;
    assert_eq!(gate(&mut w, t, 128, S_VCPU, 0, [S_TASK, S_EPT, 0, 0]).0, st::INVALID, "depth 0");
    assert_eq!(gate(&mut w, t, 128, S_VCPU, 65, [S_TASK, S_EPT, 0, 0]).0, st::INVALID, "depth 65");
    let o = w.other;
    assert_eq!(gate(&mut w, o, 128, S_VCPU, D, [S_TASK, S_EPT, 0, 0]).0, st::LOOKUP, "another task's CSpace has none of these slots");
    // after all that the VCPU is still unbound: a start is refused, and a correct bind then works
    assert_eq!(g(&mut w, 78, S_VCPU, [0; 4]).0, st::INVALID, "unbound: cannot start");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::INVALID, "a binding is for life");
    assert_eq!(g(&mut w, 78, S_VCPU, [0; 4]), (st::OK, 0), "bound: it starts");
    assert_eq!(g(&mut w, 80, S_VCPU, [0; 4]), (st::OK, 1), "Runnable (1)");
    assert_eq!(g(&mut w, 81, S_VCPU, [0; 4]), (st::OK, 0), "no exits yet");
    assert_eq!(g(&mut w, 77, S_VCPU, [OUT, 0, 0, 0]).0, st::INVALID, "no exit to describe yet");
    let _ = w.guest_task;
}

/// **Registers go in and out through the caller's memory, the record is probed before anything changes, and a bad pointer changes nothing.** 18 words: rip, rsp, rflags, rax..r15.
#[test]
fn registers_round_trip_through_user_memory_and_a_bad_pointer_changes_nothing() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    let img: Vec<u64> = (0..18).map(|i| 0x1000 + i).collect();
    put_words(&mut w, IN, &img);
    assert_eq!(g(&mut w, 75, S_VCPU, [IN, 0, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 76, S_VCPU, [OUT, 0, 0, 0]), (st::OK, 0));
    assert_eq!(get_words(&w, OUT, 18), img, "what was set is what is read");
    assert_eq!(g(&mut w, 75, S_VCPU, [0x1000 + 4096 - 8, 0, 0, 0]).0, st::INVALID, "the image does not fit in the caller's memory: nothing is set");
    assert_eq!(g(&mut w, 76, S_VCPU, [0x1000 + 4096 - 8, 0, 0, 0]).0, st::INVALID, "the record does not fit: nothing is written");
    assert_eq!(g(&mut w, 75, S_VCPU, [u64::MAX - 8, 0, 0, 0]).0, st::INVALID, "an address that overflows when the words are added");
    assert_eq!(g(&mut w, 76, S_VCPU, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 18), img, "the refused sets changed nothing");
    assert_eq!(g(&mut w, 75, S_COPY, [IN, 0, 0, 0]).0, st::LOOKUP, "slot 9 is empty");
}

/// **Injection through the gate is range-checked exactly.** A vector of 256 is INVALID, never vector 0; event kinds and the error-code encoding are exact; an event the hardware would refuse at entry is
/// refused at the call; one non-external event is pending at a time; `vcpu_pending` reports what is queued. Planted fault (`plant_gate_virt_truncate`): the vector is cut to 8 bits -> RED.
#[test]
fn injection_through_the_gate_is_range_checked_exactly() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 129, S_VCPU, [256, 0, 0, 0]).0, st::INVALID, "vector 256 is not vector 0");
    assert_eq!(g(&mut w, 131, S_VCPU, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 6)[0], 0, "nothing queued by the refused call");
    assert_eq!(g(&mut w, 129, S_VCPU, [255, 0, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 129, S_VCPU, [0x41, 0, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 131, S_VCPU, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 6)[0], 2, "two vectors pending");
    // events: kind, vector, error, insn_len
    assert_eq!(g(&mut w, 130, S_VCPU, [4, 6, 0, 0]).0, st::INVALID, "kind 4 names nothing");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 256, 0, 0]).0, st::INVALID, "vector 256");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 6, 0, 256]).0, st::INVALID, "insn_len 256");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 14, 6, 0]).0, st::INVALID, "an error code without its presence bit");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 14, (1 << 33) | 6, 0]).0, st::INVALID, "bits 33 and up");
    assert_eq!(g(&mut w, 130, S_VCPU, [1, 3, 0, 0]).0, st::INVALID, "an NMI is vector 2: the hardware would fail the entry");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 40, 0, 0]).0, st::INVALID, "an exception above vector 31");
    assert_eq!(g(&mut w, 130, S_VCPU, [3, 0x80, 0, 0]).0, st::INVALID, "a software interrupt needs its instruction length");
    assert_eq!(g(&mut w, 131, S_VCPU, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 6)[1], 0, "none of those queued an event");
    assert_eq!(g(&mut w, 130, S_VCPU, [2, 14, (1 << 32) | 6, 0]), (st::OK, 0), "#PF with its error code");
    assert_eq!(g(&mut w, 130, S_VCPU, [1, 2, 0, 0]).0, st::INVALID, "the slot is taken");
    assert_eq!(g(&mut w, 131, S_VCPU, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 6), vec![2, 1, 2, 14, (1 << 32) | 6, 0], "2 vectors, an event: kind 2, vector 14, code 6 present");
    assert_eq!(g(&mut w, 131, U_UT, [OUT, 0, 0, 0]).0, st::DENIED, "the VMM's untyped (a Memory capability) is not a VCPU");
}

/// **EPT calls through the gate: map from a frame capability, access, unmap; rights, kinds and ranges are checked; the hypervisor authority protects host ranges.**
#[test]
fn ept_map_access_and_unmap_through_the_gate() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 132, S_EPT, [0x2000, S_FRAME, 3, 0]), (st::OK, 0), "map read-write");
    let (s, host) = g(&mut w, 73, S_EPT, [0x2000, 2, 0, 0]);
    assert_eq!((s, host != 0), (st::OK, true), "a write is allowed and lands on the frame's host address");
    assert_eq!(g(&mut w, 73, S_EPT, [0x2000, 3, 0, 0]).0, st::INVALID, "access is exactly one of R / W / X");
    assert_eq!(g(&mut w, 73, S_EPT, [0x9000, 1, 0, 0]).0, st::UNMAPPED, "an unmapped page");
    assert_eq!(g(&mut w, 132, S_EPT, [0x2000, S_FRAME, 1, 0]).0, st::ALREADY_MAPPED, "a second mapping of the page");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, S_FRAME, 8, 0]).0, st::INVALID, "perms bit 3 names nothing");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, S_FRAME, 6, 0]).0, st::WRITE_EXECUTE, "write + execute");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3001, S_FRAME, 1, 0]).0, st::INVALID, "unaligned");
    assert_eq!(g(&mut w, 132, S_EPT_RO, [0x3000, S_FRAME, 1, 0]).0, st::DENIED, "no MAP on the space");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, S_EP, 1, 0]).0, st::DENIED, "an endpoint capability is not a frame");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, S_VCPU, 1, 0]).0, st::DENIED, "a VCPU capability is not a frame");
    assert_eq!(g(&mut w, 61, S_COPY, [S_FRAME, u64::from(Rights::READ.union(Rights::MAP).bits()), 0, 0]).0, st::OK, "a read-only (MAP) copy of the frame");
    assert_eq!(g(&mut w, 132, S_EPT, [0x4000, S_COPY, 2, 0]).0, st::DENIED, "the guest never gets more than the mapper held: write asked, WRITE not held");
    assert_eq!(g(&mut w, 132, S_EPT, [0x4000, S_COPY, 1, 0]), (st::OK, 0), "read through the read-only copy");
    assert_eq!(g(&mut w, 73, S_EPT, [0x4000, 2, 0, 0]).0, st::PROTECTION, "and the guest cannot write it");
    assert_eq!(g(&mut w, 72, S_EPT, [0x2000, 0, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 73, S_EPT, [0x2000, 1, 0, 0]).0, st::UNMAPPED);
    assert_eq!(g(&mut w, 72, S_EPT, [0x2000, 0, 0, 0]).0, st::INVALID, "nothing mapped there any more");
    assert_eq!(g(&mut w, 72, S_EPT_RO, [0x4000, 0, 0, 0]).0, st::DENIED, "unmap needs MAP");
    // the hypervisor authority protects a host range: the frame's own host address can no longer be mapped
    let (_, host) = g(&mut w, 73, S_EPT, [0x4000, 1, 0, 0]);
    assert_eq!(g(&mut w, 69, S_HV, [host & !0xFFF, 4096, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 132, S_EPT, [0x5000, S_FRAME, 1, 0]).0, st::HITS_PROTECTED, "a protected host range is unreachable");
    assert_eq!(g(&mut w, 69, S_EPT, [0, 4096, 0, 0]).0, st::DENIED, "an EPT capability is not the hypervisor authority");
    assert_eq!(g(&mut w, 69, S_HV, [0, 0, 0, 0]).0, st::INVALID, "an empty range");
}

/// **A VCPU destroyed through the gate takes its capabilities with it; the state and the exit count are readable only with READ.**
#[test]
fn destroy_state_and_count_through_the_gate() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 80, S_VCPU, [0; 4]), (st::OK, 0), "Stopped");
    assert_eq!(g(&mut w, 61, S_COPY, [S_VCPU, u64::from(Rights::WRITE.bits()), 0, 0]).0, st::OK, "a WRITE-only copy");
    assert_eq!(g(&mut w, 80, S_COPY, [0; 4]).0, st::DENIED, "no READ: the state is not readable");
    assert_eq!(g(&mut w, 79, S_VCPU, [0; 4]), (st::OK, 0));
    assert_eq!(g(&mut w, 80, S_VCPU, [0; 4]).0, st::DENIED, "the VCPU is gone");
    assert_eq!(g(&mut w, 80, S_COPY, [0; 4]).0, st::DENIED, "and so is the copy");
    assert_eq!(g(&mut w, 78, S_COPY, [0; 4]).0, st::DENIED);
}

/// **The wired list and the module's list agree, and a selector next to them is still not wired.**
#[test]
fn the_served_selectors_are_exactly_the_virt_list_and_their_neighbours_are_not_wired() {
    for s in microkernel::VIRT_SELECTORS {
        assert!(microkernel::WIRED.contains(&s), "{s} is served by gate_virt but not in WIRED");
    }
    let mut w = world();
    // 70, 71 and 74 are SUPERSEDED rows (ABI-SUPERSEDE-1) and answer NOT_WIRED; 133 and 136 are served now (F22a), 134 is the ARM virq row (F22 ARM, its own tests); 135 and 137 are not wired and are asserted here
    for s in [70u64, 71, 74, 135, 137, 139, 200, 201] {
        let r = g(&mut w, s, S_VCPU, [0; 4]);
        assert_eq!(r.0, st::NOT_WIRED, "selector {s}");
    }
}

// ───────────────────────────────────────────────── F22a / F22b: ring-3 creation and destruction of EPT / NPT spaces (selectors 136 and 133)

const S_NEW_EPT: u64 = 13; // destination slots of `ept_retype`
const S_NEW_NPT: u64 = 14;
const S_SCRATCH: u64 = 2; // attenuated copies
const S_SCRATCH2: u64 = 3;

/// **A ring-3 VMM makes a guest-physical space from its own CSpace, with the hypervisor authority and an untyped, and the space WORKS.** `ept_retype(hv, family, dest, index)` answers OK with 1; the capability in
/// the slot is Memory, READ | WRITE | MAP | GRANT; a frame maps into it and a VCPU binds to it; the AMD space refuses an execute-only mapping (an NPT entry is present = readable) and an Intel VCPU does not bind to it.
/// Planted faults: none needed for the behaviour here (the refusals below carry the plants).
#[test]
fn ept_retype_makes_a_working_space_in_the_named_slot() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, S_NEW_EPT]), (st::OK, 1), "family 0: an Intel EPT space");
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 1, U_DEST, S_NEW_NPT]), (st::OK, 1), "family 1: an AMD NPT space");
    let rec = lookup(&mut w, S_NEW_EPT);
    assert_eq!((rec[0], rec[1], rec[3]), (0, 1, u64::from(rw().union(Rights::MAP).union(Rights::GRANT).bits())), "a Memory capability, READ | WRITE | MAP | GRANT");
    // the space is usable once its tables are installed (HEAP-1 E5): PDPT, PD and PT out of the VMM's own untyped, linked by `ept_install_table`
    provision(&mut w, S_NEW_EPT, 0x2000, [2, 3, 9]);
    // the space is usable: a frame maps into it, the guest page translates, and the mapping is its own (the other space does not hold it)
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 73, S_NEW_EPT, [0x2000, 2, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 73, S_NEW_NPT, [0x2000, 1, 0, 0]).0, st::UNMAPPED, "the second space is a different space");
    // the family is kept: an NPT entry is present = readable, so an execute-only page is refused there and accepted by the EPT space
    assert_eq!(g(&mut w, 132, S_NEW_NPT, [0x3000, S_FRAME, 4, 0]).0, st::INVALID, "NPT: no execute-only entry");
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x3000, S_FRAME, 4, 0]), (st::OK, 0), "EPT: execute-only is expressible");
    // an Intel VCPU (made by `made`, family 0) binds to the Intel space and not to the AMD one; a refused bind changes nothing
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_NEW_NPT, 0, 0]).0, st::INVALID, "an Intel VCPU does not bind to an NPT space");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_NEW_EPT, 0, 0]).0, st::OK, "and binds to its own family's space");
}

/// Retype three tables into `slots` (PDPT, PD, PT) and install them in the space at `slot` for `gpa`: what a ring-3 VMM does before it maps.
fn provision(w: &mut W, ept: u64, gpa: u64, slots: [u64; 3]) {
    for (table, level) in slots.iter().zip([3u64, 2, 1]) {
        assert_eq!(g(w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, *table]), (st::OK, 1), "retype the level-{level} table");
        let base = gpa & !((1u64 << (12 + 9 * level)) - 1);
        assert_eq!(g(w, 138, ept, [*table, level, base, 0]), (st::OK, 0), "install the level-{level} table");
    }
}

/// **HEAP-1 E5, END TO END: a ring-3 VMM maps into a RETYPED space.** A fresh space refuses `ept_map_frame` with the typed status MISSING_LEVEL and the level to make in `rdx` (3, then 2, then 1); each
/// table is retyped (selector 48 with `RETYPE_KIND_EPT_TABLE_FLAG`, charged one frame, an object capability with MAP) and linked by `ept_install_table` (138); then the mapping lands and the guest page
/// translates. Refusals: a table installed twice (INVALID), a misaligned address (INVALID), a level outside 1..=3 (INVALID), a lower table with no table above it (MISSING_LEVEL naming the level above),
/// a frame in place of a table (DENIED), a space or table without MAP (DENIED), a slot already taken (ALREADY_MAPPED); every refusal changes nothing.
/// Planted faults: the gate half of the status mapping dropped (`MissingLevel` answered INVALID); the alignment unchecked (`plant_ept_install_noalign`, in `plants_ept_tables.py`) -> RED.
#[test]
fn a_ring3_vmm_maps_into_a_retyped_space_end_to_end() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, S_NEW_EPT]), (st::OK, 1));
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]), (st::MISSING_LEVEL, 3), "a fresh space has only its root: the PDPT is missing");
    assert_eq!(g(&mut w, 73, S_NEW_EPT, [0x2000, 1, 0, 0]).0, st::UNMAPPED);
    // a table, retyped
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, 2]), (st::OK, 1));
    // refusals before the first install change nothing
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 2, 0, 0]), (st::MISSING_LEVEL, 3), "a PD needs a PDPT above it; rdx names it");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 3, 0x1000, 0]).0, st::INVALID, "a PDPT covers 512 GiB: the address must be aligned to it");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 0, 0, 0]).0, st::INVALID, "level 0 names nothing");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 4, 0, 0]).0, st::INVALID, "level 4 is the root");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [S_FRAME, 3, 0, 0]).0, st::DENIED, "a frame is not a table");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [S_EP, 3, 0, 0]).0, st::DENIED, "an endpoint is not a table");
    let checks = w.k.hv_kernel_checks();
    assert_eq!(g(&mut w, 138, S_EPT_RO, [2, 3, 0, 0]).0, st::DENIED, "no MAP on the space");
    assert_eq!(w.k.hv_kernel_checks(), checks, "and the GATE refused it: the kernel was not entered (its own look at the right is a second layer)");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [15, 3, 0, 0]).0, st::LOOKUP, "an empty table slot");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 3, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [2, 3, 0, 0]).0, st::INVALID, "a table is installed once");
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]), (st::MISSING_LEVEL, 2), "now the PD is missing");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, 3]), (st::OK, 1));
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [3, 2, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]), (st::MISSING_LEVEL, 1), "and the PT");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, 9]), (st::OK, 1));
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [9, 1, 0, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]), (st::OK, 0), "every level is there: the mapping lands");
    assert_eq!(g(&mut w, 73, S_NEW_EPT, [0x2000, 2, 0, 0]).0, st::OK, "and the guest page translates");
    assert_eq!(g(&mut w, 132, S_NEW_EPT, [0x2000, S_FRAME, 3, 0]).0, st::ALREADY_MAPPED);
    // a second PT for another 2 MiB span: the slot above is free, the table installs; the same slot twice is ALREADY_MAPPED
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, 15]), (st::OK, 1));
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [15, 1, 0, 0]).0, st::ALREADY_MAPPED, "the PD slot for 0..2 MiB is taken");
    assert_eq!(g(&mut w, 138, S_NEW_EPT, [15, 1, 0x20_0000, 0]), (st::OK, 0));
}

/// **Making a space needs the hypervisor authority, a WRITE untyped and an exact family word; every refusal creates nothing.** An endpoint, a Memory capability and a READ-only copy of the authority are all
/// DENIED as the authority; a READ-only untyped is DENIED; the family word is exactly 0, 1 or 2 (3 and a huge word name nothing: INVALID, never masked); a depth of 0
/// is INVALID; an occupied destination, a destination past the CNode and an empty authority slot are refused and the occupied slot keeps what it held.
/// Planted faults: `plant_gate_virt_ept_noauth` (no authority is required: the endpoint makes a space) and `plant_gate_virt_family_masked` (the family word is cut to its low bit: 3 becomes 1) -> RED.
#[test]
fn ept_retype_needs_the_hypervisor_authority_a_write_untyped_and_an_exact_family() {
    let mut w = world();
    // no authority: an endpoint, an EPT capability, a READ-only copy of the real authority, an empty slot
    assert_eq!(g(&mut w, 136, U_UT, [S_EP, 0, U_DEST, S_NEW_EPT]).0, st::DENIED, "an endpoint is not the hypervisor authority");
    assert_eq!(g(&mut w, 136, U_UT, [S_EPT, 0, U_DEST, S_NEW_EPT]).0, st::DENIED, "a Memory capability is not the hypervisor authority");
    assert_eq!(g(&mut w, 61, S_SCRATCH, [S_HV, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK, "a READ-only copy of the authority");
    assert_eq!(g(&mut w, 136, U_UT, [S_SCRATCH, 0, U_DEST, S_NEW_EPT]).0, st::DENIED, "no WRITE on the authority");
    assert_eq!(g(&mut w, 136, U_UT, [15, 0, U_DEST, S_NEW_EPT]).0, st::LOOKUP, "an empty authority slot");
    // a READ-only untyped
    assert_eq!(g(&mut w, 61, S_SCRATCH2, [U_UT, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK, "a READ-only copy of the untyped");
    assert_eq!(g(&mut w, 136, S_SCRATCH2, [S_HV, 0, U_DEST, S_NEW_EPT]).0, st::DENIED, "no WRITE on the untyped");
    // the family word is exact
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 3, U_DEST, S_NEW_EPT]).0, st::INVALID, "family 3 names nothing");
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, u64::MAX, U_DEST, S_NEW_EPT]).0, st::INVALID, "a huge family word names nothing");
    // the depth
    let other = w.other;
    assert_eq!(gate(&mut w, other, 136, U_UT, D, [S_HV, 0, U_DEST, S_NEW_EPT]).0, st::LOOKUP, "a task whose CSpace holds nothing resolves nothing");
    let t = w.t;
    assert_eq!(gate(&mut w, t, 136, U_UT, 0, [S_HV, 0, U_DEST, S_NEW_EPT]).0, st::INVALID, "depth 0 is INVALID");
    // nothing was made by any refusal
    assert_eq!(lookup(&mut w, S_NEW_EPT)[0], 1, "the destination slot is still empty");
    // an occupied destination keeps what it held; a destination past the CNode is refused
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, S_NEW_EPT]), (st::OK, 1));
    let before = lookup(&mut w, S_NEW_EPT);
    assert_ne!(g(&mut w, 136, U_UT, [S_HV, 1, U_DEST, S_NEW_EPT]).0, st::OK, "the destination is occupied");
    assert_eq!(lookup(&mut w, S_NEW_EPT), before, "and still holds the first space");
    assert_ne!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, 16]).0, st::OK, "slot 16 is past the 16-slot CNode");
    assert_ne!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, u64::MAX]).0, st::OK, "a huge index");
}

/// **Family 2 makes an ARM stage-2 space, and the space keeps its family.** `ept_retype` with family word 2 answers OK with 1 and the capability is Memory, READ | WRITE | MAP | GRANT as for the x86 families;
/// a frame maps into it read-write and read-only and the page translates; a present stage-2 entry is readable, so an execute-only page is refused (`INVALID`) where the Intel space of the same call
/// accepts it; an Intel VCPU does not bind to it (the refused bind changes nothing) and the space is destroyed by its WRITE capability like any other. Planted faults:
/// `plant_gate_virt_family_arm_is_vmx` (family 2 makes an Intel space: the execute-only page is accepted and the Intel VCPU binds) and `plant_hv_arm_anyperm` (the ARM space accepts execute-only) -> RED.
#[test]
fn ept_retype_makes_an_arm_stage2_space_that_keeps_its_family() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, S_NEW_EPT]), (st::OK, 1), "family 0: an Intel EPT space (the control)");
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 2, U_DEST, S_NEW_NPT]), (st::OK, 1), "family 2: an ARM stage-2 space");
    let rec = lookup(&mut w, S_NEW_NPT);
    assert_eq!((rec[0], rec[1], rec[3]), (0, 1, u64::from(rw().union(Rights::MAP).union(Rights::GRANT).bits())), "a Memory capability, READ | WRITE | MAP | GRANT");
    // a stage-2 tree here is three levels with its root at level 3 (HEAP-1 E2): the holder installs the level-2 and level-1 tables
    for (table, level) in [2u64, 3].iter().zip([2u64, 1]) {
        assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_EPT_TABLE_FLAG, 1, U_DEST, *table]), (st::OK, 1), "retype the level-{level} table");
        assert_eq!(g(&mut w, 138, S_NEW_NPT, [*table, level, 0x2000 & !((1u64 << (12 + 9 * level)) - 1), 0]), (st::OK, 0), "install the level-{level} table");
    }
    // it works: read-write and read-only pages map and translate, and it is its own space
    assert_eq!(g(&mut w, 132, S_NEW_NPT, [0x2000, S_FRAME, 3, 0]), (st::OK, 0), "a read-write page");
    assert_eq!(g(&mut w, 132, S_NEW_NPT, [0x4000, S_FRAME, 1, 0]).0, st::OK, "a read-only page");
    assert_eq!(g(&mut w, 73, S_NEW_NPT, [0x2000, 2, 0, 0]).0, st::OK, "the read-write page is writable");
    assert_eq!(g(&mut w, 73, S_NEW_NPT, [0x4000, 2, 0, 0]).0, st::PROTECTION, "the read-only page is not");
    assert_eq!(g(&mut w, 73, S_NEW_EPT, [0x2000, 1, 0, 0]).0, st::UNMAPPED, "the Intel space is a different space");
    // the family is kept: no execute-only entry in a stage-2 space; the Intel space of the same call takes one
    assert_eq!(g(&mut w, 132, S_NEW_NPT, [0x3000, S_FRAME, 4, 0]).0, st::INVALID, "ARM stage-2: no execute-only entry");
    // (the Intel space of the same call takes an execute-only page: `ept_retype_makes_a_working_space_in_the_named_slot`)
    // an Intel VCPU does not bind to the ARM space, and the refused bind leaves it bindable to its own family's space
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_NEW_NPT, 0, 0]).0, st::INVALID, "an Intel VCPU does not bind to an ARM stage-2 space");
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_NEW_EPT, 0, 0]).0, st::OK, "and still binds to its own family's space");
    // destroyed by its own WRITE capability like any other space
    assert_eq!(g(&mut w, 133, S_NEW_NPT, [0; 4]).0, st::OK, "ept_destroy");
    assert_eq!(g(&mut w, 72, S_NEW_NPT, [0x2000, 0, 0, 0]).0, st::DENIED, "a destroyed space answers DENIED to a call that needs it");
}

/// **A space is destroyed by its own WRITE capability; its capabilities stop verifying and the VCPUs bound to it die.** `ept_destroy` (133) with a READ | MAP-only copy is DENIED and the space still works;
/// an endpoint in the slot is DENIED; with WRITE it answers OK, then the space answers DENIED to every call, the bound VCPU is Dead (state 4) and cannot be started, and a space made by `ept_retype`
/// is destroyed the same way. Planted faults: `plant_gate_virt_norights` / `plant_gate_virt_norights_gate` / `plant_hv_kernel_norights` (the right is not required) -> RED.
#[test]
fn ept_destroy_needs_write_on_the_space_and_kills_what_ran_under_it() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 132, S_EPT, [0x2000, S_FRAME, 3, 0]), (st::OK, 0));
    assert_eq!(g(&mut w, 61, S_SCRATCH, [S_EPT, u64::from(Rights::READ.union(Rights::MAP).bits()), 0, 0]).0, st::OK, "a READ | MAP copy of the space");
    assert_eq!(g(&mut w, 133, S_SCRATCH, [0; 4]).0, st::DENIED, "no WRITE: the space cannot be destroyed");
    assert_eq!(g(&mut w, 133, S_EP, [0; 4]).0, st::DENIED, "an endpoint is not a space");
    assert_eq!(g(&mut w, 133, S_VCPU, [0; 4]).0, st::DENIED, "a VCPU capability is not a space");
    assert_eq!(g(&mut w, 73, S_EPT, [0x2000, 1, 0, 0]).0, st::OK, "the refusals left the space working");
    assert_eq!(g(&mut w, 133, S_EPT, [0; 4]), (st::OK, 0));
    // (`ept_access` answers UNMAPPED for a space that is gone, as it always has: the refusal is read through `ept_unmap`, which needs the capability to verify)
    assert_eq!(g(&mut w, 72, S_EPT, [0x2000, 0, 0, 0]).0, st::DENIED, "the space is gone");
    assert_eq!(g(&mut w, 72, S_SCRATCH, [0x2000, 0, 0, 0]).0, st::DENIED, "and so is the copy");
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, S_FRAME, 1, 0]).0, st::DENIED, "nothing maps into it");
    assert_eq!(g(&mut w, 133, S_EPT, [0; 4]).0, st::DENIED, "destroying it twice finds nothing");
    assert_eq!(g(&mut w, 80, S_VCPU, [0; 4]), (st::OK, 4), "the VCPU that ran under it is Dead");
    assert_eq!(g(&mut w, 78, S_VCPU, [0; 4]).0, st::INVALID, "and cannot be started");
    // a space made by the gate is destroyed the same way, and its slot's capability stops verifying
    assert_eq!(g(&mut w, 136, U_UT, [S_HV, 0, U_DEST, S_NEW_EPT]), (st::OK, 1));
    assert_eq!(g(&mut w, 72, S_NEW_EPT, [0x9000, 0, 0, 0]).0, st::INVALID, "it exists (nothing is mapped there)");
    assert_eq!(g(&mut w, 133, S_NEW_EPT, [0; 4]), (st::OK, 0));
    assert_eq!(g(&mut w, 72, S_NEW_EPT, [0x9000, 0, 0, 0]).0, st::DENIED, "it is gone");
}

/// **The superseded pointer-style rows stay unserved.** 70, 71 and 74 pass capabilities as pointers to sealed bytes, which ABI 2.0 forbids; the definition marks each Superseded by a Wired row, and the gate
/// answers NOT_WIRED and changes nothing even for a caller that holds every capability they would have needed.
#[test]
fn the_pointer_style_rows_are_superseded_and_never_served() {
    use synthyrion_abi::def::{Gate, Status, CALLS};
    for (sel, by) in [(70u32, 136u32), (71, 132), (74, 48)] {
        let row = CALLS.iter().find(|c| c.gate == Gate::Kernel && c.selector == sel).expect("the row exists");
        assert_eq!(row.status, Status::Superseded(by), "row {sel} is superseded by {by}");
        assert!(row.ret.contains("SUPERSEDED"), "row {sel}'s text says so");
        assert!(CALLS.iter().any(|c| c.gate == Gate::Kernel && c.selector == by && c.status == Status::Wired), "the successor {by} is Wired");
    }
    for row in [133u32, 136] {
        let r = CALLS.iter().find(|c| c.gate == Gate::Kernel && c.selector == row).expect("the row exists");
        assert_eq!(r.status, Status::Wired, "row {row} is Wired");
        assert!(microkernel::WIRED.contains(&row), "and the dispatcher serves it");
    }
    let mut w = world();
    made(&mut w);
    for sel in [70u64, 71, 74] {
        assert_eq!(g(&mut w, sel, S_HV, [S_EPT, S_TASK, S_COPY, 0]).0, st::NOT_WIRED, "row {sel}");
    }
}

// ───────────────────────────────────────────────── the two layers of the rights check, each with its own plant

/// **LAYER 1, THE GATE: a capability that lacks the right a call needs is refused BY THE GATE, before the kernel is entered.** Every right-checked selector, presented with a capability that lacks exactly the
/// right it needs (and, for `vcpu_bind`, at each of its three ends), answers DENIED and leaves `hv_kernel_checks` -- the count of the KERNEL's own capability checks -- unchanged: the kernel never looked.
/// Without the gate's check the kernel's would refuse it with the same status word, so the status alone could not tell the layers apart; the count does.
/// Planted fault (`plant_gate_virt_norights_gate`: ONLY the gate's check dropped, the capability still minted with the slot's real rights, so the kernel still refuses): the status stays DENIED, the count
/// moves -> RED. (`plant_gate_virt_norights` drops both layers.)
#[test]
fn the_gate_refuses_a_weak_capability_before_the_kernel_is_entered() {
    let mut w = world();
    made(&mut w);
    // the weak capabilities: a READ-only and a WRITE-only copy of the VCPU capability, an EPT capability without READ, a frame capability without MAP
    assert_eq!(g(&mut w, 61, 9, [S_VCPU, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 61, 3, [S_VCPU, u64::from(Rights::WRITE.bits()), 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 61, 15, [S_EPT, u64::from(Rights::WRITE.union(Rights::MAP).bits()), 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 61, 14, [S_FRAME, u64::from(rw().bits()), 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 61, 2, [S_EPT, u64::from(Rights::READ.union(Rights::MAP).bits()), 0, 0]).0, st::OK, "a READ | MAP copy of the space: no WRITE");
    let (vcpu_ro, vcpu_wo, ept_noread, frame_nomap, ept_nowrite) = (9u64, 3u64, 15u64, 14u64, 2u64);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK, "bind the real one first, so a refusal below is about the capability and not the state");
    // (selector, presented slot, args, what it lacks)
    let table: [(u64, u64, [u64; 4], &str); 18] = [
        (69, S_EPT_RO, [0x1000, 4096, 0, 0], "hv_protect: not the hypervisor authority"),
        (72, S_EPT_RO, [0x2000, 0, 0, 0], "ept_unmap: no MAP"),
        (73, ept_noread, [0x2000, 1, 0, 0], "ept_access: no READ"),
        (75, vcpu_ro, [IN, 0, 0, 0], "vcpu_set_regs: no WRITE"),
        (76, vcpu_wo, [OUT, 0, 0, 0], "vcpu_regs: no READ"),
        (77, vcpu_wo, [OUT, 0, 0, 0], "vcpu_exit_info: no READ"),
        (78, vcpu_ro, [0; 4], "vcpu_start: no WRITE"),
        (79, vcpu_ro, [0; 4], "vcpu_destroy: no WRITE"),
        (80, vcpu_wo, [0; 4], "vcpu_state: no READ"),
        (81, vcpu_wo, [0; 4], "vcpu_exit_count: no READ"),
        (128, vcpu_ro, [S_TASK, S_EPT, 0, 0], "vcpu_bind: VCPU without WRITE"),
        (128, S_VCPU, [S_TASK_RO, S_EPT, 0, 0], "vcpu_bind: task without WRITE"),
        (128, S_VCPU, [S_TASK, S_EPT_RO, 0, 0], "vcpu_bind: EPT without MAP"),
        (129, vcpu_ro, [0x41, 0, 0, 0], "vcpu_inject: no WRITE"),
        (130, vcpu_ro, [2, 6, 0, 0], "vcpu_inject_event: no WRITE"),
        (131, vcpu_wo, [OUT, 0, 0, 0], "vcpu_pending: no READ"),
        (132, S_EPT_RO, [0x3000, S_FRAME, 1, 0], "ept_map_frame: EPT without MAP"),
        (133, ept_nowrite, [0; 4], "ept_destroy: no WRITE"),
    ];
    for (sel, slot, args, what) in table {
        let before = w.k.hv_kernel_checks();
        let r = g(&mut w, sel, slot, args);
        assert_eq!(r.0, st::DENIED, "{what}");
        assert_eq!(w.k.hv_kernel_checks(), before, "{what}: the kernel's own check ran, so the GATE did not refuse it");
    }
    // the frame end of ept_map_frame
    let before = w.k.hv_kernel_checks();
    assert_eq!(g(&mut w, 132, S_EPT, [0x3000, frame_nomap, 1, 0]).0, st::DENIED, "ept_map_frame: frame without MAP");
    assert_eq!(w.k.hv_kernel_checks(), before, "ept_map_frame: frame without MAP -- refused by the gate, not the kernel");
    // and the gate's refusal precedes its argument checks: a weak capability with a bad vector is DENIED, not INVALID
    assert_eq!(g(&mut w, 129, vcpu_ro, [256, 0, 0, 0]).0, st::DENIED, "the capability is judged before the vector");
}

/// **LAYER 2, THE KERNEL: the kernel's own methods refuse a weak capability whatever the gate did.** The same cases, called on the kernel entry points DIRECTLY (the gate is not involved): each
/// refuses with `Denied` (or answers `None` for the reads). Planted fault (`plant_hv_kernel_norights`: ONLY the kernel's check dropped) -> RED, though the gate in front of it is untouched.
#[test]
fn the_kernel_refuses_a_weak_capability_when_called_directly_without_the_gate() {
    use hypervisor::{Access, Perms};
    use microkernel::{Backend, HvError};
    type Fresh = (Kernel, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap, synthyrion_capauth::SealedCap);
    // a fresh world per group: a case that (wrongly) succeeds must not change the next one
    fn fresh() -> Fresh {
        let mut k = Kernel::with_secret(*b"synt.microkernel.gate.virt.00002synt.microkernel.gate.virt.00002");
        let hv = k.sealed_hv_cap(Rights::WRITE);
        let ept = k.ept_create(&hv).expect("ept");
        let ut = k.create_root_untyped(8).expect("region");
        let vo = k.retype(&ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).expect("vcpu").remove(0);
        let v = k.vcpu_cap(&vo).expect("vcpu cap");
        let frame = k.retype(&ut, RetypeKind::Frame, 1).expect("frame").remove(0);
        let t = k.spawn();
        k.vcpu_bind(&v, &k.sealed_task_cap(t, Rights::WRITE), &ept).expect("bind");
        (k, hv, ept, v, frame)
    }
    let ro = Rights::READ;
    let wo = Rights::WRITE;
    {
        let (mut k, _, _, v, _) = fresh();
        assert_eq!(k.vcpu_set_regs(&v.attenuate(ro), microkernel::VcpuRegs::default()), Err(HvError::Denied), "vcpu_set_regs: no WRITE");
        assert_eq!(k.vcpu_start(&v.attenuate(ro)), Err(HvError::Denied), "vcpu_start: no WRITE");
        assert_eq!(k.vcpu_inject(&v.attenuate(ro), 0x41), Err(HvError::Denied), "vcpu_inject: no WRITE");
        assert_eq!(k.vcpu_inject_event(&v.attenuate(ro), hypervisor::inject::Event::nmi()), Err(HvError::Denied), "vcpu_inject_event: no WRITE");
        assert_eq!(k.vcpu_destroy(&v.attenuate(ro)), Err(HvError::Denied), "vcpu_destroy: no WRITE");
        assert!(k.vcpu_state(&v).is_some(), "and the VCPU is still there");
    }
    {
        let (k, _, _, v, _) = fresh();
        let w_only = v.attenuate(wo);
        assert!(k.vcpu_regs(&w_only).is_none(), "vcpu_regs: no READ");
        assert!(k.vcpu_exit_info(&w_only).is_none(), "vcpu_exit_info: no READ");
        assert!(k.vcpu_state(&w_only).is_none(), "vcpu_state: no READ");
        assert!(k.vcpu_exit_count(&w_only).is_none(), "vcpu_exit_count: no READ");
        assert!(k.vcpu_pending_irqs(&w_only).is_none(), "vcpu_pending_irqs: no READ");
        assert!(k.vcpu_pending_event(&w_only).is_none(), "vcpu_pending_event: no READ");
    }
    {
        let (mut k, hv, ept, _, frame) = fresh();
        let no_map = ept.attenuate(ro.union(wo));
        assert_eq!(k.ept_map(&no_map, 0x1000, &frame, Perms::ro()), Err(HvError::Denied), "ept_map: EPT without MAP");
        assert_eq!(k.ept_map(&ept, 0x1000, &frame.attenuate(ro), Perms::ro()), Err(HvError::Denied), "ept_map: frame without MAP");
        assert_eq!(k.ept_map(&ept, 0x1000, &frame, Perms::ro()), Ok(()));
        assert_eq!(k.ept_unmap(&no_map, 0x1000), Err(HvError::Denied), "ept_unmap: no MAP");
        assert_eq!(k.ept_access(&ept.attenuate(wo.union(Rights::MAP)), 0x1000, Access::Read), Err(hypervisor::AccessFault::Unmapped), "ept_access: no READ answers as if nothing were mapped");
        assert_eq!(k.ept_destroy(&ept.attenuate(ro.union(Rights::MAP))), Err(HvError::Denied), "ept_destroy: no WRITE");
        assert!(k.ept_id_of(&ept).is_some(), "and the space is still there");
        assert_eq!(k.hv_protect(&hv.attenuate(ro), 0, 4096), Err(HvError::Denied), "hv_protect: not WRITE on the authority");
        assert_eq!(k.ept_mapped_pages(&ept), Some(1), "the refused unmap changed nothing");
    }
    {
        let (mut k, _, ept, _, _) = fresh();
        let ut = k.create_root_untyped(4).expect("region");
        let vo2 = k.retype(&ut, RetypeKind::Vcpu { backend: Backend::Vmx }, 1).expect("vcpu 2").remove(0);
        let v2 = k.vcpu_cap(&vo2).expect("cap");
        let t2 = k.spawn();
        assert_eq!(k.vcpu_bind(&v2.attenuate(ro), &k.sealed_task_cap(t2, Rights::WRITE), &ept), Err(HvError::Denied), "vcpu_bind: VCPU without WRITE");
        assert_eq!(k.vcpu_bind(&v2, &k.sealed_task_cap(t2, ro), &ept), Err(HvError::Denied), "vcpu_bind: task without WRITE");
        assert_eq!(k.vcpu_bind(&v2, &k.sealed_task_cap(t2, Rights::WRITE), &ept.attenuate(ro.union(wo))), Err(HvError::Denied), "vcpu_bind: EPT without MAP");
        assert_eq!(k.vcpu_binding(&v2), Some((None, None)), "still unbound");
    }
}

const S_GEPT: u64 = 2; // a GUEST-RAM EPT capability (made by `ept_create_guest`, installed by the boot authority): READ | WRITE | MAP | GRANT | EXECUTE (the named right EPT_GUEST_WX)

/// **GUEST-WX-1 through the gate: write+execute is mapped into a guest's EPT only by the NAMED RIGHT on the EPT capability the ring-3 VMM presents.** The boot authority installs the guest-RAM EPT capability
/// in the VMM's CSpace (the hypervisor authority with WRITE and GRANT made it); the VMM cannot create it itself, and cannot add the right to any capability: an ordinary EPT (slot 6) refuses W+X, an
/// attenuated copy of the guest capability that dropped the right refuses it, the guest capability itself maps it (4 KiB), and a guest may then write AND execute the page. Every other mapping is unaffected.
/// Planted fault: `plant_hv_wx_noright` (any EPT capability may map W+X) -> the first two assertions go RED.
#[test]
fn a_guest_ram_ept_capability_maps_write_execute_through_the_gate_and_nothing_else_does() {
    let mut w = world();
    made(&mut w);
    let strong = w.k.sealed_hv_cap(Rights::WRITE.union(Rights::GRANT));
    let gept = w.k.ept_create_guest(&strong).expect("a guest EPT");
    let (auth, root) = (w.auth, w.root);
    w.k.cnode_install_initial(&auth, &root, S_GEPT as usize, ObjKind::Memory, gept.object(), rw().union(Rights::MAP).union(Rights::GRANT).union(Rights::EXECUTE), 0).expect("install");
    // the ordinary EPT: W^X
    assert_eq!(g(&mut w, 132, S_EPT, [0x6000, S_FRAME, 6, 0]).0, st::WRITE_EXECUTE, "an ordinary EPT cannot map W+X");
    // an attenuated copy of the guest capability without the right: W^X again
    let no_right = (Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT)).bits();
    assert_eq!(g(&mut w, 61, S_COPY, [S_GEPT, u64::from(no_right), 0, 0]).0, st::OK, "attenuate: drop the guest right");
    assert_eq!(g(&mut w, 132, S_COPY, [0x6000, S_FRAME, 6, 0]).0, st::WRITE_EXECUTE, "a copy without the right cannot map W+X");
    // the guest capability itself: allowed, and the guest can then write and execute the page
    assert_eq!(g(&mut w, 132, S_GEPT, [0x6000, S_FRAME, 6, 0]), (st::OK, 0), "the named right maps W+X");
    assert_eq!(g(&mut w, 73, S_GEPT, [0x6000, 2, 0, 0]).0, st::OK, "the guest may write it");
    assert_eq!(g(&mut w, 73, S_GEPT, [0x6000, 4, 0, 0]).0, st::OK, "and execute it");
    // the right is on that capability only: the ordinary EPT is still W^X for the same frame
    assert_eq!(g(&mut w, 132, S_EPT, [0x7000, S_FRAME, 6, 0]).0, st::WRITE_EXECUTE, "another EPT stays W^X");
}

/// **Entering a VCPU you do not hold, or one bound into another task's space, is refused by name.** There is no "enter" call: the guest runs when the arch layer enters the VCPU bound to its task; a VMM
/// drives it only through capabilities. Another task has an empty CSpace (LOOKUP); a READ-only VCPU capability cannot start, set registers or inject (DENIED); a VCPU of one VMM is not reachable by the
/// slot numbers of another (the slots of the other CSpace are empty).
#[test]
fn a_vmm_cannot_start_or_drive_a_vcpu_it_does_not_hold() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 128, S_VCPU, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    let o = w.other;
    for (sel, args) in [(78u64, [0u64; 4]), (75, [IN, 0, 0, 0]), (76, [OUT, 0, 0, 0]), (129, [0x30, 0, 0, 0]), (79, [0; 4])] {
        assert_eq!(gate(&mut w, o, sel, S_VCPU, D, args).0, st::LOOKUP, "selector {sel}: the other task holds nothing in that slot");
    }
    assert_eq!(g(&mut w, 61, S_COPY, [S_VCPU, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK);
    for (sel, args) in [(78u64, [0u64; 4]), (75, [IN, 0, 0, 0]), (129, [0x30, 0, 0, 0]), (79, [0; 4])] {
        assert_eq!(g(&mut w, sel, S_COPY, args).0, st::DENIED, "selector {sel}: a READ-only VCPU capability drives nothing");
    }
    assert_eq!(g(&mut w, 80, S_VCPU, [0; 4]), (st::OK, 0), "none of those changed the VCPU: still Stopped");
}

/// **F22 (ARM): the gate makes an ARM VCPU (retype family 2) and `vcpu_inject_virq` (selector 134) drives it, exactly.** Family 2 is ARM and family 3 names nothing; INTID 16 ..= 1019 and priority 0 ..= 255 are
/// taken EXACTLY (2^32 + 42 is refused, not 42; priority 256 is refused, not 0); an Intel VCPU, a READ-only capability and a capability of the wrong kind are refused, and a refusal queues nothing; the weak
/// capability is refused BEFORE the kernel is entered (`hv_kernel_checks` unchanged); a repeat of a pending INTID is one interrupt. Planted faults: `plant_gate_virq_truncate` (2^32 + 42 is accepted as 42, 256 as 0)
/// and `plant_gate_vcpu_family_any` (family 4 names ARM) -> RED.
#[test]
fn an_arm_vcpu_takes_virtual_interrupts_through_the_gate_and_the_numbers_are_exact() {
    let mut w = world();
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 2, 1, U_DEST, S_VCPU]), (st::OK, 1), "family 2 = ARM");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 4, 1, U_DEST, 13]).0, st::INVALID, "family 4 names nothing (3 is a RISC-V VCPU since F25d)");
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG, 1, U_DEST, S_COPY]), (st::OK, 1), "an Intel VCPU, for the refusal below");
    assert_eq!(g(&mut w, 134, S_VCPU, [42, 0x40, 0, 0]), (st::OK, 0), "INTID 42 at priority 0x40");
    assert_eq!(g(&mut w, 134, S_VCPU, [42, 0x40, 0, 0]), (st::OK, 0), "the same INTID again is one interrupt");
    for (intid, prio, why) in [
        (0x1_0000_002Au64, 0x40u64, "2^32 + 42 is not INTID 42"),
        (3, 0x40, "an SGI"),
        (15, 0, "the last SGI"),
        (1020, 0, "a special INTID"),
        (u64::MAX, 0, "all ones"),
        (42, 256, "priority 256 is not priority 0"),
        (42, u64::MAX, "priority all ones"),
    ] {
        assert_eq!(g(&mut w, 134, S_VCPU, [intid, prio, 0, 0]).0, st::INVALID, "{why}");
    }
    assert_eq!(g(&mut w, 134, S_COPY, [42, 0x40, 0, 0]).0, st::INVALID, "an Intel VCPU has no GIC");
    assert_eq!(g(&mut w, 134, S_EP, [42, 0x40, 0, 0]).0, st::DENIED, "an endpoint capability is not a VCPU");
    // a READ-only copy is refused by the GATE: the kernel is never entered
    assert_eq!(g(&mut w, 61, 14, [S_VCPU, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK);
    let before = w.k.hv_kernel_checks();
    assert_eq!(g(&mut w, 134, 14, [43, 0x40, 0, 0]).0, st::DENIED, "READ on the VCPU is not authority to inject");
    assert_eq!(w.k.hv_kernel_checks(), before, "the gate refused it before the kernel was entered");
    // the 32-INTID bound: 31 more distinct INTIDs fill the set (42 is the first), one more is EXHAUSTED
    for n in 0..31u64 {
        assert_eq!(g(&mut w, 134, S_VCPU, [100 + n, 0, 0, 0]).0, st::OK, "distinct INTID {}", 100 + n);
    }
    assert_eq!(g(&mut w, 134, S_VCPU, [900, 0, 0, 0]).0, st::EXHAUSTED, "the 33rd distinct INTID");
    assert_eq!(g(&mut w, 134, S_VCPU, [42, 0x40, 0, 0]).0, st::OK, "an INTID already pending still coalesces when the set is full");
}

// ───────────────────────────────────────────────── F25d: the ring-3 rows of the RISC-V VCPU

const RV: u64 = 13; // a RISC-V VCPU capability (made by the gate's retype, family word 3)

/// **A RISC-V VCPU is driven from ring 3 through the gate.** It is made by `retype` (family 3) into a slot, bound, started, given a 32-word register image (`pc`, `x1..x31`), read back, raised and cleared a
/// virtual interrupt line in ITS `hvip` image, and destroyed -- by the generic rows (`vcpu_bind` 128, `vcpu_start` 78, `vcpu_state` 80, `vcpu_exit_count` 81, `vcpu_destroy` 79: served by the object's own
/// family) and its own (`rvcpu_set_regs` 149, `rvcpu_regs` 152, `rvcpu_inject` 153, `rvcpu_clear` 154, `rvcpu_exit_info` 155). The two families are not interchangeable: an x86 VCPU refuses the RISC-V rows and a
/// RISC-V VCPU refuses the x86 ones. A virtual interrupt LINE is 0, 1 or 2 exactly -- 3, 4, 5 and `u64::MAX` are INVALID, never masked into range. Planted faults: `plant_gate_rv_dispatch_x86` (the generic
/// rows treat every VCPU as x86: a RISC-V one cannot be started) and `plant_gate_rvcpu_line_masked` (the line word is cut to 2 bits: 4 is line 0) -> RED.
#[test]
fn a_riscv_vcpu_is_driven_through_the_gate_by_the_generic_rows_and_its_own_rows() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 3, 1, U_DEST, RV]), (st::OK, 1), "family 3 makes a RISC-V VCPU in the named slot");
    assert_eq!(lookup(&mut w, RV)[1], 5, "a Task-kind VCPU capability");
    assert_eq!(g(&mut w, 80, RV, [0; 4]), (st::OK, 0), "born Stopped");
    assert_eq!(g(&mut w, 78, RV, [0; 4]).0, st::INVALID, "an unbound VCPU cannot be started");
    assert_eq!(g(&mut w, 128, RV, [S_TASK, S_EPT, 0, 0]).0, st::OK, "bound, once, to a task and a G-stage");
    assert_eq!(g(&mut w, 128, RV, [S_TASK, S_EPT, 0, 0]).0, st::INVALID, "for life");
    assert_eq!(g(&mut w, 78, RV, [0; 4]).0, st::OK);
    assert_eq!(g(&mut w, 80, RV, [0; 4]), (st::OK, 1), "Runnable");
    assert_eq!(g(&mut w, 81, RV, [0; 4]), (st::OK, 0), "no exit yet");
    // the register image round-trips: 32 words, pc then x1..x31
    let img: Vec<u64> = (0..32u64).map(|n| 0x4000 + n).collect();
    put_words(&mut w, IN, &img);
    assert_eq!(g(&mut w, 149, RV, [IN, 0, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 152, RV, [OUT, 0, 0, 0]).0, st::OK);
    assert_eq!(get_words(&w, OUT, 32), img, "what was set is what is read");
    // the virtual interrupt lines, in this VCPU's own hvip image (read through the arch layer's entry: a VCPU's id is a reserved authority number, so a task capability cannot be minted over it by hand)
    let obj = lookup(&mut w, RV)[2];
    for line in [0u64, 1, 2] {
        assert_eq!(g(&mut w, 153, RV, [line, 0, 0, 0]).0, st::OK, "line {line}");
    }
    let entry = w.k.rvcpu_enter(obj).expect("the bound, started VCPU is enterable");
    assert_eq!(entry.hvip, microkernel::RV_VSSIP | microkernel::RV_VSTIP | microkernel::RV_VSEIP, "all three lines ride in the entry of THIS VCPU");
    assert_eq!(entry.regs.pc, img[0], "and the registers the VMM set");
    for bad in [3u64, 4, 5, u64::MAX] {
        assert_eq!(g(&mut w, 153, RV, [bad, 0, 0, 0]).0, st::INVALID, "line {bad} names nothing");
        assert_eq!(g(&mut w, 154, RV, [bad, 0, 0, 0]).0, st::INVALID, "line {bad} names nothing (clear)");
    }
    assert_eq!(g(&mut w, 155, RV, [OUT, 0, 0, 0]).0, st::INVALID, "no guest trap yet");
    // the two families are not interchangeable
    for (sel, args) in [(149u64, [IN, 0, 0, 0]), (152, [OUT, 0, 0, 0]), (153, [1, 0, 0, 0]), (155, [OUT, 0, 0, 0])] {
        assert_eq!(g(&mut w, sel, S_VCPU, args).0, st::DENIED, "selector {sel}: an x86 VCPU is not a RISC-V one");
    }
    for (sel, args) in [(75u64, [IN, 0, 0, 0]), (76, [OUT, 0, 0, 0]), (129, [0x30, 0, 0, 0])] {
        assert_eq!(g(&mut w, sel, RV, args).0, st::DENIED, "selector {sel}: a RISC-V VCPU is not an x86 one");
    }
    assert_eq!(g(&mut w, 79, RV, [0; 4]).0, st::OK, "destroyed");
    assert_eq!(g(&mut w, 80, RV, [0; 4]).0, st::DENIED, "and gone");
}

/// **The gate refuses a weak capability on the RISC-V rows before the kernel is entered** (layer 1, as for the x86 rows): a READ-only capability writes nothing, a WRITE-only one reads nothing, and the kernel's
/// own capability-check count does not move.
#[test]
fn the_rvcpu_rows_refuse_a_weak_capability_before_the_kernel_is_entered() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 3, 1, U_DEST, RV]), (st::OK, 1));
    assert_eq!(g(&mut w, 61, 9, [RV, u64::from(Rights::READ.bits()), 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 61, 3, [RV, u64::from(Rights::WRITE.bits()), 0, 0]).0, st::OK);
    let (ro, wo) = (9u64, 3u64);
    let table: [(u64, u64, [u64; 4], &str); 5] = [
        (149, ro, [IN, 0, 0, 0], "rvcpu_set_regs: no WRITE"),
        (152, wo, [OUT, 0, 0, 0], "rvcpu_regs: no READ"),
        (153, ro, [1, 0, 0, 0], "rvcpu_inject: no WRITE"),
        (154, ro, [1, 0, 0, 0], "rvcpu_clear: no WRITE"),
        (155, wo, [OUT, 0, 0, 0], "rvcpu_exit_info: no READ"),
    ];
    for (sel, slot, args, what) in table {
        let before = w.k.hv_kernel_checks();
        assert_eq!(g(&mut w, sel, slot, args).0, st::DENIED, "{what}");
        assert_eq!(w.k.hv_kernel_checks(), before, "{what}: the kernel's own check ran, so the GATE did not refuse it");
    }
    // the capability is judged before the line: a weak capability with a bad line is DENIED, not INVALID
    assert_eq!(g(&mut w, 153, ro, [9, 0, 0, 0]).0, st::DENIED);
}

/// **`rvcpu_clear` takes a line out of the next entry, and only that line.** Lines 0 and 2 are raised, line 2 is cleared through the gate: the entry carries VSSIP and nothing else.
#[test]
fn rvcpu_clear_takes_a_line_out_of_the_next_entry() {
    let mut w = world();
    made(&mut w);
    assert_eq!(g(&mut w, 48, U_UT, [RETYPE_KIND_VCPU_FLAG | 3, 1, U_DEST, RV]), (st::OK, 1));
    assert_eq!(g(&mut w, 128, RV, [S_TASK, S_EPT, 0, 0]).0, st::OK);
    assert_eq!(g(&mut w, 78, RV, [0; 4]).0, st::OK);
    for line in [0u64, 2] {
        assert_eq!(g(&mut w, 153, RV, [line, 0, 0, 0]).0, st::OK);
    }
    assert_eq!(g(&mut w, 154, RV, [2, 0, 0, 0]).0, st::OK);
    let obj = lookup(&mut w, RV)[2];
    let entry = w.k.rvcpu_enter(obj).expect("enterable");
    assert_eq!(entry.hvip, microkernel::RV_VSSIP, "the software line stays, the external line is gone");
}
