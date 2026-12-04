// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! **F28d UNIT A (F6/F7 checklist item 9 remainder and item 10): a kernel's address-space trees keep NO table state on the heap, and every space is born from a charged root-table frame.**
//! Decision F6F7-NEXT-1 (staged option 1). `synthyrion_vmm::TableBackend` has ONE variant now (`Charged`); the model-arena kernel runs the host emulation of the table window from the start; a legacy tree (a box root
//! nobody charged, or the kernel's own space) is born in the window with its root table and sidecar drawn from the arena, and the HEAP-BORN-EXCEPTION-1 for mapping-record frames is gone (every tree is supplied).
//!
//! Each test names the cargo feature (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test f28d_unit_a --features <plant>`.
//!   * `plant_f28d_table_shadow_on_heap` -- every table is also kept in a `Box` of the global allocator (table state back on the heap by another route): `the_census_fails_on_heap_resident_table_state` is RED BY NAME.
//!   * `plant_f28d_model_heap_default` -- the model-arena kernel starts with no window: the legacy maps are refused, both tests are RED.
//!   * `plant_f28d_heap_tree_on_real` -- a legacy tree is not prepared in the window: it is born inert and the map is refused, both tests are RED.
//!
//! RETIRED PLANTS (unit A): `plant_backend_charged_is_heap` (its variant is gone; replaced by `plant_f28d_table_shadow_on_heap`).
//!
//! STATED AT THE MECHANISM'S GRANULARITY: "no table state on the heap" is measured by `Kernel::space_heap_census` (every tree's store reports the pages it holds on the heap) and by the TYPE (`TableBackend` has no
//! heap variant); the `synthyrion_vmm::AddressSpace` struct itself, the frame-owner column and the per-tree bookkeeping are still kernel heap, and the HOST EMULATION of the window is host memory (on the machine it is the arch
//! layer's reserved window). A model-arena kernel is a MODEL: its window is the emulation.
use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, SpaceBirth, UserMem, KERNEL_ASPACE_ROOT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};

const SECRET: [u8; 64] = *b"synt.microkernel.f28d.unit.a.001synt.microkernel.f28d.unit.a.001";

/// The type-level half: `TableBackend` has exactly one variant, so this match is exhaustive with ONE arm. Were a heap variant ever added back, this function stops compiling.
#[allow(dead_code)]
fn the_table_backend_has_no_heap_variant(b: synthyrion_vmm::TableBackend<synthyrion_vmm_host::VecMem>) -> bool {
    match b {
        synthyrion_vmm::TableBackend::Charged(_) => true,
    }
}

/// A model-arena kernel with the legacy paths exercised: a task in a box root nobody charged, and an unconfined task in the kernel's own space.
fn legacy_world() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(64).expect("region");
    let f = k.retype(&ut, RetypeKind::Frame, 2).expect("frames");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let box_root = 0xA000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()), "the legacy map succeeds: its tree is born in the table window");
    let u = k.spawn();
    assert_eq!(k.map_frame(u, &f[1], 0x50_0000, true, false, None), Ok(()), "the unconfined task's map succeeds: the kernel's own tree is born in the window");
    (k, box_root)
}

/// **THE CENSUS FAILS ON HEAP-RESIDENT TABLE STATE.** After the legacy paths ran on a model-arena kernel the census reads no table page and no table byte on the heap, and the tables are in the window. The assertion
/// text names the census ("heap table pages"): it is what a planted heap route (`plant_f28d_table_shadow_on_heap`) fails by.
#[test]
fn the_census_fails_on_heap_resident_table_state() {
    let (k, box_root) = legacy_world();
    let c = k.space_heap_census().0;
    assert_eq!(c.table_pages, 0, "heap table pages must be 0: {c:?}");
    assert_eq!(c.table_bytes, 0, "heap table bytes must be 0: {c:?}");
    assert!(c.window_table_pages >= 2 * 4, "both trees keep their root table and three more tables in the window: {c:?}");
    assert_eq!(c.spaces, 2, "the box's tree and the kernel's own: {c:?}");
    assert_eq!(k.legacy_born_spaces(), vec![box_root], "the census still names the uncharged root number (its tables are in the window, not on the heap)");
    assert_eq!(k.legacy_window_refusals(), 0);
}

/// **ITEM 10, PROOF ONLY (no new ABI): every address-space creation path births its space from a charged root-table frame.** The paths: the legacy box root, the kernel's own space, and the gate placement of a
/// space the root retyped (row 142). For each space that exists: it has a root table frame, the frame table's owner column names the space as that frame's owner, and the census holds no table page on the heap.
/// `Spaces::by_root` therefore holds an index of trees whose tables are frames, not table state (the type-level half is `the_table_backend_has_no_heap_variant`, which stops compiling with a heap variant).
#[test]
fn every_creation_path_births_a_space_from_a_charged_root_table_frame() {
    // (a) and (b): the legacy box root and the kernel's own space
    let (k, box_root) = legacy_world();
    for root in [box_root, KERNEL_ASPACE_ROOT] {
        let rf = k.space_root_table(root).unwrap_or_else(|| panic!("the tree for {root:#x} has a root table frame"));
        assert_eq!(k.table_owner_of(rf), Some(root), "the owner column names {root:#x} as the owner of its root table frame {rf:#x}");
        assert!(k.space_birth(root).is_some());
    }
    assert_eq!(k.space_birth(KERNEL_ASPACE_ROOT), Some(SpaceBirth::Kernel));
    assert_eq!(k.space_heap_census().0.table_pages, 0);
    // (c): a space placed through the gate from a frame the root retyped
    let mut w = gate_world();
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    assert_eq!(w.k.space_birth(root), Some(SpaceBirth::Charged), "born charged, from the root-table frame the root retyped");
    let rf = w.k.space_root_table(root).expect("a root table frame");
    assert_eq!(w.k.table_owner_of(rf), Some(root), "the owner column names the space as the owner of the donated root frame");
    let c = w.k.space_heap_census().0;
    assert_eq!((c.table_pages, c.charged_spaces), (0, 1), "a charged space holds no table page on the heap: {c:?}");
}

// ---- the gate world (as tests/space_birth.rs) ----
const BUF: u64 = 0x1000;
struct Mem(Vec<u8>);
impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(o) = addr.checked_sub(BUF).map(|v| v as usize) else { return false };
        match self.0.get(o..o + out.len()) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}
const D: u64 = 6;
const TASK_SLOT: u64 = 20;
const PML4: u64 = 30;
struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
}
fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}
fn gate_world() -> World {
    let mut k = Kernel::with_secret(SECRET);
    let rt = k.boot_root_task(&[16, 16], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()) };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    w
}
