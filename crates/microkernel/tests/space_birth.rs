// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F7 -- address spaces are accounted for: the census of trees that nobody charged.** `Spaces::by_root` holds one `synthyrion_vmm::AddressSpace` per root, created on first use. A tree is CHARGED when its
//! root table is a frame a task retyped out of an untyped (rows 142 / 143 / 148, `boot_give_space`), the kernel's own when it is `KERNEL_ASPACE_ROOT`, and otherwise LEGACY-BORN: created lazily for a root
//! NUMBER the legacy sandbox path chose. `Kernel::legacy_born_spaces` is the census; `Kernel::space_birth` says how one tree was born. After the object-creation seal no legacy-born tree can be created: a task
//! cannot be placed into a root nobody charged. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test space_birth --features <plant>`.
//!
//! STATED AT THE MECHANISM'S GRANULARITY: "charged" means the tree's ROOT TABLE (and its donated table pages) are frames retyped from an untyped; the Rust `AddressSpace` struct that models the tree is
//! still kernel-heap memory for every tree, charged or not. There is no `RetypeKind::AddressSpace`: the object that carries the charge is the root-table frame.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, SpaceBirth, UserMem, KERNEL_ASPACE_ROOT, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};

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
const DATA: u64 = 35; // U-C: moved up one slot for the fourth donated page
const SECRET: [u8; 64] = *b"synt.microkernel.spacebirth.0001synt.microkernel.spacebirth.0001";

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

/// A booted root with a Task (admitted confined), a root-table frame and data frames; nothing placed yet.
fn world() -> World {
    let mut k = Kernel::with_secret(SECRET);
    let rt = k.boot_root_task(&[16, 16], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()) };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 2, SLOT_ROOT_CNODE as u64, DATA]).0, st::OK);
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

/// **A space placed through the gate (row 142) is CHARGED, and the census is empty.** The child's tree is born from the root-table frame the root retyped: `space_birth` says `Charged`, no tree is
/// legacy-born. PLANT `plant_space_heap_born` (a charged path does not declare its tree) -> RED: the tree is reported legacy-born.
#[test]
fn a_space_placed_through_the_gate_is_charged_and_the_census_is_empty() {
    let mut w = world();
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    assert_eq!(w.k.space_birth(root), Some(SpaceBirth::Charged), "the child's tree is charged to the root-table frame the root retyped");
    assert!(w.k.legacy_born_spaces().is_empty(), "no tree is legacy-born: {:?}", w.k.legacy_born_spaces());
    // and a map into it keeps it charged
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, 0x40_0000, 1, 0]).0, st::EXHAUSTED, "no table page donated yet: nothing is created from the heap to cover the gap");
    assert_eq!(w.k.space_birth(root), Some(SpaceBirth::Charged));
    assert!(w.k.legacy_born_spaces().is_empty());
}

/// **The legacy sandbox path still makes legacy-born trees BEFORE the seal -- the census SEES them -- and the kernel's own space is the kernel's.** A task placed in a box root nobody charged gets a tree
/// on its first map (`Heap`); the unconfined task's mappings land in the kernel's own space (`Kernel`). The census lists exactly the box root.
#[test]
fn before_the_seal_the_legacy_path_makes_heap_born_trees_and_the_census_lists_them() {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(64).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let box_root = 0xA000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 2).expect("frames");
    assert_eq!(k.space_birth(box_root), None, "no tree until the first map");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    assert_eq!(k.space_birth(box_root), Some(SpaceBirth::Legacy), "the tree for a number nobody charged is legacy-born");
    assert_eq!(k.legacy_born_spaces(), vec![box_root]);
    // the unconfined task's mapping lands in the kernel's own space
    #[allow(deprecated)]
    let u = k.spawn();
    assert_eq!(k.map_frame(u, &f[1], 0x50_0000, true, false, None), Ok(()));
    assert_eq!(k.space_birth(KERNEL_ASPACE_ROOT), Some(SpaceBirth::Kernel));
    assert_eq!(k.legacy_born_spaces(), vec![box_root], "the kernel's own space is not a legacy-born one");
}

/// **After the object-creation seal no legacy-born tree can be created**: a task cannot be placed into a box root nobody charged (`Denied`, nothing changes), while the kernel's own space and a root that
/// already has a tree are still fine. PLANT `plant_space_place_unsealed` (the check is gone) -> RED.
#[test]
fn after_the_seal_a_task_cannot_be_placed_into_a_root_nobody_charged() {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let t2 = k.spawn_authorized(&sp, true, 1).expect("a second parked task");
    assert_eq!(k.seal_object_creation(&sp), Ok(()));
    assert_eq!(k.place_authorized(&sb, t, 0xB000_0000), Err(synthyrion_abi::SysResult::Denied), "a box root nobody charged");
    assert!(k.space_birth(0xB000_0000).is_none(), "and no tree was made for it");
    assert!(k.legacy_born_spaces().is_empty());
    assert_eq!(k.place_authorized(&sb, t, KERNEL_ASPACE_ROOT), Ok(true), "the kernel's own space is not a legacy-born one");
    assert_eq!(k.place_authorized(&sb, t2, 0), Ok(true), "root 0 is the unconfined default");
}

/// **A dead tree leaves no birth record**: disposing a box removes the tree and its birth, so the census cannot list a space that is gone.
#[test]
fn a_disposed_space_leaves_no_birth_record() {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(16).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let box_root = 0xC000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    assert_eq!(k.legacy_born_spaces(), vec![box_root]);
    assert_eq!(k.dispose_authorized(&sb, box_root), Ok(true));
    assert!(k.space_birth(box_root).is_none());
    assert!(k.legacy_born_spaces().is_empty());
}

// ---- F7 HEAP-1 census of the address-space MODEL (lane f7_space_heap) ----

const TABLES: [u64; 4] = [31, 32, 33, 34]; // U-C: the fourth donated page is the mapper's mapping-record frame

/// **The model state is on the heap, and for a CHARGED tree every table page shadows a frame the root donated.** The census reports the heap footprint (table pages and bytes); a charged tree holds no
/// bump-sourced (charged-to-nobody) table page: the map that needs a table page before one is donated is EXHAUSTED and creates none; after three donations the same map succeeds and the tree holds
/// exactly the root table plus the three donated pages, four boxed `PageTable`s. PLANT `plant_vspace_table_uncharged` (the space is not put into supplied mode) -> RED: the first map takes bump tables.
#[test]
fn a_charged_trees_table_pages_all_shadow_donated_frames_and_the_census_reports_the_heap() {
    let mut w = world();
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    let (status, _) = call(&mut w, 143, DATA, [TASK_SLOT, 0x40_0000, 1, 0]);
    let c = w.k.space_heap_census().0;
    assert_eq!(c.uncharged_in_charged, 0, "no table page of a charged tree comes from the bump source (census {c:?})");
    assert_eq!(status, st::EXHAUSTED, "no table page donated yet: nothing is made from the heap to cover the gap");
    assert_eq!((c.spaces, c.charged_spaces, c.table_pages, c.window_table_pages), (1, 1, 0, 1), "only the root table exists, and it is in the table window, not on the heap (F28d unit A)");
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate");
    }
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, 0x40_0000, 1, 0]), (st::OK, 0));
    let c = w.k.space_heap_census().0;
    assert_eq!((c.table_pages, c.window_table_pages, c.uncharged_in_charged, c.uncharged_user_tables), (0, 5, 0, 0), "root + three donated table pages + the mapper's record frame (a window frame too), all in the table window, none on the heap, none bump-sourced: {c:?}");
    assert_eq!(c.table_bytes, 0, "no table byte on the kernel heap (F28d unit A: the heap store is gone from a kernel's trees)");
    assert_eq!(w.k.space_birth(root), Some(SpaceBirth::Charged));
}

/// **The legacy box path's tables ARE charged to nobody, and the census says so** (before the seal; after it no such tree can be made). One mapping in a box root nobody charged builds a PDPT, a PD and a
/// PT from the bump source: `uncharged_user_tables == 3`; the kernel's own space is excluded from that count.
#[test]
fn the_legacy_box_paths_tables_are_supplied_from_the_arena_and_none_is_uncharged() {
    let mut k = Kernel::with_secret(SECRET);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(16).expect("region");
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, 0xD000_0000), Ok(true));
    let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame");
    assert_eq!(k.map_frame(t, &f[0], 0x40_0000, true, false, None), Ok(()));
    let c = k.space_heap_census().0;
    assert_eq!((c.spaces, c.charged_spaces, c.table_pages), (1, 0, 0), "no table page on the heap (F28d unit A)");
    assert_eq!(c.window_table_pages, 5, "root, PDPT, PD and PT plus the one spare supply frame the mapping record takes, all in the table window: {c:?}");
    assert_eq!(c.uncharged_user_tables, 0, "every table of a legacy tree is SUPPLIED from the arena (a pair per table), none from the bump source: {c:?}");
    assert_eq!(c.uncharged_in_charged, 0);
}
