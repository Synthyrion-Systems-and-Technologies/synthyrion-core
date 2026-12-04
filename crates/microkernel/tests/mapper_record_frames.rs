// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in this crate's `src/lib.rs` is an INNER attribute and
// reaches none of it, so it is restated here.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the same sealed-gate-bypassing fixture as frames_reclaimed.rs: the syscall path is the test's subject, not its authority check

//! KMATH-SEP-RED-1: **THE MAPPER'S RECORD FRAMES ARE A NAMED, EXACT QUANTITY.**
//!
//! HEAP-UC unit 2a (044a86aff) made every mapped legacy tree draw one RECORD frame for its task's region records. Such a frame is
//! allocated and held by NO tree, so the separation refinement's coupling invariant (`synthyrion_kmath::sep::alpha`: every allocated frame is
//! a tree's hold or one of the kernel's own frames) went red on main: 12 allocated, 1 held, 10 share table. The coupling must name the
//! record frames the way it names the share table's, and it can only do that from a count the kernel states exactly.
//! `Kernel::mapper_record_frames` is that count; this file pins it against the arena independently of the model, so the model's use of
//! it is checked by something that does not trust the model.
//!
//! The count is only worth anything if it moves with the arena, in BOTH directions (a constant `1` would satisfy half of these):
//! none on a fresh kernel, one per mapped tree, unchanged by an unmap (the tree keeps its record frame until disposed), two trees
//! two frames, and back to none when the trees are disposed.

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::{Admitted, KernelAdmit};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::Kernel;

const PAGE: u64 = 4096;
/// Arena frames one legacy tree costs at its first map (F28d unit A): a root table, three tables and the spare record frame, each with a sidecar: `2 * (1 + 3 + 1)`. It contains the record frame (one of the five).
const TREE: usize = 2 * (1 + 3 + 1);

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.recframes.t0001synt.microkernel.recframes.t0001")
}

fn live_box(sb: &mut Sandboxer) -> SessionBox {
    sb.open_session(
        &[Permission::Storage, Permission::Cookies],
        &[Permission::Storage],
        ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 },
    )
}

fn place_in(k: &mut Kernel, b: &SessionBox) -> u64 {
    let t = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.place(t, &b.placement().expect("live box")), "the box is live, so placement succeeds");
    t
}

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, len, 0, 0] })
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, 0, 0, 0] })
}

/// A held frame is a leaf of some tree; the arena holds exactly those, the share table's frames and the record frames. The record
/// term is the one under test, so the arena equation is written out here with the other two read independently.
fn arena_equation_holds(k: &Kernel) -> bool {
    let held = k.frame_holders().0.values().filter(|(roots, _)| !roots.is_empty()).count();
    // F28d unit A: the legacy trees' table-window frames are a fourth named kind (less the record frames they contain, which have their own term)
    let window = k.legacy_window_arena_frames().saturating_sub(k.mapper_record_frames());
    held + microkernel::MODEL_KERNEL_OWN_FRAMES + k.mapper_record_frames() + window == k.frames_in_use()
}

#[test]
fn a_fresh_kernel_has_no_record_frames_and_the_arena_equation_holds() {
    let k = kernel();
    assert_eq!(k.mapper_record_frames(), 0);
    assert!(arena_equation_holds(&k));
}

#[test]
fn a_mapped_tree_has_exactly_one_record_frame_and_an_unmap_does_not_return_it() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    let baseline = k.frames_in_use();

    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(k.mapper_record_frames(), 1, "one mapped tree, one record frame");
    assert_eq!(k.frames_in_use(), baseline + 1 + TREE, "the data frame and the tree (its record frame among them), and the count agrees with the arena");
    assert!(arena_equation_holds(&k));

    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(k.mapper_record_frames(), 1, "the tree keeps its record frame until it is disposed");
    assert_eq!(k.frames_in_use(), baseline + TREE, "the data frame came back; the tree keeps its frames");
    assert!(arena_equation_holds(&k));
}

#[test]
fn two_mapped_trees_have_two_record_frames_and_a_disposal_returns_its_own() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut a = live_box(&mut sb);
    let b = live_box(&mut sb);
    let ta = place_in(&mut k, &a);
    let tb = place_in(&mut k, &b);
    let baseline = k.frames_in_use();

    assert_eq!(map(&mut k, ta, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(map(&mut k, tb, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(k.mapper_record_frames(), 2);
    assert_eq!(k.frames_in_use(), baseline + 2 + 2 * TREE);
    assert!(arena_equation_holds(&k));

    assert!(sb.close(&mut a));
    assert!(k.dispose(&a.disposal().expect("scrubbed")), "box A's tree is collected");
    assert_eq!(k.mapper_record_frames(), 1, "A's record frame went with A's tree; B's is still there");
    assert_eq!(k.frames_in_use(), baseline + 1 + TREE, "B's data frame and B's tree remain");
    assert!(arena_equation_holds(&k));
}

#[test]
fn many_pages_in_one_tree_still_cost_one_record_frame() {
    // 127 records fit one frame, and a mapping takes two (frame-chain + region): 8 pages in ONE call are still one region record.
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE * 8), SysResult::Ok(0x4000));
    assert_eq!(k.mapper_record_frames(), 1);
    assert!(arena_equation_holds(&k));
}
