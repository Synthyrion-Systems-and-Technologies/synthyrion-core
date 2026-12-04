// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)] // the fixture spawns through the same admitted-task path the other kernel tests use.
//! BYROOT-1 unit 2 / unit 3 (BYROOT-UNIT3-SHAPE-1): the kernel keeps NO address-space object. A tree is the record in its root table's sidecar, viewed over ONE window every tree shares.
//!
//! 1. **Observers return what their walk observed** (BYROOT-OBSERVERS-1). A bad entry found by `Kernel::translate` comes back as a `ReadHealth` (the reader cannot write the record); the caller that holds
//!    `&mut` applies it (`apply_read_health`) and the scrubber then heals the tree exactly as it did when the reader marked the tree itself. `plant_observer_health_dropped` (the caller's delta is dropped)
//!    turns `an_observers_health_applied_by_its_caller_makes_the_tree_heal` RED.
//! 2. **An observer that reads no entry returns `ReadHealth::NONE`**: documented, not exempted.
//! 3. **Isolation on the shared window** (condition (b)): an operation on tree A can neither read nor write a table frame of tree B. `plant_tree_owner_unchecked` (the owner is not checked) turns
//!    `a_view_of_one_tree_can_neither_read_nor_write_a_table_frame_of_another` RED.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::{Admitted, KernelAdmit};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_kheal::Target;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use synthyrion_vmm::ReadHealth;
use microkernel::Kernel;

const PAGE: u64 = 4096;
const VA: u64 = 0x40_0000;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.byroot.view.t01synt.microkernel.byroot.view.t01")
}

fn open(sb: &mut Sandboxer) -> SessionBox {
    sb.open_session(&[Permission::Storage, Permission::Cookies], &[Permission::Storage], ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 })
}

fn task_in(k: &mut Kernel, b: &SessionBox) -> u64 {
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.place(id, &b.placement().expect("live box")));
    id
}

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, id, Rights::MAP), args: [virt, len, 0, 0] })
}

/// Two boxes, one task each, each with 8 pages mapped at the same virtual address.
fn world() -> (Kernel, u64, u64, u64, u64) {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let (a, b) = (open(&mut sb), open(&mut sb));
    let (ta, tb) = (task_in(&mut k, &a), task_in(&mut k, &b));
    assert!(matches!(map(&mut k, ta, VA, 8 * PAGE), SysResult::Ok(_)));
    assert!(matches!(map(&mut k, tb, VA, 8 * PAGE), SysResult::Ok(_)));
    let (ra, rb) = (k.selfheal_root_of(ta).unwrap(), k.selfheal_root_of(tb).unwrap());
    assert_ne!(ra, rb);
    (k, ta, tb, ra, rb)
}

/// The page table of `root` that holds the leaf of `virt` (the one table whose entry for `virt` names the data frame).
fn leaf_table(k: &Kernel, task: u64, root: u64, virt: u64) -> (u64, usize) {
    let idx = ((virt >> 12) & 0x1FF) as usize;
    let data = k.translate(task, virt).0.expect("mapped").0 & !0xFFF;
    let t = k
        .selfheal_pt_frames(root)
        .into_iter()
        .find(|f| k.table_window_word(root, *f, idx).is_some_and(|w| w & 1 != 0 && (w & 0x000F_FFFF_FFFF_F000) == data))
        .expect("one of the tables is the leaf table");
    (t, idx)
}

#[test]
fn an_observers_health_applied_by_its_caller_makes_the_tree_heal() {
    let (mut k, ta, _tb, ra, _rb) = world();
    let (leaf, idx) = leaf_table(&k, ta, ra, VA);
    assert!(k.selfheal_inject_pt(ra, leaf, Target::Word(idx), 3), "a bit of the leaf entry is flipped");
    // the OBSERVER finds it: the page is refused, and the walk's observation comes back beside the answer
    let (page, health) = k.translate(ta, VA);
    assert_eq!(page, None, "an entry that fails its check word is refused, never trusted");
    assert!(health.suspect && health.read_faults >= 1, "the walk observed the bad entry: {health:?}");
    // a reader cannot write the record: NOTHING healed, nothing counted until a caller that holds `&mut` applies the observation
    let before = k.selfheal_counters();
    let _ = k.selfheal_step(0);
    assert_eq!(k.selfheal_counters(), before, "an observation nobody applied marks nothing: the tree is not suspect");
    k.apply_read_health(ta, health);
    let _ = k.selfheal_step(0);
    let after = k.selfheal_counters();
    assert!(after.1 > before.1, "the applied observation made the tree suspect and the scrubber repaired the entry: {before:?} -> {after:?}");
    assert!(k.translate(ta, VA).0.is_some(), "the page translates again");
}

#[test]
fn an_observer_that_reads_no_entry_returns_none() {
    let (k, ta, _tb, ra, _rb) = world();
    // a task with no tree, an address nothing maps in a healthy tree, a region list, the census, the frame relation of healthy trees
    assert_eq!(k.translate(9_999, VA).1, ReadHealth::NONE, "an unknown task reads nothing");
    assert_eq!(k.translate(ta, VA).1, ReadHealth::NONE, "a healthy walk observes nothing");
    assert_eq!(k.translate(ta, 0x7000_0000).1, ReadHealth::NONE, "an absent entry is not a fault");
    assert_eq!(k.frame_word(ta, 0x7000_0000).1, ReadHealth::NONE);
    assert_eq!(k.mappings(ta).1, ReadHealth::NONE, "a region list is records in the mapper's frames: no table entry is read");
    assert_eq!(k.space_heap_census().1, ReadHealth::NONE, "the census reads each tree's record and counts, never an entry");
    assert_eq!(k.frame_holders().1, ReadHealth::NONE);
    assert_eq!(k.real_table_image(ra).1, ReadHealth::NONE);
    assert_eq!(k.real_leaves(ra).1, ReadHealth::NONE);
    assert_eq!(k.is_writable(ta, VA).1, ReadHealth::NONE);
    assert_eq!(k.is_executable(ta, VA).1, ReadHealth::NONE);
}

#[test]
fn a_view_of_one_tree_can_neither_read_nor_write_a_table_frame_of_another() {
    let (mut k, ta, tb, ra, rb) = world();
    let (lb, idx) = leaf_table(&k, tb, rb, VA);
    let word_b = k.table_window_word(rb, lb, idx).expect("B's own view reads B's leaf entry");
    let page_b = k.translate(tb, VA);
    // A's view asked for B's table frame: refused, on the one window both trees live in
    assert_eq!(k.table_window_word(ra, lb, idx), None, "A's view read a table word of B");
    assert!(!k.selfheal_inject_pt(ra, lb, Target::Word(idx), 7), "A's view wrote a table word of B");
    assert!(!k.selfheal_inject_pt(ra, lb, Target::Sum(idx), 9), "A's view wrote a check word of B");
    assert!(!k.selfheal_pt_frames(ra).contains(&lb), "B's table frame is on A's chain");
    // and B is exactly as it was
    assert_eq!(k.table_window_word(rb, lb, idx), Some(word_b), "B's table word changed");
    assert_eq!(k.translate(tb, VA), page_b, "B's translation changed");
    assert!(k.table_links_verified(), "every chain still verifies");
    let _ = ta;
}
