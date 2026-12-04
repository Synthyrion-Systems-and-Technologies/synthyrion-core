// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)] // the fixture spawns through the same admitted-task path the other kernel tests use.
//! SELF-HEAL in the KERNEL (L5-PREFREEZE-1): the budgeted scrubber tick repairs a flipped page-table entry in place, contains the owners of a table it cannot repair, keeps
//! the counters and the log, and never touches another box. Plants (cargo features, never shipped): `plant_selfheal_no_contain`, `plant_selfheal_skip_last_space`
//! turn these RED; the table-level plants of synthyrion_vmm / synthyrion_kheal do too.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::{Admitted, KernelAdmit};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_kheal::{Outcome, Target};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::Kernel;

const PAGE: u64 = 4096;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.selfheal.pt.t01synt.microkernel.selfheal.pt.t01")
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
    assert!(matches!(map(&mut k, ta, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    assert!(matches!(map(&mut k, tb, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    let (ra, rb) = (k.selfheal_root_of(ta).unwrap(), k.selfheal_root_of(tb).unwrap());
    assert_ne!(ra, rb);
    (k, ta, tb, ra, rb)
}

/// The page table of `root` that holds the leaf of `virt`. A box's tables are allocated PML4, PDPT, PD, PT in ascending frame order, so with one region mapped the LAST is the
/// leaf table; asserted by flipping nothing but checking the translation exists and the tree has exactly four tables.
fn leaf_table(k: &Kernel, task: u64, root: u64, virt: u64) -> u64 {
    assert!(k.translate(task, virt).0.is_some());
    let frames = k.selfheal_pt_frames(root);
    assert_eq!(frames.len(), 4, "one mapped region: PML4 + PDPT + PD + PT");
    // F28d unit A: the tables are window frames drawn from the arena in supply order, so the PT is no longer the highest of the four: it is the one table whose entry for `virt` names the DATA frame
    let idx = ((virt >> 12) & 0x1FF) as usize;
    let data = k.translate(task, virt).0.expect("mapped").0 & !0xFFF;
    frames
        .iter()
        .copied()
        .find(|f| k.table_window_word(root, *f, idx).is_some_and(|w| w & 1 != 0 && (w & 0x000F_FFFF_FFFF_F000) == data))
        .expect("one of the four tables is the leaf table")
}

#[test]
fn a_clean_world_scrubs_clean_and_a_pass_completes() {
    let (mut k, ..) = world();
    let before = k.selfheal_counters();
    let mut checked = 0;
    for _ in 0..4000 {
        checked += k.selfheal_step(64).checked;
        if k.selfheal_passes() > 0 {
            break;
        }
    }
    assert!(k.selfheal_passes() >= 1, "a full pass over every table finished");
    assert!(checked >= 2 * 4 * 513, "at least two boxes x four tables x 513 slots were verified: {checked}");
    assert_eq!(k.selfheal_counters(), before);
    assert_eq!(k.selfheal_counters(), (0, 0, 0));
}

#[test]
fn one_step_never_verifies_more_than_its_budget() {
    let (mut k, ..) = world();
    for budget in [1usize, 7, 64, 513, 1000] {
        for _ in 0..20 {
            let st = k.selfheal_step(budget);
            assert!(st.checked <= budget as u64, "budget {budget}: a step checked {}", st.checked);
        }
    }
}

#[test]
fn a_repairable_flip_reads_as_absent_then_the_tick_repairs_it_and_logs_it() {
    let (mut k, ta, tb, ra, _rb) = world();
    let want = k.translate(ta, 0x40_0000 + 3 * PAGE).0;
    let wantb = k.translate(tb, 0x40_0000 + 3 * PAGE).0;
    assert!(want.is_some());
    let t = leaf_table(&k, ta, ra, 0x40_0000);
    // flip a bit of the leaf entry for page 3 (an address bit)
    assert!(k.selfheal_inject_pt(ra, t, Target::Word((((0x40_0000 + 3 * PAGE) >> 12) & 0x1FF) as usize), 14));
    let (page, seen) = k.translate(ta, 0x40_0000 + 3 * PAGE);
    assert_eq!(page, None, "a corrupt entry reads as ABSENT, never as the corrupt value");
    // BYROOT-OBSERVERS-1: a `&self` observer cannot mark the tree; the caller that holds `&mut` applies what the walk observed, and the next tick heals the suspect space
    k.apply_read_health(ta, seen);
    assert_eq!(k.translate(tb, 0x40_0000 + 3 * PAGE).0, wantb, "another box is untouched");
    let st = k.selfheal_step(16);
    assert_eq!(st.repaired, 1, "the suspect space is healed on the next tick, before the cursor would reach it");
    assert_eq!(k.translate(ta, 0x40_0000 + 3 * PAGE).0, want, "restored to exactly the old translation");
    let (d, r, c) = k.selfheal_counters();
    assert_eq!((d, r, c), (1, 1, 0));
    let ev = k.selfheal_event(0).unwrap();
    assert_eq!((ev.outcome, ev.key), (Outcome::Repaired, ra));
    assert!(!k.selfheal_space_poisoned(ra));
}

#[test]
fn a_flip_nobody_reads_is_found_by_the_budgeted_pass() {
    let (mut k, ta, _tb, ra, rb) = world();
    // flip a parity word and an entry no mapping uses, in the LAST table of the LAST box
    let t = *k.selfheal_pt_frames(rb).last().unwrap();
    assert!(k.selfheal_inject_pt(rb, t, Target::Word(500), 33));
    let t0 = k.selfheal_pt_frames(ra)[0];
    assert!(k.selfheal_inject_pt(ra, t0, Target::Parity, 9));
    let mut repaired = 0;
    for _ in 0..4000 {
        repaired += k.selfheal_step(64).repaired;
        if k.selfheal_passes() >= 1 {
            break;
        }
    }
    assert_eq!(repaired, 2, "both flips found inside one pass (including the one in the last table of the last space)");
    assert_eq!(k.selfheal_counters(), (2, 2, 0));
    assert!(k.translate(ta, 0x40_0000).0.is_some());
}

/// CONTAIN: two bad words in one table of box A. A's task is retired and the space refuses everything; box B is untouched; the counters and the log say Contained.
#[test]
fn an_unrepairable_table_contains_its_owners_and_only_its_owners() {
    let (mut k, ta, tb, ra, rb) = world();
    let before = k.task_count();
    let t = leaf_table(&k, ta, ra, 0x40_0000);
    assert!(k.selfheal_inject_pt(ra, t, Target::Word(((0x40_0000 >> 12) & 0x1FF) as usize), 14));
    assert!(k.selfheal_inject_pt(ra, t, Target::Word(400), 30));
    for _ in 0..1000 {
        k.selfheal_step(256);
        if k.selfheal_space_poisoned(ra) && k.task_count() < before {
            break;
        }
    }
    assert!(k.selfheal_space_poisoned(ra));
    assert!(!k.selfheal_space_poisoned(rb));
    assert_eq!(k.task_count(), before - 1, "exactly the owner of the poisoned space was retired");
    assert!(k.translate(ta, 0x40_0000).0.is_none(), "the dead task translates nothing");
    assert!(k.translate(tb, 0x40_0000).0.is_some(), "the other box still runs");
    let (d, _r, c) = k.selfheal_counters();
    assert_eq!(c, 1, "one containment");
    assert!(d >= 1);
    let ev = k.selfheal_event(0).unwrap();
    assert_eq!((ev.outcome, ev.key), (Outcome::Contained, ra));
    assert!(!k.selfheal_kernel_space_poisoned());
    // acted on once: more ticks do not contain it again
    for _ in 0..10 {
        k.selfheal_step(256);
    }
    assert_eq!(k.selfheal_counters().2, 1);
}

/// PREEMPTIBLE-LONG-OPS-1 (F29B): the page-table scrub walks a KEY cursor, so a space made while a pass is under way neither shifts the others nor makes any space be verified twice:
/// the pass verifies exactly what a quiet pass verifies, plus the new space's slots only when its root lies ahead of the cursor. Convicted by `plant_selfheal_skip_last_space` (a space is missed).
#[test]
fn a_space_made_mid_pass_is_neither_skipped_nor_verified_twice() {
    // the reference: one quiet pass over the two boxes of `world()`
    let (mut q, ..) = world();
    // HEAPROW-INBOX unit 6: every task is a frame row the scrubber also visits, so the third task is made BEFORE the pass in both runs (its row counts the same in each); only its SPACE is made mid-pass
    let pre_q = q.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    let _ = pre_q;
    let mut quiet = 0u64;
    for _ in 0..2000 {
        if q.selfheal_passes() > 0 {
            break;
        }
        quiet += q.selfheal_step(64).checked;
    }
    assert!(q.selfheal_passes() > 0, "a quiet pass finished");
    // HEAPROW-INBOX unit 6: what the third space adds is MEASURED (a quiet pass over the same three spaces made before the pass, minus the quiet pass over two), not a hand-counted constant: the scrubber also
    // visits the frame row of every task and the space's own frames, so the old `4 * 513` understates it
    let per_space = {
        let mut k3 = kernel();
        let mut sb3 = Sandboxer::new(DirId(1));
        let (a3, b3) = (open(&mut sb3), open(&mut sb3));
        let (ta3, tb3) = (task_in(&mut k3, &a3), task_in(&mut k3, &b3));
        assert!(matches!(map(&mut k3, ta3, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
        assert!(matches!(map(&mut k3, tb3, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
        let tc3 = k3.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
        let c3 = open(&mut sb3);
        assert!(k3.place(tc3, &c3.placement().expect("live box")));
        assert!(matches!(map(&mut k3, tc3, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
        let mut full = 0u64;
        for _ in 0..2000 {
            if k3.selfheal_passes() > 0 {
                break;
            }
            full += k3.selfheal_step(64).checked;
        }
        assert!(k3.selfheal_passes() > 0, "a quiet pass over three spaces finished");
        assert!(full > quiet, "a third space adds slots to a pass");
        full - quiet
    };
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let (a, b) = (open(&mut sb), open(&mut sb));
    let (ta, tb) = (task_in(&mut k, &a), task_in(&mut k, &b));
    assert!(matches!(map(&mut k, ta, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    assert!(matches!(map(&mut k, tb, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    let tc = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    let mut checked = 0u64;
    // run part of the pass, then make a third box with its own mapped space
    for _ in 0..8 {
        checked += k.selfheal_step(64).checked;
    }
    assert_eq!(k.selfheal_passes(), 0, "the pass is still under way");
    let c = open(&mut sb);
    assert!(k.place(tc, &c.placement().expect("live box")));
    assert!(matches!(map(&mut k, tc, 0x40_0000, 8 * PAGE), SysResult::Ok(_)));
    for _ in 0..2000 {
        if k.selfheal_passes() > 0 {
            break;
        }
        checked += k.selfheal_step(64).checked;
    }
    assert!(k.selfheal_passes() > 0, "the pass finished although a space was made mid-way");
    assert!(checked == quiet || checked == quiet + per_space, "one pass verified {checked} slots; a quiet pass verifies {quiet}, a space made ahead of the cursor adds {per_space}");
}
