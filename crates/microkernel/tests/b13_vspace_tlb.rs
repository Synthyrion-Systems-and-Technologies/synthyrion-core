// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F21 U2 (lane KERNEL-VSPACE): the kernel's OWN paths use the ASID machinery. A TLB MODEL is driven only by what the kernel says: `space_switch` at every switch-in and
//! `take_tlb_invalidations` after every kernel call that removes a mapping. The model fills itself from `Kernel::translate` and a STALE read (a cached translation that the page table no longer
//! holds, or holds differently) is the failure. Host tests of the model kernel, NOT a hardware run. Each test names the cargo feature (a PLANT) that turns it RED:
//! `cargo test -p microkernel --test b13_vspace_tlb --features <plant>`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the legacy `syscall` path carries the `Unmap` call under test

use std::collections::BTreeMap;

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_capauth::SealedCap;
use synthyrion_vmm::asid::SwitchKind;
use microkernel::{Kernel, RetypeKind, RevokeStep, SpaceSwitch, TlbDrain, TlbInval, MAX_TLB_PENDING};

const V0: u64 = 0x5000_0000;
const V1: u64 = 0x5000_1000;
const M2: u64 = 2 << 20;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.b13.vsptlb.t001synt.microkernel.b13.vsptlb.t001")
}

/// The model of one core's TLB: `(pcid, vaddr) -> physical page`, loaded by access, dropped only as the kernel's decisions say.
#[derive(Default)]
struct Tlb {
    entries: BTreeMap<(u16, u64), u64>,
    /// The PCID the running task's space was loaded under (0 for a space with no PCID).
    pcid: u16,
}

impl Tlb {
    /// Execute the kernel's switch decision for `task`, exactly as the arch layer would.
    fn switch(&mut self, k: &mut Kernel, task: u64) {
        match k.space_switch(task).expect("the task is placed") {
            SpaceSwitch::Pcid { pcid, kind } => {
                match kind {
                    SwitchKind::NoFlush => {}
                    SwitchKind::FlushAsid => self.entries.retain(|(p, _), _| *p != pcid),
                    SwitchKind::FlushAll => self.entries.clear(),
                }
                self.pcid = pcid;
            }
            SpaceSwitch::Pcid0 { flush, flush_all } => {
                if flush_all {
                    self.entries.clear();
                }
                if flush {
                    self.entries.retain(|(p, _), _| *p != 0);
                }
                self.pcid = 0;
            }
        }
    }

    /// Execute what the kernel queued, with a buffer of `cap` entries.
    fn drain(&mut self, k: &mut Kernel, cap: usize) -> TlbDrain {
        let mut buf = vec![TlbInval::default(); cap];
        let d = k.take_tlb_invalidations(&mut buf);
        if d.flush_all {
            self.entries.clear();
        } else {
            for e in &buf[..d.n] {
                self.entries.remove(&(e.pcid, e.vaddr));
            }
        }
        d
    }

    /// The running task reads `v`: from the TLB if cached, else by walking the page table (and caching). `Err` is a STALE read: the TLB answers something the page table does not.
    fn access(&mut self, k: &Kernel, task: u64, v: u64) -> Result<Option<u64>, String> {
        let truth = k.translate(task, v).0.map(|(p, _)| p & !0xfff);
        match self.entries.get(&(self.pcid, v)).copied() {
            Some(cached) if Some(cached) != truth => Err(format!("stale: pcid {} vaddr {v:#x} cached {cached:#x}, page table says {truth:?}", self.pcid)),
            Some(cached) => Ok(Some(cached)),
            None => {
                if let Some(p) = truth {
                    self.entries.insert((self.pcid, v), p);
                }
                Ok(truth)
            }
        }
    }
}

fn revoke_all(k: &mut Kernel, ut: &SealedCap) {
    for _ in 0..64 {
        if let Ok(RevokeStep::Done { .. }) = k.revoke_untyped_step(ut, 64) {
            return;
        }
    }
    panic!("revoke did not finish");
}

/// A task placed in its own address space `box_root` (nothing mapped yet).
fn space_task(k: &mut Kernel, ut: &SealedCap, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    // the address space exists once something is mapped: one anchor page well away from V0 / V1 and the bulk-mapping range
    let anchor = k.retype(ut, RetypeKind::Frame, 1).expect("anchor frame")[0];
    assert_eq!(k.map_frame(t, &anchor, 0x7FFF_0000, true, false, None), Ok(()));
    t
}

/// A kernel with a pool of 2 PCIDs, tasks `a` and `b` in it, and `c` with NO pool (PCID 0); each has V0 and V1 mapped from frames of `ut` (returned too).
fn world() -> (Kernel, SealedCap, u64, u64, u64) {
    let mut k = kernel();
    let ut = k.create_root_untyped(4096).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &ut, 2).expect("pool");
    let (a, b, c) = (space_task(&mut k, &ut, 0xA000_0000), space_task(&mut k, &ut, 0xB000_0000), space_task(&mut k, &ut, 0xC000_0000));
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    assert_eq!(k.asid_assign(&pool, 0xB000_0000), Ok(()));
    for t in [a, b, c] {
        for v in [V0, V1] {
            let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
            assert_eq!(k.map_frame(t, &f, v, true, false, None), Ok(()));
        }
    }
    (k, ut, a, b, c)
}

fn unmap_syscall(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}

/// **The `Unmap` system call queues the TLB invalidation of the page it removed, for a pooled space AND for a space with no PCID (PCID 0).** The running task caches V0, unmaps it with the
/// system call, the arch layer drains the queue and executes it: the next read must find the page gone, never the cached translation. Planted fault `plant_tlb_syscall_unmap_unrecorded`
/// (the call removes the page but queues nothing) -> RED with a stale read.
#[test]
fn the_unmap_system_call_leaves_no_stale_translation_for_a_pooled_space_or_pcid_0() {
    let (mut k, _ut, a, _b, c) = world();
    let mut tlb = Tlb::default();
    for t in [a, c] {
        tlb.switch(&mut k, t);
        assert!(tlb.access(&k, t, V0).expect("cold read").is_some(), "mapped: the walk finds it");
        assert!(tlb.access(&k, t, V1).expect("cold read").is_some());
        assert_eq!(unmap_syscall(&mut k, t, V0), SysResult::Ok(4096));
        let d = tlb.drain(&mut k, 8);
        assert!(d.n >= 1 || d.flush_all, "the unmap queued something for the arch layer");
        assert_eq!(tlb.access(&k, t, V0), Ok(None), "no stale read after the drain (task {t}, pcid {})", tlb.pcid);
        assert!(tlb.access(&k, t, V1).expect("untouched").is_some(), "the neighbour page is still mapped");
    }
}

/// **Deleting a frame object (its untyped is revoked) queues the invalidation of every mapping of it,** in a pooled space and in a PCID-0 space. Planted fault
/// `plant_tlb_frame_delete_unrecorded` -> RED with a stale read.
#[test]
fn deleting_a_frame_leaves_no_stale_translation() {
    let mut k = kernel();
    let root = k.create_root_untyped(4096).expect("region");
    let frames = k.create_root_untyped(16).expect("a region just for the frames that will die");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &root, 2).expect("pool");
    let (a, c) = (space_task(&mut k, &root, 0xA000_0000), space_task(&mut k, &root, 0xC000_0000));
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    for t in [a, c] {
        let f = k.retype(&frames, RetypeKind::Frame, 1).expect("frame")[0];
        assert_eq!(k.map_frame(t, &f, V0, true, false, None), Ok(()));
    }
    let mut tlb = Tlb::default();
    for t in [a, c] {
        tlb.switch(&mut k, t);
        assert!(tlb.access(&k, t, V0).expect("cold").is_some());
    }
    revoke_all(&mut k, &frames);
    tlb.drain(&mut k, 8);
    for t in [a, c] {
        tlb.switch(&mut k, t);
        assert_eq!(tlb.access(&k, t, V0), Ok(None), "the frame is gone: no cached translation of it (task {t})");
    }
}

/// **`frame_unmap` queues the invalidation too,** so an arch layer that ignores the PCID in the answer still drops the entry when it drains. Planted fault
/// `plant_tlb_frame_unmap_unrecorded` -> RED.
#[test]
fn frame_unmap_queues_its_own_invalidation() {
    let mut k = kernel();
    let ut = k.create_root_untyped(1024).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &ut, 4).expect("pool");
    let a = space_task(&mut k, &ut, 0xA000_0000);
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(a, &f, V0, true, false, None), Ok(()));
    let mut tlb = Tlb::default();
    tlb.switch(&mut k, a);
    assert!(tlb.access(&k, a, V0).expect("cold").is_some());
    k.frame_unmap(&f, a, V0).expect("the frame's own mapping");
    tlb.drain(&mut k, 8);
    assert_eq!(tlb.access(&k, a, V0), Ok(None), "no stale read: the drain removed (pcid, V0)");
}

/// **A 2 MiB mapping is in the task's `maps` and the `Unmap` system call removes the whole leaf** (it used to answer `Invalid`: the record did not hold it), queuing its invalidation.
/// Planted fault `plant_large_maps_unrecorded` (the mapping is not recorded) -> RED.
#[test]
fn a_large_mapping_is_recorded_and_the_unmap_call_removes_the_whole_leaf() {
    let mut k = kernel();
    let ut = k.create_root_untyped(4096).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &ut, 4).expect("pool");
    let a = space_task(&mut k, &ut, 0xA000_0000);
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let va = 8 * M2;
    assert_eq!(k.map_frame(a, &big, va, true, false, None), Ok(()));
    assert!(k.mappings(a).0.is_some_and(|m| m.contains(&(va, M2))), "the large mapping is in the task's record at its own size");
    let mut tlb = Tlb::default();
    tlb.switch(&mut k, a);
    assert!(tlb.access(&k, a, va + 0x1234).expect("cold").is_some(), "a byte inside the leaf");
    assert_eq!(unmap_syscall(&mut k, a, va), SysResult::Ok(M2), "the whole leaf goes");
    assert!(k.translate(a, va + 0x1234).0.is_none());
    tlb.drain(&mut k, 8);
    assert_eq!(tlb.access(&k, a, va), Ok(None), "no stale translation of the leaf");
    assert_eq!(k.frame_size(&big), Some(synthyrion_vmm::bigpage::PageSize::M2), "the frame object itself is alive and can be mapped again");
    assert_eq!(k.map_frame(a, &big, va, true, false, None), Ok(()));
}

/// **A full queue is a full FLUSH, never a lost entry.** More unmaps than `MAX_TLB_PENDING` between two drains: the drain says `flush_all`, and a buffer too small for the queue says it too; after
/// either the model holds no stale translation. Planted fault `plant_tlb_queue_overflow_drops` (a full queue forgets the entry) -> RED with a stale read.
#[test]
fn a_full_queue_turns_into_a_full_flush_and_never_drops_an_entry() {
    let mut k = kernel();
    let ut = k.create_root_untyped(4096).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &ut, 4).expect("pool");
    let a = space_task(&mut k, &ut, 0xA000_0000);
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    let n = MAX_TLB_PENDING + 20;
    let base = 0x6000_0000u64;
    for i in 0..n as u64 {
        let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
        assert_eq!(k.map_frame(a, &f, base + i * 4096, true, false, None), Ok(()));
    }
    let mut tlb = Tlb::default();
    tlb.switch(&mut k, a);
    for i in 0..n as u64 {
        assert!(tlb.access(&k, a, base + i * 4096).expect("cold").is_some());
    }
    for i in 0..n as u64 {
        assert_eq!(unmap_syscall(&mut k, a, base + i * 4096), SysResult::Ok(4096));
    }
    let d = tlb.drain(&mut k, MAX_TLB_PENDING);
    assert!(d.flush_all, "{n} unmaps overflowed a queue of {MAX_TLB_PENDING}: the drain says flush everything");
    for i in 0..n as u64 {
        assert_eq!(tlb.access(&k, a, base + i * 4096), Ok(None), "page {i}: no stale read");
    }
    // a buffer smaller than the queue says flush_all too (nothing is silently cut off)
    let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    let g = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(a, &f, V0, true, false, None), Ok(()));
    assert_eq!(k.map_frame(a, &g, V1, true, false, None), Ok(()));
    assert!(tlb.access(&k, a, V0).expect("cold").is_some() && tlb.access(&k, a, V1).expect("cold").is_some());
    unmap_syscall(&mut k, a, V0);
    unmap_syscall(&mut k, a, V1);
    let d = tlb.drain(&mut k, 1);
    assert!(d.flush_all, "two entries into a buffer of one: flush everything");
    assert_eq!(tlb.access(&k, a, V1), Ok(None));
}

/// **The switch-in decision: a space with no PCID is loaded as PCID 0 and PCID 0 is flushed; the full flush a dying pool or a disposed space owes is paid by whichever switch comes next.**
/// Planted fault `plant_space_switch_stale_pcid` (a space with no PCID is loaded without a flush) -> RED: the previous PCID-0 space's translation of V0 is read by the next one.
#[test]
fn a_space_with_no_pcid_is_flushed_at_every_switch_in_and_the_owed_flush_is_paid_once() {
    let mut k = kernel();
    let ut = k.create_root_untyped(1024).expect("region");
    let dying = k.create_root_untyped(2).expect("the dying pool's region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &dying, 2).expect("pool");
    let (c1, c2, a) = (space_task(&mut k, &ut, 0xC000_0000), space_task(&mut k, &ut, 0xD000_0000), space_task(&mut k, &ut, 0xA000_0000));
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    for (t, _) in [(c1, 1), (c2, 2)] {
        let f = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
        assert_eq!(k.map_frame(t, &f, V0, true, false, None), Ok(()));
    }
    let mut tlb = Tlb::default();
    tlb.switch(&mut k, c1);
    assert!(tlb.access(&k, c1, V0).expect("cold").is_some(), "c1 caches V0 under PCID 0");
    tlb.switch(&mut k, c2);
    assert_eq!(tlb.access(&k, c2, V0).map(|p| p.is_some()), Ok(true));
    let c1_phys = k.translate(c1, V0).0.map(|(p, _)| p & !0xfff);
    let c2_phys = k.translate(c2, V0).0.map(|(p, _)| p & !0xfff);
    assert_ne!(c1_phys, c2_phys, "two spaces, two frames at the same virtual address");
    assert_eq!(tlb.entries.get(&(0, V0)).copied(), c2_phys, "c2 saw its own frame, not c1's cached translation");

    // a pool dies: the flush it owes is paid by the next switch even when that switch is a PCID-0 space
    tlb.switch(&mut k, a);
    assert!(tlb.access(&k, a, V0).map(|_| ()).is_ok());
    revoke_all(&mut k, &dying);
    assert!(k.asid_flush_owed());
    assert_eq!(k.space_switch(c1), Ok(SpaceSwitch::Pcid0 { flush: true, flush_all: true }), "the PCID-0 switch pays the owed full flush");
    assert!(!k.asid_flush_owed());
    assert_eq!(k.space_switch(c2), Ok(SpaceSwitch::Pcid0 { flush: true, flush_all: false }), "paid once");
}

/// **F7 step 3a review F3: a bad page-directory entry that CAN be repaired does not block a large map; one that cannot is `Corrupt`, never a plain `Occupied`.** A 4 KiB page elsewhere in the PD makes
/// the tables exist; one flipped bit in the PD word of the (empty) 2 MiB slot is repaired by the healing query and the 2 MiB frame maps; two bad words in the PD cannot be repaired and the map
/// is refused as `Corrupt`, mapping nothing. RED before the fix: the repairable flip was answered `Occupied` (the unreadable range was read as an overlap).
#[test]
fn a_repairable_bad_directory_entry_does_not_block_a_large_map_and_an_unrepairable_one_is_corrupt() {
    let mut k = kernel();
    let ut = k.create_root_untyped(4096).expect("region");
    let a = space_task(&mut k, &ut, 0xA000_0000);
    let root = k.aspace_root(a).expect("root");
    let small = k.retype(&ut, RetypeKind::Frame, 1).expect("4 KiB")[0];
    assert_eq!(k.map_frame(a, &small, 12 * M2 + 0x1000, true, false, None), Ok(()));
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let va = 8 * M2;
    assert!(k.inject_space_fault(root, va, 2, 12), "one bit of the PD word of the target slot");
    assert_eq!(k.map_frame(a, &big, va, true, false, None), Ok(()), "a repairable bad entry is healed and the map goes through");
    assert!(k.translate(a, va + 0x10).0.is_some());

    let big2 = k.retype(&ut, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let v2 = 16 * M2;
    assert!(k.inject_space_fault(root, v2, 2, 12) && k.inject_space_fault(root, v2 + M2, 2, 12), "two bad words in the PD");
    assert_eq!(k.map_frame(a, &big2, v2, true, false, None), Err(microkernel::MapError::Corrupt), "an unrepairable PD is Corrupt, not Occupied");
    assert!(k.translate(a, v2 + 0x10).0.is_none(), "nothing was mapped");
}

/// **F7 step 3a review F4: an Unmap whose walk cannot be read is refused and the mapping record is KEPT** (it used to fall through to the 4 KiB loop, drop the record and leave the large leaf
/// mapped). Two bad words in the PD make the walk of a mapped 2 MiB leaf unreadable and unrepairable. RED before the fix: the call answered `Ok` and the record was gone.
#[test]
fn an_unmap_whose_walk_is_unreadable_is_refused_and_keeps_the_mapping_record() {
    let mut k = kernel();
    let ut = k.create_root_untyped(4096).expect("region");
    let a = space_task(&mut k, &ut, 0xA000_0000);
    let root = k.aspace_root(a).expect("root");
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let va = 8 * M2;
    assert_eq!(k.map_frame(a, &big, va, true, false, None), Ok(()));
    assert!(k.inject_space_fault(root, va, 2, 12) && k.inject_space_fault(root, va + M2, 2, 12));
    assert_eq!(unmap_syscall(&mut k, a, va), SysResult::Invalid, "an unreadable walk is refused");
    assert!(k.mappings(a).0.is_some_and(|m| m.contains(&(va, M2))), "and the mapping record is still there");
}
