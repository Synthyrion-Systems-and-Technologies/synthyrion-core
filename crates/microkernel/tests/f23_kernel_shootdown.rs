// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F23 U5 + F21: the kernel's TLB invalidations reach EVERY core (`src/tlbcores.rs`). A host MODEL of N per-core TLBs is driven only by what the kernel answers: `space_switch_on` at
//! every switch-in on a core, and after EVERY kernel call the arch layer's exit protocol: `tlb_shootdown_begin` on the calling core, the initiator's local flush, the handler on each
//! core in `targets` (a core in `evict` loads the kernel's address space and drops everything), then `tlb_shootdown_complete`. Between the page-table change and a target's handler,
//! the target core's user code may still STORE through what it caches (the hardware window): the model does exactly that. Failures:
//! * STALE: a core reads through a cached translation the page table no longer holds (or holds differently);
//! * REUSE: a frame a core still caches is handed out again;
//! * LEAK: a freshly handed-out frame does not read zero (a store through a stale translation survived the scrub).
//!
//! Host tests of the model kernel, NOT a VM and NOT hardware. Each test names the cargo feature (a PLANT) that turns it RED:
//! `cargo test -p microkernel --test f23_kernel_shootdown --features <plant>`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // the legacy `syscall` path carries `MapMemory` / `Unmap`

use std::collections::BTreeMap;

use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_capauth::SealedCap;
use synthyrion_vmm::asid::SwitchKind;
use microkernel::{Kernel, ObjError, RetypeKind, RevokeStep, SpaceSwitch, TlbInval};

const V0: u64 = 0x5000_0000;
const V1: u64 = 0x5000_1000;
const PAGE: u64 = 4096;
const MARK: u64 = 0xDEAD_5707_E000_0001;
const CORES: usize = 3;
/// Spaces: A holds tasks a and b (two threads of one space), C, D in the pool, E has NO pool (PCID 0).
const RA: u64 = 0xA000_0000;
const RC: u64 = 0xC000_0000;
const RD: u64 = 0xD000_0000;
const RE: u64 = 0xE000_0000;

#[derive(Default, Clone)]
struct Core {
    entries: BTreeMap<(u16, u64), u64>,
    pcid: u16,
    task: Option<u64>,
}

struct World {
    k: Kernel,
    ut: SealedCap,
    sb: SealedCap,
    /// a, b, c, d, e
    t: [u64; 5],
    cores: Vec<Core>,
    disposed: bool,
}

fn task_in(k: &mut Kernel, root: u64, anchor: Option<&SealedCap>) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert!(k.place_authorized(&sb, t, root).is_ok(), "placed");
    if let Some(f) = anchor {
        assert_eq!(k.map_frame(t, f, 0x7FFF_0000, true, false, None), Ok(()), "the anchor makes the space exist");
    }
    t
}

fn map_anon(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, PAGE, 0, 0] })
}

fn unmap(k: &mut Kernel, t: u64, v: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::Unmap, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [v, 0, 0, 0] })
}

/// The world with an ASID pool of `pool` PCIDs, every task with V0 mapped from the allocator, SMP on for `CORES` cores.
fn world(pool: u16) -> World {
    world_in(Kernel::with_secret(*b"synt.microkernel.f23.shootdown.1synt.microkernel.f23.shootdown.1"), pool)
}

/// SUITE-SPEED-3: the exhaustive sweep builds a world per sequence (31,850 of them) and the default model arena (65,536 frames) allocates and fills about 5 MiB of per-frame columns on EVERY
/// build; a world here holds a 4,096-frame region plus a few dozen frames of objects, so the sweep uses 8,192 frames (a configuration of the MODEL, as in b13_objects).
fn sweep_world(pool: u16) -> World {
    world_in(Kernel::with_secret_and_arena(*b"synt.microkernel.f23.shootdown.1synt.microkernel.f23.shootdown.1", 8192), pool)
}

fn world_in(mut k: Kernel, pool: u16) -> World {
    let ut = k.create_root_untyped(4096).expect("region");
    let ctl = k.retype(&ut, RetypeKind::AsidControl, 1).expect("control")[0];
    let p = k.asid_pool_make(&ctl, &ut, pool).expect("pool");
    let mut anchors = Vec::new();
    for _ in 0..4 {
        anchors.push(k.retype(&ut, RetypeKind::Frame, 1).expect("anchor")[0]);
    }
    let a = task_in(&mut k, RA, Some(&anchors[0]));
    let b = task_in(&mut k, RA, None);
    let c = task_in(&mut k, RC, Some(&anchors[1]));
    let d = task_in(&mut k, RD, Some(&anchors[2]));
    let e = task_in(&mut k, RE, Some(&anchors[3]));
    for r in [RA, RC, RD] {
        assert_eq!(k.asid_assign(&p, r), Ok(()));
    }
    for t in [a, c, d, e] {
        assert!(matches!(map_anon(&mut k, t, V0), SysResult::Ok(_)), "V0 mapped");
    }
    assert_eq!(k.smp_tlb_enable(CORES), Ok(()));
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    World { k, ut, sb, t: [a, b, c, d, e], cores: vec![Core::default(); CORES], disposed: false }
}

impl World {
    fn switch(&mut self, c: usize, t: u64) {
        let sw = self.k.space_switch_on(c, t).expect("a placed task switches");
        let core = &mut self.cores[c];
        match sw {
            SpaceSwitch::Pcid { pcid, kind } => {
                match kind {
                    SwitchKind::NoFlush => {}
                    SwitchKind::FlushAsid => core.entries.retain(|(p, _), _| *p != pcid),
                    SwitchKind::FlushAll => core.entries.clear(),
                }
                core.pcid = pcid;
            }
            SpaceSwitch::Pcid0 { flush, flush_all } => {
                if flush_all {
                    core.entries.clear();
                }
                if flush {
                    core.entries.retain(|(p, _), _| *p != 0);
                }
                core.pcid = 0;
            }
        }
        core.task = Some(t);
    }

    /// The core's task reads `v`: STALE if what the TLB answers is not what the page table says.
    fn read(&mut self, c: usize, v: u64) -> Result<(), String> {
        let Some(t) = self.cores[c].task else { return Ok(()) };
        let truth = self.k.translate(t, v).0.map(|(p, _)| p & !0xfff);
        let core = &mut self.cores[c];
        match core.entries.get(&(core.pcid, v)).copied() {
            Some(cached) if Some(cached) != truth => Err(format!("STALE: core {c} task {t} pcid {} vaddr {v:#x} cached {cached:#x}, page table {truth:?}", core.pcid)),
            Some(_) => Ok(()),
            None => {
                if let Some(p) = truth {
                    core.entries.insert((core.pcid, v), p);
                }
                Ok(())
            }
        }
    }

    /// The arch layer's exit protocol after a kernel call on core `c`. Before a target runs its handler, its user code stores through everything it caches (the hardware window).
    fn exit(&mut self, c: usize) {
        let mut buf = [TlbInval::default(); 16];
        let plan = self.k.tlb_shootdown_begin(c, &mut buf).expect("a shootdown opens");
        let entries: Vec<TlbInval> = buf[..plan.n].to_vec();
        for i in 0..CORES {
            let bit = 1u32 << i;
            if i != c && plan.targets & bit == 0 {
                continue; // not interrupted: keeps what it caches
            }
            if i != c {
                let cached: Vec<u64> = self.cores[i].entries.values().copied().collect();
                for p in cached {
                    self.k.model_store_through_stale(p, MARK);
                }
            }
            let core = &mut self.cores[i];
            if plan.evict & bit != 0 {
                core.entries.clear();
                core.task = None;
            } else if plan.flush_all {
                core.entries.clear();
            } else {
                for e in &entries {
                    core.entries.remove(&(e.pcid, e.vaddr));
                }
            }
        }
        assert!(self.k.tlb_shootdown_complete(plan.ticket).is_ok(), "the open ticket completes");
        assert_eq!(self.k.tlb_held_frames(), 0, "every frame freed by the call is released once the shootdown completed");
    }

    /// A fresh frame was handed to `t` at `v`: no core may cache it (REUSE) and it reads zero (LEAK).
    fn check_fresh(&self, t: u64, v: u64) -> Result<(), String> {
        let Some((p, _)) = self.k.translate(t, v).0 else { return Ok(()) };
        let p = p & !0xfff;
        for (i, core) in self.cores.iter().enumerate() {
            if core.entries.values().any(|&x| x == p) {
                return Err(format!("REUSE: frame {p:#x} handed to task {t} is still cached by core {i}"));
            }
        }
        match self.k.model_word_at(p) {
            0 => Ok(()),
            w => Err(format!("LEAK: frame {p:#x} handed to task {t} holds {w:#x}")),
        }
    }

    fn running_elsewhere(&self, c: usize, t: u64) -> bool {
        self.cores.iter().enumerate().any(|(i, x)| i != c && x.task == Some(t))
    }

    fn op(&mut self, o: Op) -> Result<(), String> {
        match o {
            Op::Run(c, ti) => {
                let t = self.t[ti];
                if self.running_elsewhere(c, t) || (self.disposed && ti == 3) {
                    return Ok(());
                }
                self.switch(c, t);
                self.exit(c);
            }
            Op::Read(c) => self.read(c, V0)?,
            Op::Map(c) => {
                let Some(t) = self.cores[c].task else { return Ok(()) };
                if self.k.translate(t, V0).0.is_none() {
                    assert!(matches!(map_anon(&mut self.k, t, V0), SysResult::Ok(_)), "V0 mapped");
                    self.check_fresh(t, V0)?;
                }
                self.exit(c);
            }
            Op::Unmap(c) => {
                let Some(t) = self.cores[c].task else { return Ok(()) };
                if self.k.translate(t, V0).0.is_some() {
                    // only the task that mapped the region may unmap it (b shares a's space but not a's region): a refusal changes nothing
                    match unmap(&mut self.k, t, V0) {
                        SysResult::Ok(PAGE) => {}
                        SysResult::Invalid => assert!(self.k.translate(t, V0).0.is_some(), "a refused unmap leaves the page"),
                        r => panic!("unmap answered {r:?}"),
                    }
                }
                self.exit(c);
            }
            Op::DisposeD(c) => {
                if self.disposed {
                    return Ok(());
                }
                self.disposed = true;
                assert_eq!(self.k.dispose_authorized(&self.sb, RD), Ok(true));
                self.exit(c);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Run(usize, usize),
    Read(usize),
    Map(usize),
    Unmap(usize),
    DisposeD(usize),
}

fn alphabet() -> Vec<Op> {
    let mut v = Vec::new();
    for c in 0..CORES {
        for t in 0..5 {
            v.push(Op::Run(c, t));
        }
        v.push(Op::Read(c));
        v.push(Op::Map(c));
        v.push(Op::Unmap(c));
    }
    v.push(Op::DisposeD(0));
    v
}

#[allow(dead_code)] // kept beside `run_in`: the sequence runners call `run_in` with their own world (TEST-WARNINGS-1)
fn run(pool: u16, ops: &[Op]) -> Result<(), String> {
    run_in(world(pool), pool, ops)
}

fn run_in(mut w: World, pool: u16, ops: &[Op]) -> Result<(), String> {
    for (i, &o) in ops.iter().enumerate() {
        w.op(o).map_err(|e| format!("{e} (step {i} of {ops:?}, pool {pool})"))?;
    }
    // every core reads at the end: whatever it still caches must be the truth
    for c in 0..CORES {
        w.read(c, V0).map_err(|e| format!("{e} (final read after {ops:?}, pool {pool})"))?;
    }
    Ok(())
}

/// **EXHAUSTIVE to depth 3** over 25 operations (switch any of 5 tasks on any of 3 cores, read, map, unmap, dispose a space) for a pool of 1 PCID (every new switch wraps the
/// generation) and of 2, each sequence followed by a read on every core; plus seeded random walks of 60 steps. No STALE, REUSE or LEAK, and every held frame released. RED under
/// `plant_shoot_targets_none`, `plant_shoot_hold_off`, `plant_shoot_no_rescrub`, `plant_shoot_no_remote_mark`, `plant_shoot_no_loaded_inval`, `plant_shoot_no_evict` (and the directed tests
/// below each name the one they pin).
#[test]
fn no_core_keeps_a_stale_translation_exhaustive_depth_3_and_random_walks() {
    let n = sweep_shootdown(std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16), true, 1);
    assert_eq!(n, 2 * (25 * 25 * 25 + 300), "the sweep ran every sequence");
}

/// Every (pool, sequence) of the sweep in the ORIGINAL order (pool 1: the 25^3 triples then the 300 seeded walks; pool 2 likewise), cut into disjoint contiguous shards, one per thread
/// (SUITE-SPEED-3). Returns the number of sequences run; asserts the shards covered exactly the list (count and index sum). The first failing sequence stops every shard and its own
/// message is re-raised.
fn sweep_shootdown(threads: usize, lean: bool, every: usize) -> u64 {
    let a = alphabet();
    let mut items: Vec<(u16, Vec<Op>)> = Vec::new();
    for pool in [1u16, 2] {
        for x in &a {
            for y in &a {
                for z in &a {
                    items.push((pool, vec![*x, *y, *z]));
                }
            }
        }
        let mut s: u64 = 0x9E37_79B9_7F4A_7C15 ^ u64::from(pool);
        for _ in 0..300 {
            let mut ops = Vec::new();
            for _ in 0..60 {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                ops.push(a[(s % a.len() as u64) as usize]);
            }
            items.push((pool, ops));
        }
    }
    // `every` keeps every n-th sequence of the list (1 = the whole sweep); only the equality test below thins it
    let items: Vec<(u16, Vec<Op>)> = items.into_iter().step_by(every.max(1)).collect();
    let total = items.len();
    let shard = total.div_ceil(threads.max(1)).max(1);
    let items = &items;
    let failed = std::sync::atomic::AtomicBool::new(false);
    let failed = &failed;
    let out: Vec<(u64, u64)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..threads.max(1))
            .map(|t| {
                sc.spawn(move || {
                    let (mut count, mut index_sum) = (0u64, 0u64);
                    for i in (t * shard).min(total)..((t + 1) * shard).min(total) {
                        if failed.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let (pool, ops) = &items[i];
                        let w = if lean { sweep_world(*pool) } else { world(*pool) };
                        if let Err(e) = run_in(w, *pool, ops) {
                            failed.store(true, std::sync::atomic::Ordering::Relaxed);
                            panic!("{e}");
                        }
                        count += 1;
                        index_sum += i as u64;
                    }
                    (count, index_sum)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
    });
    let total64 = total as u64;
    assert_eq!(out.iter().map(|o| o.0).sum::<u64>(), total64, "the shards cover exactly the whole sequence list (count)");
    assert_eq!(out.iter().map(|o| o.1).sum::<u64>(), total64 * (total64 - 1) / 2, "the shards visit every sequence exactly once (index sum)");
    total64
}

/// **SUITE-SPEED-3: the sharded sweep on the lean arena runs exactly the sequences the serial sweep on the default arena runs** (the same count, the same verdict: both return `Ok` for every one).
/// One thread on the default arena against 8 shards (and 3) on the 8,192-frame arena, over every 16th sequence of the list; planted faults (`plant_shoot_*`) turn BOTH red, by the named STALE/REUSE/LEAK message.
#[test]
fn the_sharded_lean_shootdown_sweep_equals_the_serial_default_arena_sweep() {
    // every 16th sequence of the list (1,991 of the 31,850: triples and seeded walks of both pools)
    let serial = sweep_shootdown(1, false, 16);
    assert_eq!(serial, 31_850u64.div_ceil(16));
    assert_eq!(serial, sweep_shootdown(8, true, 16));
    assert_eq!(sweep_shootdown(3, true, 16), serial, "a shard count that does not divide the list");
}

/// **An unmap on one core is executed on the other core running the same space.** a on core 0, b (same space) on core 1 caches V0; a unmaps it; core 1's next read misses.
/// Plant `plant_shoot_targets_none` (the plan names no target) -> RED (STALE on core 1).
#[test]
fn an_unmap_reaches_the_other_core_running_the_same_space() {
    let mut w = world(2);
    let (a, b) = (0, 1);
    w.op(Op::Run(0, a)).unwrap();
    w.op(Op::Run(1, b)).unwrap();
    w.op(Op::Read(1)).unwrap();
    assert!(!w.cores[1].entries.is_empty(), "core 1 caches V0");
    w.op(Op::Unmap(0)).unwrap();
    w.read(1, V0).unwrap();
}

/// **A frame freed by an unmap is not reusable until the shootdown completes, and a store through a stale translation in the window is wiped.** Core 1 caches V0 of space A, core 0
/// unmaps it, core 1 stores through its translation before its handler runs (the model does that for every target), then core 0 maps V0 again (the allocator hands out the lowest free
/// frame: the same one). It must read zero. Plants `plant_shoot_hold_off` (freed at once, the store lands in a free frame) and `plant_shoot_no_rescrub` (held, released unscrubbed) -> RED (LEAK).
#[test]
fn a_store_through_a_stale_translation_in_the_window_never_reaches_the_next_owner() {
    let mut w = world(2);
    w.op(Op::Run(0, 0)).unwrap();
    w.op(Op::Run(1, 1)).unwrap();
    w.op(Op::Read(1)).unwrap();
    let before = w.k.translate(w.t[0], V0).0.unwrap().0 & !0xfff;
    w.op(Op::Unmap(0)).unwrap();
    w.op(Op::Map(0)).unwrap();
    let after = w.k.translate(w.t[0], V0).0.unwrap().0 & !0xfff;
    assert_eq!(before, after, "the allocator reissued the same frame (the test exercises reuse)");
}

/// **A freed frame is HELD while the shootdown is open:** between `tlb_shootdown_begin` and `_complete` the frame is not in the allocator (`tlb_held_frames` counts it). Plant
/// `plant_shoot_hold_off` -> RED.
#[test]
fn a_freed_frame_is_held_until_the_shootdown_completes() {
    let mut w = world(2);
    w.op(Op::Run(0, 0)).unwrap();
    let in_use = w.k.frames_in_use();
    assert_eq!(unmap(&mut w.k, w.t[0], V0), SysResult::Ok(PAGE));
    assert_eq!(w.k.tlb_held_frames(), 1, "the frame is held");
    assert_eq!(w.k.frames_in_use(), in_use, "and not back in the allocator");
    let mut buf = [TlbInval::default(); 16];
    let plan = w.k.tlb_shootdown_begin(0, &mut buf).unwrap();
    assert_eq!(w.k.tlb_shootdown_begin(0, &mut buf), Err(ObjError::Invalid), "one shootdown at a time");
    assert_eq!(w.k.tlb_shootdown_complete(plan.ticket.wrapping_add(1)), Err(ObjError::Invalid), "only the open ticket completes");
    assert_eq!(w.k.tlb_held_frames(), 1, "still held before the acknowledgements");
    assert_eq!(w.k.tlb_shootdown_complete(plan.ticket), Ok(1));
    assert_eq!(w.k.frames_in_use(), in_use - 1, "released after");
}

/// **A region whose deleted frame object another core may still cache refuses `retype` until the shootdown completes, and the frame is re-scrubbed.** A frame of a sub-region is
/// mapped at V1 in space A and cached by core 1; core 0 revokes the region; in the window core 1 stores through it; a retype before completion is `Revoking`; after, the reissued frame
/// reads zero. Plants `plant_shoot_region_retype_early` (the retype is allowed) and `plant_shoot_no_rescrub` -> RED.
#[test]
fn a_revoked_region_waits_for_the_shootdown_and_its_frames_are_rescrubbed() {
    let mut w = world(2);
    let sub = w.k.retype(&w.ut, RetypeKind::Untyped { frames: microkernel::region_frames_for(1, 1) }, 1).expect("sub-region")[0];
    let f = w.k.retype(&sub, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(w.k.map_frame(w.t[0], &f, V1, true, false, None), Ok(()));
    w.op(Op::Run(0, 0)).unwrap();
    w.op(Op::Run(1, 1)).unwrap();
    w.read(1, V1).unwrap();
    let phys = w.k.translate(w.t[1], V1).0.unwrap().0 & !0xfff;
    assert!(matches!(w.k.revoke_untyped_step(&sub, 64), Ok(RevokeStep::Done { .. })));
    assert_eq!(w.k.tlb_held_frames(), 1, "the region's frame is held");
    w.k.model_store_through_stale(phys, MARK); // core 1 still caches it: its user code stores in the window
    assert_eq!(w.k.retype(&sub, RetypeKind::Frame, 1).err(), Some(ObjError::Revoking), "the region waits for the shootdown");
    w.exit(0);
    w.read(1, V1).unwrap();
    let f2 = w.k.retype(&sub, RetypeKind::Frame, 1).expect("after the shootdown the region reissues")[0];
    assert_eq!(w.k.map_frame(w.t[0], &f2, V1, true, false, None), Ok(()));
    assert_eq!(w.k.translate(w.t[0], V1).0.unwrap().0 & !0xfff, phys, "the same frame");
    assert_eq!(w.k.model_word_at(phys), 0, "re-scrubbed: the store in the window is gone");
}

/// **A PCID that changed owner on one core is flushed by every other core before it loads it.** Pool of 1 PCID. Core 1 runs a and caches V0 under the PCID; core 0 runs c (the
/// generation wraps: c takes the PCID, core 0 flushes everything); core 1 runs e, then c: the pool says `NoFlush` (c is live) but core 1 still holds a's entry under that PCID.
/// Plant `plant_shoot_no_remote_mark` -> RED (STALE: core 1 reads a's frame for c).
#[test]
fn a_pcid_that_changed_owner_is_flushed_on_every_core_that_loads_it() {
    let mut w = world(1);
    w.op(Op::Run(1, 0)).unwrap();
    w.op(Op::Read(1)).unwrap();
    w.op(Op::Run(0, 2)).unwrap();
    w.op(Op::Run(0, 4)).unwrap();
    w.op(Op::Run(1, 2)).unwrap();
    w.read(1, V0).unwrap();
}

/// **An unmap in a space still RUNNING on a core after a wrap invalidates it under the PCID that core loaded it with.** Pool of 1. Core 1 runs a, caches V0; core 0 runs c (wrap:
/// a's space is no longer live in the pool); core 1 unmaps V0. U2 alone queues nothing (the pool says nothing is cached for a non-live space). Plant `plant_shoot_no_loaded_inval` -> RED.
#[test]
fn an_unmap_in_a_space_still_loaded_after_a_wrap_is_invalidated() {
    let mut w = world(1);
    w.op(Op::Run(1, 0)).unwrap();
    w.op(Op::Read(1)).unwrap();
    w.op(Op::Run(0, 2)).unwrap();
    w.op(Op::Unmap(1)).unwrap();
    w.read(1, V0).unwrap();
}

/// **A core running a space that is disposed is evicted by the shootdown** (it loads the kernel's address space and drops everything). Core 1 runs d and caches V0; core 0 disposes
/// d's space (no per-page invalidation is queued: disposal owes a flush). Plant `plant_shoot_no_evict` -> RED (STALE: core 1 still reads the freed frame).
#[test]
fn a_core_running_a_disposed_space_is_evicted() {
    let mut w = world(2);
    w.op(Op::Run(1, 3)).unwrap();
    w.op(Op::Read(1)).unwrap();
    w.op(Op::Run(0, 4)).unwrap();
    w.op(Op::DisposeD(0)).unwrap();
    assert_eq!(w.cores[1].task, None, "core 1 was evicted");
    w.read(1, V0).unwrap();
}

/// **With SMP on, a switch that does not name its core is refused.** Plant `plant_shoot_global_switch_allowed` -> RED.
#[test]
fn the_single_core_switch_is_refused_once_smp_is_on() {
    let mut w = world(2);
    assert_eq!(w.k.space_switch(w.t[0]), Err(ObjError::Invalid));
    assert!(w.k.space_switch_on(CORES, w.t[0]).is_err(), "a core that does not exist");
    assert_eq!(w.k.smp_tlb_enable(2), Err(ObjError::Invalid), "enabled once");
}
