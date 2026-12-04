// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! TIME-PROT-1: the kernel half of time protection (`src/timeprot.rs`): LLC colouring at map time, core pinning of domains, and SMT confinement in the per-core dispatcher. The pure decisions are in
//! `synthyrion_smp` (`tests/timeprot.rs` there). Plants (cargo features, never shipped), each of which must turn a test here RED:
//! `plant_timeprot_colour_off`, `plant_timeprot_nopin`, `plant_timeprot_nosmt_check`, `plant_timeprot_smt_blind`.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use synthyrion_smp::timeprot::smt_from_cpuid;
use microkernel::{Dispatch, Kernel, MapError, RetypeKind, Window};

const P1: u64 = 0xA000_0000;
const P2: u64 = 0xB000_0000;

fn task_of(d: Option<Dispatch>) -> Option<u64> {
    match d {
        Some(Dispatch::RealTime(id) | Dispatch::BestEffort(id)) => Some(id),
        _ => None,
    }
}

/// A kernel with `cores` cores and the two-window schedule P1 | P2, `per` tasks in each partition. Returns the tasks of P1 and of P2.
fn two_domain_kernel(cores: usize, per: usize) -> (Kernel, Vec<u64>, Vec<u64>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.1synt.microkernel.timeprot.test.1");
    assert!(k.set_core_count(cores));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let sched = vec![Window { partition: P1, ticks: 1 }, Window { partition: P2, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&auth, sched), SysResult::Ok(2));
    let (mut a, mut b) = (vec![], vec![]);
    for i in 0..2 * per {
        let t = k.spawn();
        let p = if i < per { P1 } else { P2 };
        assert!(matches!(k.move_task_partition_sealed(&auth, t, p), SysResult::Ok(_)));
        if i < per { a.push(t) } else { b.push(t) }
    }
    (k, a, b)
}

// --- core pinning -----------------------------------------------------------------------------------------------------------------------------

/// A domain pinned to core 0 never starts on core 1: core 1 idles in P1's window instead of running a P1 task, the refusal is COUNTED, and core 0 runs it. Plant `plant_timeprot_nopin`
/// (the mask is ignored) -> core 1 runs the P1 task and this goes RED.
#[test]
fn a_domain_pinned_to_one_core_never_runs_on_another() {
    let (mut k, p1, _p2) = two_domain_kernel(2, 2);
    assert!(!k.pin_domain_to_cores(P1, 0), "an empty core mask is refused");
    assert!(k.pin_domain_to_cores(P1, 0b01));
    // both cores in P1's window
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "core 1 may not run P1");
    assert_eq!(k.core_current(1), None);
    assert_eq!(k.timeprot_refusals(), (1, 0), "the refusal is counted");
    let t = task_of(k.dispatch_core(0)).expect("core 0 runs P1");
    assert!(p1.contains(&t));
    // an unpinned domain is unaffected: move core 1 to P2's window
    assert!(k.set_core_phase(1, 1));
    assert!(task_of(k.dispatch_core(1)).is_some(), "P2 is not pinned: it runs on core 1");
}

// --- SMT --------------------------------------------------------------------------------------------------------------------------------------

/// Intel Hyper-Threading: x2APIC ids 0 and 1 are the two threads of one core (CPUID.(0BH,0): shift 1 bit, 2 threads, level type 1 = SMT).
fn ht() -> synthyrion_smp::timeprot::SmtTopology {
    smt_from_cpuid(0x16, 1 << 28, 8 << 16, 1, 2, 1 << 8)
}

/// Core 0 runs a P1 task; its SIBLING thread (core 1) may not start a P2 task (they share L1/L2 concurrently, a flush cannot help): it idles and the refusal is counted.
/// Controls: with no topology reported the second domain runs (so the refusal is the check's, not the schedule's); on NON-sibling cores (apic ids 0 and 2) both domains run.
/// Plants `plant_timeprot_nosmt_check` and `plant_timeprot_smt_blind` -> the sibling runs the other domain and this goes RED.
#[test]
fn two_domains_never_run_on_sibling_threads_at_once() {
    // control: nothing reported -> both run, in different domains
    let (mut k, _a, _b) = two_domain_kernel(2, 1);
    assert!(k.set_core_phase(1, 1));
    let t0 = task_of(k.dispatch_core(0)).expect("P1 on core 0");
    let t1 = task_of(k.dispatch_core(1)).expect("without a topology the kernel cannot know: P2 runs on core 1");
    assert_ne!(k.sched_partition_of(t0), k.sched_partition_of(t1));

    // siblings: refused
    let (mut k, _a, _b) = two_domain_kernel(2, 1);
    k.set_core_apic_ids(vec![0, 1]);
    k.set_smt_topology(ht());
    assert!(k.set_core_phase(1, 1));
    assert!(task_of(k.dispatch_core(0)).is_some());
    assert_eq!(k.dispatch_core(1), Some(Dispatch::Idle), "the sibling thread must not run the other domain");
    assert_eq!(k.core_current(1), None);
    assert_eq!(k.timeprot_refusals(), (0, 1));

    // non-siblings (apic ids 0 and 2 are different cores): both run
    let (mut k, _a, _b) = two_domain_kernel(2, 1);
    k.set_core_apic_ids(vec![0, 2]);
    k.set_smt_topology(ht());
    assert!(k.set_core_phase(1, 1));
    assert!(task_of(k.dispatch_core(0)).is_some());
    assert!(task_of(k.dispatch_core(1)).is_some(), "different physical cores: both domains run");

    // siblings running the SAME domain are fine (one trust domain shares L1/L2)
    let (mut k, _a, _b) = two_domain_kernel(2, 2);
    k.set_core_apic_ids(vec![0, 1]);
    k.set_smt_topology(ht());
    assert!(task_of(k.dispatch_core(0)).is_some());
    assert!(task_of(k.dispatch_core(1)).is_some(), "both siblings in P1's window: the same domain");
}

// --- colouring --------------------------------------------------------------------------------------------------------------------------------

const VA: u64 = 0x4000_0000;

fn task_in_box(k: &mut Kernel, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    t
}

/// With two colour bits (4 colours), box A owns colours 0 and 1 and box B colours 2 and 3: a frame maps into A only if its colour is A's, into B only if B's; a refused map names
/// `WrongColour` and maps nothing; with NO colours assigned every frame maps (behaviour as before). Plant `plant_timeprot_colour_off` -> a frame of the wrong colour maps and this goes RED.
#[test]
fn a_frame_maps_only_into_a_domain_that_owns_its_colour() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.2synt.microkernel.timeprot.test.2");
    let root = k.create_root_untyped_for(64, 12).expect("region");
    let ta = task_in_box(&mut k, P1);
    let frames = k.retype(&root, RetypeKind::Frame, 8).expect("8 frames");
    // control: no colours assigned: every frame maps (into A, at distinct addresses)
    for (i, f) in frames.iter().enumerate() {
        assert_eq!(k.map_frame(ta, f, VA + i as u64 * 4096, false, false, None), Ok(()), "colouring is off: frame {i} maps");
    }
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.3synt.microkernel.timeprot.test.3");
    let root = k.create_root_untyped_for(64, 12).expect("region");
    let ta = task_in_box(&mut k, P1);
    let tb = task_in_box(&mut k, P2);
    let frames = k.retype(&root, RetypeKind::Frame, 8).expect("8 frames");
    assert!(k.set_colour_bits(2));
    assert_eq!(k.set_domain_colours(P1, 0b0011), Ok(()));
    assert_eq!(k.set_domain_colours(P2, 0b0011), Err(synthyrion_smp::colour::ColourError::Overlap { other: P1 }), "overlap refused");
    assert_eq!(k.set_domain_colours(P2, 0b1100), Ok(()));
    assert!(!k.set_colour_bits(3), "the colour count cannot change once domains have colours");
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    give_tables(&mut k, &auth, P1, &[0, 1], 12, 1000);
    give_tables(&mut k, &auth, P2, &[2, 3], 12, 1000);
    let (mut into_a, mut into_b) = (0, 0);
    for (i, f) in frames.iter().enumerate() {
        let base = k.frame_base(f).expect("base");
        let colour = (base >> 12) & 3;
        let va = VA + i as u64 * 4096;
        let ra = k.map_frame(ta, f, va, false, false, None);
        let rb = k.map_frame(tb, f, va, false, false, None);
        if colour < 2 {
            assert_eq!(ra, Ok(()), "frame {i} (colour {colour}) is A's");
            assert_eq!(rb, Err(MapError::WrongColour), "frame {i} (colour {colour}) is not B's");
            into_a += 1;
        } else {
            assert_eq!(ra, Err(MapError::WrongColour), "frame {i} (colour {colour}) is not A's");
            assert_eq!(rb, Ok(()), "frame {i} (colour {colour}) is B's");
            into_b += 1;
        }
        assert_eq!((k.translate(ta, va).0.is_some(), k.translate(tb, va).0.is_some()), (colour < 2, colour >= 2), "only the allowed map exists: the refused one mapped nothing");
    }
    assert!(into_a > 0 && into_b > 0, "the eight consecutive frames cover both colour sets");
    // LLC-2: the page tables the map_frame door built are of the mapping domain's colours too (A: 0,1; B: 2,3), and each domain's tables are its own
    let (ta_frames, tb_frames) = (k.space_table_frames(P1), k.space_table_frames(P2));
    assert_eq!((ta_frames.len(), tb_frames.len()), (4, 4), "one PDPT, PD and PT each, and the fourth pool frame each domain's mapper took for its mapping records (U-C)");
    assert!(ta_frames.iter().all(|f| (f >> 12) & 3 < 2), "A's tables: {ta_frames:x?}");
    assert!(tb_frames.iter().all(|f| (f >> 12) & 3 >= 2), "B's tables: {tb_frames:x?}");
}

// --- coloured anonymous frames (u2a) ------------------------------------------------------------------------------------------------------------

use synthyrion_abi::{Request, Syscall};

const ARENA: u64 = 0x1000_0000;
fn anon(k: &mut Kernel, t: u64, va: u64, pages: u64) -> SysResult {
    k.syscall(t, Request { call: Syscall::MapMemory, cap: Kernel::endpoint_cap(t, Rights::MAP), args: [va, pages * 4096, microkernel::MAP_MODE_ANON, 0] })
}
/// 4 colours; P1 owns 0,1 and P2 owns 2,3. Frame n of the arena has colour n & 3.
fn coloured() -> (Kernel, u64, u64, synthyrion_capauth::SealedCap) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.4synt.microkernel.timeprot.test.4");
    let (t1, t2) = (task_in_box(&mut k, P1), task_in_box(&mut k, P2));
    assert!(k.set_colour_bits(2));
    assert_eq!(k.set_domain_colours(P1, 0b0011), Ok(()));
    assert_eq!(k.set_domain_colours(P2, 0b1100), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    (k, t1, t2, auth)
}
fn frames_with(colours: &[u64], n: usize, from: u64) -> Vec<u64> {
    (from..).map(|i| ARENA + i * 4096).filter(|a| colours.contains(&((a >> 12) & 3))).take(n).collect()
}

/// LLC-2: a coloured domain's PAGE TABLES come from its own pool too, so every test that maps into a coloured domain donates frames for them first. Frames are taken far from the low arena the
/// tests' regions use (index 1000 and up), `n` of the given colours.
fn give_tables(k: &mut Kernel, auth: &synthyrion_capauth::SealedCap, domain: u64, colours: &[u64], n: usize, from: u64) -> Vec<u64> {
    let f = frames_with(colours, n, from);
    assert_eq!(k.donate_colour_frames(auth, domain, &f), SysResult::Ok(n as u64));
    f
}

/// **Anonymous frames of a coloured domain come only from that domain's pool.** Control: with no colours anonymous maps work from the shared allocator. Coloured: no pool = the map is refused and writes
/// nothing; donation is all-or-nothing (a wrong-coloured frame, a duplicate, no authority all change nothing); after a donation every anonymous frame has the domain's colours; exhausting the pool refuses
/// the map and takes nothing; unmapping returns the frame to the SAME pool. Plants: `plant_colour_anon_shared` (shared allocator) and `plant_colour_free_shared` (frees to the shared pool) -> RED.
#[test]
fn a_coloured_domains_anonymous_frames_come_only_from_its_own_pool() {
    // control
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.5synt.microkernel.timeprot.test.5");
    let t = task_in_box(&mut k, P1);
    assert_eq!(anon(&mut k, t, VA, 2), SysResult::Ok(VA), "colouring off: the shared allocator serves");

    let (mut k, t1, t2, auth) = coloured();
    assert_eq!(anon(&mut k, t1, VA, 1), SysResult::Invalid, "no pool yet: closed world, the map is refused");
    assert!(k.translate(t1, VA).0.is_none(), "and nothing was mapped");
    // donation refusals change nothing
    // F28d unit A: 17 frames. The domain's first map draws its whole tree from the pool: a root table, three tables and the mapper's record frame, each with a sidecar (`TREE` = 2 * (1 + 3 + 1) = 10), then the data
    // frames (three, and one more below): 10 + 3 + 1 = 14 leave the 3 the exhaustion checks below start from. (Before unit A: 11, the tables were single frames and the root table was not a frame.)
    const TREE: usize = 2 * (1 + 3 + 1);
    let good = frames_with(&[0, 1], 17, 0);
    let bad = frames_with(&[2, 3], 1, 0);
    assert_eq!(k.donate_colour_frames(&auth, P1, &[good[0], bad[0]]), SysResult::Invalid, "one wrong-coloured frame refuses the whole batch");
    assert_eq!(k.colour_pool_free(P1), 0);
    assert_eq!(k.donate_colour_frames(&auth, P1, &[good[0], good[0]]), SysResult::Invalid, "a duplicate");
    assert_eq!(k.donate_colour_frames(&k.sealed_schedule_cap(Rights::READ), P1, &good), SysResult::Denied, "no write authority");
    assert_eq!(k.donate_colour_frames(&auth, 0xC000_0000, &good), SysResult::Invalid, "a domain with no colours");
    assert_eq!(k.donate_colour_frames(&auth, P1, &good), SysResult::Ok(17));
    assert_eq!(k.donate_colour_frames(&auth, P1, &good[..1]), SysResult::Invalid, "a frame already donated is not free");
    assert_eq!(k.colour_pool_free(P1), 17);
    // anonymous map draws only P1's colours
    assert_eq!(anon(&mut k, t1, VA, 3), SysResult::Ok(VA));
    for p in 0..3 {
        let phys = k.translate(t1, VA + p * 4096).0.expect("mapped").0;
        assert!(good.contains(&phys), "page {p} came from the donated pool (phys {phys:#x})");
        assert!([0, 1].contains(&((phys >> 12) & 3)), "colour {} is P1's", (phys >> 12) & 3);
    }
    // LLC-2: the three page tables (PDPT, PD, PT) of the new space came from the same pool, so they carry P1's colours too
    let tables = k.space_table_frames(P1);
    assert_eq!(tables.len(), 3 + 1, "a first mapping builds PDPT, PD and PT, and the space also lists the one frame it keeps for its task's region records (HEAP-UC 2a)");
    for tf in &tables {
        assert!(good.contains(tf) && [0, 1].contains(&((tf >> 12) & 3)), "table frame {tf:#x} (colour {}) is P1's", (tf >> 12) & 3);
    }
    assert_eq!(k.colour_pool_free(P1), 17 - 3 - TREE, "three data frames and the tree: root pair, three table pairs and the record pair");
    // a neighbouring page of the same 2 MiB region needs no new table
    assert_eq!(anon(&mut k, t1, VA + 0x10_0000, 1), SysResult::Ok(VA + 0x10_0000));
    assert_eq!(k.space_table_frames(P1).len(), 3 + 1, "the same PT serves it (and the same record frame)");
    assert_eq!(k.colour_pool_free(P1), 3);
    // exhaustion: refused, takes nothing
    assert_eq!(anon(&mut k, t1, VA + 0x20_0000, 4), SysResult::Invalid, "only 3 frames left in the pool (4 pages and a new PT pair need 6)");
    assert_eq!(k.colour_pool_free(P1), 3, "a refused map keeps the pool");
    // a page whose tables the pool cannot cover is refused even though one data frame is free
    assert_eq!(anon(&mut k, t1, 0x80_0000_0000, 1), SysResult::Invalid, "a new PDPT, PD and PT (three pairs) plus a data frame need 7 frames, 3 are free");
    assert_eq!(k.colour_pool_free(P1), 3, "nothing taken");
    assert!(k.translate(t1, 0x80_0000_0000).0.is_none());
    // P2 has its own (empty) pool: P1's frames are not P2's
    assert_eq!(anon(&mut k, t2, VA, 1), SysResult::Invalid);
    // unmap returns the frame to P1's pool, not to a shared one
    let r = k.syscall(t1, Request { call: Syscall::Unmap, cap: Kernel::endpoint_cap(t1, Rights::MAP), args: [VA, 0, 0, 0] });
    assert_eq!(r, SysResult::Ok(3 * 4096), "three frames reclaimed");
    assert_eq!(k.colour_pool_free(P1), 6, "the three frames are back in P1's pool (the tables stay: Unmap does not tear a table down)");
    // and P2 still cannot get them, nor can an uncoloured allocation
    assert_eq!(anon(&mut k, t2, VA, 1), SysResult::Invalid);
}

/// **A dead domain's colour pool goes back to the shared allocator.** Pool frames are reserved out of the shared allocator, so without this a torn-down coloured domain would leak its whole donation for the
/// life of the boot. After `dispose_authorized` of the box: the pool is empty, the frames mapped in the dead tree are released too, and the SAME frames can be donated again (before: refused, they were
/// not free). Plant `plant_colour_teardown_leak` -> the re-donation is refused and this goes RED.
#[test]
fn a_dead_domains_pool_is_returned_to_the_shared_allocator() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.6synt.microkernel.timeprot.test.6");
    let t1 = task_in_box(&mut k, P1);
    assert!(k.set_colour_bits(3));
    assert_eq!(k.set_domain_colours(P1, 0b0000_0011), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let frames: Vec<u64> = (0u64..64).map(|i| ARENA + i * 4096).filter(|a| [0, 1].contains(&((a >> 12) & 7))).take(13).collect(); // F28d unit A: 13 = the tree (10: root pair, three table pairs, record pair) + two data frames + one left over. Before: 7, one more than before (the record frame of the box's task regions)
    assert_eq!(k.donate_colour_frames(&auth, P1, &frames), SysResult::Ok(13));
    assert_eq!(anon(&mut k, t1, VA, 2), SysResult::Ok(VA), "two frames are mapped in the box's tree");
    assert_eq!(k.colour_pool_free(P1), 1, "two data frames and the tree (root pair, three table pairs, record pair) came out of the pool");
    assert_eq!(k.donate_colour_frames(&auth, P1, &frames[..1]), SysResult::Invalid, "before teardown the frames are not free");
    let sb = k.sealed_sandbox_cap(Rights::WRITE);
    assert_eq!(k.dispose_authorized(&sb, P1), Ok(true));
    assert_eq!(k.colour_pool_free(P1), 0, "the pool is gone");
    assert_eq!(k.donate_colour_frames(&auth, P1, &frames), SysResult::Ok(13), "ALL thirteen frames (one pooled, two that were mapped, ten of the tree) are free again");
}

// --- colour-filtered retype and map_anonymous_from (u2d) -------------------------------------------------------------------------------------

/// **A coloured domain maps anonymous memory from a named region with its own colours, and the skipped frames are charged.** Four pages from one 64-frame region for domain P1 (colours 0,1 of 4): every
/// mapped page has colour 0 or 1; the region is charged exactly the frames consumed up to the fourth allowed frame (the wrong-coloured ones as padding); the children still tile the region
/// (`untyped_invariants`); domain P2 mapping from the same region gets colours 2,3 and no frame is shared. A region whose only frame is the wrong colour is `Exhausted` and NOTHING is charged or mapped.
/// Plants: `plant_colour_retype_unfiltered` (frames are not filtered: the map-time backstop refuses, so the call fails) and `plant_colour_charge_dropped` (padding uncharged: the tiling breaks) -> RED.
#[test]
fn a_coloured_domain_maps_anonymous_memory_from_a_region_with_its_own_colours() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.7synt.microkernel.timeprot.test.7");
    let (t1, t2) = (task_in_box(&mut k, P1), task_in_box(&mut k, P2));
    assert!(k.set_colour_bits(2));
    assert_eq!(k.set_domain_colours(P1, 0b0011), Ok(()));
    assert_eq!(k.set_domain_colours(P2, 0b1100), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    give_tables(&mut k, &auth, P1, &[0, 1], 12, 1000);
    give_tables(&mut k, &auth, P2, &[2, 3], 12, 1000);
    let root = k.create_root_untyped_for(64, 12).expect("region");
    // the region's first frame, read back through a probe frame object is not possible without consuming; derive it from the untyped itself
    let base = k.untyped_base(&root).expect("base");
    let consumed_for = |want: usize, mask: u64| -> u64 {
        let (mut n, mut got) = (0u64, 0usize);
        while got < want {
            if mask >> (((base >> 12) + n) & 3) & 1 != 0 {
                got += 1;
            }
            n += 1;
        }
        n
    };
    assert_eq!(k.map_anonymous_from(t1, &root, VA, 4 * 4096), Ok(()));
    for p in 0..4u64 {
        let phys = k.translate(t1, VA + p * 4096).0.expect("mapped").0;
        assert!([0, 1].contains(&((phys >> 12) & 3)), "page {p}: colour {} is P1's", (phys >> 12) & 3);
    }
    let used1 = consumed_for(4, 0b0011);
    assert_eq!(k.untyped_free_frames(&root), Some(64 - used1 as usize), "charged: 4 frames plus the skipped wrong-coloured ones ({} in all)", used1);
    assert_eq!(k.untyped_invariants(), Ok(()), "the children still tile the region, padding included");
    // P2 from the same region: its own colours, continuing after P1's last frame
    assert_eq!(k.map_anonymous_from(t2, &root, VA, 4 * 4096), Ok(()));
    for p in 0..4u64 {
        let phys = k.translate(t2, VA + p * 4096).0.expect("mapped").0;
        assert!([2, 3].contains(&((phys >> 12) & 3)), "P2 page {p}: colour {}", (phys >> 12) & 3);
        assert_ne!(Some(phys), k.translate(t1, VA + p * 4096).0.map(|x| x.0));
    }
    assert_eq!(k.untyped_invariants(), Ok(()));
    // a 1-frame region whose frame is the wrong colour: Exhausted, nothing charged, nothing mapped
    let mut found = false;
    for i in 0..8u64 {
        let one = k.create_root_untyped_for(1, 1).expect("tiny region");
        let va = VA + 0x100_0000 + i * 0x1000;
        match k.map_anonymous_from(t1, &one, va, 4096) {
            Ok(()) => {}
            Err(e) => {
                assert_eq!(e, microkernel::MapError::Exhausted, "no frame of P1's colours in the region");
                assert_eq!(k.untyped_free_frames(&one), Some(1), "nothing charged");
                assert!(k.translate(t1, va).0.is_none(), "nothing mapped");
                assert_eq!(k.untyped_invariants(), Ok(()));
                found = true;
                break;
            }
        }
    }
    assert!(found, "within 8 one-frame regions at least one has the wrong colour for P1");
}

/// What the boot reports to the kernel is readable back: the x2APIC ids per core and the SMT topology (the SMP scene checks this on the booted kernel; plant `smp_plant_tp_notopo` skips the report).
#[test]
fn the_kernel_reports_back_the_apic_ids_and_the_topology_the_boot_gave_it() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.timeprot.test.8synt.microkernel.timeprot.test.8");
    assert!(k.core_apic_ids().is_empty() && k.smt_topology().is_none(), "nothing reported yet");
    let topo = ht();
    k.set_core_apic_ids(vec![0, 2, 4, 6]);
    k.set_smt_topology(topo);
    assert_eq!(k.core_apic_ids(), &[0, 2, 4, 6]);
    assert_eq!(k.smt_topology(), Some(topo));
}
