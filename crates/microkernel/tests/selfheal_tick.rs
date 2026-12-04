// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! SELFHEAL-UNSCHEDULED-1: the timer tick's guaranteed scrub quantum (`Kernel::scrub_on_tick`). A tick is exactly one `selfheal_step(TICK_SCRUB_UNITS)`: counted, bounded, and it REALLY scrubs (a
//! flipped page-table entry is repaired by ticks alone, no other caller). PLANT (feature `plant_tick_scrub_dropped`, never shipped): the tick is counted and no step runs -> the repair test goes RED.
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::{Admitted, KernelAdmit};
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_kheal::Target;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::Sandboxer;
use microkernel::{Kernel, TICK_SCRUB_UNITS};

const PAGE: u64 = 4096;
const VA: u64 = 0x40_0000;

/// One kernel with one placed task that has 8 pages mapped; returns it with the task and its space root.
fn world() -> (Kernel, u64, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.selfheal.tick.1synt.microkernel.selfheal.tick.1");
    let mut sb = Sandboxer::new(DirId(1));
    let b = sb.open_session(&[Permission::Storage], &[Permission::Storage], ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 });
    let t = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.place(t, &b.placement().expect("live box")));
    let r = k.syscall(t, Request { call: Syscall::MapMemory, cap: Cap::new(ObjKind::Memory, t, Rights::MAP), args: [VA, 8 * PAGE, 0, 0] });
    assert!(matches!(r, SysResult::Ok(_)));
    let root = k.selfheal_root_of(t).expect("a placed task has a space");
    (k, t, root)
}

#[test]
fn every_tick_is_counted_and_one_tick_never_verifies_more_than_its_quantum() {
    let (mut k, ..) = world();
    assert_eq!(k.tick_scrub_count(), 0);
    for n in 1..=50u64 {
        let st = k.scrub_on_tick();
        assert_eq!(k.tick_scrub_count(), n, "each tick is counted once");
        assert!(st.checked <= TICK_SCRUB_UNITS as u64, "tick {n}: a tick verified {} units, the quantum is {TICK_SCRUB_UNITS}", st.checked);
    }
}

#[test]
fn ticks_alone_repair_a_flipped_page_table_entry_and_finish_a_pass() {
    let (mut k, t, root) = world();
    let page = VA + 3 * PAGE;
    let want = k.translate(t, page).0;
    assert!(want.is_some());
    let frames = k.selfheal_pt_frames(root);
    assert_eq!(frames.len(), 4, "one mapped region: PML4 + PDPT + PD + PT");
    // F28d unit A: the PT is the table whose entry for `page` names the data frame (the tables are window frames drawn from the arena in supply order, not ascending by level)
    let idx = ((page >> 12) & 0x1FF) as usize;
    let data = k.translate(t, page).0.expect("mapped").0 & !0xFFF;
    let leaf = frames
        .iter()
        .copied()
        .find(|f| k.table_window_word(root, *f, idx).is_some_and(|w| w & 1 != 0 && (w & 0x000F_FFFF_FFFF_F000) == data))
        .expect("one of the four tables is the leaf table");
    assert!(k.selfheal_inject_pt(root, leaf, Target::Word(idx), 14));
    let (seen_page, seen) = k.translate(t, page);
    assert_eq!(seen_page, None, "a corrupt entry reads as absent");
    k.apply_read_health(t, seen); // BYROOT-OBSERVERS-1: the caller that holds `&mut` applies what the observer's walk saw
    // nothing but ticks: no direct selfheal_step call
    let mut ticks = 0u64;
    while k.translate(t, page).0 != want && ticks < 4000 {
        let _ = k.scrub_on_tick();
        ticks += 1;
    }
    assert_eq!(k.translate(t, page).0, want, "the tick repaired the entry to exactly the old translation (after {ticks} ticks)");
    let (repaired, ..) = k.selfheal_counters();
    assert!(repaired >= 1, "and the kernel counted a repair");
    // and the ticks go on to complete a whole pass over every table
    let mut n = 0u64;
    while k.selfheal_passes() == 0 && n < 4000 {
        let _ = k.scrub_on_tick();
        n += 1;
    }
    assert!(k.selfheal_passes() >= 1, "ticks alone finish a full pass ({n} more ticks)");
}

#[test]
fn the_cycle_counter_tick_owes_one_quantum_per_period_and_the_excess_over_the_cap_is_counted_as_missed() {
    use microkernel::tick_quanta_due;
    let hz = 3_000_000_000u64; // a 3 GHz counter, a 100 Hz tick: one quantum per 30,000,000 cycles
    assert_eq!(tick_quanta_due(0, hz, 100, 0, 8), (0, 0));
    assert_eq!(tick_quanta_due(29_999_999, hz, 100, 0, 8), (0, 0), "not yet a full period");
    assert_eq!(tick_quanta_due(30_000_000, hz, 100, 0, 8), (1, 0));
    assert_eq!(tick_quanta_due(30_000_000, hz, 100, 1, 8), (0, 0), "already accounted");
    // a long gap: 10 periods owed, the cap is 4: run 4, MISS 6 (never silently dropped)
    assert_eq!(tick_quanta_due(10 * 30_000_000, hz, 100, 0, 4), (4, 6), "a late lap catches up by at most the cap and counts the excess as missed");
    // a stall of one second at 100 Hz = 100 periods
    assert_eq!(tick_quanta_due(hz, hz, 100, 0, 4), (4, 96));
    assert_eq!(tick_quanta_due(1 << 63, hz, 100, 0, 4).0, 4, "no overflow");
    assert_eq!(tick_quanta_due(123, 0, 100, 0, 4), (0, 0), "a zero counter rate owes nothing, never divides");
}
