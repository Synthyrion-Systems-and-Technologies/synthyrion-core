// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! LIVE scenarios (B17): events that come from the AArch64 HARDWARE drive the microkernel's own objects.
//!
//! The scenarios in `scen.rs` call the kernel's API directly. These start one step earlier: the MMU raises a real page fault, the GIC delivers a real timer interrupt, and the
//! result is turned into the kernel's fault message / signal the way the platform glue must do it. The interrupt service routine touches no kernel state (it only notes the
//! line, as the x86 domain wiring does); the thread of control turns the note into `irq_fired`. A planted fault in the glue (cargo features `plant_live_kind`, `plant_irq_dropped`)
//! must turn the scenario RED, and the panic line then names it.
#![allow(deprecated)] // `Kernel::spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test here
use synthyrion_a64::abort::Access;
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use alloc::vec::Vec;
use microkernel::{Fault, FaultDisposition, FaultKind, Kernel, Received};

/// BOOT-SAFETY (12z): the scenario kernel is built INTO this static (`Kernel::init_in`), never returned by value or held in a local: a `Kernel` is about 51 KB.
/// Each scenario asks for its kernel in turn and is finished with the previous one (single core, scenarios run one after another), so the slot is reused.
static mut LIVE_KERNEL: Option<Kernel> = None;

/// HEAPROW-INBOX-1c: the tasks a live scenario makes before the hand-off: the fault scenario's faulting task and its handler, the interrupt scenario's driver and filler (two each).
pub(crate) const LIVE_BOOT_TASKS: usize = 2;
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the live scenes (frames, reserve not counted); the arena is derived from it.
// measured use 12 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const LIVE_USED_FRAMES: usize = 94;
pub(crate) const LIVE_ARENA_FRAMES: usize = crate::arena::arena_frames(LIVE_USED_FRAMES, LIVE_BOOT_TASKS);

#[allow(unsafe_code)]
fn kernel() -> &'static mut Kernel {
    // SAFETY: single core, scenarios strictly sequential: the borrow handed out here is dead before the next call re-initialises the slot.
    unsafe {
        let slot = &mut *core::ptr::addr_of_mut!(LIVE_KERNEL);
        // the PREVIOUS scene's end state: its use must still be within half of the arena (a refusal by name)
        crate::arena::close(slot.as_ref(), "live", LIVE_BOOT_TASKS);
        Kernel::init_in_with_arena_reserve(slot, crate::authority::authority512(b"synt.aarch64.live.scenario.0001"), LIVE_ARENA_FRAMES, LIVE_BOOT_TASKS)
    }
}

/// HEAPROW-INBOX-1c: a boot task is a frame row, never a heap row (the legacy `Task::new` row with its 64-slot inbox): the scenario's own kernel says so, or the scenario stops naming it.
fn assert_frame_born(k: &Kernel, scene: &str) {
    if cfg!(feature = "plant_heap_born_late") {
        return; // PLANT (proofs only): the live check is skipped so the later scenes' own checks are the ones convicted
    }
    if k.task_rows_by_home().0 != 0 {
        // the named line first (the proof reads it), then the scenario stops
        crate::puts("A64-TEST live-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve is in use) FAIL\n");
    }
    assert_eq!(k.task_rows_by_home().0, 0, "{scene}: a boot task is a HEAP row (the boot-task reserve is not in use)");
}

fn rx(k: &mut Kernel, who: u64) -> Result<Received, SysResult> {
    let cap = k.sealed_endpoint_cap(who, Rights::READ);
    k.receive(who, &cap)
}

fn ticks(k: &mut Kernel, n: usize) -> Vec<u64> {
    (0..n).filter_map(|_| k.schedule()).collect()
}

/// The glue under test: an AArch64 abort's access kind becomes the kernel's fault kind.
fn fault_kind(a: Access) -> FaultKind {
    match a {
        Access::Read => FaultKind::PageRead,
        // PLANT (`plant_live_kind`, proofs only): a write fault is reported to the handler as a read fault.
        Access::Write if cfg!(feature = "plant_live_kind") => FaultKind::PageRead,
        Access::Write => FaultKind::PageWrite,
        Access::Exec => FaultKind::PageExec,
    }
}

/// A real fault, delivered to a supervisor: `probe` makes the access, the abort is recorded by the vector hook, the glue raises it in the kernel, the handler receives exactly
/// (task, kind, address, instruction pointer) and its reply resumes the task.
fn fault_scenario(name: &'static str, probe: fn(), want_access: Access, want_kind: FaultKind, want_addr: u64) {
    crate::set_scenario(name);
    let k = kernel();
    let (f, h) = (k.spawn(), k.spawn());
    assert_frame_born(k, name);
    assert_eq!(k.set_fault_handler(&k.sealed_task_cap(f, Rights::WRITE), &k.sealed_endpoint_cap(h, Rights::WRITE)), SysResult::Ok(0));
    assert!(ticks(k, 4).contains(&f), "control: the task runs before it faults");
    crate::mmu::arm(true);
    probe();
    crate::mmu::arm(false);
    // synthyrion-sast: allow kernel-no-panic -- ARGUED: boot_aarch64's `live` module is compiled ONLY with the `scenarios` cargo feature (main.rs `#[cfg(feature = "scenarios")] mod live;`), a proof image that is never the release image; the scenario's FAIL IS this panic (the module header: the panic line names the planted fault), so the expectation stops the scenario with its message instead of continuing on a state that is not the one under test.
    let rec = crate::mmu::take().expect("the CPU raised no abort for the probe");
    assert_eq!(rec.abort.access, want_access, "the syndrome's access kind");
    assert_eq!(rec.addr, want_addr, "FAR_ELx is the probed address");
    let fault = Fault { kind: fault_kind(rec.abort.access), addr: rec.addr, ip: rec.ip };
    assert_eq!(k.raise_fault(f, fault), FaultDisposition::Delivered { handler: h });
    assert!(!ticks(k, 8).contains(&f), "a faulted task is not dispatched");
    match rx(k, h) {
        Ok(Received::Fault { task, fault: got, reply }) => {
            assert_eq!(task, f);
            assert_eq!(got.kind, want_kind, "the handler is told the right KIND of fault");
            assert_eq!(got.addr, want_addr, "and the faulting address");
            assert_ne!(got.ip, 0, "and where the instruction was");
            assert_eq!(k.reply(h, &reply, 77, &[]), SysResult::Ok(0));
        }
        // synthyrion-sast: allow kernel-no-panic -- ARGUED: boot_aarch64's `live` module is compiled ONLY with the `scenarios` cargo feature (main.rs `#[cfg(feature = "scenarios")] mod live;`), a proof image that is never the release image; the scenario's FAIL IS this panic (the module header: the panic line names the planted fault), so the expectation stops the scenario with its message instead of continuing on a state that is not the one under test.
        other => panic!("expected a fault report at the handler, got {other:?}"),
    }
    assert!(ticks(k, 4).contains(&f), "the handler's reply resumed the task");
    assert_eq!(k.take_fault_resume(f), Some(77));
}

/// SELFHEAL-UNSCHEDULED-1: run one scrub quantum (`Kernel::scrub_on_tick`) for each timer tick the handler has counted since `done`; returns the new `done`. The loop is bounded by the ticks the
/// handler counted (at `irq::TICK_HZ`, a few per call). PLANT (`plant_tick_not_scrubbed`, never shipped): the tick is seen and the call is never made.
fn tick_scrub(k: &mut Kernel, mut done: u64) -> u64 {
    let seen = crate::irq::ticks();
    while done < seen {
        #[cfg(not(feature = "plant_tick_not_scrubbed"))]
        let _ = k.scrub_on_tick();
        done += 1;
    }
    done
}

/// A real timer interrupt reaches a driver task as a badge bit: GIC -> note (ISR) -> `irq_fired` -> bound notification -> the blocked driver wakes and receives the badge.
fn irq_scenario(freq: u64) {
    crate::set_scenario("live::a_real_timer_interrupt_wakes_a_blocked_driver_with_its_badge_bit");
    let line = u64::from(synthyrion_a64::gic::INTID_TIMER_PHYS);
    let k = kernel();
    let driver = k.spawn();
    let _filler = k.spawn();
    assert_frame_born(k, "live::irq");
    let n = k.create_notification();
    // synthyrion-sast: allow kernel-no-panic -- ARGUED: boot_aarch64's `live` module is compiled ONLY with the `scenarios` cargo feature (main.rs `#[cfg(feature = "scenarios")] mod live;`), a proof image that is never the release image; the scenario's FAIL IS this panic (the module header: the panic line names the planted fault), so the expectation stops the scenario with its message instead of continuing on a state that is not the one under test.
    let sig = k.sealed_signal_cap(n, 1 << 0).expect("a signal capability");
    assert_eq!(k.bind_notification(&k.sealed_task_cap(driver, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));
    // F18: this kernel seals the generic line mint; the timer line is owned through the IRQControl (a handler), and the legacy mint confers nothing
    let sched = k.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k.seal_irq_minting(&sched), Ok(()));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(line, Rights::WRITE), &sig), SysResult::Denied, "a generic line capability confers nothing after the seal");
    // synthyrion-sast: allow kernel-no-panic -- ARGUED: boot_aarch64's `live` module is compiled ONLY with the `scenarios` cargo feature (main.rs `#[cfg(feature = "scenarios")] mod live;`), a proof image that is never the release image; the scenario's FAIL IS this panic (the module header: the panic line names the planted fault), so the expectation stops the scenario with its message instead of continuing on a state that is not the one under test.
    let control = k.host_irq_control_cap(&sched).expect("the IRQControl for this host");
    // synthyrion-sast: allow kernel-no-panic -- ARGUED: boot_aarch64's `live` module is compiled ONLY with the `scenarios` cargo feature (main.rs `#[cfg(feature = "scenarios")] mod live;`), a proof image that is never the release image; the scenario's FAIL IS this panic (the module header: the panic line names the planted fault), so the expectation stops the scenario with its message instead of continuing on a state that is not the one under test.
    let handler = k.irq_handler_get(&control, line).expect("the timer line's handler");
    assert_eq!(k.irq_handler_set_notification(&handler, &sig), SysResult::Ok(0));
    k.set_blocked(driver);
    assert!(!ticks(k, 6).contains(&driver), "control: the idle driver is not dispatched");
    let _ = crate::irq::take_pending();
    crate::irq::timer_start(freq, 1000 / crate::irq::TICK_HZ); // 200 Hz = one tick every 5 ms
    crate::irq::irq_enable();
    let t0 = crate::mrs_cntpct();
    let mut fired = false;
    // SELFHEAL-UNSCHEDULED-1: the thread of control that owns the kernel runs ONE scrub quantum per timer tick the handler counted (`irq::TICK_HZ`); the handler only counts.
    let mut scrubbed = 0u64;
    while crate::mrs_cntpct() < t0 + freq / 2 && !fired {
        scrubbed = tick_scrub(k, scrubbed);
        if crate::irq::take_pending() & (1u64 << line) != 0 {
            fired = k.irq_fired(line);
        }
        core::hint::spin_loop();
    }
    scrubbed = tick_scrub(k, scrubbed);
    crate::irq::irq_disable();
    crate::irq::timer_stop();
    assert!(fired, "no timer interrupt reached the kernel within 500 ms");
    // the tick REALLY reached the scrubber: every tick the handler counted is one quantum the kernel counted (PLANT `plant_tick_not_scrubbed` skips the call: this fails)
    assert!(scrubbed >= 1 && k.tick_scrub_count() == scrubbed, "the timer tick did not reach the scrubber: {scrubbed} ticks seen, {} scrubbed", k.tick_scrub_count());
    assert!(ticks(k, 6).contains(&driver), "the interrupt woke the blocked driver");
    assert_eq!(rx(k, driver), Ok(Received::Signal(0b1)), "and told it which line");
}

/// Run every live scenario; the caller counts them. A failed assertion panics (the image halts with the scenario's name).
pub fn run_all(freq: u64) -> u32 {
    use crate::mmu::{probe_call, probe_read, probe_write, PAGE_NX, PAGE_RO, UNMAPPED};
    fault_scenario("live::a_store_to_a_read_only_page_is_a_page_write_fault_the_supervisor_answers", || probe_write(PAGE_RO, 1), Access::Write, FaultKind::PageWrite, PAGE_RO);
    fault_scenario("live::a_fetch_from_a_data_page_is_a_page_exec_fault_the_supervisor_answers", || probe_call(PAGE_NX), Access::Exec, FaultKind::PageExec, PAGE_NX);
    fault_scenario("live::a_load_from_an_unmapped_address_is_a_page_read_fault_the_supervisor_answers", || { let _ = probe_read(UNMAPPED); }, Access::Read, FaultKind::PageRead, UNMAPPED);
    irq_scenario(freq);
    // ARCH-ARENA-1: building the next (idle) kernel closes the LAST scene: its use is checked against half of the arena before the slot is rebuilt.
    let _ = kernel();
    4
}
