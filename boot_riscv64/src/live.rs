// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! LIVE scenarios (F25d): events that come from the RISC-V HARDWARE drive the microkernel's own objects.
//!
//! The scenarios in `scen.rs` call the kernel's API directly. These start one step earlier: the MMU raises a real page fault, the SBI timer delivers a real supervisor timer interrupt, and the
//! result is turned into the kernel's fault message / signal the way the platform glue must do it. The interrupt service routine touches no kernel state (it only notes the
//! line, as the x86 domain wiring does); the thread of control turns the note into `irq_fired`. A planted fault in the glue (cargo features `plant_live_kind`, `plant_irq_dropped`)
//! must turn the scenario RED, and the panic line then names it.
#![allow(deprecated)] // `Kernel::spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test here
use synthyrion_rv64::Access;
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use alloc::vec::Vec;
use microkernel::{Fault, FaultDisposition, FaultKind, Kernel, Received};

/// BOOT-SAFETY (12z): the scenario kernel is built INTO this static (`Kernel::init_in`), never returned by value or held in a local: a `Kernel` is about 51 KB.
/// Each scenario asks for its kernel in turn and is finished with the previous one (single core, scenarios run one after another), so the slot is reused.
static mut LIVE_KERNEL: Option<Kernel> = None;

/// HEAPROW-INBOX-1c: the tasks a live scenario makes before the hand-off: the fault scenario's faulting task and handler, the timer and PLIC scenarios' driver and filler (two each).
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
        Kernel::init_in_with_arena_reserve(slot, crate::authority::authority512(b"synt.riscv64.live.scenario.0001"), LIVE_ARENA_FRAMES, LIVE_BOOT_TASKS)
    }
}

/// HEAPROW-INBOX-1c: a boot task is a frame row, never a heap row (the legacy `Task::new` row with its 64-slot inbox): the scenario's own kernel says so, or the scenario stops naming it.
fn assert_frame_born(k: &Kernel, scene: &str) {
    if cfg!(feature = "plant_heap_born_late") {
        return; // PLANT (proofs only): the live check is skipped so the later scenes' own checks are the ones convicted
    }
    if k.task_rows_by_home().0 != 0 {
        // the named line first (the proof reads it), then the scenario stops
        crate::puts("RV64-TEST live-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve is in use) FAIL\n");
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

/// The glue under test: a RISC-V page fault's access kind becomes the kernel's fault kind.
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
    let rec = crate::mmu::take().expect("the CPU raised no abort for the probe");
    assert_eq!(rec.fault.access, want_access, "scause's access kind");
    assert_eq!(rec.addr, want_addr, "stval is the probed address");
    let fault = Fault { kind: fault_kind(rec.fault.access), addr: rec.addr, ip: rec.ip };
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
        other => panic!("expected a fault report at the handler, got {other:?}"),
    }
    assert!(ticks(k, 4).contains(&f), "the handler's reply resumed the task");
    assert_eq!(k.take_fault_resume(f), Some(77));
}

/// A real timer interrupt reaches a driver task as a badge bit: SBI timer -> note (ISR) -> `irq_fired` -> bound notification -> the blocked driver wakes and receives the badge.
fn irq_scenario(freq: u64) {
    crate::set_scenario("live::a_real_timer_interrupt_wakes_a_blocked_driver_with_its_badge_bit");
    let line = crate::irq::LINE_TIMER;
    let k = kernel();
    let driver = k.spawn();
    let _filler = k.spawn();
    assert_frame_born(k, "live::irq");
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 1 << 0).expect("a signal capability");
    assert_eq!(k.bind_notification(&k.sealed_task_cap(driver, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(line, Rights::WRITE), &sig), SysResult::Ok(0));
    k.set_blocked(driver);
    assert!(!ticks(k, 6).contains(&driver), "control: the idle driver is not dispatched");
    let _ = crate::irq::take_pending();
    crate::irq::timer_start(freq, 5);
    crate::irq::irq_enable();
    let t0 = crate::rdtime();
    let mut fired = false;
    while crate::rdtime() < t0 + freq / 2 && !fired {
        if crate::irq::take_pending() & (1u64 << line) != 0 {
            fired = k.irq_fired(line);
        }
        core::hint::spin_loop();
    }
    crate::irq::irq_disable();
    crate::irq::timer_stop();
    assert!(fired, "no timer interrupt reached the kernel within 500 ms");
    assert!(ticks(k, 6).contains(&driver), "the interrupt woke the blocked driver");
    assert_eq!(rx(k, driver), Ok(Received::Signal(0b1)), "and told it which line");
}

/// A real DEVICE interrupt through the PLIC reaches a driver task as a badge bit: UART transmit-empty -> PLIC source 10 -> claim (ISR, source masked) -> note -> `irq_fired` on line
/// `LINE_PLIC_BASE + 10` -> bound notification -> the blocked driver wakes and receives the badge. Then the driver services the device (quiesces it) and the source is re-enabled.
fn plic_scenario(freq: u64) {
    crate::set_scenario("live::a_real_device_interrupt_through_the_plic_wakes_a_blocked_driver_with_its_badge_bit");
    let line = crate::plic::LINE_PLIC_BASE + u64::from(crate::plic::UART0_SRC);
    let k = kernel();
    let driver = k.spawn();
    let _filler = k.spawn();
    assert_frame_born(k, "live::irq");
    let n = k.create_notification();
    let sig = k.sealed_signal_cap(n, 1 << 1).expect("a signal capability");
    assert_eq!(k.bind_notification(&k.sealed_task_cap(driver, Rights::WRITE), &k.sealed_wait_cap(n)), SysResult::Ok(0));
    assert_eq!(k.bind_irq(&k.sealed_irq_cap(line, Rights::WRITE), &sig), SysResult::Ok(0));
    k.set_blocked(driver);
    assert!(!ticks(k, 6).contains(&driver), "control: the idle driver is not dispatched");
    crate::plic::init();
    let _ = crate::plic::take_pending_lines();
    crate::plic::enable(crate::plic::UART0_SRC);
    crate::plic::ext_enable(true);
    crate::irq::irq_enable();
    crate::plic::uart_thre_irq(true);
    let t0 = crate::rdtime();
    let mut fired = false;
    while crate::rdtime() < t0 + freq / 2 && !fired {
        if crate::plic::take_pending_lines() & (1u64 << line) != 0 {
            fired = k.irq_fired(line);
        }
        core::hint::spin_loop();
    }
    crate::plic::uart_thre_irq(false);
    crate::irq::irq_disable();
    crate::plic::ext_enable(false);
    crate::plic::disable(crate::plic::UART0_SRC);
    assert!(fired, "no PLIC device interrupt reached the kernel within 500 ms");
    assert!(ticks(k, 6).contains(&driver), "the device interrupt woke the blocked driver");
    assert_eq!(rx(k, driver), Ok(Received::Signal(0b10)), "and told it which line");
}

/// Run every live scenario; the caller counts them. A failed assertion panics (the image halts with the scenario's name).
pub fn run_all(freq: u64) -> u32 {
    use crate::mmu::{probe_call, probe_read, probe_write, PAGE_NX, PAGE_RO, UNMAPPED};
    fault_scenario("live::a_store_to_a_read_only_page_is_a_page_write_fault_the_supervisor_answers", || probe_write(PAGE_RO, 1), Access::Write, FaultKind::PageWrite, PAGE_RO);
    fault_scenario("live::a_fetch_from_a_data_page_is_a_page_exec_fault_the_supervisor_answers", || probe_call(PAGE_NX), Access::Exec, FaultKind::PageExec, PAGE_NX);
    fault_scenario("live::a_load_from_an_unmapped_address_is_a_page_read_fault_the_supervisor_answers", || { let _ = probe_read(UNMAPPED); }, Access::Read, FaultKind::PageRead, UNMAPPED);
    irq_scenario(freq);
    plic_scenario(freq);
    // ARCH-ARENA-1: building the next (idle) kernel closes the LAST scene: its use is checked against half of the arena before the slot is rebuilt.
    let _ = kernel();
    5
}
