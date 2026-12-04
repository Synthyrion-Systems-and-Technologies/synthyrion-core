// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP (HOST tests): the 8254's ONE-SHOT modes, as a tickless Linux uses them. Linux programs channel 0 once with control word 0x38 (mode 4, software-triggered strobe, lobyte/hibyte) and then, for
//! every next event, only writes a new count: the timer fires once, `ns_to_next_irq0` says when (so a HLT can be woken), and a spent one-shot does not fire again until reloaded. Mode 0 behaves the same.
//! Plant `PitPlant::OneShotIgnored`: the one-shot modes never fire; every test below turns RED.

use synthyrion_vmhost::bus::PortDevice;
use synthyrion_vmhost::pit::{Pit, PitPlant, PitPorts, PitWindow, PIT_HZ};
use std::cell::RefCell;
use std::rc::Rc;

fn setup(plant: PitPlant) -> (Rc<RefCell<Pit>>, PitPorts, PitPorts) {
    let pit = Rc::new(RefCell::new(Pit::new().with_plant(plant)));
    (pit.clone(), PitPorts::new(pit.clone(), PitWindow::Timer), PitPorts::new(pit, PitWindow::PortB))
}

fn program(t: &mut PitPorts, control: u8, count: u16) {
    t.port_write(0x43, 1, u32::from(control));
    t.port_write(0x40, 1, u32::from(count & 0xFF));
    t.port_write(0x40, 1, u32::from(count >> 8));
}

fn ns(clocks: u64) -> u64 {
    clocks * 1_000_000_000 / PIT_HZ + 1
}

fn run(plant: PitPlant, control: u8) -> Result<(), String> {
    let (pit, mut t, _) = setup(plant);
    program(&mut t, control, 1000);
    let next = pit.borrow().ns_to_next_irq0().ok_or("a loaded one-shot must say when it fires")?;
    if next < ns(990) || next > ns(1010) {
        return Err(format!("it fires in {next} ns, about 1000 clocks"));
    }
    pit.borrow_mut().advance(ns(999));
    if pit.borrow_mut().take_irq0() != 0 {
        return Err("it fired early".into());
    }
    pit.borrow_mut().advance(ns(2));
    if pit.borrow_mut().take_irq0() != 1 {
        return Err("it did not fire at the count".into());
    }
    pit.borrow_mut().advance(ns(5000));
    if pit.borrow_mut().take_irq0() != 0 || pit.borrow().ns_to_next_irq0().is_some() {
        return Err("a spent one-shot fired again".into());
    }
    // the next event: ONLY a new count is written (no control word), as Linux's pit_next_event does
    t.port_write(0x40, 1, 500);
    t.port_write(0x40, 1, 0);
    pit.borrow_mut().advance(ns(501));
    if pit.borrow_mut().take_irq0() != 1 {
        return Err("a reloaded one-shot did not fire".into());
    }
    Ok(())
}

#[test]
fn mode_4_the_strobe_linux_uses_for_oneshot_fires_once_per_load() {
    run(PitPlant::None, 0x38).unwrap();
}

#[test]
fn mode_0_terminal_count_fires_once_per_load() {
    run(PitPlant::None, 0x30).unwrap();
}

#[test]
fn the_oneshot_plant_is_caught() {
    assert!(run(PitPlant::OneShotIgnored, 0x38).is_err());
    assert!(run(PitPlant::OneShotIgnored, 0x30).is_err());
}

#[test]
fn the_periodic_mode_is_untouched_by_the_oneshot_plant() {
    // mode 2 (rate generator) still ticks under the plant: the plant removes ONLY the one-shot modes
    let (pit, mut t, _) = setup(PitPlant::OneShotIgnored);
    program(&mut t, 0x34, 1000);
    pit.borrow_mut().advance(ns(3000));
    assert!(pit.borrow_mut().take_irq0() >= 2);
}
