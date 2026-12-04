// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U7b-2 evidence (HOST tests): the local APIC and I/O APIC models, driven through their register pages the way an OS drives them. Virtual time only. HOST strength.
//! Every property has a PLANT the same scenario must convict (`plants_convict`).

use synthyrion_vmhost::ioapic::{IoApic, Plant as IoPlant};
use synthyrion_vmhost::lapic::{Lapic, Plant as LPlant};

fn enabled(plant: LPlant) -> Lapic {
    let mut l = Lapic::new().with_plant(plant);
    l.write(0x0F0, 0x1FF); // software enable, spurious vector 0xFF
    l
}

fn lapic_priority(plant: LPlant) -> Result<(), String> {
    let mut l = enabled(plant);
    l.accept(0x41, false);
    if l.ack() != Some(0x41) {
        return Err("0x41 not delivered".into());
    }
    // in service: a LOWER class waits, a HIGHER class preempts
    l.accept(0x35, false);
    if l.peek().is_some() {
        return Err("a lower-priority vector was offered while 0x41 is in service".into());
    }
    l.accept(0x51, false);
    if l.peek() != Some(0x51) {
        return Err("a higher-priority vector did not preempt".into());
    }
    l.ack();
    // EOI retires the HIGHEST in-service vector (0x51), leaving 0x41
    l.write(0x0B0, 0);
    if l.take_eoi() != Some(0x51) {
        return Err("EOI did not retire the highest in-service vector".into());
    }
    if l.read(0x100 + 0x10 * 2) & (1 << 1) == 0 {
        return Err("0x41 should still be in service (ISR bit 0x41)".into());
    }
    // the task priority register blocks classes at or below it
    let mut t = enabled(plant);
    t.write(0x080, 0x60);
    t.accept(0x55, false);
    if t.peek().is_some() {
        return Err("TPR 0x60 did not block 0x55".into());
    }
    t.accept(0x71, false);
    if t.peek() != Some(0x71) {
        return Err("0x71 above TPR 0x60 was not offered".into());
    }
    Ok(())
}

fn lapic_enable(plant: LPlant) -> Result<(), String> {
    let mut l = Lapic::new().with_plant(plant);
    l.accept(0x40, false);
    if l.peek().is_some() {
        return Err("a software-disabled APIC delivered".into());
    }
    // the reset LVT entries are masked
    if l.read(0x320) & (1 << 16) == 0 {
        return Err("LVT timer not masked at reset".into());
    }
    l.write(0x0F0, 0x1FF);
    l.write(0x320, 0xEF); // unmasked one-shot
    l.write(0x0F0, 0xFF); // software-disable again
    if l.read(0x320) & (1 << 16) == 0 {
        return Err("software-disable did not mask the LVT".into());
    }
    Ok(())
}

fn lapic_timer(plant: LPlant) -> Result<(), String> {
    // divide-by-1 (register value 0xB): one tick = 10 ns; count 100 -> fires at 1000 ns
    let mut l = enabled(plant);
    l.write(0x3E0, 0xB);
    l.write(0x320, 0xEF); // vector 0xEF, unmasked, one-shot
    l.write(0x380, 100);
    if l.next_timer_ns() != Some(1000) {
        return Err(format!("next_timer_ns = {:?}", l.next_timer_ns()));
    }
    l.advance(999);
    if l.peek().is_some() || l.read(0x390) != 1 {
        return Err(format!("fired early or wrong current count {}", l.read(0x390)));
    }
    l.advance(1);
    if l.ack() != Some(0xEF) {
        return Err("the one-shot did not deliver at expiry".into());
    }
    l.write(0x0B0, 0);
    l.advance(5000);
    if l.peek().is_some() || l.timer_fired != 1 {
        return Err(format!("a one-shot fired {} times", l.timer_fired));
    }
    // periodic: three periods = three firings
    let mut p = enabled(plant);
    p.write(0x3E0, 0xB);
    p.write(0x320, 0xEF | (1 << 17));
    p.write(0x380, 100);
    p.advance(3000);
    if p.timer_fired != 3 {
        return Err(format!("periodic fired {} times in 3 periods", p.timer_fired));
    }
    // divide-by-16 (register value 3) stretches the tick: 100 ticks = 16000 ns
    let mut d = enabled(plant);
    d.write(0x3E0, 0x3);
    d.write(0x320, 0xEF);
    d.write(0x380, 100);
    if d.next_timer_ns() != Some(16_000) {
        return Err("divide-by-16 period wrong".into());
    }
    // a masked timer counts but delivers nothing
    let mut m = enabled(plant);
    m.write(0x3E0, 0xB);
    m.write(0x320, 0xEF | (1 << 16));
    m.write(0x380, 10);
    m.advance(1000);
    if m.peek().is_some() {
        return Err("a masked timer delivered".into());
    }
    Ok(())
}

#[test]
fn the_local_apic_orders_interrupts_by_priority_and_retires_them_by_eoi() {
    lapic_priority(LPlant::None).unwrap();
}

#[test]
fn a_disabled_local_apic_is_inert_and_its_lvt_resets_masked() {
    lapic_enable(LPlant::None).unwrap();
}

#[test]
fn the_local_apic_timer_counts_down_in_virtual_time() {
    lapic_timer(LPlant::None).unwrap();
}

#[test]
fn illegal_vectors_and_the_self_ipi() {
    let mut l = enabled(LPlant::None);
    l.accept(0x05, false);
    assert!(l.peek().is_none());
    assert_ne!(l.read(0x280) & (1 << 6), 0, "ESR illegal-vector bit");
    l.write(0x280, 0);
    assert_eq!(l.read(0x280), 0);
    // self-IPI shorthand (bits 19:18 = 1), fixed mode
    l.write(0x300, (1 << 18) | 0x40);
    assert_eq!(l.peek(), Some(0x40));
    // an IPI to another CPU is counted and dropped (one processor)
    l.write(0x310, 1 << 24);
    l.write(0x300, 0x41);
    assert_eq!(l.ipis_dropped, 1);
    assert_eq!(l.peek(), Some(0x40));
}

#[test]
fn virtual_wire_is_lint0_unmasked_in_extint_mode() {
    let mut l = enabled(LPlant::None);
    assert!(!l.lint0_extint());
    l.write(0x350, 0x700); // ExtINT, unmasked
    assert!(l.lint0_extint());
    l.write(0x350, 0x700 | (1 << 16));
    assert!(!l.lint0_extint());
}

// ---- the I/O APIC ----

fn program(io: &mut IoApic, pin: u32, low: u32) {
    io.write(0x00, 0x10 + 2 * pin);
    io.write(0x10, low);
    io.write(0x00, 0x11 + 2 * pin);
    io.write(0x10, 0);
}

fn ioapic_scenario(plant: IoPlant) -> Result<(), String> {
    let mut io = IoApic::new().with_plant(plant);
    io.write(0x00, 1);
    if io.read(0x10) != 0x0017_0011 {
        return Err(format!("version register {:#x}", io.read(0x10)));
    }
    // a MASKED entry with a vector delivers nothing
    program(&mut io, 6, 0x36 | (1 << 16));
    if io.set_line(6, true).is_some() {
        return Err("a masked entry delivered".into());
    }
    io.set_line(6, false);
    // edge: vector 0x34, unmasked
    program(&mut io, 4, 0x34);
    if io.set_line(4, true) != Some(0x34) {
        return Err("the rising edge did not deliver 0x34".into());
    }
    if io.set_line(4, true).is_some() {
        return Err("a held line delivered twice".into());
    }
    io.set_line(4, false);
    if io.set_line(4, true) != Some(0x34) {
        return Err("the second edge did not deliver".into());
    }
    io.set_line(4, false);
    // level: vector 0x40, level-triggered
    program(&mut io, 9, 0x40 | (1 << 15));
    if io.set_line(9, true) != Some(0x40) {
        return Err("level assert did not deliver".into());
    }
    // the same pin raising again before EOI must not re-deliver (remote IRR)
    if io.set_line(9, true).is_some() {
        return Err("a level entry delivered again before EOI (remote IRR ignored)".into());
    }
    // EOI with the line still asserted: delivers again
    if io.eoi(0x40) != Some(0x40) {
        return Err("EOI with the line still high did not re-deliver (or the EOI was lost)".into());
    }
    // line drops, EOI: nothing more
    io.set_line(9, false);
    if io.eoi(0x40).is_some() {
        return Err("EOI with the line low delivered".into());
    }
    // active-low pin: asserted by driving LOW
    program(&mut io, 11, 0x50 | (1 << 15) | (1 << 13));
    if io.set_line(11, true).is_some() {
        return Err("an active-low pin delivered on a high level".into());
    }
    if io.set_line(11, false) != Some(0x50) {
        return Err("an active-low pin did not deliver on a low level".into());
    }
    // remote IRR (bit 14) is read-only through the window
    io.write(0x00, 0x10 + 2 * 11);
    let before = io.read(0x10);
    io.write(0x10, before & !(1 << 14));
    if io.read(0x10) & (1 << 14) == 0 {
        return Err("the guest cleared the read-only remote IRR".into());
    }
    Ok(())
}

#[test]
fn the_io_apic_delivers_edges_and_levels_through_its_redirection_table() {
    ioapic_scenario(IoPlant::None).unwrap();
}

#[test]
fn plants_convict() {
    for p in [LPlant::EoiClearsLowest, LPlant::IgnoreTpr] {
        assert!(lapic_priority(p).is_err(), "{p:?} must be convicted by the priority scenario");
    }
    assert!(lapic_enable(LPlant::DisabledStillDelivers).is_err(), "a disabled APIC that delivers must be convicted");
    for p in [LPlant::TimerIgnoresMask, LPlant::OneShotReloads] {
        assert!(lapic_timer(p).is_err(), "{p:?} must be convicted by the timer scenario");
    }
    for p in [IoPlant::IgnoreMask, IoPlant::IgnoreRemoteIrr, IoPlant::EoiLost, IoPlant::IgnorePolarity] {
        assert!(ioapic_scenario(p).is_err(), "{p:?} must be convicted by the I/O APIC scenario");
    }
}
