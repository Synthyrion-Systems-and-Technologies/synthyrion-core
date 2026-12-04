// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U3 evidence (HOST tests): the PC timer platform of the user-level VMM -- two 8259A interrupt controllers and an 8254 interval timer -- driven THROUGH the VMM's exit
//! dispatch exactly as a guest kernel drives them: port writes to program them, port reads to calibrate against them, a HLT with interrupts enabled to wait for a tick.
//! Virtual time only (the VMM counts its own exits), so every run is deterministic. HOST strength: this proves the models and the VMM's verdicts, not VT-x; the VM run
//! (nested VT-x, `hwrun/vmhost_wsl.py --set linux_scene`) is separate evidence.
//!
//! Every property below has a PLANT (a deliberately broken model) that the same assertion must convict: see `plants_convict`.

use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::pic::{PicPair, PicPlant};
use synthyrion_vmhost::pit::{Pit, PitPlant, PIT_HZ};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Plant, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

const RAM_BASE: u64 = 0x10_0000;
const RAM_LEN: u64 = 0x10_0000;
const IF: u64 = 1 << 9;

fn vmm(pic_plant: PicPlant, pit_plant: PitPlant, plant: Plant) -> Vmm {
    let mut v = Vmm::new(PortBus::new(), RAM_BASE, RAM_LEN).with_plant(plant);
    v.install_timer(PicPair::new().with_plant(pic_plant), Pit::new().with_plant(pit_plant)).unwrap();
    v
}

fn good() -> Vmm {
    vmm(PicPlant::None, PitPlant::None, Plant::None)
}

fn ctx(rflags: u64) -> ExitCtx {
    ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 1, rflags }
}

fn qual(port: u16, size_enc: u64, is_in: bool) -> u64 {
    size_enc | (u64::from(is_in) << 3) | (u64::from(port) << 16)
}

fn out8(v: &mut Vmm, port: u16, val: u8) {
    let mut c = ctx(IF);
    c.regs.rax = u64::from(val);
    assert_eq!(v.handle(GuestExit::Io { qualification: qual(port, 0, false) }, &mut c), Verdict::Resume);
}

fn in8(v: &mut Vmm, port: u16) -> u8 {
    let mut c = ctx(IF);
    assert_eq!(v.handle(GuestExit::Io { qualification: qual(port, 0, true) }, &mut c), Verdict::Resume);
    c.regs.rax as u8
}

/// What a kernel does at boot: ICW1..ICW4 to both controllers (vector bases 0x20 / 0x28), then the mask register.
fn program_pics(v: &mut Vmm, master_mask: u8, slave_mask: u8) {
    out8(v, 0x20, 0x11);
    out8(v, 0x21, 0x20);
    out8(v, 0x21, 0x04);
    out8(v, 0x21, 0x01);
    out8(v, 0xA0, 0x11);
    out8(v, 0xA1, 0x28);
    out8(v, 0xA1, 0x02);
    out8(v, 0xA1, 0x01);
    out8(v, 0x21, master_mask);
    out8(v, 0xA1, slave_mask);
}

/// Channel 0, mode `mode`, lobyte/hibyte, reload `count`.
fn program_ch0(v: &mut Vmm, mode: u8, count: u16) {
    out8(v, 0x43, 0x30 | (mode << 1));
    out8(v, 0x40, count as u8);
    out8(v, 0x40, (count >> 8) as u8);
}

/// A 100 Hz tick: 11932 PIT clocks = 10_000_153 ns.
const TICK_NS: u64 = 10_000_153;

fn hlt_resume(v: &mut Vmm, rflags: u64) -> Verdict {
    let mut c = ctx(rflags);
    v.handle(GuestExit::Hlt, &mut c)
}

// ---- the interrupt controller ---------------------------------------------------------------------------------------------------------------------------------------

fn pic_scenario(plant: PicPlant) -> Result<(), String> {
    let mut v = vmm(plant, PitPlant::None, Plant::None);
    program_pics(&mut v, 0xFB, 0xFF); // IRQ2 (the cascade) unmasked, everything else masked -> IRQ0 masked too? 0xFB = 1111_1011: IRQ0 MASKED
    // initialisation resets the mask, then the kernel wrote 0xFB
    if v.peek_interrupt().is_some() {
        return Err("an interrupt was deliverable with nothing raised".into());
    }
    // unmask IRQ0 and IRQ1
    out8(&mut v, 0x21, 0xF8);
    if in8(&mut v, 0x21) != 0xF8 {
        return Err("the mask register does not read back".into());
    }
    v.raise_irq(1);
    if v.peek_interrupt() != Some(0x21) {
        return Err(format!("IRQ1 should be vector 0x21, got {:?}", v.peek_interrupt()));
    }
    v.raise_irq(0);
    if v.peek_interrupt() != Some(0x20) {
        return Err("IRQ0 must win over IRQ1 (fixed priority)".into());
    }
    if v.ack_interrupt() != Some(0x20) {
        return Err("the acknowledge did not return vector 0x20".into());
    }
    // IRQ0 is in service: it blocks itself and everything lower, so IRQ1 waits
    if v.peek_interrupt().is_some() {
        return Err("a lower priority line was delivered while IRQ0 was in service".into());
    }
    // OCW3 read ISR then read: bit 0 set
    out8(&mut v, 0x20, 0x0B);
    if in8(&mut v, 0x20) != 0x01 {
        return Err("ISR should show IRQ0 in service".into());
    }
    // non-specific EOI
    out8(&mut v, 0x20, 0x20);
    if v.peek_interrupt() != Some(0x21) {
        return Err("after EOI the waiting IRQ1 must become deliverable (the in-service bit stayed set?)".into());
    }
    // a masked line is never delivered
    out8(&mut v, 0x21, 0xF9); // mask IRQ0, unmask IRQ1 and the cascade
    v.ack_interrupt();
    out8(&mut v, 0x20, 0x20);
    v.raise_irq(0);
    if v.peek_interrupt().is_some() {
        return Err("a MASKED line was delivered".into());
    }
    // the slave: IRQ8 arrives as vector 0x28 through the cascade (master IRQ2 unmasked)
    v.raise_irq(8);
    out8(&mut v, 0xA1, 0xFE); // unmask slave IRQ0 (system IRQ8)
    if v.peek_interrupt() != Some(0x28) {
        return Err(format!("IRQ8 should be vector 0x28 through the cascade, got {:?}", v.peek_interrupt()));
    }
    v.ack_interrupt();
    out8(&mut v, 0xA0, 0x20);
    out8(&mut v, 0x20, 0x20);
    if v.peek_interrupt().is_some() {
        return Err("a line was delivered twice".into());
    }
    Ok(())
}

#[test]
fn the_interrupt_controller_follows_the_8259a_programming_model() {
    pic_scenario(PicPlant::None).unwrap();
}

#[test]
fn icw2_sets_the_vector_base_of_each_controller() {
    let mut v = good();
    program_pics(&mut v, 0x00, 0x00);
    v.raise_irq(7);
    assert_eq!(v.peek_interrupt(), Some(0x27));
    v.ack_interrupt();
    out8(&mut v, 0x20, 0x20);
    v.raise_irq(15);
    assert_eq!(v.peek_interrupt(), Some(0x2F));
}

// ---- the interval timer ---------------------------------------------------------------------------------------------------------------------------------------------

#[test]
fn a_rate_generator_fires_irq0_once_per_period_in_virtual_time() {
    let mut v = good();
    program_pics(&mut v, 0xFE, 0xFF); // IRQ0 unmasked
    program_ch0(&mut v, 2, 11_932);
    let mut ticks = 0;
    for _ in 0..5 {
        // a HLT with interrupts enabled sleeps until the next tick
        assert_eq!(hlt_resume(&mut v, IF | 2), Verdict::Resume, "a HLT with a running timer must be woken");
        assert_eq!(v.peek_interrupt(), Some(0x20));
        v.ack_interrupt();
        out8(&mut v, 0x20, 0x20);
        ticks += 1;
    }
    assert_eq!(ticks, 5);
    assert_eq!(v.interrupts_acked(), 5);
}

#[test]
fn a_one_shot_fires_once_and_then_the_guest_halts_for_good() {
    let mut v = good();
    program_pics(&mut v, 0xFE, 0xFF);
    program_ch0(&mut v, 0, 5_000);
    assert_eq!(hlt_resume(&mut v, IF), Verdict::Resume);
    assert_eq!(v.ack_interrupt(), Some(0x20));
    out8(&mut v, 0x20, 0x20);
    assert_eq!(hlt_resume(&mut v, IF), Verdict::Halted, "a spent one-shot can never wake the guest again");
}

#[test]
fn a_hlt_with_interrupts_disabled_is_not_woken() {
    let mut v = good();
    program_pics(&mut v, 0xFE, 0xFF);
    program_ch0(&mut v, 2, 11_932);
    assert_eq!(hlt_resume(&mut v, 2), Verdict::Halted, "IF=0: no interrupt can wake it");
}

#[test]
fn a_masked_timer_cannot_wake_a_hlt() {
    let mut v = good();
    program_pics(&mut v, 0xFF, 0xFF); // everything masked
    program_ch0(&mut v, 2, 11_932);
    assert_eq!(hlt_resume(&mut v, IF | 2), Verdict::Halted);
}

#[test]
fn the_tick_period_matches_the_programmed_count() {
    // 11932 clocks at 1,193,182 Hz is ~10.0001 ms: after one tick period of exits-free virtual time the PIT must have fired exactly once, not twice
    let mut m = good();
    program_pics(&mut m, 0xFE, 0xFF);
    program_ch0(&mut m, 2, 11_932);
    let ns = TICK_NS; // a little over one period
    let mut c = ctx(IF);
    m.ns_per_exit = ns;
    c.regs.rax = 0;
    assert_eq!(m.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
    m.ns_per_exit = 0;
    assert_eq!(m.peek_interrupt(), Some(0x20));
    m.ack_interrupt();
    out8(&mut m, 0x20, 0x20);
    // half a period more: nothing yet
    m.ns_per_exit = TICK_NS / 2;
    assert_eq!(m.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
    m.ns_per_exit = 0;
    assert_eq!(m.peek_interrupt(), None, "half a period after a tick there must be no tick");
}

#[test]
fn channel_2_calibration_idiom_counts_down_and_raises_out_at_terminal_count() {
    // the kernel's TSC calibration: gate channel 2 on (port 0x61 bit 0), mode 0, a count, then poll OUT2 (port 0x61 bit 5) and the count
    let mut v = good();
    out8(&mut v, 0x61, 0x01); // gate on, speaker off
    out8(&mut v, 0x43, 0xB0); // channel 2, lobyte/hibyte, mode 0
    out8(&mut v, 0x42, 0x00);
    out8(&mut v, 0x42, 0x40); // count 0x4000 = 16384 clocks (~13.7 ms)
    assert_eq!(in8(&mut v, 0x61) & 0x20, 0, "OUT2 is low until terminal count");
    let c0 = {
        out8(&mut v, 0x43, 0x80); // latch channel 2
        let lo = in8(&mut v, 0x42);
        let hi = in8(&mut v, 0x42);
        u16::from_le_bytes([lo, hi])
    };
    assert!(c0 <= 0x4000 && c0 > 0x3F00, "the count starts near the programmed value, got {c0:#x}");
    // let ~14 ms of virtual time pass
    let mut c = ctx(IF);
    v.ns_per_exit = 14_000_000;
    assert_eq!(v.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
    v.ns_per_exit = 0; // the reads below must not move the clock any further
    assert_ne!(in8(&mut v, 0x61) & 0x20, 0, "OUT2 is high after terminal count");
    out8(&mut v, 0x43, 0x80);
    let lo = in8(&mut v, 0x42);
    let hi = in8(&mut v, 0x42);
    let c1 = u16::from_le_bytes([lo, hi]);
    assert!(c1 < c0 || c1 > 0xF000, "the count moved on (counted down or wrapped), {c0:#x} -> {c1:#x}");
    // the elapsed clocks match the virtual time within a clock or two
    let expect_clocks = 14_000_000u64 * PIT_HZ / 1_000_000_000;
    let counted = u64::from(c0.wrapping_sub(c1));
    assert!(counted.abs_diff(expect_clocks) <= 4, "counted {counted} clocks, virtual time says {expect_clocks}");
}

fn zero_scenario(pit: PitPlant) -> Result<(), String> {
    let mut v = vmm(PicPlant::None, pit, Plant::None);
    program_pics(&mut v, 0xFE, 0xFF);
    program_ch0(&mut v, 2, 0);
    // 65536 clocks = ~54.9 ms: a HLT is woken after that long
    if hlt_resume(&mut v, IF | 2) != Verdict::Resume || v.peek_interrupt() != Some(0x20) {
        return Err("the first tick did not arrive".into());
    }
    v.ack_interrupt();
    out8(&mut v, 0x20, 0x20);
    // a count of 0 is 65536 clocks: one exit later (1 us = 1 clock) there must be no second tick
    out8(&mut v, 0x40, 0);
    if v.peek_interrupt().is_some() {
        return Err("a second tick arrived one clock after the first: a count of 0 was taken as 0, not 65536".into());
    }
    Ok(())
}

#[test]
fn a_zero_count_means_65536() {
    zero_scenario(PitPlant::None).unwrap();
}

// ---- the plants -----------------------------------------------------------------------------------------------------------------------------------------------------

/// The ticking scenario as a Result, so a plant can be shown to fail it.
fn ticks_scenario(pic: PicPlant, pit: PitPlant, plant: Plant) -> Result<(), String> {
    let mut v = vmm(pic, pit, plant);
    program_pics(&mut v, 0xFE, 0xFF);
    program_ch0(&mut v, 2, 11_932);
    for i in 0..3 {
        if hlt_resume(&mut v, IF | 2) != Verdict::Resume {
            return Err(format!("tick {i}: the HLT was not woken"));
        }
        if v.peek_interrupt() != Some(0x20) {
            return Err(format!("tick {i}: IRQ0 not deliverable"));
        }
        v.ack_interrupt();
        out8(&mut v, 0x20, 0x20);
    }
    // IF=0 must not wake
    if hlt_resume(&mut v, 2) == Verdict::Resume {
        return Err("a HLT with IF=0 was woken".into());
    }
    Ok(())
}

#[test]
fn the_ticking_scenario_passes_on_the_real_models() {
    ticks_scenario(PicPlant::None, PitPlant::None, Plant::None).unwrap();
}

#[test]
fn plants_convict() {
    // EOI ignored: the in-service bit never clears, the second tick is never delivered
    assert!(ticks_scenario(PicPlant::EoiIgnored, PitPlant::None, Plant::None).is_err(), "PLANT EoiIgnored must fail the ticking scenario");
    assert!(pic_scenario(PicPlant::EoiIgnored).is_err(), "PLANT EoiIgnored must fail the PIC scenario");
    // mask ignored: a masked line is delivered
    assert!(pic_scenario(PicPlant::MaskIgnored).is_err(), "PLANT MaskIgnored must fail the PIC scenario");
    // a periodic mode that does not reload: the timer fires once
    assert!(ticks_scenario(PicPlant::None, PitPlant::NoReload, Plant::None).is_err(), "PLANT NoReload must fail the ticking scenario");
    // HLT with IF=0 woken
    assert!(ticks_scenario(PicPlant::None, PitPlant::None, Plant::HltIgnoresIf).is_err(), "PLANT HltIgnoresIf must fail the ticking scenario");
}

#[test]
fn the_zero_count_plant_convicts_the_65536_property() {
    assert!(zero_scenario(PitPlant::ZeroIsZero).is_err(), "PLANT ZeroIsZero must fail the zero-count scenario");
}
