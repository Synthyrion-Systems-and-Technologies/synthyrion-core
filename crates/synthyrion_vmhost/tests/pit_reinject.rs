// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP (HOST tests): the PIT's tick is never lost. Ticks that pass while the previous one is still undelivered are counted and delivered ONE AT A TIME as each is taken and EOI'd (KVM's PIT
//! "reinject" policy), so a guest counting ticks (jiffies) keeps pace with its TSC however long the host kept a CPU out of its interrupt window. Without it a stretch of virtual time that holds
//! five PIT periods raises ONE interrupt; the clocksource watchdog then sees the TSC run ahead of jiffies and marks it unstable. Plant `Plant::PitDropsCoalesced` = the old coalescing.

use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::pic::PicPair;
use synthyrion_vmhost::pit::{Pit, PIT_HZ};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Plant, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

const IF: u64 = 1 << 9;

fn out8(v: &mut Vmm, port: u16, val: u8) {
    let mut c = ExitCtx { regs: GuestRegs { rax: u64::from(val), ..GuestRegs::default() }, rip: 0x1000, instr_len: 1, rflags: IF };
    let q = (u64::from(port) << 16) | 0;
    assert_eq!(v.handle(GuestExit::Io { qualification: q }, &mut c), Verdict::Resume);
}

fn machine(reinject: bool, plant: Plant) -> Vmm {
    let mut v = Vmm::new(PortBus::new(), 0x10_0000, 0x10_0000).with_plant(plant);
    if reinject {
        v = v.with_pit_reinject();
    }
    v.install_timer(PicPair::new(), Pit::new()).unwrap();
    // ICW1..ICW4 on both chips (bases 0x20 / 0x28), everything unmasked
    for (cmd, data, base, wiring) in [(0x20u16, 0x21u16, 0x20u8, 0x04u8), (0xA0, 0xA1, 0x28, 0x02)] {
        out8(&mut v, cmd, 0x11);
        out8(&mut v, data, base);
        out8(&mut v, data, wiring);
        out8(&mut v, data, 0x01);
        out8(&mut v, data, 0x00);
    }
    // channel 0: mode 2 (rate generator), lobyte/hibyte, a period of 1000 PIT clocks
    out8(&mut v, 0x43, 0x34);
    out8(&mut v, 0x40, (1000 & 0xFF) as u8);
    out8(&mut v, 0x40, (1000 >> 8) as u8);
    v
}

/// Let `periods` PIT periods pass in ONE step, then take every tick the machine will give, EOI-ing each. Returns how many ticks the CPU took.
fn ticks_taken(mut v: Vmm, periods: u64) -> u64 {
    let ns = periods * 1000 * 1_000_000_000 / PIT_HZ + 1000;
    v.advance_time(ns);
    let mut n = 0;
    while v.peek_interrupt().is_some() && n < 100 {
        assert!(v.ack_interrupt().is_some());
        n += 1;
        out8(&mut v, 0x20, 0x20); // EOI
    }
    n
}

#[test]
fn five_periods_in_one_step_deliver_five_ticks() {
    assert_eq!(ticks_taken(machine(true, Plant::None), 5), 5);
}

#[test]
fn without_reinject_the_five_coalesce_into_one_as_before() {
    assert_eq!(ticks_taken(machine(false, Plant::None), 5), 1);
}

#[test]
fn the_backlog_is_bounded_so_a_masked_timer_does_not_make_a_storm() {
    let mut v = machine(true, Plant::None);
    out8(&mut v, 0x21, 0x01); // mask IRQ0
    let ns = 5000u64 * 1000 * 1_000_000_000 / PIT_HZ;
    v.advance_time(ns);
    out8(&mut v, 0x21, 0x00); // unmask
    v.advance_time(1000);
    let mut n = 0;
    while v.peek_interrupt().is_some() && n < 2000 {
        v.ack_interrupt();
        out8(&mut v, 0x20, 0x20);
        n += 1;
    }
    assert!(n <= 2, "a timer that was masked does not replay its masked time as a burst; got {n}");
}

#[test]
fn the_coalescing_plant_is_caught() {
    assert!(ticks_taken(machine(true, Plant::PitDropsCoalesced), 5) < 5, "the plant drops coalesced ticks");
}
