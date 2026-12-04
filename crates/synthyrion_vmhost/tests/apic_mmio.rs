// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U7b-3 evidence (HOST tests): the APIC pages as the VMM serves them -- an EPT violation on 0xFEE00000 / 0xFEC00000, the instruction supplied by the driver, decoded
//! (synthyrion_vmhost::x86dec), executed against the local APIC / I/O APIC models, RIP advanced by the DECODED length -- and the interrupt routing between the 8254, the 8259A, the
//! I/O APIC and the local APIC. HOST strength; the VM run is `hwrun/vmhost_wsl.py --set linux_scene`. Plants: see `plants_convict`.

use synthyrion_vmhost::apic_platform::{ApicPlatform, Plant as APlant};
use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::ioapic::IoApic;
use synthyrion_vmhost::lapic::Lapic;
use synthyrion_vmhost::pic::PicPair;
use synthyrion_vmhost::pit::Pit;
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Plant, StopReason, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

const LAPIC: u64 = 0xFEE0_0000;
const IOAPIC: u64 = 0xFEC0_0000;

fn vmm(aplant: APlant, plant: Plant) -> Vmm {
    let mut v = Vmm::new(PortBus::new(), 0, 0x800_0000).with_cpu(synthyrion_vmhost::vmm::CpuModel::Generic64).with_plant(plant);
    v.install_timer(PicPair::new(), Pit::new()).unwrap();
    v.install_apic(ApicPlatform::new(Lapic::new(), IoApic::new()).with_plant(aplant));
    v
}

fn ctx(rax: u64) -> ExitCtx {
    // instr_len deliberately WRONG (an EPT violation does not define it): the VMM must use the decoded length
    ExitCtx { regs: GuestRegs { rax, ..GuestRegs::default() }, rip: 0xFFFF_FFFF_8100_0000, instr_len: 0x3F, rflags: 0x200 }
}

/// `mov [mem], eax` (89 06) at `gpa` with EAX = `val`.
fn store(v: &mut Vmm, gpa: u64, val: u32) -> Verdict {
    v.set_insn(&[0x89, 0x06, 0x90, 0x90]);
    let mut c = ctx(u64::from(val));
    let r = v.handle(GuestExit::EptViolation { gpa, write: true }, &mut c);
    assert_eq!(c.rip, 0xFFFF_FFFF_8100_0002, "RIP must advance by the decoded length (2), not the exit's");
    r
}

/// `mov eax, [mem]` (8B 06) from `gpa`; returns the loaded value.
fn load(v: &mut Vmm, gpa: u64) -> u32 {
    v.set_insn(&[0x8B, 0x06, 0x90]);
    let mut c = ctx(0xFFFF_FFFF_FFFF_FFFF);
    assert_eq!(v.handle(GuestExit::EptViolation { gpa, write: false }, &mut c), Verdict::Resume);
    assert_eq!(c.regs.rax >> 32, 0, "a 32-bit load zero-extends");
    c.regs.rax as u32
}

fn io_write(v: &mut Vmm, reg: u32, val: u32) {
    assert_eq!(store(v, IOAPIC, reg), Verdict::Resume);
    assert_eq!(store(v, IOAPIC + 0x10, val), Verdict::Resume);
}

fn program_pin(v: &mut Vmm, pin: u32, low: u32) {
    io_write(v, 0x10 + 2 * pin, low);
    io_write(v, 0x11 + 2 * pin, 0);
}

fn enable_lapic(v: &mut Vmm) {
    assert_eq!(store(v, LAPIC + 0xF0, 0x1FF), Verdict::Resume);
}

fn timer_irq_scenario(aplant: APlant, plant: Plant) -> Result<(), String> {
    let mut v = vmm(aplant, plant);
    if load(&mut v, LAPIC + 0x30) != 0x0005_0014 {
        return Err("LAPIC version register wrong".into());
    }
    // the 8254 channel 0 as a rate generator, count 0x0400
    for (port, val) in [(0x43u16, 0x34u8), (0x40, 0x00), (0x40, 0x04)] {
        let mut c = ExitCtx { regs: GuestRegs { rax: u64::from(val), ..GuestRegs::default() }, rip: 0x1000, instr_len: 1, rflags: 0x200 };
        if v.handle(GuestExit::Io { qualification: (u64::from(port) << 16) }, &mut c) != Verdict::Resume {
            return Err("pit programming refused".into());
        }
    }
    // APIC OFF: the tick goes to the 8259A (master vector base is its reset state, 0x08, until the guest programs it)
    v.advance_time(2_000_000);
    if v.apic().unwrap().peek().is_some() {
        return Err("the local APIC saw an interrupt while software-disabled".into());
    }
    if v.peek_interrupt().is_none() {
        return Err("with the APIC off the tick did not reach the 8259A".into());
    }
    v.ack_interrupt();
    // APIC ON, IOAPIC pin 2 (IRQ0's GSI, via the MADT override) -> vector 0x30
    enable_lapic(&mut v);
    program_pin(&mut v, 2, 0x30);
    v.advance_time(2_000_000);
    if v.peek_interrupt() != Some(0x30) {
        return Err(format!("the tick did not arrive as vector 0x30 through the I/O APIC (got {:?})", v.peek_interrupt()));
    }
    if v.ack_interrupt() != Some(0x30) {
        return Err("ack".into());
    }
    // EOI through the register page retires it
    store(&mut v, LAPIC + 0xB0, 0);
    if v.apic().unwrap().lapic.read(0x100 + 0x10) & (1 << 16) != 0 {
        return Err("EOI left vector 0x30 in service".into());
    }
    Ok(())
}

#[test]
fn register_pages_are_served_from_the_decoded_instruction() {
    let mut v = vmm(APlant::None, Plant::None);
    assert_eq!(load(&mut v, LAPIC + 0x30), 0x0005_0014);
    enable_lapic(&mut v);
    assert!(v.apic().unwrap().lapic.enabled());
    // the IOAPIC window
    assert_eq!(store(&mut v, IOAPIC, 1), Verdict::Resume);
    assert_eq!(load(&mut v, IOAPIC + 0x10), 0x0017_0011);
    assert_eq!(v.mmio_accesses, 4);
    // CPUID leaf 1 now advertises the APIC; IA32_APIC_BASE reads back enabled at 0xFEE00000
    let mut c = ctx(1);
    c.regs.rcx = 0;
    assert_eq!(v.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
    assert_ne!(c.regs.rdx & (1 << 9), 0);
    let mut c = ctx(0);
    c.regs.rcx = 0x1B;
    v.handle(GuestExit::Msr { write: false }, &mut c);
    assert_eq!(c.regs.rax & 0xFFFF_F000, 0xFEE0_0000);
}

#[test]
fn an_undecodable_or_unsupplied_instruction_stops_the_guest_by_name() {
    let mut v = vmm(APlant::None, Plant::None);
    v.set_insn(&[0xF3, 0xA5]); // rep movsd
    let mut c = ctx(0);
    assert_eq!(v.handle(GuestExit::EptViolation { gpa: LAPIC + 0xF0, write: true }, &mut c), Verdict::Stop(StopReason::BadMmio(LAPIC + 0xF0)));
    // a wild address that is no device is still a wild gpa
    let mut c = ctx(0);
    assert_eq!(v.handle(GuestExit::EptViolation { gpa: 0xE000_0000, write: false }, &mut c), Verdict::Stop(StopReason::WildGpa(0xE000_0000)));
}

#[test]
fn the_timer_tick_follows_the_8259a_until_the_guest_switches_to_the_io_apic() {
    timer_irq_scenario(APlant::None, Plant::None).unwrap();
}

#[test]
fn a_level_entry_redelivers_after_eoi_only_while_the_line_is_asserted() {
    let mut v = vmm(APlant::None, Plant::None);
    enable_lapic(&mut v);
    // pin 5, level, vector 0x45
    program_pin(&mut v, 5, 0x45 | (1 << 15));
    v.raise_irq(5);
    assert_eq!(v.ack_interrupt(), Some(0x45));
    // a second pulse before EOI: the remote IRR holds it back
    v.raise_irq(5);
    assert_eq!(v.peek_interrupt(), None);
    store(&mut v, LAPIC + 0xB0, 0);
    // the pulsed line is low again, so EOI does not re-deliver
    assert_eq!(v.peek_interrupt(), None);
    // and a fresh pulse delivers again
    v.raise_irq(5);
    assert_eq!(v.peek_interrupt(), Some(0x45));
}

#[test]
fn the_local_apic_timer_wakes_a_halted_guest_through_mmio_programming() {
    let mut v = vmm(APlant::None, Plant::None);
    enable_lapic(&mut v);
    store(&mut v, LAPIC + 0x3E0, 0xB); // divide by 1
    store(&mut v, LAPIC + 0x320, 0xEF); // one-shot, vector 0xEF
    store(&mut v, LAPIC + 0x380, 1000); // 10 us
    let mut c = ctx(0);
    c.rflags = 0x200;
    assert_eq!(v.handle(GuestExit::Hlt, &mut c), Verdict::Resume, "the LAPIC timer must wake a HLT with IF=1");
    assert_eq!(v.peek_interrupt(), Some(0xEF));
    // IF=0: the same HLT ends the run
    let mut v2 = vmm(APlant::None, Plant::None);
    let mut c2 = ctx(0);
    c2.rflags = 0;
    assert_eq!(v2.handle(GuestExit::Hlt, &mut c2), Verdict::Halted);
}

#[test]
fn plants_convict() {
    // RIP advanced by the exit's length: the store helper's own assertion convicts it
    let r = std::panic::catch_unwind(|| {
        let mut v = vmm(APlant::None, Plant::MmioUsesExitLength);
        store(&mut v, LAPIC + 0xF0, 0x1FF);
    });
    assert!(r.is_err(), "MmioUsesExitLength must be convicted");
    // IRQ0 not overridden to GSI 2: the programmed pin 2 never sees the tick
    assert!(timer_irq_scenario(APlant::Irq0NotOverridden, Plant::None).is_err(), "Irq0NotOverridden must be convicted");
    // no EOI broadcast: the level entry stays blocked forever
    let r = std::panic::catch_unwind(|| {
        let mut v = vmm(APlant::NoEoiBroadcast, Plant::None);
        enable_lapic(&mut v);
        program_pin(&mut v, 5, 0x45 | (1 << 15));
        v.raise_irq(5);
        v.ack_interrupt();
        store(&mut v, LAPIC + 0xB0, 0);
        v.raise_irq(5);
        assert_eq!(v.peek_interrupt(), Some(0x45), "a fresh pulse after EOI must deliver");
    });
    assert!(r.is_err(), "NoEoiBroadcast must be convicted");
}
