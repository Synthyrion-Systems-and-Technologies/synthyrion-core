// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a SMP phase 2c (HOST tests): what the VMM does per processor while two VCPUs run. (1) The vector a CPU is handed comes from ITS OWN local APIC (`peek`/`ack` follow `set_cpu`).
//! (2) The VMM's interrupt entry points do the same, and the 8259A / I/O APIC feed only the BSP. (3) CPUID leaf 1 reports the initial APIC id of the CPU that asked.
//! Plants: `apic_platform::Plant::PeekBspOnly` turns (1) and (2) RED; `vmm::Plant::CpuidIdIsZero` turns (3) RED.

use synthyrion_vmhost::apic_platform::{ApicPlatform, Plant as PPlant};
use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::ioapic::IoApic;
use synthyrion_vmhost::lapic::Lapic;
use synthyrion_vmhost::vmm::{CpuModel, ExitCtx, GuestExit, Plant as VPlant, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

const LAPIC: u64 = 0xFEE0_0000;

fn platform(plant: PPlant) -> ApicPlatform {
    ApicPlatform::new(Lapic::new(), IoApic::new()).with_cpus(2).with_plant(plant)
}

/// CPU `cpu` software-enables its local APIC; then CPU 0 sends a FIXED IPI with `vector` to apic id 1.
fn ipi_to_ap(p: &mut ApicPlatform, vector: u8) {
    for c in [0, 1] {
        p.set_cpu(c);
        p.write(LAPIC + 0xF0, 4, 0x1FF);
    }
    p.set_cpu(0);
    p.write(LAPIC + 0x310, 4, 1 << 24);
    p.write(LAPIC + 0x300, 4, u64::from(vector));
}

#[test]
fn each_cpu_is_handed_the_vector_of_its_own_local_apic() {
    let mut p = platform(PPlant::None);
    ipi_to_ap(&mut p, 0xEC);
    p.set_cpu(1);
    assert_eq!(p.peek(), Some(0xEC), "the AP sees the IPI sent to it");
    p.set_cpu(0);
    assert_eq!(p.peek(), None, "the BSP does not");
    p.set_cpu(1);
    assert_eq!(p.ack(), Some(0xEC), "taking the vector empties the AP's IRR");
    assert_eq!(p.peek(), None);
    p.set_cpu(0);
    assert_eq!(p.ack(), None, "and the BSP had nothing to take");
}

#[test]
fn the_vmm_hands_an_ap_only_what_its_own_apic_holds() {
    let mut p = platform(PPlant::None);
    ipi_to_ap(&mut p, 0xED);
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000);
    v.install_apic(p);
    v.set_cpu(1);
    assert_eq!(v.peek_interrupt(), Some(0xED));
    v.set_cpu(0);
    assert_eq!(v.peek_interrupt(), None, "the BSP is not handed the AP's vector");
    v.set_cpu(1);
    assert_eq!(v.ack_interrupt(), Some(0xED));
    assert_eq!(v.peek_interrupt(), None);
}

#[test]
fn cpuid_leaf_1_names_the_cpu_that_asked() {
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000).with_cpu(CpuModel::Generic64);
    v.install_apic(platform(PPlant::None));
    for cpu in [0usize, 1] {
        v.set_cpu(cpu);
        let mut c = ExitCtx { regs: GuestRegs { rax: 1, ..GuestRegs::default() }, rip: 0x1000, instr_len: 2, rflags: 0x200 };
        assert_eq!(v.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
        assert_eq!((c.regs.rbx >> 24) & 0xFF, cpu as u64, "initial APIC id in EBX[31:24] of CPU {cpu}");
        assert_ne!(c.regs.rdx & (1 << 9), 0, "the local APIC bit is set on CPU {cpu}");
    }
}

#[test]
fn the_plants_are_caught() {
    // PeekBspOnly: the AP is handed nothing, the BSP is handed the AP's vector
    let mut p = platform(PPlant::PeekBspOnly);
    ipi_to_ap(&mut p, 0xEC);
    p.set_cpu(1);
    assert_ne!(p.peek(), Some(0xEC), "the plant hides the AP's own vector");
    // CpuidIdIsZero: both CPUs report id 0
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000).with_cpu(CpuModel::Generic64).with_plant(VPlant::CpuidIdIsZero);
    v.install_apic(platform(PPlant::None));
    v.set_cpu(1);
    let mut c = ExitCtx { regs: GuestRegs { rax: 1, ..GuestRegs::default() }, rip: 0x1000, instr_len: 2, rflags: 0x200 };
    v.handle(GuestExit::Cpuid, &mut c);
    assert_eq!((c.regs.rbx >> 24) & 0xFF, 0, "the plant reports id 0 on the AP");
}

const IOAPIC: u64 = 0xFEC0_0000;

/// Program redirection entry `pin` (low dword `lo`, destination in the high dword's top byte).
fn program(p: &mut ApicPlatform, pin: u32, lo: u32, dest: u8) {
    p.write(IOAPIC, 4, u64::from(0x10 + 2 * pin));
    p.write(IOAPIC + 0x10, 4, u64::from(lo));
    p.write(IOAPIC, 4, u64::from(0x11 + 2 * pin));
    p.write(IOAPIC + 0x10, 4, u64::from(u32::from(dest) << 24));
}

#[test]
fn an_ioapic_interrupt_goes_to_the_cpu_its_entry_names() {
    let mut p = platform(PPlant::None);
    for c in [0, 1] {
        p.set_cpu(c);
        p.write(LAPIC + 0xF0, 4, 0x1FF);
    }
    program(&mut p, 11, 0x41, 1); // physical destination: APIC id 1, fixed, edge
    assert!(p.route_isa(11));
    assert_eq!(p.peek_cpu(1), Some(0x41), "the AP is handed the interrupt its entry names");
    assert_eq!(p.peek_cpu(0), None, "the BSP is not");
    program(&mut p, 10, 0x42, 0); // destination APIC id 0
    assert!(p.route_isa(10));
    assert_eq!(p.peek_cpu(0), Some(0x42));
    // logical destination, flat model: CPU 1's LDR bit
    p.set_cpu(1);
    p.write(LAPIC + 0xE0, 4, 0xFFFF_FFFF);
    p.write(LAPIC + 0xD0, 4, 0x02 << 24);
    program(&mut p, 9, 0x43 | (1 << 11), 0x02);
    assert!(p.route_isa(9));
    assert_eq!(p.peek_cpu(1), Some(0x43), "a logical destination reaches the CPU whose LDR matches");
}

#[test]
fn with_one_cpu_every_ioapic_interrupt_still_goes_to_it() {
    let mut p = ApicPlatform::new(Lapic::new(), IoApic::new());
    p.write(LAPIC + 0xF0, 4, 0x1FF);
    program(&mut p, 11, 0x41, 5); // a destination the machine has no CPU for
    assert!(p.route_isa(11));
    assert_eq!(p.peek_cpu(0), Some(0x41));
}

#[test]
fn the_ioapic_plant_is_caught() {
    let mut p = platform(PPlant::IoapicBspOnly);
    for c in [0, 1] {
        p.set_cpu(c);
        p.write(LAPIC + 0xF0, 4, 0x1FF);
    }
    program(&mut p, 11, 0x41, 1);
    assert!(p.route_isa(11));
    assert_eq!(p.peek_cpu(0), Some(0x41), "the plant sends it to the BSP");
    assert_eq!(p.peek_cpu(1), None);
}

// ---- F27a SMP TSC: the guest learns its TSC frequency from CPUID, not from calibration ----

use synthyrion_vmhost::vmm::{GUEST_CRYSTAL_KHZ, GUEST_TSC_KHZ};

fn cpuid(v: &mut Vmm, leaf: u32) -> [u32; 4] {
    let mut c = ExitCtx { regs: GuestRegs { rax: u64::from(leaf), ..GuestRegs::default() }, rip: 0x1000, instr_len: 2, rflags: 0x200 };
    assert_eq!(v.handle(GuestExit::Cpuid, &mut c), Verdict::Resume);
    [c.regs.rax as u32, c.regs.rbx as u32, c.regs.rcx as u32, c.regs.rdx as u32]
}

#[test]
fn a_virtual_tsc_is_published_in_cpuid_the_way_real_hypervisors_do() {
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000).with_cpu(CpuModel::Generic64).with_virtual_tsc();
    assert!(cpuid(&mut v, 0)[0] >= 0x16, "leaf 0x15 and 0x16 exist");
    let l15 = cpuid(&mut v, 0x15);
    // TSC = crystal Hz * numerator / denominator
    assert_eq!(u64::from(l15[2]) * u64::from(l15[1]) / u64::from(l15[0]) / 1000, GUEST_TSC_KHZ, "CPUID 15H gives the TSC frequency");
    assert_eq!(u64::from(l15[2]) / 1000, GUEST_CRYSTAL_KHZ);
    assert_eq!(cpuid(&mut v, 0x16)[0], (GUEST_TSC_KHZ / 1000) as u32, "CPUID 16H base MHz");
    assert_eq!(cpuid(&mut v, 0x4000_0010)[0], GUEST_TSC_KHZ as u32, "the hypervisor timing leaf: TSC kHz");
    assert!(cpuid(&mut v, 0x4000_0000)[0] >= 0x4000_0010);
    assert_ne!(cpuid(&mut v, 0x8000_0007)[3] & (1 << 8), 0, "invariant TSC");
}

#[test]
fn a_real_tsc_publishes_nothing_so_the_one_cpu_scene_is_unchanged() {
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000).with_cpu(CpuModel::Generic64);
    assert_eq!(cpuid(&mut v, 0)[0], 7);
    assert_eq!(cpuid(&mut v, 0x15), [0; 4]);
    assert_eq!(cpuid(&mut v, 0x8000_0007), [0; 4]);
}

#[test]
fn the_tsc_leaf_plant_is_caught() {
    let mut v = Vmm::new(PortBus::new(), 0, 0x10_0000).with_cpu(CpuModel::Generic64).with_virtual_tsc().with_plant(VPlant::CpuidNoTscLeaves);
    assert_eq!(cpuid(&mut v, 0x15), [0; 4], "the plant withholds the frequency: the guest must calibrate");
    assert_eq!(cpuid(&mut v, 0x8000_0007)[3] & (1 << 8), 0);
}
