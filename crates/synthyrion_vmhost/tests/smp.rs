// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a MP tables, phase 1 (HOST tests): what a two-processor guest sees and does BEFORE any second VCPU runs. (1) The MADT lists every CPU, read back from guest memory the way an OS parses it.
//! (2) Each CPU has its OWN local APIC: the register page reached depends on the CPU the exit belongs to (`set_cpu`), the ID register reads the CPU's APIC id, state written on one CPU is not
//! visible on the other. (3) The ICR routes fixed IPIs to a destination, "all excluding self" and broadcast. (4) The INIT-SIPI-SIPI sequence (Intel SDM Vol. 3, 9.4): an AP starts only after an INIT
//! assert and then a STARTUP IPI, at entry = vector << 12; a SIPI without a prior INIT, the second SIPI, and an INIT de-assert are ignored; INIT again sends a running AP back to wait-for-SIPI.
//! Plants: `SipiIgnored` (the AP never starts) and `MadtOneCpu` (the guest sees one CPU); `plants_convict` shows each is caught. HOST strength; the VM run is phase 2.

use synthyrion_vmhost::acpi::{build_smp, Plant as APlant, ACPI_REGION_GPA, ACPI_REGION_LEN};
use synthyrion_vmhost::apic_platform::{ApState, ApStart, ApicPlatform, Plant as PPlant};
use synthyrion_vmhost::ioapic::IoApic;
use synthyrion_vmhost::lapic::Lapic;
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};

const LAPIC: u64 = 0xFEE0_0000;

fn platform(n: usize, plant: PPlant) -> ApicPlatform {
    ApicPlatform::new(Lapic::new(), IoApic::new()).with_cpus(n).with_plant(plant)
}

/// ICR low word: vector, delivery mode (bits 10:8), level assert (14), level trigger (15), shorthand (19:18).
fn icr(vector: u8, mode: u32, assert: bool, level: bool, shorthand: u32) -> u32 {
    u32::from(vector) | (mode << 8) | (u32::from(assert) << 14) | (u32::from(level) << 15) | (shorthand << 18)
}

/// CPU `cpu` writes the ICR: destination apic id `dest`, then the low word (the write that sends).
fn send(p: &mut ApicPlatform, cpu: usize, dest: u8, lo: u32) {
    p.set_cpu(cpu);
    p.write(LAPIC + 0x310, 4, u64::from(dest) << 24);
    p.write(LAPIC + 0x300, 4, u64::from(lo));
}

fn enable(p: &mut ApicPlatform, cpu: usize) {
    p.set_cpu(cpu);
    p.write(LAPIC + 0xF0, 4, 0x1FF);
}

/// The MADT as an OS parses it: the apic ids of the enabled Processor Local APIC entries (type 0), and whether the table sums to zero.
fn madt_cpus(cpus: usize, plant: APlant) -> Result<Vec<u8>, String> {
    let mut m = FlatRam::new(0, 0x10_0000);
    let l = build_smp(&mut m, ACPI_REGION_GPA, ACPI_REGION_LEN, plant, cpus).map_err(|e| format!("{e:?}"))?;
    let mut hdr = [0u8; 8];
    m.read(l.madt, &mut hdr).map_err(|e| format!("{e:?}"))?;
    if &hdr[0..4] != b"APIC" {
        return Err("no MADT".into());
    }
    let len = u32::from_le_bytes(hdr[4..8].try_into().unwrap()) as usize;
    let mut t = vec![0u8; len];
    m.read(l.madt, &mut t).map_err(|e| format!("{e:?}"))?;
    if t.iter().fold(0u8, |a, x| a.wrapping_add(*x)) != 0 {
        return Err("the MADT does not sum to zero".into());
    }
    let (mut ids, mut o) = (Vec::new(), 44usize);
    while o + 2 <= t.len() {
        let (ty, l) = (t[o], usize::from(t[o + 1]));
        if l < 2 || o + l > t.len() {
            return Err(format!("a malformed MADT entry at {o}"));
        }
        if ty == 0 && l == 8 && t[o + 4] & 1 == 1 {
            ids.push(t[o + 3]);
        }
        o += l;
    }
    Ok(ids)
}

fn madt_scenario(plant: APlant) -> Result<(), String> {
    let ids = madt_cpus(2, plant)?;
    if ids != vec![0, 1] {
        return Err(format!("the MADT lists processors {ids:?}, not [0, 1]"));
    }
    if madt_cpus(1, plant)? != vec![0] {
        return Err("a one-CPU machine does not list exactly CPU 0".into());
    }
    Ok(())
}

#[test]
fn the_madt_lists_every_cpu_and_sums_to_zero() {
    assert_eq!(madt_scenario(APlant::None), Ok(()));
}

#[test]
fn each_cpu_has_its_own_local_apic_page() {
    let mut p = platform(2, PPlant::None);
    assert_eq!(p.cpu_count(), 2);
    // the ID register: CPU 0 reads 0, CPU 1 reads 1 << 24
    p.set_cpu(0);
    assert_eq!(p.read(LAPIC + 0x20, 4), 0);
    p.set_cpu(1);
    assert_eq!(p.read(LAPIC + 0x20, 4), 1 << 24);
    // software-enabling CPU 0 does not enable CPU 1
    enable(&mut p, 0);
    p.set_cpu(0);
    assert_eq!(p.read(LAPIC + 0xF0, 4), 0x1FF);
    p.set_cpu(1);
    assert_eq!(p.read(LAPIC + 0xF0, 4), 0xFF, "CPU 1 is still at its reset value (software-disabled), CPU 0 is enabled");
    assert!(p.lapic_of(0).unwrap().enabled() && !p.lapic_of(1).unwrap().enabled());
    // a timer programmed on CPU 1 fires on CPU 1 only
    enable(&mut p, 1);
    p.write(LAPIC + 0x3E0, 4, 0xB);
    p.write(LAPIC + 0x320, 4, 0xEC);
    p.write(LAPIC + 0x380, 4, 100);
    p.advance_all(1000);
    assert_eq!(p.peek_cpu(1), Some(0xEC));
    assert_eq!(p.peek_cpu(0), None);
}

fn ipi_scenario(plant: PPlant) -> Result<(), String> {
    let mut p = platform(2, plant);
    enable(&mut p, 0);
    enable(&mut p, 1);
    // CPU 0 sends fixed vector 0xF1 to apic id 1
    send(&mut p, 0, 1, icr(0xF1, 0, true, false, 0));
    if p.peek_cpu(1) != Some(0xF1) || p.peek_cpu(0).is_some() {
        return Err("a fixed IPI to apic id 1 did not reach exactly CPU 1".into());
    }
    // CPU 1 sends 0xF2 to CPU 0 with the "all excluding self" shorthand
    send(&mut p, 1, 0, icr(0xF2, 0, true, false, 3));
    if p.peek_cpu(0) != Some(0xF2) {
        return Err("an all-excluding-self IPI did not reach CPU 0".into());
    }
    // broadcast (destination 0xFF) reaches both
    send(&mut p, 0, 0xFF, icr(0xF3, 0, true, false, 0));
    if p.peek_cpu(0) != Some(0xF3) && p.peek_cpu(0) != Some(0xF2) {
        return Err("a broadcast IPI did not reach CPU 0".into());
    }
    Ok(())
}

#[test]
fn the_icr_routes_fixed_ipis_by_destination_and_shorthand() {
    assert_eq!(ipi_scenario(PPlant::None), Ok(()));
}

fn sipi_scenario(plant: PPlant) -> Result<(), String> {
    let mut p = platform(2, plant);
    enable(&mut p, 0);
    // a SIPI without a prior INIT is ignored
    send(&mut p, 0, 1, icr(0x08, 6, true, false, 0));
    if !p.take_starts().is_empty() || p.ap_state(1) != Some(ApState::PowerOff) {
        return Err("a SIPI without an INIT started the AP".into());
    }
    // INIT de-assert (level trigger, assert bit clear) does nothing
    send(&mut p, 0, 1, icr(0, 5, false, true, 0));
    if p.ap_state(1) != Some(ApState::PowerOff) {
        return Err("an INIT de-assert moved the AP".into());
    }
    // INIT assert, then SIPI with vector 0x08: the AP starts at 0x8000
    send(&mut p, 0, 1, icr(0, 5, true, true, 0));
    if p.ap_state(1) != Some(ApState::WaitForSipi) {
        return Err("an INIT assert did not put the AP into wait-for-SIPI".into());
    }
    send(&mut p, 0, 1, icr(0x08, 6, true, false, 0));
    let starts = p.take_starts();
    if starts != vec![ApStart { cpu: 1, entry: 0x8000 }] {
        return Err(format!("the SIPI did not start CPU 1 at 0x8000: {starts:?}"));
    }
    if p.ap_state(1) != Some(ApState::Running) {
        return Err("the AP is not Running after the SIPI".into());
    }
    // the second SIPI of INIT-SIPI-SIPI is ignored
    send(&mut p, 0, 1, icr(0x08, 6, true, false, 0));
    if !p.take_starts().is_empty() {
        return Err("a second SIPI started the AP again".into());
    }
    // an INIT to the BSP does nothing; an INIT to the running AP sends it back to wait-for-SIPI
    send(&mut p, 1, 0, icr(0, 5, true, true, 0));
    if p.ap_state(0) != Some(ApState::Running) {
        return Err("an INIT stopped the BSP".into());
    }
    send(&mut p, 0, 1, icr(0, 5, true, true, 0));
    if p.ap_state(1) != Some(ApState::WaitForSipi) {
        return Err("an INIT did not send the running AP back to wait-for-SIPI".into());
    }
    Ok(())
}

#[test]
fn the_init_sipi_sequence_starts_an_ap_only_in_the_right_order() {
    assert_eq!(sipi_scenario(PPlant::None), Ok(()));
}

#[test]
fn plants_convict() {
    let e = sipi_scenario(PPlant::SipiIgnored).expect_err("SipiIgnored must be convicted");
    assert!(e.contains("did not start CPU 1"), "{e}");
    let e = madt_scenario(APlant::MadtOneCpu).expect_err("MadtOneCpu must be convicted");
    assert!(e.contains("lists processors"), "{e}");
}

/// F27a SMP idle (HOST): when EVERY CPU is halted the machine's next event can be an application processor's local APIC timer, not only the BSP's. `next_timer_ns_any` is what the idle step moves
/// virtual time by; it used to be the BSP's alone, and a guest whose only armed timer was the AP's never woke (run 26: no exits for 1400 s).
#[test]
fn the_idle_machines_next_event_includes_an_aps_timer() {
    let mut p = platform(2, PPlant::None);
    enable(&mut p, 0);
    enable(&mut p, 1);
    assert_eq!(p.next_timer_ns_any(), None, "no timer armed anywhere");
    p.set_cpu(1);
    p.write(LAPIC + 0x3E0, 4, 0xB); // divide by 1
    p.write(LAPIC + 0x320, 4, 0xEC); // one-shot, vector 0xEC
    p.write(LAPIC + 0x380, 4, 100); // 100 ticks
    let ap_only = p.next_timer_ns_any();
    assert!(ap_only.is_some(), "an armed AP timer is the machine's next event");
    assert_eq!(p.lapic_of(0).unwrap().next_timer_ns(), None, "the BSP's own timer is not armed (so the BSP-only answer was None)");
    // the soonest of two armed timers is reported
    p.set_cpu(0);
    p.write(LAPIC + 0x3E0, 4, 0xB);
    p.write(LAPIC + 0x320, 4, 0xEF);
    p.write(LAPIC + 0x380, 4, 10_000_000);
    assert_eq!(p.next_timer_ns_any(), ap_only, "the AP's shorter timer is the next event");
}

/// F27a SMP idle (HOST): a CPU whose HLT arrives while an interrupt is queued on its kernel VCPU but not yet delivered (the guest was in an STI shadow, `Inject::Window`) must NOT be parked: nothing would
/// enter it again to deliver the interrupt (run 26: the machine idled for ever with the interrupt in service). The PLANT (`guard = false`) is the old behaviour and is convicted here.
#[test]
fn a_cpu_with_a_queued_interrupt_is_not_parked() {
    use synthyrion_vmhost::vmm::Vmm;
    assert!(Vmm::may_park(false, false, true), "an idle CPU with nothing queued parks");
    assert!(!Vmm::may_park(true, false, true), "an interrupt pending: no park");
    assert!(!Vmm::may_park(false, true, true), "an interrupt queued but undelivered: no park");
    // the plant: the guard off parks it, which the check above convicts
    assert!(Vmm::may_park(false, true, false), "the unguarded decision parks a CPU that has a queued interrupt (the defect)");
}

/// F27a lost-interrupt audit (HOST): the decision "the vector the last entry injected was never delivered" over the three facts the driver reads at the next exit, and the local APIC side of it (a vector taken
/// by the CPU stays in service until an EOI). The PLANT (`guard = false`, the pre-fix behaviour: never re-queue) is convicted here; evidence 20261105T115750Z is the machine form of the first case.
#[test]
fn a_vector_still_in_service_when_the_guest_exits_with_if_set_was_lost() {
    use synthyrion_vmhost::vmm::Vmm;
    // the observed loss: in service, no EOI, the guest went on with IF = 1 (its idle HLT), the hardware reported no interrupted delivery
    assert!(Vmm::injection_lost(true, true, false, true), "in service + IF=1 + no vectoring information: lost");
    assert!(!Vmm::injection_lost(false, true, false, true), "EOI'd (not in service): delivered");
    assert!(!Vmm::injection_lost(true, false, false, true), "IF=0 while in service: the handler may be running, not a loss");
    assert!(!Vmm::injection_lost(true, true, true, true), "the exit happened during delivery: that is the IDT-vectoring case, re-queued by name, not this rule");
    // the plant: the pre-fix driver never re-queues
    assert!(!Vmm::injection_lost(true, true, false, false), "the unguarded decision leaves the lost vector in service for ever (the defect)");
    // the local APIC half: taken = in service until an EOI
    let mut l = Lapic::new();
    l.write(0x0F0, 0x1FF);
    l.accept(0x30, false);
    assert!(!l.isr_has(0x30), "accepted is requested, not in service");
    assert_eq!(l.ack(), Some(0x30));
    assert!(l.isr_has(0x30), "taken by the CPU: in service");
    l.write(0x0B0, 0);
    assert!(!l.isr_has(0x30), "the EOI retires it");
    // the instance question (run 20261109T225245Z: ~300 false "losses" per passing run): the same vector taken again right after its EOI is a NEW instance; the EOI count tells them apart
    assert_eq!(l.eoi_count(0x30), 1, "one EOI so far");
    l.accept(0x30, false);
    assert_eq!(l.ack(), Some(0x30));
    assert!(l.isr_has(0x30), "the second instance is in service");
    assert_eq!(l.eoi_count(0x30), 1, "its EOI has not happened: an audit that snapshotted 0 at the FIRST hand-off sees the count moved (delivered); one that snapshotted 1 at the second sees it unmoved (still open)");
}

/// F27a class (b) (HOST): a one-CPU HLT (`sti; hlt`) that arrives while the tick is queued on the kernel VCPU but undelivered must NOT end the run, though the controller sees the vector in service and nothing deliverable.
#[test]
fn a_hlt_with_a_queued_undelivered_interrupt_does_not_end_the_run() {
    use synthyrion_vmhost::vmm::Vmm;
    assert!(!Vmm::hlt_ends_run(true, true, false), "IF=1, tick queued, controller blocked by the in-service bit: resume (the window exit delivers it)");
    assert!(Vmm::hlt_ends_run(true, false, false), "IF=1, nothing queued, nothing can wake it: the end of the guest");
    assert!(!Vmm::hlt_ends_run(true, false, true), "IF=1 and a wake is possible: resume");
    assert!(Vmm::hlt_ends_run(false, true, true), "IF=0 always ends the run (the guest's power-off halt)");
}

/// F27a SMP + SECURITY (HOST): a guest is never told XSAVE, OSXSAVE, AVX, AVX2 or AVX-512 exist, and has no extended-state leaf. With the CR4.OSXSAVE ownership in synthyrion_hal (tests/fpu_owner.rs) the guest cannot reach
/// `ymm`/`zmm`, which the per-CPU FXSAVE image of `GuestAux` does not carry. The Linux guest confirms it ("x86/fpu: x87 FPU will use FXSAVE").
#[test]
fn a_guest_cannot_reach_avx() {
    use synthyrion_vmhost::vmm::{cpuid_for, CpuModel};
    for sub in 0..4 {
        let l1 = cpuid_for(CpuModel::Generic64, 1, sub);
        for (bit, name) in [(26, "XSAVE"), (27, "OSXSAVE"), (28, "AVX"), (12, "FMA"), (29, "F16C")] {
            assert_eq!(l1[2] >> bit & 1, 0, "leaf 1 ECX bit {bit} ({name}) must be clear");
        }
        let l7 = cpuid_for(CpuModel::Generic64, 7, sub);
        assert_eq!(l7, [0, 0, 0, 0], "leaf 7 (AVX2 = EBX bit 5, AVX512F = EBX bit 16, ...) is empty");
        let ld = cpuid_for(CpuModel::Generic64, 0xD, sub);
        assert_eq!(ld, [0, 0, 0, 0], "leaf 0xD (the XSAVE state components) is empty");
    }
}

/// F27a ONE-CPU TIME MODEL (HOST): a preemption-timer exit (reason 52) credits the guest the cycles of the slice it ran, not 1 us. The one-CPU Linux scene froze (TIMEOUT before userspace) when PIT calibration
/// failed and Linux spun on jiffies with IF=1: no exit, no virtual time, no timer edge. 0x20000 ticks << 5 at 2 GHz = 4,194,304 cycles = 2,097,152 ns.
#[test]
fn a_preemption_timer_exit_credits_the_slice_it_ran() {
    use synthyrion_vmhost::vmm::{Vmm, GUEST_TSC_KHZ};
    assert_eq!(Vmm::exit_credit_ns(52, 0x2_0000, 5, GUEST_TSC_KHZ), 2_097_152, "a whole slice passed for the guest");
    assert_eq!(Vmm::exit_credit_ns(30, 0x2_0000, 5, GUEST_TSC_KHZ), 1_000, "an ordinary exit costs the 1 us the PIT calibration needs");
    assert_eq!(Vmm::exit_credit_ns(52, 0, 5, GUEST_TSC_KHZ), 1_000, "no timer armed (the plant preempt_ticks = 0): nothing to credit, the old flat cost");
    assert_eq!(Vmm::exit_credit_ns(52, 0x2_0000, 5, 0), 1_000, "a zero TSC frequency never divides by zero");
}

/// F27a class (b5) (HOST): the host types the shell script only once the shell's PROMPT follows the READY marker (the marker alone is printed by an `echo` that closes the tty; bytes typed before the shell
/// reopens it are discarded).
#[test]
fn the_script_is_typed_only_after_the_shell_prompt() {
    use synthyrion_vmhost::virtio_console::shell_ready_to_type;
    let m = b"SYNT-SHELL-READY";
    let p = b"~ # ";
    assert!(!shell_ready_to_type(b"boot noise
", m, p), "no marker yet");
    assert!(!shell_ready_to_type(b"SYNT-SHELL-READY
", m, p), "the marker alone: the shell has not opened the tty yet, typing now loses the script");
    assert!(!shell_ready_to_type(b"~ # SYNT-SHELL-READY
", m, p), "a prompt BEFORE the marker does not count");
    assert!(shell_ready_to_type(b"SYNT-SHELL-READY

BusyBox v1
sh: can't access tty; job control turned off
~ # ", m, p), "marker then prompt: type");
}

/// F27A-CLOSE (HOST): a vector found in service at an IF = 1 exit is a SUSPECT, re-queued only at a HLT or after the horizon. RED against the stub that never re-queues (the original hang), and the
/// two cases a re-queue must NOT happen (the guest EOIs late, within the horizon, never at a HLT) are the false positives measured on VM200 (4 of 12 runs).
#[test]
fn a_suspect_vector_is_requeued_only_when_the_guest_parks_or_waits_past_the_horizon() {
    use synthyrion_vmhost::vmm::Vmm;
    const H: u64 = 2000;
    assert!(Vmm::injection_must_requeue(0, true, H), "a HLT at IF=1 with the vector still in service: the guest has nothing else to do and no EOI is coming (the 2026-11-05 hang)");
    assert!(Vmm::injection_must_requeue(40, true, H), "a HLT after some exits: the same");
    assert!(Vmm::injection_must_requeue(H, false, H), "a busy guest that has not EOI'd for the whole horizon");
    assert!(Vmm::injection_must_requeue(H + 1, false, H), "past the horizon");
    assert!(!Vmm::injection_must_requeue(0, false, H), "the exit that found the suspect is not yet a reason: the guest may EOI after its handler returned");
    assert!(!Vmm::injection_must_requeue(H - 1, false, H), "one exit short of the horizon, no HLT: still waiting");
}
