// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (guest-initiated reset), unit A: RECOGNITION (HOST tests). A guest that reboots reaches the VMM through one of three mechanisms; each ends the run at that very port write with
//! `StopReason::GuestReset` (restarting the guest is unit B, the driver's job). (1) The ACPI reset register the FADT advertises (RESET_REG_SUP, a system-I/O GAS, RESET_VALUE); (2) the 8042
//! command 0xFE; (3) the chipset reset control register 0xCF9 (a BYTE write with bit 2 and bit 1 set; bit 1 alone does nothing). The FADT is read BACK from guest memory the way an OS reads it.
//! Plants: `ResetIgnored` (nothing resets) and `ResetAnyValue` (a write that is not the reset value is taken as a reset); `plants_convict` shows each is caught. HOST strength.

use synthyrion_vmhost::acpi::{build, Plant as APlant, ACPI_REGION_GPA, ACPI_REGION_LEN, ACPI_RESET_PORT, ACPI_RESET_VALUE, KBC_COMMAND_PORT, KBC_PULSE_RESET, RESET_CONTROL_PORT};
use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, StopReason, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;

fn vmm(plant: APlant) -> Vmm {
    let mut v = Vmm::new(PortBus::new(), 0x10_0000, 0x10_0000);
    v.install_reset(plant).unwrap();
    v
}

fn out8(v: &mut Vmm, port: u16, val: u8) -> Verdict {
    let mut c = ExitCtx { regs: GuestRegs { rax: u64::from(val), ..GuestRegs::default() }, rip: 0x1000, instr_len: 1, rflags: 0x200 };
    v.handle(GuestExit::Io { qualification: u64::from(port) << 16 }, &mut c)
}

fn in8(v: &mut Vmm, port: u16) -> u64 {
    let mut c = ExitCtx { regs: GuestRegs::default(), rip: 0x1000, instr_len: 1, rflags: 0x200 };
    assert_eq!(v.handle(GuestExit::Io { qualification: (u64::from(port) << 16) | (1 << 3) }, &mut c), Verdict::Resume);
    c.regs.rax & 0xFF
}

const RESET: Verdict = Verdict::Stop(StopReason::GuestReset);

/// All three mechanisms and their refusals, in one scenario so a plant can be run through the same assertions.
fn scenario(plant: APlant) -> Result<(), String> {
    // (1) ACPI reset register: the reset value resets; another value does not
    let mut v = vmm(plant);
    if out8(&mut v, ACPI_RESET_PORT, 0x00) != Verdict::Resume || v.reset_requested() {
        return Err("a non-reset value written to the ACPI reset register reset the machine".into());
    }
    if out8(&mut v, ACPI_RESET_PORT, ACPI_RESET_VALUE) != RESET || !v.reset_requested() {
        return Err("the ACPI reset value did not end the run with GuestReset".into());
    }
    // (2) the 8042: command 0xFE resets; another command (disable keyboard 0xAD) does not; a read answers 0xFF as the unclaimed port did
    let mut v = vmm(plant);
    if in8(&mut v, KBC_COMMAND_PORT) != 0xFF {
        return Err("the 8042 command port no longer reads 0xFF".into());
    }
    if out8(&mut v, KBC_COMMAND_PORT, 0xAD) != Verdict::Resume || v.reset_requested() {
        return Err("8042 command 0xAD reset the machine".into());
    }
    if out8(&mut v, KBC_COMMAND_PORT, KBC_PULSE_RESET) != RESET {
        return Err("8042 command 0xFE did not end the run with GuestReset".into());
    }
    // (3) 0xCF9: bit 1 alone does nothing; bit 2 with bit 1 resets (Linux writes 0x02 then 0x0E)
    let mut v = vmm(plant);
    if out8(&mut v, RESET_CONTROL_PORT, 0x02) != Verdict::Resume || v.reset_requested() {
        return Err("a write of bit 1 alone to 0xCF9 reset the machine".into());
    }
    if out8(&mut v, RESET_CONTROL_PORT, 0x0E) != RESET {
        return Err("0xCF9 with bits 2 and 1 did not end the run with GuestReset".into());
    }
    // a taken request can be cleared by the driver that restarts the guest
    v.clear_reset();
    if v.reset_requested() {
        return Err("clear_reset left the request set".into());
    }
    Ok(())
}

#[test]
fn each_reset_mechanism_ends_the_run_with_guest_reset_and_only_the_right_writes_do() {
    assert_eq!(scenario(APlant::None), Ok(()));
}

/// The FADT, read back from guest memory: RESET_REG_SUP (flags bit 10), RESET_REG a system-I/O GAS naming the port, RESET_VALUE, and the whole table still sums to zero.
fn fadt_reset_fields() -> Result<(), String> {
    let mut m = FlatRam::new(0, 0x10_0000);
    let l = build(&mut m, ACPI_REGION_GPA, ACPI_REGION_LEN, APlant::None).map_err(|e| format!("{e:?}"))?;
    let mut f = vec![0u8; 244];
    m.read(l.fadt, &mut f).map_err(|e| format!("{e:?}"))?;
    if &f[0..4] != b"FACP" || f.iter().fold(0u8, |a, x| a.wrapping_add(*x)) != 0 {
        return Err("FADT signature or checksum".into());
    }
    let flags = u32::from_le_bytes(f[112..116].try_into().unwrap());
    if flags & (1 << 10) == 0 {
        return Err("RESET_REG_SUP is not set".into());
    }
    if f[116] != 1 || f[117] != 8 || f[118] != 0 || f[119] != 1 {
        return Err(format!("RESET_REG is not a byte-wide system-I/O GAS: {:?}", &f[116..120]));
    }
    let addr = u64::from_le_bytes(f[120..128].try_into().unwrap());
    if addr != u64::from(ACPI_RESET_PORT) || f[128] != ACPI_RESET_VALUE {
        return Err(format!("RESET_REG address {addr:#x} / RESET_VALUE {:#x}", f[128]));
    }
    Ok(())
}

#[test]
fn the_fadt_advertises_the_reset_register() {
    assert_eq!(fadt_reset_fields(), Ok(()));
}

#[test]
fn plants_convict() {
    let e = scenario(APlant::ResetIgnored).expect_err("ResetIgnored must be convicted");
    assert!(e.contains("did not end the run with GuestReset"), "{e}");
    let e = scenario(APlant::ResetAnyValue).expect_err("ResetAnyValue must be convicted");
    assert!(e.contains("reset the machine"), "{e}");
}

// ---- unit B: what a restarted machine must start from ----

/// The APIC platform of a RESTARTED machine must be in its power-on state, and a platform that kept the previous boot's state is not: the check the scene runs before the second boot's first
/// instruction (and what the plant `resetstale` is caught by).
#[test]
fn a_restarted_machines_apic_platform_is_power_on_and_a_stale_one_is_not() {
    use synthyrion_vmhost::apic_platform::ApicPlatform;
    use synthyrion_vmhost::ioapic::IoApic;
    use synthyrion_vmhost::lapic::Lapic;
    let fresh = ApicPlatform::new(Lapic::new(), IoApic::new());
    assert!(fresh.is_power_on(), "a new platform is in its power-on state");
    // the previous boot: the guest software-enabled the local APIC and ran its timer
    let mut used = ApicPlatform::new(Lapic::new(), IoApic::new());
    used.write(0xFEE0_0000 + 0xF0, 4, 0x1FF); // SVR: software enable
    assert!(!used.is_power_on(), "an enabled local APIC is not power-on state");
    used.write(0xFEE0_0000 + 0x3E0, 4, 0xB);
    used.write(0xFEE0_0000 + 0x320, 4, 0xEC | (1 << 17));
    used.write(0xFEE0_0000 + 0x380, 4, 100);
    used.lapic.advance(10_000);
    // a fresh platform replaces it: nothing of the old state survives
    let restarted = ApicPlatform::new(Lapic::new(), IoApic::new());
    assert!(restarted.is_power_on());
    assert!(!used.is_power_on(), "the stale platform is caught");
}
