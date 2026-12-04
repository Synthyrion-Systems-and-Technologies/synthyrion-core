// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U7 evidence (HOST tests): the ACPI tables the VMM presents and the PM1 power-off block. The tables are read BACK FROM GUEST MEMORY the way an OS walks them (RSDP ->
//! XSDT -> FADT -> DSDT, MADT), every checksum is recomputed, and the power-off request is driven through the port-I/O bus. HOST strength; the VM run (Linux enumerating the
//! tables) is `hwrun/vmhost_wsl.py --set linux_scene`. Each property has a PLANT that the same check must convict.

use synthyrion_vmhost::acpi::{add_acpi_to_zero_page, build, Layout, Plant, Pm1, ACPI_REGION_GPA, ACPI_REGION_LEN, PM1A_CNT, PM1A_EVT, S5_SLP_TYP};
use synthyrion_vmhost::bus::PortBus;
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use std::cell::Cell;
use std::rc::Rc;

fn rd(m: &FlatRam, gpa: u64, n: usize) -> Vec<u8> {
    let mut v = vec![0u8; n];
    m.read(gpa, &mut v).unwrap();
    v
}
fn rd32(m: &FlatRam, gpa: u64) -> u32 {
    u32::from_le_bytes(rd(m, gpa, 4).try_into().unwrap())
}
fn rd64(m: &FlatRam, gpa: u64) -> u64 {
    u64::from_le_bytes(rd(m, gpa, 8).try_into().unwrap())
}
fn sum(b: &[u8]) -> u8 {
    b.iter().fold(0u8, |a, x| a.wrapping_add(*x))
}

/// A table at `gpa` with signature `sig`: its length, and a sum of zero over the whole table.
fn table(m: &FlatRam, gpa: u64, sig: &[u8; 4]) -> Result<Vec<u8>, String> {
    if rd(m, gpa, 4) != sig {
        return Err(format!("no {} at {gpa:#x}", String::from_utf8_lossy(sig)));
    }
    let len = rd32(m, gpa + 4) as usize;
    if !(36..=0x1000).contains(&len) {
        return Err(format!("{}: length {len}", String::from_utf8_lossy(sig)));
    }
    let t = rd(m, gpa, len);
    if sum(&t) != 0 {
        return Err(format!("{}: checksum does not sum to zero", String::from_utf8_lossy(sig)));
    }
    Ok(t)
}

fn walk(plant: Plant) -> Result<Layout, String> {
    let mut m = FlatRam::new(0, 0x10_0000);
    m.write(0, &vec![0xFF; 0x10_0000]).unwrap();
    let l = build(&mut m, ACPI_REGION_GPA, ACPI_REGION_LEN, plant).map_err(|e| format!("{e:?}"))?;
    // RSDP: signature, both checksums, revision 2, XSDT pointer
    let rsdp = rd(&m, l.rsdp, 36);
    if &rsdp[0..8] != b"RSD PTR " || sum(&rsdp[0..20]) != 0 || sum(&rsdp) != 0 || rsdp[15] != 2 {
        return Err("RSDP malformed".into());
    }
    let xsdt_gpa = rd64(&m, l.rsdp + 24);
    let xsdt = table(&m, xsdt_gpa, b"XSDT")?;
    let entries: Vec<u64> = xsdt[36..].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let mut fadt_gpa = None;
    let mut madt_gpa = None;
    for e in &entries {
        match &rd(&m, *e, 4)[..] {
            b"FACP" => fadt_gpa = Some(*e),
            b"APIC" => madt_gpa = Some(*e),
            _ => {}
        }
    }
    let fadt = table(&m, fadt_gpa.ok_or("the XSDT lists no FADT")?, b"FACP")?;
    let madt = table(&m, madt_gpa.ok_or("the XSDT lists no MADT")?, b"APIC")?;
    // the FADT names the DSDT (32- and 64-bit) and the PM1 ports the device model serves
    let dsdt_gpa = u64::from(u32::from_le_bytes(fadt[40..44].try_into().unwrap()));
    if u64::from_le_bytes(fadt[140..148].try_into().unwrap()) != dsdt_gpa {
        return Err("FADT DSDT and X_DSDT disagree".into());
    }
    let dsdt = table(&m, dsdt_gpa, b"DSDT")?;
    if !dsdt.windows(5).any(|w| w == [0x12, 0x08, 0x04, 0x0A, S5_SLP_TYP]) || !dsdt.windows(4).any(|w| w == b"_S5_") {
        return Err("the DSDT carries no _S5_ package".into());
    }
    if u32::from_le_bytes(fadt[56..60].try_into().unwrap()) != u32::from(PM1A_EVT) || u32::from_le_bytes(fadt[64..68].try_into().unwrap()) != u32::from(PM1A_CNT) {
        return Err("FADT PM1 ports differ from the device".into());
    }
    // the MADT: one enabled processor and one IOAPIC
    let (mut cpus, mut ioapics, mut o) = (0, 0, 44);
    while o + 2 <= madt.len() {
        let (ty, len) = (madt[o], usize::from(madt[o + 1]));
        if len < 2 {
            return Err("MADT entry of length < 2".into());
        }
        match ty {
            0 if madt[o + 4] & 1 == 1 => cpus += 1,
            1 => ioapics += 1,
            _ => {}
        }
        o += len;
    }
    if cpus != 1 || ioapics != 1 || o != madt.len() {
        return Err(format!("MADT: {cpus} cpus {ioapics} ioapics, walk ended at {o} of {}", madt.len()));
    }
    Ok(l)
}

#[test]
fn an_os_can_walk_rsdp_to_every_table_and_every_checksum_holds() {
    walk(Plant::None).unwrap();
}

fn pm1_scenario(plant: Plant) -> Result<(), String> {
    let off = Rc::new(Cell::new(false));
    let mut bus = PortBus::new();
    bus.register(PM1A_EVT, 4, Box::new(Pm1::new(off.clone(), plant))).map_err(|e| format!("{e:?}"))?;
    bus.register(PM1A_CNT, 2, Box::new(Pm1::new(off.clone(), plant))).map_err(|e| format!("{e:?}"))?;
    if bus.read(PM1A_CNT, 2) & 1 != 1 {
        return Err("SCI_EN must read 1".into());
    }
    // S3 (type 3) with SLP_EN is a sleep request this machine does not do: it must NOT power off
    bus.write(PM1A_CNT, 2, (3 << 10) | (1 << 13));
    if off.get() {
        return Err("an S3 request powered the guest off".into());
    }
    // the right type without SLP_EN is only a register write
    bus.write(PM1A_CNT, 2, u32::from(S5_SLP_TYP) << 10);
    if off.get() {
        return Err("SLP_TYP without SLP_EN powered the guest off".into());
    }
    bus.write(PM1A_CNT, 2, (u32::from(S5_SLP_TYP) << 10) | (1 << 13) | 1);
    if !off.get() {
        return Err("S5 + SLP_EN did not power the guest off".into());
    }
    Ok(())
}

#[test]
fn the_pm1_control_block_powers_off_on_s5_and_only_on_s5() {
    pm1_scenario(Plant::None).unwrap();
}

fn zero_page_scenario() -> Result<(), String> {
    let mut m = FlatRam::new(0, 0x10_000);
    // a zero page at 0x1000 with the loader's two entries: low RAM and RAM from 1 MiB
    let ents: [(u64, u64, u32); 2] = [(0, 0x9_F000, 1), (0x10_0000, 0x700_0000, 1)];
    m.write(0x1000 + 0x1E8, &[2]).unwrap();
    for (i, (a, s, t)) in ents.iter().enumerate() {
        let o = 0x1000 + 0x2D0 + 20 * i as u64;
        m.write(o, &a.to_le_bytes()).unwrap();
        m.write(o + 8, &s.to_le_bytes()).unwrap();
        m.write(o + 16, &t.to_le_bytes()).unwrap();
    }
    add_acpi_to_zero_page(&mut m, 0x1000, ACPI_REGION_GPA, ACPI_REGION_GPA, ACPI_REGION_LEN).map_err(|e| format!("{e:?}"))?;
    if rd64(&m, 0x1000 + 0x70) != ACPI_REGION_GPA {
        return Err("acpi_rsdp_addr not set".into());
    }
    if rd(&m, 0x1000 + 0x1E8, 1)[0] != 3 {
        return Err("E820 count not 3".into());
    }
    let e = |i: u64| (rd64(&m, 0x1000 + 0x2D0 + 20 * i), rd64(&m, 0x1000 + 0x2D0 + 20 * i + 8), rd32(&m, 0x1000 + 0x2D0 + 20 * i + 16));
    if e(0) != (0, 0x9_F000, 1) || e(1) != (ACPI_REGION_GPA, ACPI_REGION_LEN, 3) || e(2) != (0x10_0000, 0x700_0000, 1) {
        return Err(format!("E820 wrong or unsorted: {:x?} {:x?} {:x?}", e(0), e(1), e(2)));
    }
    // a region that overlaps RAM is refused
    if add_acpi_to_zero_page(&mut m, 0x1000, 0x8_0000, 0x8_0000, 0x4_0000).is_ok() {
        return Err("an overlapping region was accepted".into());
    }
    Ok(())
}

#[test]
fn the_zero_page_names_the_rsdp_and_the_e820_entry_is_sorted_and_never_overlaps() {
    zero_page_scenario().unwrap();
}

#[test]
fn plants_convict() {
    assert!(walk(Plant::BadFadtChecksum).is_err(), "a bad FADT checksum must be caught");
    assert!(walk(Plant::XsdtOmitsMadt).is_err(), "an XSDT without the MADT must be caught");
    assert!(pm1_scenario(Plant::PowerOffAnyType).is_err(), "powering off on any sleep type must be caught");
    assert!(pm1_scenario(Plant::NeverPowersOff).is_err(), "a PM1 block that never powers off must be caught");
}

fn vmm_poweroff(plant: Plant, typ: u32) -> synthyrion_vmhost::vmm::Verdict {
    use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Vmm};
    use hypervisor::runloop::GuestRegs;
    let mut v = Vmm::new(PortBus::new(), 0x10_0000, 0x10_0000);
    v.install_acpi_pm(plant).unwrap();
    let mut c = ExitCtx { regs: GuestRegs { rax: u64::from((typ << 10) | (1 << 13)), ..GuestRegs::default() }, rip: 0x1000, instr_len: 1, rflags: 0x200 };
    // OUT DX, AX (16-bit, size encoding 1) to the PM1a control port
    v.handle(GuestExit::Io { qualification: 1 | (u64::from(PM1A_CNT) << 16) }, &mut c)
}

#[test]
fn an_s5_write_to_pm1_ends_the_run_at_that_port_write_and_s3_does_not() {
    use synthyrion_vmhost::vmm::Verdict;
    assert_eq!(vmm_poweroff(Plant::None, u32::from(S5_SLP_TYP)), Verdict::Halted);
    assert_eq!(vmm_poweroff(Plant::None, 3), Verdict::Resume);
    // plants: never powers off / powers off on S3
    assert_ne!(vmm_poweroff(Plant::NeverPowersOff, u32::from(S5_SLP_TYP)), Verdict::Halted);
    assert_eq!(vmm_poweroff(Plant::PowerOffAnyType, 3), Verdict::Halted, "the plant kills an S3 request: the assertion above would convict it");
}

/// Parse the DSDT's `Scope(\_SB_) { Device(PCI0) { .. _PRT .. } }` (every PkgLength checked against the bytes that follow) and return the `(slot, gsi)` pairs of the routing table.
fn prt_routes(plant: Plant) -> Result<Vec<(u8, u8)>, String> {
    let mut m = FlatRam::new(0, 0x10_0000);
    m.write(0, &vec![0xFF; 0x10_0000]).unwrap();
    let l = build(&mut m, ACPI_REGION_GPA, ACPI_REGION_LEN, plant).map_err(|e| format!("{e:?}"))?;
    let d = table(&m, l.dsdt, b"DSDT")?;
    let aml = &d[36..];
    let at = aml.windows(1).position(|w| w[0] == 0x10).ok_or("no ScopeOp")?;
    // two-byte PkgLength
    if aml[at + 1] & 0xC0 != 0x40 { return Err("the Scope PkgLength is not the two-byte form".into()); }
    let scope_len = usize::from(aml[at + 1] & 0xF) | (usize::from(aml[at + 2]) << 4);
    if at + 1 + scope_len != aml.len() { return Err(format!("the Scope PkgLength {scope_len} does not span the rest of the table ({})", aml.len() - at - 1)); }
    if aml[at + 3..at + 8] != [0x5C, b'_', b'S', b'B', b'_'] { return Err("the scope is not the SB root".into()); }
    let dev = at + 8;
    if aml[dev] != 0x5B || aml[dev + 1] != 0x82 { return Err("no Device(PCI0)".into()); }
    // the Device PkgLength is one byte below 64 and two bytes above (three _PRT entries make the device 71 bytes: a one-byte length there is what Linux rejected with AE_AML_PACKAGE_LIMIT)
    let (dev_len, dev_len_bytes) = match aml[dev + 2] >> 6 {
        0 => (usize::from(aml[dev + 2]), 1),
        1 => (usize::from(aml[dev + 2] & 0xF) | (usize::from(aml[dev + 3]) << 4), 2),
        _ => return Err("the Device PkgLength has an unsupported width".into()),
    };
    if &aml[dev + 2 + dev_len_bytes..dev + 6 + dev_len_bytes] != b"PCI0" { return Err("no Device(PCI0)".into()); }
    if dev + 2 + dev_len != aml.len() { return Err("the Device PkgLength does not end where the scope ends".into()); }
    if !aml[dev..].windows(10).any(|w| w == [0x08, b'_', b'H', b'I', b'D', 0x0C, 0x41, 0xD0, 0x0A, 0x03]) { return Err("no _HID PNP0A03".into()); }
    let prt = aml.windows(5).position(|w| w == [0x08, b'_', b'P', b'R', b'T']).ok_or("no _PRT")? + 5;
    if aml[prt] != 0x12 { return Err("_PRT is not a Package".into()); }
    let pkg_len = usize::from(aml[prt + 1]);
    if prt + 1 + pkg_len != aml.len() { return Err("the _PRT PkgLength does not end at the table end".into()); }
    let n = usize::from(aml[prt + 2]);
    let mut at = prt + 3;
    let mut out = Vec::new();
    for _ in 0..n {
        if aml[at] != 0x12 || aml[at + 2] != 4 || aml[at + 3] != 0x0C { return Err("a _PRT entry is malformed".into()); }
        let l = usize::from(aml[at + 1]);
        let (adr, pin, src, gsi_op, gsi) = (&aml[at + 4..at + 8], aml[at + 8], aml[at + 9], aml[at + 10], aml[at + 11]);
        if adr[0] != 0xFF || adr[1] != 0xFF || adr[3] != 0 || pin != 0 || src != 0 || gsi_op != 0x0A { return Err("a _PRT entry names something but slot / INTA / GSI".into()); }
        out.push((adr[2], gsi));
        at += 1 + l;
    }
    if at != aml.len() { return Err("bytes after the _PRT".into()); }
    Ok(out)
}

/// **The DSDT routes the virtio slots' INTA to the GSIs the devices raise.** Slot 3 (virtio-console) -> GSI 10, slot 4 (virtio-blk) -> GSI 11, in well-formed AML (every PkgLength spans exactly its body). A guest that uses the
/// I/O APIC takes its PCI interrupts from this table; without it the virtio drivers never get a line. Plant `PrtMisrouted` -> RED.
#[test]
fn the_dsdt_routes_the_virtio_slots_through_prt() {
    assert_eq!(prt_routes(Plant::None), Ok(vec![(3, 10), (4, 11), (5, 5)]));
    assert_eq!(prt_routes(Plant::PrtMisrouted), Ok(vec![(3, 11), (4, 12), (5, 6)]), "the planted table is well formed but routes one GSI too high");
    assert_ne!(prt_routes(Plant::PrtMisrouted), Ok(vec![(3, 10), (4, 11), (5, 5)]), "the assertion above convicts the planted routing");
}
