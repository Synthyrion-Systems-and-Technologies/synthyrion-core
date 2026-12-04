// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ACPI presentation for a hosted guest (F27a U7, shared with F27b W1): the tables an OS reads to learn the machine (RSDP rev 2, XSDT, FADT rev 3, a DSDT whose only content is the
//! `_S5_` sleep object, MADT), and the PM1 power-management block whose SLP_EN write ends the guest ("poweroff" is a request the VMM sees, not a HLT it must guess at).
//! Written from the ACPI 6.x specification's table layouts (chapters 5.2.x, 4.8.3) -- facts, not ported source. Every table carries its checksum; sizes are computed with
//! `checked_*`; nothing is written outside the region the caller hands over.
//!
//! The machine described has ONE processor and the legacy PIC path: no local APIC is advertised in CPUID yet (the MADT still lists the processor and the IOAPIC address so the tables
//! are the ones a real machine would give; an OS that sees no APIC in CPUID ignores them and stays on the PIC). No PM timer (PM_TMR_BLK = 0, length 0).

use crate::bus::PortDevice;
use crate::mem::{GuestMemory, MemError};
use alloc::rc::Rc;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;

/// Where the tables live: the firmware area, which the E820 map marks ACPI data (see [`add_acpi_to_zero_page`]).
pub const ACPI_REGION_GPA: u64 = 0xE_0000;
pub const ACPI_REGION_LEN: u64 = 0x2_0000;
/// PM1a event block (4 bytes: status, enable) and control block (2 bytes), at fixed ports.
pub const PM1A_EVT: u16 = 0x600;
pub const PM1A_CNT: u16 = 0x604;
/// The FADT's RESET_REG: a byte I/O port. A guest that writes [`ACPI_RESET_VALUE`] there asks the machine to reset (Linux `reboot=acpi`, the default; Windows uses it too).
pub const ACPI_RESET_PORT: u16 = 0x608;
pub const ACPI_RESET_VALUE: u8 = 0x06;
/// The 8042 keyboard controller's command port: command 0xFE pulses the CPU reset line (Linux `reboot=k`, the fallback after ACPI).
pub const KBC_COMMAND_PORT: u16 = 0x64;
pub const KBC_PULSE_RESET: u8 = 0xFE;
/// The chipset reset control register (Linux `reboot=p`): bit 1 selects a hard reset, a 0 -> 1 write of bit 2 resets the CPU. Bit 1 alone does nothing.
pub const RESET_CONTROL_PORT: u16 = 0xCF9;
/// SCI interrupt line.
pub const SCI_IRQ: u16 = 9;
/// `SLP_TYPa` the DSDT's `_S5_` object names: a write of SLP_EN with this type is the power-off request.
pub const S5_SLP_TYP: u8 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The FADT checksum byte is left wrong.
    BadFadtChecksum,
    /// The XSDT does not list the MADT.
    XsdtOmitsMadt,
    /// The PM1 control block treats any SLP_EN write as power-off whatever the sleep type (a guest asking for S3 would be killed).
    PowerOffAnyType,
    /// A write to the PM1 control block never powers off.
    NeverPowersOff,
    /// The `_PRT` routes every device one GSI too high: the guest programs a pin nobody raises.
    PrtMisrouted,
    /// The MADT lists ONE processor whatever the machine has: the guest never sees the others.
    MadtOneCpu,
    /// A reset request is never honoured (the register, the 8042 and port 0xCF9 accept the write and the machine goes on).
    ResetIgnored,
    /// A write that is NOT the reset value (or an 8042 command that is not 0xFE, or a 0xCF9 write without both bits) is taken as a reset request.
    ResetAnyValue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AcpiError {
    Mem(MemError),
    /// The tables do not fit the region, or the region collides with an E820 entry.
    RegionTooSmall,
}

impl From<MemError> for AcpiError {
    fn from(e: MemError) -> Self {
        AcpiError::Mem(e)
    }
}

/// Where each table landed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub rsdp: u64,
    pub xsdt: u64,
    pub fadt: u64,
    pub dsdt: u64,
    pub madt: u64,
    /// One past the last byte written.
    pub end: u64,
}

fn checksum(bytes: &[u8]) -> u8 {
    // wrapping is the DEFINED meaning of an ACPI checksum (the bytes sum to zero modulo 256)
    0u8.wrapping_sub(bytes.iter().fold(0u8, |a, b| a.wrapping_add(*b)))
}

fn header(sig: &[u8; 4], len: usize, rev: u8, id: &[u8; 8]) -> Vec<u8> {
    let mut t = vec![0u8; len];
    t[0..4].copy_from_slice(sig);
    t[4..8].copy_from_slice(&(len as u32).to_le_bytes());
    t[8] = rev;
    t[10..16].copy_from_slice(b"SYNT  ");
    t[16..24].copy_from_slice(id);
    t[24..28].copy_from_slice(&1u32.to_le_bytes());
    t[28..32].copy_from_slice(b"SYNT");
    t[32..36].copy_from_slice(&1u32.to_le_bytes());
    t
}

fn seal(t: &mut [u8], plant_bad: bool) {
    t[9] = 0;
    let c = checksum(t);
    t[9] = if plant_bad { c.wrapping_add(1) } else { c };
}

/// The PCI interrupt routing the DSDT declares: slot 3 INTA -> GSI 10, slot 4 INTA -> GSI 11 and slot 5 INTA -> GSI 5, the lines the scene's virtio-console, virtio-blk and modern virtio-net raise (their config space's Interrupt Line says the same).
pub const PRT_ROUTES: [(u8, u8); 3] = [(3, 10), (4, 11), (5, 5)];

/// One `_PRT` entry as AML: `Package(4) { (slot << 16) | 0xFFFF, 0 /* INTA */, 0 /* the source is a GSI */, gsi }`.
fn prt_entry(slot: u8, gsi: u8) -> Vec<u8> {
    let mut e = vec![0x12, 0x0B, 0x04, 0x0C, 0xFF, 0xFF, slot, 0x00, 0x00, 0x00, 0x0A, gsi];
    // PkgLength counts itself and the bytes after it: 1 + 1 (element count) + 5 + 1 + 1 + 2
    e[1] = u8::try_from(e.len().saturating_sub(1)).unwrap_or(0);
    e
}

/// An AML PkgLength for a package whose content (everything after the length bytes) is `content` bytes: one byte (value below 64) counts itself; otherwise two bytes,
/// the first holding the byte count in bits 7:6 and the low nibble of the total, the second the total >> 4 (totals up to 0xFFF). The total counts the length bytes.
fn pkg_length(content: usize) -> Vec<u8> {
    let one = content.saturating_add(1);
    if one < 64 {
        return vec![u8::try_from(one).unwrap_or(0)];
    }
    let total = content.saturating_add(2);
    vec![0x40 | u8::try_from(total & 0xF).unwrap_or(0), u8::try_from((total >> 4) & 0xFF).unwrap_or(0)]
}

/// `Scope(\_SB_) { Device(PCI0) { _HID PNP0A03, _ADR 0, _UID 0, _PRT { PRT_ROUTES } } }`: the host bridge and its interrupt routing, so a guest that uses the I/O APIC (ACPI IRQ routing) finds its PCI devices' lines.
fn pci_bridge_aml(plant: Plant) -> Vec<u8> {
    let mut prt_body: Vec<u8> = Vec::new();
    for (slot, gsi) in PRT_ROUTES {
        let gsi = if plant == Plant::PrtMisrouted { gsi.saturating_add(1) } else { gsi };
        prt_body.extend_from_slice(&prt_entry(slot, gsi));
    }
    // Package(N) { entries }: PkgLength (1 byte, bodies here are tiny) counts itself, the element count and the entries
    let mut prt_pkg = vec![0x12, u8::try_from(prt_body.len().saturating_add(2)).unwrap_or(0), u8::try_from(PRT_ROUTES.len()).unwrap_or(0)];
    prt_pkg.extend_from_slice(&prt_body);
    let mut dev_body: Vec<u8> = Vec::new();
    dev_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0C, 0x41, 0xD0, 0x0A, 0x03]); // Name(_HID, EisaId("PNP0A03"))
    dev_body.extend_from_slice(&[0x08, b'_', b'A', b'D', b'R', 0x00]);
    dev_body.extend_from_slice(&[0x08, b'_', b'U', b'I', b'D', 0x00]);
    dev_body.extend_from_slice(&[0x08, b'_', b'P', b'R', b'T']);
    dev_body.extend_from_slice(&prt_pkg);
    // DeviceOp: 0x5B 0x82, PkgLength (counts itself, the name and the body), NameSeg
    // (the length is one byte only while it stays below 64: three _PRT entries make this device 71 bytes, so the encoding is chosen by size)
    let mut dev = vec![0x5B, 0x82];
    dev.extend_from_slice(&pkg_length(dev_body.len().saturating_add(4)));
    dev.extend_from_slice(b"PCI0");
    dev.extend_from_slice(&dev_body);
    // ScopeOp: 0x10, two-byte PkgLength (content >= 63): low nibble | 0x40, then length >> 4; counts itself, the name string and the device
    let mut scope = vec![0x10];
    scope.extend_from_slice(&pkg_length(dev.len().saturating_add(5)));
    scope.extend_from_slice(&[0x5C, b'_', b'S', b'B', b'_']);
    scope.extend_from_slice(&dev);
    scope
}

/// The DSDT: a header, `Name(_S5_, Package(4){ 5, 5, 0, 0 })` and the PCI host bridge with its `_PRT`.
fn dsdt(plant: Plant) -> Vec<u8> {
    let mut aml: Vec<u8> = vec![0x08, b'_', b'S', b'5', b'_', 0x12, 0x08, 0x04, 0x0A, S5_SLP_TYP, 0x0A, S5_SLP_TYP, 0x00, 0x00];
    aml.extend_from_slice(&pci_bridge_aml(plant));
    let mut t = header(b"DSDT", 36usize.saturating_add(aml.len()), 2, b"SYNTDSDT");
    if let Some(dst) = t.get_mut(36..) {
        dst.copy_from_slice(&aml);
    }
    seal(&mut t, false);
    t
}

fn fadt(dsdt_gpa: u64, plant: Plant) -> Vec<u8> {
    let mut t = header(b"FACP", 244, 3, b"SYNTFADT");
    t[40..44].copy_from_slice(&(dsdt_gpa as u32).to_le_bytes());
    t[44] = 0; // reserved (was INT_MODEL)
    t[45] = 1; // PM profile: desktop
    t[46..48].copy_from_slice(&SCI_IRQ.to_le_bytes());
    // SMI_CMD, ACPI_ENABLE, ACPI_DISABLE = 0: no SMI handler, ACPI mode is the only mode (SCI_EN reads 1 in the control block)
    t[56..60].copy_from_slice(&u32::from(PM1A_EVT).to_le_bytes());
    t[64..68].copy_from_slice(&u32::from(PM1A_CNT).to_le_bytes());
    t[88] = 4; // PM1_EVT_LEN
    t[89] = 2; // PM1_CNT_LEN
    t[96..98].copy_from_slice(&101u16.to_le_bytes()); // P_LVL2_LAT: > 100 = C2 unsupported
    t[98..100].copy_from_slice(&1001u16.to_le_bytes()); // P_LVL3_LAT: > 1000 = C3 unsupported
    t[109..111].copy_from_slice(&0x0003u16.to_le_bytes()); // IAPC_BOOT_ARCH: legacy devices + 8042
    // FLAGS: WBINVD (bit 0) and RESET_REG_SUP (bit 10): the reset register below is valid
    t[112..116].copy_from_slice(&(0x0000_0001u32 | (1 << 10)).to_le_bytes());
    // RESET_REG: a Generic Address Structure -- address space 1 (system I/O), width 8, bit offset 0, access size 1 (byte), then the 64-bit address; RESET_VALUE follows
    t[116..120].copy_from_slice(&[1, 8, 0, 1]);
    t[120..128].copy_from_slice(&u64::from(ACPI_RESET_PORT).to_le_bytes());
    t[128] = ACPI_RESET_VALUE;
    t[140..148].copy_from_slice(&dsdt_gpa.to_le_bytes()); // X_DSDT
    seal(&mut t, plant == Plant::BadFadtChecksum);
    t
}

fn madt(cpus: usize, plant: Plant) -> Vec<u8> {
    // header(36) + local APIC address(4) + flags(4) = 44, then: one processor LAPIC entry (8) per CPU, IOAPIC (12), interrupt-source override IRQ0 -> GSI 2 (10).
    // The body is built by appending (no computed indexing: the census proves this function panic-free) and copied behind the header once.
    let listed = if plant == Plant::MadtOneCpu { 1 } else { cpus.clamp(1, 255) };
    let mut body: Vec<u8> = Vec::new();
    body.extend_from_slice(&0xFEE0_0000u32.to_le_bytes()); // local APIC address
    body.extend_from_slice(&1u32.to_le_bytes()); // PCAT_COMPAT: dual 8259s present
    for cpu in 0..listed {
        // type 0 Processor Local APIC: acpi processor id = apic id = cpu, flags 1 (enabled)
        let id = u8::try_from(cpu).unwrap_or(0);
        body.extend_from_slice(&[0, 8, id, id, 1, 0, 0, 0]);
    }
    body.extend_from_slice(&[1, 12, 0, 0]); // type 1 I/O APIC, length 12, id 0, reserved
    body.extend_from_slice(&0xFEC0_0000u32.to_le_bytes()); // I/O APIC address
    body.extend_from_slice(&0u32.to_le_bytes()); // global system interrupt base
    body.extend_from_slice(&[2, 10, 0, 0, 2, 0, 0, 0, 0, 0]); // type 2 override: bus 0, source IRQ 0, GSI 2, flags 0
    let mut t = header(b"APIC", 36usize.saturating_add(body.len()), 3, b"SYNTMADT");
    if let Some(dst) = t.get_mut(36..) {
        dst.copy_from_slice(&body);
    }
    seal(&mut t, false);
    t
}

/// Write RSDP, XSDT, FADT, DSDT and MADT into `[base, base + region_len)` and return where each landed.
pub fn build(mem: &mut dyn GuestMemory, base: u64, region_len: u64, plant: Plant) -> Result<Layout, AcpiError> {
    build_smp(mem, base, region_len, plant, 1)
}

/// [`build`] for a machine with `cpus` processors: the MADT lists them all (a planted `MadtOneCpu` lists one).
pub fn build_smp(mem: &mut dyn GuestMemory, base: u64, region_len: u64, plant: Plant, cpus: usize) -> Result<Layout, AcpiError> {
    let dsdt_t = dsdt(plant);
    let madt_t = madt(cpus, plant);
    // fixed, 16-byte aligned positions: RSDP 0x00 (36), XSDT 0x40, FADT 0x100, DSDT 0x200, MADT 0x300
    let (rsdp_o, xsdt_o, fadt_o, dsdt_o, madt_o) = (0u64, 0x40u64, 0x100u64, 0x200u64, 0x300u64);
    let end_o = madt_o.checked_add(madt_t.len() as u64).ok_or(AcpiError::RegionTooSmall)?;
    if end_o > region_len || base.checked_add(end_o).is_none() {
        return Err(AcpiError::RegionTooSmall);
    }
    let fadt_t = fadt(base + dsdt_o, plant);
    let entries: Vec<u64> = if plant == Plant::XsdtOmitsMadt { vec![base + fadt_o] } else { vec![base + fadt_o, base + madt_o] };
    let mut xsdt = header(b"XSDT", 36 + 8 * entries.len(), 1, b"SYNTXSDT");
    for (i, e) in entries.iter().enumerate() {
        xsdt[36 + 8 * i..44 + 8 * i].copy_from_slice(&e.to_le_bytes());
    }
    seal(&mut xsdt, false);
    let mut rsdp = vec![0u8; 36];
    rsdp[0..8].copy_from_slice(b"RSD PTR ");
    rsdp[9..15].copy_from_slice(b"SYNT  ");
    rsdp[15] = 2; // revision 2: the XSDT is used
    rsdp[20..24].copy_from_slice(&36u32.to_le_bytes());
    rsdp[24..32].copy_from_slice(&(base + xsdt_o).to_le_bytes());
    rsdp[8] = checksum(&rsdp[0..20]); // checksum of the first 20 bytes
    rsdp[32] = checksum(&rsdp); // extended checksum over all 36 (byte 32 is still 0 here)
    // the whole region is written, so no stale bytes survive between tables
    mem.write(base, &vec![0u8; end_o as usize])?;
    mem.write(base + rsdp_o, &rsdp)?;
    mem.write(base + xsdt_o, &xsdt)?;
    mem.write(base + fadt_o, &fadt_t)?;
    mem.write(base + dsdt_o, &dsdt_t)?;
    mem.write(base + madt_o, &madt_t)?;
    Ok(Layout { rsdp: base + rsdp_o, xsdt: base + xsdt_o, fadt: base + fadt_o, dsdt: base + dsdt_o, madt: base + madt_o, end: base + end_o })
}

// zero-page fields (the boot_params layout the x86 boot protocol defines)
const ZP_ACPI_RSDP_ADDR: u64 = 0x70;
const ZP_E820_ENTRIES: u64 = 0x1E8;
const ZP_E820_TABLE: u64 = 0x2D0;
const E820_ACPI: u32 = 3;

/// Patch an in-memory zero page: set `acpi_rsdp_addr` and insert an E820 type-3 (ACPI data) entry for `[region, region + len)`. The region must lie in a hole between existing entries
/// (the loader leaves [0x9F000, 0x100000) out); entries stay sorted (the new one goes before the first entry that starts above it). Refuses an overlap and a full table.
pub fn patch_zero_page(zp: &mut [u8], rsdp: u64, region: u64, len: u64) -> Result<(), AcpiError> {
    if zp.len() < 4096 {
        return Err(AcpiError::RegionTooSmall);
    }
    let n = usize::from(zp[ZP_E820_ENTRIES as usize]);
    if n >= 127 {
        return Err(AcpiError::RegionTooSmall);
    }
    let t0 = ZP_E820_TABLE as usize;
    let end = region.checked_add(len).ok_or(AcpiError::RegionTooSmall)?;
    let mut pos = n;
    for i in 0..n {
        let o = t0 + 20 * i;
        let a = u64::from_le_bytes(zp[o..o + 8].try_into().unwrap_or([0; 8]));
        let s = u64::from_le_bytes(zp[o + 8..o + 16].try_into().unwrap_or([0; 8]));
        let e = a.checked_add(s).ok_or(AcpiError::RegionTooSmall)?;
        if region < e && a < end {
            return Err(AcpiError::RegionTooSmall); // overlaps an existing range
        }
        if a >= end && pos == n {
            pos = i;
        }
    }
    // shift entries [pos, n) up by one slot, then write the new one
    zp.copy_within(t0 + 20 * pos..t0 + 20 * n, t0 + 20 * (pos + 1));
    let o = t0 + 20 * pos;
    zp[o..o + 8].copy_from_slice(&region.to_le_bytes());
    zp[o + 8..o + 16].copy_from_slice(&len.to_le_bytes());
    zp[o + 16..o + 20].copy_from_slice(&E820_ACPI.to_le_bytes());
    zp[ZP_E820_ENTRIES as usize] = (n + 1) as u8;
    zp[ZP_ACPI_RSDP_ADDR as usize..ZP_ACPI_RSDP_ADDR as usize + 8].copy_from_slice(&rsdp.to_le_bytes());
    Ok(())
}

/// [`patch_zero_page`] on a zero page that is already in guest memory (read, patch, write back).
pub fn add_acpi_to_zero_page(mem: &mut dyn GuestMemory, zero_page: u64, rsdp: u64, region: u64, len: u64) -> Result<(), AcpiError> {
    let mut zp = vec![0u8; 4096];
    mem.read(zero_page, &mut zp)?;
    patch_zero_page(&mut zp, rsdp, region, len)?;
    mem.write(zero_page, &zp)?;
    Ok(())
}

/// The PM1a event and control blocks. Event: status (2 bytes) and enable (2 bytes). Control: SCI_EN (bit 0) reads as 1; a write with SLP_EN (bit 13) and SLP_TYP (bits 10..=12)
/// equal to [`S5_SLP_TYP`] raises the shared power-off flag the VMM turns into the end of the run.
pub struct Pm1 {
    evt: [u8; 4],
    cnt: u16,
    plant: Plant,
    off: Rc<Cell<bool>>,
}

impl Pm1 {
    pub fn new(off: Rc<Cell<bool>>, plant: Plant) -> Pm1 {
        Pm1 { evt: [0; 4], cnt: 1, plant, off }
    }
}

impl PortDevice for Pm1 {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        if port >= PM1A_CNT {
            let v = u32::from(self.cnt);
            return if size == 1 { (v >> (8 * u32::from(port - PM1A_CNT))) & 0xFF } else { v };
        }
        let o = usize::from(port - PM1A_EVT);
        (0..usize::from(size)).fold(0u32, |a, i| a | (u32::from(self.evt.get(o + i).copied().unwrap_or(0)) << (8 * i)))
    }

    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        if port >= PM1A_CNT {
            if size == 2 && port == PM1A_CNT {
                let v = value as u16;
                self.cnt = (v & !(1 << 13)) | 1; // SLP_EN is write-only; SCI_EN stays 1
                let typ = ((v >> 10) & 7) as u8;
                let en = v & (1 << 13) != 0;
                let kill = match self.plant {
                    Plant::NeverPowersOff => false,
                    Plant::PowerOffAnyType => en,
                    _ => en && typ == S5_SLP_TYP,
                };
                if kill {
                    self.off.set(true);
                }
            }
            return;
        }
        let o = usize::from(port - PM1A_EVT);
        for i in 0..usize::from(size) {
            if let Some(b) = self.evt.get_mut(o + i) {
                let byte = (value >> (8 * i)) as u8;
                if o + i < 2 {
                    *b &= !byte; // status bits are write-one-to-clear
                } else {
                    *b = byte;
                }
            }
        }
    }
}

/// The reset request line the three reset mechanisms raise (shared with the VMM, like the power-off flag).
pub type ResetFlag = Rc<Cell<bool>>;

/// The ACPI reset register (one byte at [`ACPI_RESET_PORT`]): writing [`ACPI_RESET_VALUE`] raises the reset flag; any other value does nothing.
pub struct ResetReg {
    flag: ResetFlag,
    plant: Plant,
}

impl ResetReg {
    pub fn new(flag: ResetFlag, plant: Plant) -> ResetReg {
        ResetReg { flag, plant }
    }
}

impl crate::bus::PortDevice for ResetReg {
    fn port_read(&mut self, _port: u16, _size: u8) -> u32 {
        0
    }
    fn port_write(&mut self, _port: u16, _size: u8, value: u32) {
        let ok = (value & 0xFF) as u8 == ACPI_RESET_VALUE || self.plant == Plant::ResetAnyValue;
        if ok && self.plant != Plant::ResetIgnored {
            self.flag.set(true);
        }
    }
}

/// The 8042's command port as far as a reboot needs it: a read answers 0xFF (no controller -- what the unclaimed port said before, so the guest's probe is unchanged); a write of
/// command 0xFE raises the reset flag.
pub struct KbcReset {
    flag: ResetFlag,
    plant: Plant,
}

impl KbcReset {
    pub fn new(flag: ResetFlag, plant: Plant) -> KbcReset {
        KbcReset { flag, plant }
    }
}

impl crate::bus::PortDevice for KbcReset {
    fn port_read(&mut self, _port: u16, _size: u8) -> u32 {
        0xFF
    }
    fn port_write(&mut self, _port: u16, _size: u8, value: u32) {
        let ok = (value & 0xFF) as u8 == KBC_PULSE_RESET || self.plant == Plant::ResetAnyValue;
        if ok && self.plant != Plant::ResetIgnored {
            self.flag.set(true);
        }
    }
}

/// Whether a byte written to the chipset reset control register ([`RESET_CONTROL_PORT`]) is a reset: bit 2 (RST_CPU) with bit 1 (SYS_RST) set. Bit 1 alone does nothing.
pub fn reset_control_is_reset(value: u8, plant: Plant) -> bool {
    if plant == Plant::ResetIgnored {
        return false;
    }
    (value & 0x06) == 0x06 || plant == Plant::ResetAnyValue
}
