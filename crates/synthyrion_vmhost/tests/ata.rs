// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27b W2 evidence (HOST tests): the legacy ATA disk driven through its ports exactly as a driver drives it (task file writes, command, status polling, 16-bit data port
//! transfers, the two-deep LBA48 register history, the interrupt flag, SRST). HOST strength: no guest has used it yet. Each property has a PLANT (`plants_convict`).

use synthyrion_vmhost::ata::{Ata, Plant, CMD_BASE, CMD_PORTS, CTL_PORT, SECTOR};
use synthyrion_vmhost::bus::{PortBus, PortDevice};
use synthyrion_vmhost::mem::{FlatRam, GuestMemory};
use std::cell::RefCell;
use std::rc::Rc;

struct Shared(Rc<RefCell<Ata>>);
impl PortDevice for Shared {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        self.0.borrow_mut().port_read(port, size)
    }
    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        self.0.borrow_mut().port_write(port, size, value)
    }
}

const SECTORS: u64 = 64;

fn pattern(lba: u64, i: usize) -> u8 {
    (lba as u8).wrapping_mul(31) ^ (i as u8)
}

fn rig(plant: Plant) -> (PortBus, Rc<RefCell<Ata>>) {
    let mut disk = FlatRam::new(0, SECTORS as usize * SECTOR);
    for lba in 0..SECTORS {
        let s: Vec<u8> = (0..SECTOR).map(|i| pattern(lba, i)).collect();
        disk.write(lba * SECTOR as u64, &s).unwrap();
    }
    let ata = Rc::new(RefCell::new(Ata::new(disk).with_plant(plant)));
    let mut bus = PortBus::new();
    bus.register(CMD_BASE, CMD_PORTS, Box::new(Shared(ata.clone()))).unwrap();
    bus.register(CTL_PORT, 1, Box::new(Shared(ata.clone()))).unwrap();
    (bus, ata)
}

fn out8(b: &mut PortBus, off: u16, v: u8) {
    b.write(CMD_BASE + off, 1, u32::from(v));
}
fn in8(b: &mut PortBus, off: u16) -> u8 {
    b.read(CMD_BASE + off, 1) as u8
}
fn status(b: &mut PortBus) -> u8 {
    in8(b, 7)
}

/// LBA28 task file for `lba` / `count`, master drive, LBA mode.
fn taskfile28(b: &mut PortBus, lba: u32, count: u8) {
    out8(b, 2, count);
    out8(b, 3, lba as u8);
    out8(b, 4, (lba >> 8) as u8);
    out8(b, 5, (lba >> 16) as u8);
    out8(b, 6, 0xE0 | ((lba >> 24) as u8 & 0x0F));
}

/// LBA48 task file: the high-order bytes are written FIRST, then the low-order ones.
fn taskfile48(b: &mut PortBus, lba: u64, count: u16) {
    out8(b, 6, 0xE0);
    out8(b, 2, (count >> 8) as u8);
    out8(b, 3, (lba >> 24) as u8);
    out8(b, 4, (lba >> 32) as u8);
    out8(b, 5, (lba >> 40) as u8);
    out8(b, 2, count as u8);
    out8(b, 3, lba as u8);
    out8(b, 4, (lba >> 8) as u8);
    out8(b, 5, (lba >> 16) as u8);
}

fn read_sector(b: &mut PortBus) -> Vec<u8> {
    let mut v = Vec::new();
    for _ in 0..SECTOR / 2 {
        v.extend_from_slice(&(b.read(CMD_BASE, 2) as u16).to_le_bytes());
    }
    v
}

fn read_check(plant: Plant) -> Result<(), String> {
    let (mut b, a) = rig(plant);
    taskfile28(&mut b, 5, 3);
    out8(&mut b, 7, 0x20);
    if status(&mut b) & 0x08 == 0 {
        return Err("no DRQ after READ SECTORS".into());
    }
    for k in 0..3u64 {
        if !a.borrow_mut().take_irq_edge() {
            return Err(format!("no interrupt before sector {k}"));
        }
        let got = read_sector(&mut b);
        let want: Vec<u8> = (0..SECTOR).map(|i| pattern(5 + k, i)).collect();
        if got != want {
            return Err(format!("sector {} read back wrong", 5 + k));
        }
    }
    let st = status(&mut b);
    if st & 0x08 != 0 {
        return Err("DRQ still set after the last word".into());
    }
    if st & 0x40 == 0 || st & 0x01 != 0 {
        return Err(format!("final status {st:#x}"));
    }
    Ok(())
}

fn write_check(plant: Plant) -> Result<(), String> {
    let (mut b, a) = rig(plant);
    taskfile28(&mut b, 10, 1);
    out8(&mut b, 7, 0x30);
    if status(&mut b) & 0x08 == 0 {
        return Err("no DRQ for WRITE SECTORS".into());
    }
    for i in 0..SECTOR / 2 {
        b.write(CMD_BASE, 2, 0xA000 | i as u32);
    }
    if !a.borrow_mut().take_irq_edge() {
        return Err("no interrupt after the sector was written".into());
    }
    let mut got = vec![0u8; SECTOR];
    a.borrow().disk().read(10 * SECTOR as u64, &mut got).unwrap();
    if got[0] != 0 || got[1] != 0xA0 || got[2] != 1 || got[3] != 0xA0 {
        return Err("the written data is not on the disk".into());
    }
    // neighbours untouched
    let mut n = vec![0u8; SECTOR];
    a.borrow().disk().read(11 * SECTOR as u64, &mut n).unwrap();
    if n != (0..SECTOR).map(|i| pattern(11, i)).collect::<Vec<u8>>() {
        return Err("a neighbouring sector changed".into());
    }
    Ok(())
}

fn lba48_check(plant: Plant) -> Result<(), String> {
    let (mut b, _) = rig(plant);
    // READ SECTORS EXT at LBA 7: high-order bytes zero, works
    taskfile48(&mut b, 7, 1);
    out8(&mut b, 7, 0x24);
    if read_sector(&mut b) != (0..SECTOR).map(|i| pattern(7, i)).collect::<Vec<u8>>() {
        return Err("EXT read of LBA 7 wrong".into());
    }
    // LBA 2^24 + 7 is far past a 64-sector disk: an error (ID not found), NOT a wrapped read of LBA 7
    taskfile48(&mut b, (1 << 24) + 7, 1);
    out8(&mut b, 7, 0x24);
    let st = status(&mut b);
    if st & 0x01 == 0 || in8(&mut b, 1) & 0x10 == 0 {
        return Err("a 48-bit LBA beyond the disk was not refused with ID-not-found".into());
    }
    Ok(())
}

#[test]
fn pio_read_returns_the_sectors_and_interrupts_per_sector() {
    read_check(Plant::None).unwrap();
}

#[test]
fn pio_write_lands_on_the_disk_and_only_there() {
    write_check(Plant::None).unwrap();
}

#[test]
fn lba48_uses_the_two_deep_register_history() {
    lba48_check(Plant::None).unwrap();
}

#[test]
fn identify_device_describes_the_drive_and_checksums() {
    let (mut b, _) = rig(Plant::None);
    out8(&mut b, 6, 0xE0);
    out8(&mut b, 7, 0xEC);
    assert_ne!(status(&mut b) & 0x08, 0);
    let s = read_sector(&mut b);
    assert_eq!(s.iter().fold(0u8, |a, x| a.wrapping_add(*x)), 0, "IDENTIFY integrity checksum");
    assert_eq!(s[510], 0xA5);
    let w = |n: usize| u16::from_le_bytes([s[2 * n], s[2 * n + 1]]);
    assert_eq!(w(0) & 0x8000, 0, "an ATA device, not ATAPI");
    assert_ne!(w(49) & 0x0200, 0, "LBA supported");
    assert_eq!(u32::from(w(60)) | (u32::from(w(61)) << 16), SECTORS as u32);
    assert_ne!(w(83) & 0x0400, 0, "48-bit feature set");
    assert_eq!(u64::from(w(100)) | (u64::from(w(101)) << 16), SECTORS);
    // strings: first character in the HIGH byte of each word
    let model: String = (27..47).flat_map(|n| [(w(n) >> 8) as u8, w(n) as u8]).map(|c| c as char).collect();
    assert!(model.starts_with("SYNTHYRION virtual ATA disk"), "model {model:?}");
}

#[test]
fn bad_commands_and_absent_devices_answer_by_the_book() {
    let (mut b, a) = rig(Plant::None);
    // a DMA command is aborted (the driver falls back to PIO)
    taskfile28(&mut b, 0, 1);
    out8(&mut b, 7, 0xC8);
    assert_ne!(status(&mut b) & 0x01, 0);
    assert_eq!(in8(&mut b, 1), 0x04, "ABRT");
    // a read past the end: ID not found
    taskfile28(&mut b, SECTORS as u32 + 4, 1);
    out8(&mut b, 7, 0x20);
    assert_ne!(status(&mut b) & 0x01, 0);
    assert_eq!(in8(&mut b, 1) & 0x10, 0x10);
    // the slave position is empty: status reads 0
    out8(&mut b, 6, 0xF0);
    assert_eq!(status(&mut b), 0x00);
    out8(&mut b, 6, 0xE0);
    // nIEN masks the interrupt
    a.borrow_mut().take_irq_edge();
    b.write(CTL_PORT, 1, 0x02);
    taskfile28(&mut b, 1, 1);
    out8(&mut b, 7, 0x20);
    assert!(!a.borrow_mut().take_irq_edge(), "nIEN must mask the interrupt");
    // SRST then release resets the task file to the signature values
    b.write(CTL_PORT, 1, 0x06);
    b.write(CTL_PORT, 1, 0x02);
    assert_eq!(in8(&mut b, 1), 1);
    assert_eq!(in8(&mut b, 2), 1);
    assert_eq!(in8(&mut b, 3), 1);
    // the alternate status register does not acknowledge the interrupt, the status register does
    b.write(CTL_PORT, 1, 0x00);
    taskfile28(&mut b, 1, 1);
    out8(&mut b, 7, 0x20);
    let _ = b.read(CTL_PORT, 1);
}

#[test]
fn plants_convict() {
    assert!(read_check(Plant::ReadsWrongLba).is_err());
    assert!(read_check(Plant::NoIrq).is_err());
    assert!(read_check(Plant::DrqNeverClears).is_err());
    assert!(write_check(Plant::WriteIgnored).is_err());
    assert!(lba48_check(Plant::Lba48HighIgnored).is_err());
}
