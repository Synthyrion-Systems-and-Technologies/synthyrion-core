// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A legacy ATA (IDE) disk on the primary channel, F27b W2: the storage a Windows (or any firmware-era) guest has an in-box driver for, reached by port I/O only (command block
//! 0x1F0..=0x1F7, control block 0x3F6), no PCI BAR or MMIO needed. Written from the ATA/ATAPI-7 command set and register description (status bits, 28- and 48-bit LBA with the
//! two-deep register FIFO, PIO data-in / data-out, IDENTIFY DEVICE word layout) -- facts, not ported source.
//!
//! Scope, stated: ONE drive (master); PIO transfers only (the bus-master DMA commands are aborted, which a driver answers by falling back to PIO); LBA28 and LBA48 read / write /
//! verify / flush; IDENTIFY DEVICE; SET FEATURES accepted. The slave position reads 0x00 (nothing there). Windows reaches an IDE controller through PCI enumeration or an ACPI
//! PNP0600 device: presenting that is an open F27b item, this is the device behind it.
//!
//! The interrupt is a flag the glue turns into IRQ14 ([`Ata::take_irq_edge`]); nIEN (device control bit 1) masks it. Written with `get` / `checked_*` and no computed indexing.

use crate::bus::PortDevice;
use crate::mem::FlatRam;
use alloc::vec::Vec;

pub const CMD_BASE: u16 = 0x1F0;
pub const CMD_PORTS: u16 = 8;
pub const CTL_PORT: u16 = 0x3F6;
pub const SECTOR: usize = 512;

const ST_ERR: u8 = 0x01;
const ST_DRQ: u8 = 0x08;
const ST_DRDY: u8 = 0x40;
const ST_BSY: u8 = 0x80;
const ER_ABRT: u8 = 0x04;
const ER_IDNF: u8 = 0x10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// READ SECTORS reads LBA + 1.
    ReadsWrongLba,
    /// No interrupt after a transfer completes.
    NoIrq,
    /// DRQ stays set after the last word of a sector transfer.
    DrqNeverClears,
    /// The 48-bit commands ignore the high-order registers (an EXT command at LBA >= 2^28 wraps).
    Lba48HighIgnored,
    /// WRITE SECTORS accepts the data but never stores it.
    WriteIgnored,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    Idle,
    /// PIO data-in: the guest reads `remaining` more sectors; the sector buffer is being drained.
    DataIn,
    /// PIO data-out: the guest writes `remaining` more sectors into the buffer.
    DataOut,
}

pub struct Ata {
    disk: FlatRam,
    plant: Plant,
    // task file; each of the three LBA registers and the count keeps a two-deep history for 48-bit commands
    error: u8,
    features: u8,
    count: [u8; 2],
    lba: [[u8; 3]; 2],
    dev: u8,
    status: u8,
    ctl: u8,
    state: State,
    cmd: u8,
    remaining: u32,
    next_lba: u64,
    buf: [u8; SECTOR],
    pos: usize,
    irq: bool,
    edge: bool,
    pub sectors_read: u64,
    pub sectors_written: u64,
}

fn words_to_bytes(w: &[u16]) -> Vec<u8> {
    let mut v = Vec::new();
    for x in w {
        v.extend_from_slice(&x.to_le_bytes());
    }
    v
}

/// Copy an ASCII field into IDENTIFY words: two characters per word, FIRST character in the HIGH byte, padded with spaces.
fn put_string(words: &mut [u16], text: &str) {
    let mut chars = text.bytes().chain(core::iter::repeat(b' '));
    for w in words.iter_mut() {
        let hi = chars.next().unwrap_or(b' ');
        let lo = chars.next().unwrap_or(b' ');
        *w = (u16::from(hi) << 8) | u16::from(lo);
    }
}

impl Ata {
    /// A drive over `disk` (its length is the capacity, rounded down to whole sectors).
    pub fn new(disk: FlatRam) -> Ata {
        Ata {
            disk,
            plant: Plant::None,
            error: 0,
            features: 0,
            count: [0; 2],
            lba: [[0; 3]; 2],
            dev: 0xA0,
            status: ST_DRDY,
            ctl: 0,
            state: State::Idle,
            cmd: 0,
            remaining: 0,
            next_lba: 0,
            buf: [0; SECTOR],
            pos: 0,
            irq: false,
            edge: false,
            sectors_read: 0,
            sectors_written: 0,
        }
    }

    pub fn with_plant(mut self, p: Plant) -> Ata {
        self.plant = p;
        self
    }

    pub fn capacity(&self) -> u64 {
        self.disk.len() / SECTOR as u64
    }

    pub fn disk(&self) -> &FlatRam {
        &self.disk
    }

    /// `true` once per new interrupt (the glue raises IRQ14 on it).
    pub fn take_irq_edge(&mut self) -> bool {
        let e = self.edge;
        self.edge = false;
        e
    }

    fn raise(&mut self) {
        if self.plant != Plant::NoIrq && self.ctl & 2 == 0 {
            self.irq = true;
            self.edge = true;
        }
    }

    fn slave_selected(&self) -> bool {
        self.dev & 0x10 != 0
    }

    fn lba_of(&self, ext: bool) -> u64 {
        let l = &self.lba;
        let low = u64::from(l[0][0]) | (u64::from(l[0][1]) << 8) | (u64::from(l[0][2]) << 16);
        if ext && self.plant != Plant::Lba48HighIgnored {
            low | (u64::from(l[1][0]) << 24) | (u64::from(l[1][1]) << 32) | (u64::from(l[1][2]) << 40)
        } else if ext {
            low
        } else {
            low | (u64::from(self.dev & 0x0F) << 24)
        }
    }

    fn sector_count(&self, ext: bool) -> u32 {
        if ext {
            let c = (u32::from(self.count[1]) << 8) | u32::from(self.count[0]);
            if c == 0 { 65_536 } else { c }
        } else if self.count[0] == 0 {
            256
        } else {
            u32::from(self.count[0])
        }
    }

    fn abort(&mut self) {
        self.error = ER_ABRT;
        self.status = ST_DRDY | ST_ERR;
        self.state = State::Idle;
        self.raise();
    }

    fn fail_idnf(&mut self) {
        self.error = ER_IDNF;
        self.status = ST_DRDY | ST_ERR;
        self.state = State::Idle;
        self.raise();
    }

    fn identify(&mut self) {
        let mut w = [0u16; 256];
        w[0] = 0x0040; // fixed disk
        w[1] = 16_383;
        w[3] = 16;
        w[6] = 63;
        put_string(&mut w[10..20], "SYNTHYRIONDISK0001");
        put_string(&mut w[23..27], "1.0");
        put_string(&mut w[27..47], "SYNTHYRION virtual ATA disk");
        w[49] = 0x0200; // LBA supported
        w[53] = 0x0006; // words 64-70 and 88 valid
        let cap = self.capacity();
        let lba28 = u32::try_from(cap.min(0x0FFF_FFFF)).unwrap_or(0x0FFF_FFFF);
        w[60] = lba28 as u16;
        w[61] = (lba28 >> 16) as u16;
        w[83] = 0x4400; // word valid + 48-bit address feature set
        w[86] = 0x0400; // 48-bit enabled
        w[100] = cap as u16;
        w[101] = (cap >> 16) as u16;
        w[102] = (cap >> 32) as u16;
        w[103] = (cap >> 48) as u16;
        // integrity word: signature 0xA5 in the low byte, two's-complement checksum of the 511 bytes before it in the high byte
        w[255] = 0x00A5;
        let sum: u8 = words_to_bytes(&w).iter().fold(0u8, |a, b| a.wrapping_add(*b));
        w[255] = 0x00A5 | (u16::from(0u8.wrapping_sub(sum)) << 8);
        let bytes = words_to_bytes(&w);
        self.buf.copy_from_slice(bytes.get(..SECTOR).unwrap_or(&[0u8; SECTOR]));
        self.pos = 0;
        self.remaining = 1;
        self.state = State::DataIn;
        self.status = ST_DRDY | ST_DRQ;
        self.raise();
    }

    /// Load the next sector of a READ into the buffer. `false`: the LBA is past the disk.
    fn load_sector(&mut self) -> bool {
        let lba = if self.plant == Plant::ReadsWrongLba { self.next_lba.checked_add(1) } else { Some(self.next_lba) };
        let Some(lba) = lba else { return false };
        let Some(off) = lba.checked_mul(SECTOR as u64).and_then(|o| o.checked_add(self.disk.base())) else { return false };
        use crate::mem::GuestMemory;
        if self.disk.read(off, &mut self.buf).is_err() {
            return false;
        }
        self.sectors_read += 1;
        true
    }

    fn store_sector(&mut self) -> bool {
        use crate::mem::GuestMemory;
        let Some(off) = self.next_lba.checked_mul(SECTOR as u64).and_then(|o| o.checked_add(self.disk.base())) else { return false };
        if self.plant != Plant::WriteIgnored && self.disk.write(off, &self.buf).is_err() {
            return false;
        }
        self.sectors_written += 1;
        true
    }

    fn start_read(&mut self, ext: bool) {
        self.next_lba = self.lba_of(ext);
        self.remaining = self.sector_count(ext);
        if !self.load_sector() {
            return self.fail_idnf();
        }
        self.pos = 0;
        self.state = State::DataIn;
        self.status = ST_DRDY | ST_DRQ;
        self.raise();
    }

    fn start_write(&mut self, ext: bool) {
        self.next_lba = self.lba_of(ext);
        self.remaining = self.sector_count(ext);
        let in_range = self.next_lba.checked_add(u64::from(self.remaining)).is_some_and(|end| end <= self.capacity());
        if !in_range {
            return self.fail_idnf();
        }
        self.pos = 0;
        self.state = State::DataOut;
        self.status = ST_DRDY | ST_DRQ; // no interrupt before the first sector's data, per the ATA PIO-out protocol
    }

    fn command(&mut self, cmd: u8) {
        self.cmd = cmd;
        self.error = 0;
        self.irq = false;
        match cmd {
            0xEC => self.identify(),
            0x20 | 0x21 => self.start_read(false),
            0x24 => self.start_read(true),
            0x30 | 0x31 => self.start_write(false),
            0x34 => self.start_write(true),
            0x40 | 0x42 => {
                // READ VERIFY: check the range exists, transfer nothing
                let ext = cmd == 0x42;
                let end = self.lba_of(ext).checked_add(u64::from(self.sector_count(ext)));
                if end.is_some_and(|e| e <= self.capacity()) {
                    self.status = ST_DRDY;
                    self.raise();
                } else {
                    self.fail_idnf();
                }
            }
            0xE7 | 0xEA | 0xEF | 0x91 | 0x10 | 0xE0 | 0xE1 | 0xE5 => {
                // FLUSH CACHE (+EXT), SET FEATURES, INITIALIZE DEVICE PARAMETERS, RECALIBRATE, STANDBY / IDLE IMMEDIATE, CHECK POWER MODE: nothing to do, done
                self.status = ST_DRDY;
                if cmd == 0xE5 {
                    self.count[0] = 0xFF; // active
                }
                self.raise();
            }
            _ => self.abort(), // including every DMA command: the driver falls back to PIO
        }
    }

    fn read_word(&mut self) -> u16 {
        if self.state != State::DataIn {
            return 0;
        }
        let lo = self.buf.get(self.pos).copied().unwrap_or(0);
        let hi = self.pos.checked_add(1).and_then(|p| self.buf.get(p)).copied().unwrap_or(0);
        self.pos = self.pos.saturating_add(2); // an index into a 512-byte buffer, bounded by the check below
        if self.pos >= SECTOR {
            self.remaining = self.remaining.saturating_sub(1);
            if self.cmd == 0xEC {
                self.remaining = 0;
            }
            if self.remaining == 0 {
                self.state = State::Idle;
                if self.plant != Plant::DrqNeverClears {
                    self.status = ST_DRDY;
                }
            } else {
                self.next_lba = self.next_lba.wrapping_add(1); // an LBA counter; the next load checks it against the disk
                if self.load_sector() {
                    self.pos = 0;
                    self.raise();
                } else {
                    self.fail_idnf();
                }
            }
        }
        u16::from(lo) | (u16::from(hi) << 8)
    }

    fn write_word(&mut self, v: u16) {
        if self.state != State::DataOut {
            return;
        }
        if let Some(b) = self.buf.get_mut(self.pos) {
            *b = v as u8;
        }
        if let Some(b) = self.pos.checked_add(1).and_then(|p| self.buf.get_mut(p)) {
            *b = (v >> 8) as u8;
        }
        self.pos = self.pos.saturating_add(2);
        if self.pos >= SECTOR {
            if !self.store_sector() {
                return self.fail_idnf();
            }
            self.pos = 0;
            self.remaining = self.remaining.saturating_sub(1);
            self.next_lba = self.next_lba.wrapping_add(1);
            if self.remaining == 0 {
                self.state = State::Idle;
                self.status = ST_DRDY;
            }
            self.raise();
        }
    }

    fn status_byte(&self) -> u8 {
        if self.slave_selected() {
            0x00
        } else {
            self.status & !ST_BSY
        }
    }

    fn reset(&mut self) {
        self.state = State::Idle;
        self.status = ST_DRDY;
        self.error = 1; // diagnostic code: no error
        self.count = [1, 0];
        self.lba = [[1, 0, 0], [0, 0, 0]];
        self.dev &= 0x10;
        self.dev |= 0xA0;
        self.irq = false;
    }
}

impl PortDevice for Ata {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        if port == CTL_PORT {
            return u32::from(self.status_byte()); // alternate status: reading it does not clear the interrupt
        }
        // the high-order-byte view (device control bit 7) shows the older half of the two-deep history
        let (cnt, l) = if self.ctl & 0x80 != 0 { (self.count[1], self.lba[1]) } else { (self.count[0], self.lba[0]) };
        match port.wrapping_sub(CMD_BASE) {
            0 => {
                if size >= 2 {
                    u32::from(self.read_word())
                } else {
                    u32::from(self.read_word() as u8)
                }
            }
            1 => u32::from(self.error),
            2 => u32::from(cnt),
            3 => u32::from(l[0]),
            4 => u32::from(l[1]),
            5 => u32::from(l[2]),
            6 => u32::from(self.dev),
            7 => {
                self.irq = false; // reading the status register acknowledges the interrupt
                u32::from(self.status_byte())
            }
            _ => 0xFF,
        }
    }

    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        if port == CTL_PORT {
            let v = value as u8;
            let was_srst = self.ctl & 4 != 0;
            self.ctl = v;
            if was_srst && v & 4 == 0 {
                self.reset();
            }
            return;
        }
        let b = value as u8;
        match port.wrapping_sub(CMD_BASE) {
            0 => {
                if size >= 2 {
                    self.write_word(value as u16);
                } else {
                    self.write_word(u16::from(b));
                }
            }
            1 => self.features = b,
            2 => {
                self.count[1] = self.count[0];
                self.count[0] = b;
            }
            3 => {
                self.lba[1][0] = self.lba[0][0];
                self.lba[0][0] = b;
            }
            4 => {
                self.lba[1][1] = self.lba[0][1];
                self.lba[0][1] = b;
            }
            5 => {
                self.lba[1][2] = self.lba[0][2];
                self.lba[0][2] = b;
            }
            6 => self.dev = b | 0xA0,
            7 => {
                if !self.slave_selected() {
                    self.command(b);
                }
            }
            _ => {}
        }
    }
}
