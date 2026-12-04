// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The port-I/O bus: devices claim ranges of I/O ports; an access to a port nobody claims reads as all ones (the value a floating ISA bus returns) and a write to it
//! is dropped, both COUNTED so a guest probing the machine is visible.

use alloc::boxed::Box;
use alloc::vec::Vec;

/// A device on the port-I/O bus.
pub trait PortDevice {
    /// A read of `size` bytes (1, 2 or 4) at `port`; the bus masks the result to `size`.
    fn port_read(&mut self, port: u16, size: u8) -> u32;
    /// A write of the low `size` bytes of `value` at `port`.
    fn port_write(&mut self, port: u16, size: u8, value: u32);
}

/// Why a registration was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BusError {
    /// A zero-length range, or one that runs past port 0xFFFF.
    BadRange,
    /// The range overlaps a device already registered.
    Overlap,
}

struct Entry {
    first: u16,
    last: u16,
    dev: Box<dyn PortDevice>,
}

/// The bus.
#[derive(Default)]
pub struct PortBus {
    entries: Vec<Entry>,
    pub unclaimed_reads: u64,
    pub unclaimed_writes: u64,
}

const fn mask(size: u8) -> u32 {
    match size {
        1 => 0xFF,
        2 => 0xFFFF,
        _ => 0xFFFF_FFFF,
    }
}

impl PortBus {
    pub fn new() -> PortBus {
        PortBus::default()
    }

    /// Claim `count` ports from `first`. Refuses an empty range, a range past 0xFFFF, and an overlap with a device already there.
    pub fn register(&mut self, first: u16, count: u16, dev: Box<dyn PortDevice>) -> Result<(), BusError> {
        if count == 0 {
            return Err(BusError::BadRange);
        }
        let last = first.checked_add(count - 1).ok_or(BusError::BadRange)?;
        if self.entries.iter().any(|e| first <= e.last && e.first <= last) {
            return Err(BusError::Overlap);
        }
        self.entries.push(Entry { first, last, dev });
        Ok(())
    }

    fn find(&mut self, port: u16) -> Option<&mut Entry> {
        self.entries.iter_mut().find(|e| e.first <= port && port <= e.last)
    }

    pub fn read(&mut self, port: u16, size: u8) -> u32 {
        match self.find(port) {
            Some(e) => e.dev.port_read(port, size) & mask(size),
            None => {
                self.unclaimed_reads += 1;
                mask(size)
            }
        }
    }

    pub fn write(&mut self, port: u16, size: u8, value: u32) {
        match self.find(port) {
            Some(e) => e.dev.port_write(port, size, value & mask(size)),
            None => self.unclaimed_writes += 1,
        }
    }
}
