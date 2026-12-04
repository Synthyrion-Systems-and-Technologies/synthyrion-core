// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Guest physical memory behind a trait, so the VMM never knows whether the bytes are a `Vec` (host tests) or the frames an EPT object maps (the kernel path).

use alloc::vec;
use alloc::vec::Vec;

/// A refused guest-memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemError {
    /// The range is not (wholly) inside guest RAM, or its arithmetic overflowed.
    OutOfRange,
}

/// Guest physical memory.
pub trait GuestMemory {
    fn read(&self, gpa: u64, out: &mut [u8]) -> Result<(), MemError>;
    fn write(&mut self, gpa: u64, data: &[u8]) -> Result<(), MemError>;
}

/// One flat RAM region `[base, base + len)`.
#[derive(Clone, Debug)]
pub struct FlatRam {
    base: u64,
    bytes: Vec<u8>,
}

impl FlatRam {
    pub fn new(base: u64, len: usize) -> FlatRam {
        FlatRam { base, bytes: vec![0; len] }
    }

    pub fn base(&self) -> u64 {
        self.base
    }

    pub fn len(&self) -> u64 {
        self.bytes.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The byte range of `[gpa, gpa + n)` inside the region, or `None`.
    fn span(&self, gpa: u64, n: usize) -> Option<core::ops::Range<usize>> {
        let off = usize::try_from(gpa.checked_sub(self.base)?).ok()?;
        let end = off.checked_add(n)?;
        (end <= self.bytes.len()).then_some(off..end)
    }
}

impl GuestMemory for FlatRam {
    fn read(&self, gpa: u64, out: &mut [u8]) -> Result<(), MemError> {
        let r = self.span(gpa, out.len()).ok_or(MemError::OutOfRange)?;
        out.copy_from_slice(&self.bytes[r]);
        Ok(())
    }

    fn write(&mut self, gpa: u64, data: &[u8]) -> Result<(), MemError> {
        let r = self.span(gpa, data.len()).ok_or(MemError::OutOfRange)?;
        self.bytes[r].copy_from_slice(data);
        Ok(())
    }
}
