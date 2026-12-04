// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The virtio console device (virtio 1.x spec section 5.3), single port, no features (no multiport, no size, no emergency write): queue 0 is receiveq (host input -> the
//! guest, `hvc0` reads it), queue 1 is transmitq (the guest's output -> a buffer the host reads).
//!
//! Lengths are guest-controlled: a transmit chain may claim gigabytes, so it is read in 4 KiB pieces and at most [`TX_CAP`] bytes of one chain are kept (the rest is
//! consumed and counted in `tx_truncated`, the chain is still returned to the driver).

use crate::mem::GuestMemory;
use crate::virtio_pci::VirtioBackend;
use crate::virtq::{Queue, QueueError};
use alloc::collections::VecDeque;
use alloc::vec::Vec;

pub const DEVICE_ID: u32 = 3;
pub const RECEIVEQ: usize = 0;
pub const TRANSMITQ: usize = 1;
/// Most bytes kept from one transmit chain.
pub const TX_CAP: u64 = 1 << 20;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsolePlant {
    None,
    /// Transmitted bytes are not recorded.
    TxDropped,
    /// A receive chain is returned with length 0 even though bytes were written into it.
    RxLengthZero,
}

#[derive(Debug, Default)]
pub struct VirtioConsole {
    out: Vec<u8>,
    rx: VecDeque<u8>,
    pub tx_truncated: u64,
    /// Diagnostic (lost-input hunt): every byte the device wrote into a guest receive buffer, first 4 KiB, and how many buffers it used.
    pub delivered: Vec<u8>,
    pub delivered_chunks: Vec<u32>,
    plant: Option<ConsolePlant>,
}

impl VirtioConsole {
    pub fn new() -> VirtioConsole {
        VirtioConsole::default()
    }

    pub fn with_plant(mut self, p: ConsolePlant) -> VirtioConsole {
        self.plant = Some(p);
        self
    }

    fn is(&self, p: ConsolePlant) -> bool {
        self.plant == Some(p)
    }

    /// Queue bytes for the guest to read.
    pub fn push_input(&mut self, data: &[u8]) {
        self.rx.extend(data.iter().copied());
    }

    /// Everything the guest has written since the last call.
    pub fn take_output(&mut self) -> Vec<u8> {
        core::mem::take(&mut self.out)
    }

    pub fn output(&self) -> &[u8] {
        &self.out
    }
}

impl VirtioBackend for VirtioConsole {
    fn device_id(&self) -> u32 {
        DEVICE_ID
    }
    fn pci_class(&self) -> u32 {
        0x07_80_00
    }
    fn features(&self) -> u32 {
        0
    }
    fn queue_count(&self) -> usize {
        2
    }
    fn config_read(&self, _off: u32, _size: u8) -> u32 {
        0
    }
    fn wants_service(&self, q: usize) -> bool {
        q == RECEIVEQ && !self.rx.is_empty()
    }
    fn reset(&mut self) {}

    fn process(&mut self, q: usize, queue: &mut Queue, mem: &mut dyn GuestMemory) -> Result<bool, QueueError> {
        let mut returned = false;
        match q {
            TRANSMITQ => {
                while let Some(chain) = queue.pop(mem)? {
                    let total = chain.readable_len();
                    let keep = total.min(TX_CAP);
                    let mut got = 0u64;
                    let mut buf = [0u8; 4096];
                    while got < keep {
                        let want = ((keep - got).min(4096)) as usize;
                        let n = chain.read_at(mem, got, &mut buf[..want])?;
                        if n == 0 {
                            break;
                        }
                        if !self.is(ConsolePlant::TxDropped) {
                            self.out.extend_from_slice(&buf[..n]);
                        }
                        got += n as u64;
                    }
                    if total > keep {
                        self.tx_truncated += 1;
                    }
                    queue.push_used(mem, chain.head, 0)?;
                    returned = true;
                }
            }
            RECEIVEQ => {
                while !self.rx.is_empty() {
                    let Some(chain) = queue.pop(mem)? else { break };
                    if chain.writable_len() == 0 {
                        return Err(QueueError::BadOrder);
                    }
                    let n = (chain.writable_len().min(self.rx.len() as u64)) as usize;
                    let data: Vec<u8> = self.rx.iter().copied().take(n).collect();
                    let w = chain.write_at(mem, 0, &data)?;
                    if self.delivered.len() < 4096 {
                        self.delivered.extend_from_slice(&data[..w.min(data.len())]);
                    }
                    if self.delivered_chunks.len() < 64 {
                        self.delivered_chunks.push(w as u32);
                    }
                    self.rx.drain(..w);
                    queue.push_used(mem, chain.head, if self.is(ConsolePlant::RxLengthZero) { 0 } else { w as u32 })?;
                    returned = true;
                }
            }
            _ => {}
        }
        Ok(returned)
    }
}

/// F27a class (b5): when may the host type the shell script? The fixture's /init writes the READY marker, then `exec sh < /dev/hvc0`: the marker is printed by an `echo` that CLOSES the tty, and the shell then
/// OPENS it again. Bytes typed between the marker and the shell's start are echoed by the line discipline and then DISCARDED when the shell takes the tty (run 20261110T114808Z: the first four script lines were
/// echoed and lost, the rest ran as the tail of an unterminated quote). The shell's own PROMPT after the marker proves the tty is open and the shell is reading it.
pub fn shell_ready_to_type(output: &[u8], marker: &[u8], prompt: &[u8]) -> bool {
    let Some(i) = output.windows(marker.len()).position(|w| w == marker) else { return false };
    let after = &output[i + marker.len()..];
    after.windows(prompt.len()).any(|w| w == prompt)
}
