// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The EHCI firmware-to-OS ownership handoff, done by the KERNEL on behalf of a ring-3 USB domain** (lane KERNEL-FINISH, 2026-10-19).
//!
//! WHY THE KERNEL AND NOT THE DOMAIN. EHCI §5 puts a "legacy support" extended capability in the controller's PCI configuration space: a firmware-owned semaphore
//! (bit 16) and an OS-owned semaphore (bit 24) in `USBLEGSUP`, and the SMI enables of `USBLEGCTLSTS` in the next dword. A domain may not write that space: the
//! register policy ([`crate::pci_cfg_check`]) allows a granted function's command register and its interrupt-line byte and nothing else, because the capability
//! list is where MSI enables live. MEASURED on the test server (2026-10-19): the domain's ownership write was refused, the firmware-owned bit stayed set, and the EHCI pass ended
//! `firmware-handoff-timeout` -- no USB. So the handoff is a platform act, and the platform performs it BEFORE the domain starts, by this function.
//!
//! WHAT IT DOES: walk the extended-capability chain from `eecp`; at the legacy-support capability set the OS-owned semaphore and wait for the firmware-owned one to
//! drop (a firmware that is listening drops it within a few milliseconds). If it does not drop within `max_wait_ms`, take the controller anyway (the firmware's SMI
//! handler is gone or never ran: after `ExitBootServices` nobody else is going to use it): clear the firmware-owned bit ourselves. Either way, switch every SMI enable off
//! and clear every SMI status, so the firmware cannot trap into SMM on a USB event the OS now owns. Pure, over [`CfgAccess`], so both directions and the planted
//! "never takes it" are proved on the host.

/// Configuration-space access to ONE function, by byte offset (always dword-aligned here), plus a millisecond delay.
pub trait CfgAccess {
    /// Read the dword at `off`.
    fn read(&mut self, off: u8) -> u32;
    /// Write the dword at `off`.
    fn write(&mut self, off: u8, value: u32);
    /// Wait about `ms` milliseconds.
    fn wait_ms(&mut self, ms: u32);
}

/// How the handoff ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Handoff {
    /// No legacy-support capability: nothing to take from a firmware.
    NoCapability,
    /// The firmware released the controller when asked.
    Released,
    /// The firmware did not release it within the wait; the kernel took it.
    Taken,
}

/// `USBLEGSUP` firmware-owned semaphore.
pub const FW_OWNED: u32 = 1 << 16;
/// `USBLEGSUP` OS-owned semaphore.
pub const OS_OWNED: u32 = 1 << 24;
/// `USBLEGCTLSTS` write that turns every SMI enable (bits 15:0) off and clears every status bit (31:16, write-1-to-clear).
pub const SMI_OFF_CLEAR: u32 = 0xFFFF_0000;

/// Perform the handoff for the controller whose `HCCPARAMS` EECP field is `eecp` (0 or below 0x40: no extended capabilities).
pub fn ehci_take<C: CfgAccess>(cfg: &mut C, eecp: u8, max_wait_ms: u32) -> Handoff {
    let mut off = eecp;
    let mut hops = 0;
    while off >= 0x40 && hops < 16 {
        let dw = cfg.read(off);
        if dw & 0xFF == 1 {
            cfg.write(off, dw | OS_OWNED);
            let mut waited = 0;
            let mut released = false;
            loop {
                if cfg.read(off) & FW_OWNED == 0 {
                    released = true;
                    break;
                }
                if waited >= max_wait_ms {
                    break;
                }
                cfg.wait_ms(1);
                waited += 1;
            }
            if !released {
                // the firmware never answered: the semaphore is ours to clear
                let now = cfg.read(off);
                cfg.write(off, (now & !FW_OWNED) | OS_OWNED);
            }
            cfg.write(off + 4, SMI_OFF_CLEAR);
            return if released { Handoff::Released } else { Handoff::Taken };
        }
        off = ((dw >> 8) & 0xFF) as u8;
        hops += 1;
    }
    Handoff::NoCapability
}
