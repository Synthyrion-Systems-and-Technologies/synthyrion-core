// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-BCM5720 (MICROKERNEL-REAL-1): the policy a ring-3 NIC domain runs under -- a device-private config register granted BY NAME, and the mailbox the kernel
//! shares with it (untrusted indices, lengths and text). Each test states what the planted violation in the shipped code makes it say.
#![forbid(unsafe_code)]
use synthyrion_driver::domain::*;
use synthyrion_driver::nicbox::*;
use synthyrion_driver::{CfgDenied, GrantError, Resource};

fn nic_host() -> (DomainHost, usize, usize) {
    let mut h = DomainHost::new();
    let nic = h.create("bcm5720", 2).unwrap();
    let other = h.create("other", 2).unwrap();
    h.grant(nic, Resource::PciFn { bus: 2, dev: 0, func: 0 }).unwrap();
    h.grant(other, Resource::PciFn { bus: 0, dev: 1, func: 0 }).unwrap();
    (h, nic, other)
}

#[test]
fn a_granted_private_register_is_writable_and_its_neighbours_are_not() {
    let (mut h, nic, _) = nic_host();
    // before the grant: the register is a refused write outside the command register
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x68, 4, true, 0x1234), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)));
    h.allow_cfg_write(nic, 0x68, 4).unwrap();
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x68, 4, true, 0x1234), Ok(()), "Misc Host Control, the granted dword");
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x6C, 4, true, 0), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)), "the next dword is not granted");
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x64, 4, true, 0), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)), "the previous dword is not granted");
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x68, 2, true, 0), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)), "a different WIDTH at the same offset is not granted");
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x6A, 2, true, 0), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)), "the upper half alone is not granted");
}

#[test]
fn the_private_register_grant_does_not_widen_the_function_or_the_neighbour() {
    let (mut h, nic, other) = nic_host();
    h.allow_cfg_write(nic, 0x68, 4).unwrap();
    assert_eq!(h.check_pci(nic, 2, 0, 1, 0x68, 4, true, 0), Err(Refusal::PciFnNotGranted), "the same offset of the other port of the card");
    assert_eq!(h.check_pci(nic, 0, 1, 0, 0x68, 4, true, 0), Err(Refusal::PciFnOwnedByAnother), "the neighbour domain's function");
    assert_eq!(h.check_pci(other, 0, 1, 0, 0x68, 4, true, 0), Err(Refusal::PciRegister(CfgDenied::WriteOutsideCommand)), "the neighbour was never granted the register");
}

#[test]
fn the_standard_header_can_never_be_granted() {
    let (mut h, nic, _) = nic_host();
    for (off, w) in [(0x04u16, 2u8), (0x10, 4), (0x14, 4), (0x24, 4), (0x30, 4), (0x34, 1), (0x3C, 1), (0x00, 4), (0x3C, 4)] {
        assert_eq!(h.allow_cfg_write(nic, off, w), Err(GrantError::Conflict), "header register {off:#x}/{w}");
    }
    assert_eq!(h.allow_cfg_write(nic, 0x68, 3), Err(GrantError::Conflict), "bad width");
    assert_eq!(h.allow_cfg_write(nic, 0x69, 4), Err(GrantError::Conflict), "unaligned");
    assert_eq!(h.allow_cfg_write(nic, 0xFE, 4), Err(GrantError::Conflict), "past the legacy space");
    assert_eq!(h.allow_cfg_write(nic, 0x100, 4), Err(GrantError::Conflict), "extended space is not grantable");
    assert_eq!(h.allow_cfg_write(9, 0x68, 4), Err(GrantError::UnknownDriver));
    // and the BAR range stays refused as BarWrite even when something nearby is granted
    h.allow_cfg_write(nic, 0x68, 4).unwrap();
    assert_eq!(h.check_pci(nic, 2, 0, 0, 0x10, 4, true, 0), Err(Refusal::PciRegister(CfgDenied::BarWrite)));
}

#[test]
fn the_table_is_bounded() {
    let (mut h, nic, _) = nic_host();
    for k in 0..MAX_CFG_REGS as u16 {
        h.allow_cfg_write(nic, 0x68 + 4 * k, 4).unwrap();
    }
    assert_eq!(h.allow_cfg_write(nic, 0x90, 4), Err(GrantError::Conflict));
    assert_eq!(h.allow_cfg_write(nic, 0x68, 4), Ok(()), "granting the same register again is a no-op, not a second slot");
}

// ------------------------------------------------------------------------------------------------------------------ the mailbox

// A layout assertion over constants: it is a test on purpose, so a changed constant fails the build's tests.
#[allow(clippy::assertions_on_constants)]
#[test]
fn the_layout_fits_its_window_and_nothing_overlaps() {
    assert!(USED_BYTES <= WINDOW_BYTES);
    assert!(OFF_DIAG + DIAG_MAX <= TX_BASE, "diagnostic text ends before the first slot");
    assert!(OFF_STATS + N_STATS * 4 <= OFF_DIAG_LEN);
    assert_eq!(RX_BASE, TX_BASE + N_TX * SLOT_BYTES);
    // every field offset is distinct and aligned for its size
    let words = [OFF_STATE, OFF_ERR, OFF_LINK, OFF_EPOCH, OFF_REQ, OFF_ACK, OFF_RXEN, OFF_TX_PROD, OFF_TX_CONS, OFF_RX_PROD, OFF_RX_CONS, OFF_DIAG_LEN];
    for (i, a) in words.iter().enumerate() {
        assert_eq!(a % 4, 0);
        for b in &words[i + 1..] {
            assert_ne!(a, b);
        }
    }
    assert_eq!(OFF_MAC % 8, 0);
    assert_eq!(OFF_BEAT % 8, 0);
    // consecutive slots do not overlap, and the last receive slot ends inside the used area
    assert_eq!(tx_slot(1) - tx_slot(0), SLOT_BYTES);
    assert_eq!(tx_slot(N_TX as u32), tx_slot(0), "the counter wraps onto slot 0");
    assert_eq!(rx_slot(N_RX as u32 - 1) + SLOT_BYTES, USED_BYTES);
    assert!(rx_slot(u32::MAX) < USED_BYTES, "a wrapped counter still lands inside the ring");
    assert!(tx_slot(N_TX as u32 - 1) + SLOT_BYTES == RX_BASE, "the transmit ring ends exactly where the receive ring begins");
}

#[test]
fn pending_counts_across_the_wrap_and_rejects_a_lying_producer() {
    assert_eq!(pending(0, 0, N_RX), Pending::Count(0));
    assert_eq!(pending(5, 2, N_RX), Pending::Count(3));
    assert_eq!(pending(N_RX as u32, 0, N_RX), Pending::Count(N_RX as u32), "exactly full is legal");
    assert_eq!(pending(N_RX as u32 + 1, 0, N_RX), Pending::Corrupt, "one more than the ring holds");
    assert_eq!(pending(u32::MAX, 0, N_RX), Pending::Corrupt, "a producer that jumped");
    assert_eq!(pending(3, u32::MAX - 1, N_RX), Pending::Count(5), "the u32 counters wrap and the difference stays right");
    assert_eq!(pending(0, 1, N_RX), Pending::Corrupt, "a producer BEHIND the consumer is the same as a huge lead");
    assert!(has_room(0, 0, N_TX));
    assert!(has_room(N_TX as u32 - 1, 0, N_TX));
    assert!(!has_room(N_TX as u32, 0, N_TX), "full");
    assert!(!has_room(1000, 0, N_TX), "corrupt counts as no room, never as room");
}

#[test]
fn a_received_length_is_a_frame_the_kernel_can_hold() {
    assert!(!rx_len_ok(0));
    assert!(!rx_len_ok(13), "shorter than an Ethernet header");
    assert!(rx_len_ok(14));
    assert!(rx_len_ok(60));
    assert!(rx_len_ok(1514), "the largest frame the controller delivers");
    assert!(!rx_len_ok(1515));
    assert!(!rx_len_ok(SLOT_DATA as u32 + 1), "past the slot");
    assert!(!rx_len_ok(u32::MAX), "the wrapped length a hostile domain writes");
    assert!(!rx_len_ok(0x8000_0000));
    assert!(tx_len_ok(14) && tx_len_ok(1514) && !tx_len_ok(13) && !tx_len_ok(1515) && !tx_len_ok(usize::MAX));
}

#[test]
fn the_diagnostic_text_is_bounded_and_printable() {
    assert_eq!(diag_len(0), 0);
    assert_eq!(diag_len(100), 100);
    assert_eq!(diag_len(512), 512);
    assert_eq!(diag_len(513), 512);
    assert_eq!(diag_len(u32::MAX), 512);
    assert_eq!(diag_char(b'A'), b'A');
    assert_eq!(diag_char(b' '), b' ');
    assert_eq!(diag_char(b'~'), b'~');
    assert_eq!(diag_char(0x1B), b'?', "ESC: a terminal control sequence");
    assert_eq!(diag_char(0x7F), b'?');
    assert_eq!(diag_char(0xFF), b'?');
    assert_eq!(diag_char(b'\n'), b'?', "a newline would forge a log line");
    assert!(state_valid(STATE_FAILED) && !state_valid(4) && !state_valid(u32::MAX));
}

#[test]
fn the_magic_spells_the_protocol() {
    assert_eq!(&MAGIC.to_le_bytes(), b"BMCBOX01");
}
