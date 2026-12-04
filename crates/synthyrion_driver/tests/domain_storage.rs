// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-STORAGE (MICROKERNEL-REAL-1): shared windows, grant queries and per-endpoint IPC between domains, driven both ways (every refusal named; the
//! planted permissive host lets the same accesses through, which is what shows the refusals are doing the stopping).
#![forbid(unsafe_code)]
use synthyrion_driver::domain::*;
use synthyrion_driver::{GrantError, Resource};

fn storage_host() -> (DomainHost, usize, usize, usize, usize) {
    // ahci holds the controller; synthyrionfs holds no hardware at all; two shared windows join them (a sector buffer, a mailbox with the kernel)
    let mut h = DomainHost::new();
    let ahci = h.create("ahci", 8).unwrap();
    let fs = h.create("synthyrionfs", 8).unwrap();
    h.grant(ahci, Resource::PciFn { bus: 0, dev: 3, func: 0 }).unwrap();
    h.grant(ahci, Resource::Mmio { base: 0xFEB0_0000, len: 0x2000 }).unwrap();
    h.grant(ahci, Resource::Irq(11)).unwrap();
    h.grant(ahci, Resource::Dma { base: 0x1CA_0000, len: 0x6000 }).unwrap();
    let sector_buf = h.create_shared(0x1C3_0000, 0x5000).unwrap();
    let mailbox = h.create_shared(0x1C4_0000, 0x5000).unwrap();
    h.grant_shared(ahci, sector_buf, true).unwrap();
    h.grant_shared(fs, sector_buf, true).unwrap();
    h.grant_shared(fs, mailbox, true).unwrap();
    h.grant_endpoints(ahci, 1 << 9, 1 << 8).unwrap(); // sends replies on 9, receives requests on 8
    h.grant_endpoints(fs, (1 << 8) | (1 << 17), (1 << 9) | (1 << 16)).unwrap();
    (h, ahci, fs, sector_buf, mailbox)
}

#[test]
fn a_shared_window_is_held_by_name_by_each_holder() {
    let (mut h, ahci, fs, _sb, _mb) = storage_host();
    assert_eq!(h.check_shared(ahci, 0x1C3_0000, 0x1000, true), Ok(()));
    assert_eq!(h.check_shared(fs, 0x1C3_0000, 0x5000, true), Ok(()));
    assert_eq!(h.check_shared(fs, 0x1C4_0000, 16, false), Ok(()));
    // the sector-buffer holder that is not a holder of the mailbox is refused, by name
    assert_eq!(h.check_shared(ahci, 0x1C4_0000, 16, false), Err(Refusal::SharedNotHeld));
    assert_eq!(Refusal::SharedNotHeld.label(), "shared-window-not-granted");
    // one byte past the window, and straddling its start
    assert_eq!(h.check_shared(fs, 0x1C3_0000 + 0x4FF8, 16, false), Err(Refusal::SharedNotHeld));
    assert_eq!(h.check_shared(fs, 0x1C3_0000 - 8, 16, false), Err(Refusal::SharedNotHeld));
    assert_eq!(h.check_shared(fs, 0x1C3_0000, 0, false), Err(Refusal::SharedNotHeld), "an empty range is not an access");
}

#[test]
fn a_read_only_holder_cannot_write() {
    let (mut h, ahci, _fs, _sb, _mb) = storage_host();
    let policy = h.create_shared(0x1C5_0000, 0x1000).unwrap();
    h.grant_shared(ahci, policy, false).unwrap(); // the driver may READ its policy, never write it
    assert_eq!(h.check_shared(ahci, 0x1C5_0000, 64, false), Ok(()));
    assert_eq!(h.check_shared(ahci, 0x1C5_0000, 64, true), Err(Refusal::SharedReadOnly));
    assert_eq!(Refusal::SharedReadOnly.label(), "shared-window-read-only");
    assert!(h.shared_of(ahci).any(|(w, rw)| w.base == 0x1C5_0000 && !rw));
}

#[test]
fn shared_windows_never_overlap_hardware_grants_or_each_other() {
    let (mut h, ahci, fs, _sb, _mb) = storage_host();
    // a window over the AHCI DMA arena would make the same RAM both a device's and a mailbox
    assert_eq!(h.create_shared(0x1CA_2000, 0x1000), Err(GrantError::Conflict));
    assert_eq!(h.create_shared(0xFEB0_1000, 0x1000), Err(GrantError::Conflict), "over an MMIO grant");
    assert_eq!(h.create_shared(0x1C3_4000, 0x2000), Err(GrantError::Conflict), "over another shared window");
    assert_eq!(h.create_shared(0x1C9_0000, 0), Err(GrantError::Conflict), "empty");
    // and the other order: a DMA/MMIO grant over a shared window is refused
    assert!(h.grant(fs, Resource::Dma { base: 0x1C3_1000, len: 0x1000 }).is_err());
    assert!(h.grant(ahci, Resource::Mmio { base: 0x1C4_0000, len: 0x1000 }).is_err());
}

#[test]
fn the_planted_permissive_host_lets_the_shared_access_through() {
    let (mut h, ahci, _fs, _sb, _mb) = storage_host();
    assert!(h.check_shared(ahci, 0x1C4_0000, 16, false).is_err());
    h.plant_permit_all();
    assert_eq!(h.check_shared(ahci, 0x1C4_0000, 16, true), Ok(()));
}

#[test]
fn a_domain_can_ask_what_it_was_granted_and_nothing_else() {
    let (h, ahci, fs, _sb, _mb) = storage_host();
    assert_eq!(h.grant_query(ahci, GrantKind::PciFn, 0, 0), Some(3 << 8));
    assert_eq!(h.grant_query(ahci, GrantKind::PciFn, 1, 0), None);
    assert_eq!(h.grant_query(ahci, GrantKind::Mmio, 0, 0), Some(0xFEB0_0000));
    assert_eq!(h.grant_query(ahci, GrantKind::Mmio, 0, 1), Some(0x2000));
    assert_eq!(h.grant_query(ahci, GrantKind::Irq, 0, 0), Some(11));
    assert_eq!(h.grant_query(ahci, GrantKind::Dma, 0, 0), Some(0x1CA_0000));
    assert_eq!(h.grant_query(ahci, GrantKind::Dma, 0, 1), Some(0x6000));
    assert_eq!(h.grant_query(ahci, GrantKind::Shared, 0, 0), Some(0x1C3_0000));
    assert_eq!(h.grant_query(ahci, GrantKind::Shared, 0, 2), Some(1));
    // the file-system domain holds no hardware: it learns that, and nothing about the driver's grants
    assert_eq!(h.grant_query(fs, GrantKind::PciFn, 0, 0), None);
    assert_eq!(h.grant_query(fs, GrantKind::Mmio, 0, 0), None);
    assert_eq!(h.grant_query(fs, GrantKind::Dma, 0, 0), None);
    assert_eq!(h.grant_query(fs, GrantKind::Shared, 0, 0), Some(0x1C3_0000));
    assert_eq!(h.grant_query(99, GrantKind::Shared, 0, 0), None);
    assert_eq!(GrantKind::from_u64(3), Some(GrantKind::Dma));
    assert_eq!(GrantKind::from_u64(0), None);
    assert_eq!(GrantKind::from_u64(6), None);
}

#[test]
fn endpoints_carry_messages_between_the_holders_and_only_them() {
    let (mut h, ahci, fs, _sb, _mb) = storage_host();
    // fs -> ahci on 8
    assert_eq!(h.ipc_send(fs, 8, &[1; MSG_LEN]), Ok(()));
    assert_eq!(h.ipc_recv(ahci, 8), Ok(Some([1; MSG_LEN])));
    assert_eq!(h.ipc_recv(ahci, 8), Ok(None));
    // ahci -> fs on 9
    assert_eq!(h.ipc_send(ahci, 9, &[2; MSG_LEN]), Ok(()));
    assert_eq!(h.ipc_recv(fs, 9), Ok(Some([2; MSG_LEN])));
    // the file-system domain may not send where the driver replies, nor receive the driver's requests, nor touch the kernel's control endpoint 12
    assert_eq!(h.ipc_send(fs, 9, &[0; MSG_LEN]), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.ipc_recv(fs, 8), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.ipc_send(fs, 12, &[0; MSG_LEN]), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.ipc_send(ahci, 12, &[0; MSG_LEN]), Err(Refusal::EndpointNotGranted));
    // the kernel is ring 0: any endpoint
    assert_eq!(h.kernel_send(12, &[3; MSG_LEN]), Ok(()));
    assert_eq!(h.kernel_recv(12), Some([3; MSG_LEN]));
    assert_eq!(h.kernel_recv(12), None);
    // an endpoint number past the table is refused by name even for the planted permissive host (it must not index past the rings)
    assert_eq!(h.ipc_send(fs, 40, &[0; MSG_LEN]), Err(Refusal::EndpointNotGranted));
    h.plant_permit_all();
    assert_eq!(h.ipc_send(fs, 40, &[0; MSG_LEN]), Err(Refusal::EndpointNotGranted));
    assert_eq!(h.ipc_send(fs, 12, &[4; MSG_LEN]), Ok(()), "the plant is what makes the ungranted endpoint work");
}

#[test]
fn a_full_endpoint_drops_and_counts_and_a_restart_clears_the_request_queue() {
    let (mut h, ahci, fs, _sb, _mb) = storage_host();
    for i in 0..RING_DEPTH {
        assert_eq!(h.ipc_send(fs, 8, &[i as u8; MSG_LEN]), Ok(()));
    }
    assert_eq!(h.ipc_send(fs, 8, &[9; MSG_LEN]), Err(Refusal::IpcFull));
    assert_eq!(h.ipc_stats(8), (RING_DEPTH as u64, 1, RING_DEPTH));
    // the driver restarts: what it had not answered is gone (its client retries); the replies already queued for the client stay
    h.ipc_send(ahci, 9, &[7; MSG_LEN]).unwrap();
    h.ipc_reset_recv(ahci);
    assert_eq!(h.ipc_stats(8).2, 0, "the request queue is empty after the restart");
    assert_eq!(h.ipc_stats(8).0, RING_DEPTH as u64, "the counters survive");
    assert_eq!(h.ipc_recv(fs, 9), Ok(Some([7; MSG_LEN])), "a reply addressed to the client is not the driver's to forget");
}
