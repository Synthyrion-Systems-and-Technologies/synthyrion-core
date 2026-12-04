// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — network device abstraction + Ethernet framing (`synthyrion_netdev`).
//!
//! The safe DATA MODEL for networking: MAC addresses, Ethernet header parsing, a network-device
//! descriptor, and bounded TX/RX frame rings. This crate holds no hardware access at all: it is pure,
//! allocation-only, `#![forbid(unsafe_code)]` Rust.
//!
//! The real NIC drivers — the MMIO/DMA/IRQ that touches hardware, via `synthyrion_driver`/`synthyrion_hal` — are
//! **written, not planned** as this doc used to say: `drv_net` (virtio-net) and `drv_rtl8168`, the latter
//! proven on real Realtek silicon on the owner's machine, plus `synthyrion_virtio_nic` for the descriptor rings.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

/// 802.1Q VLAN tag parse / untag / tag (OS-NET gap 4). Pure bytes; the allowlist is the caller's.
pub mod vlan;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

/// A 48-bit IEEE 802 MAC address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacAddr(pub [u8; 6]);

impl MacAddr {
    /// The broadcast address `ff:ff:ff:ff:ff:ff`.
    pub const BROADCAST: MacAddr = MacAddr([0xFF; 6]);

    /// Construct from six octets.
    pub const fn new(bytes: [u8; 6]) -> MacAddr {
        MacAddr(bytes)
    }

    /// The raw six octets.
    pub fn bytes(&self) -> &[u8; 6] {
        &self.0
    }

    /// True only for the all-ones broadcast address.
    pub fn is_broadcast(&self) -> bool {
        self.0 == [0xFF; 6]
    }

    /// True if the multicast (group) bit — bit 0 of the first octet — is set. Broadcast is a
    /// special case of multicast, so `is_broadcast()` implies `is_multicast()`.
    pub fn is_multicast(&self) -> bool {
        self.0[0] & 0x01 != 0
    }
}

/// EtherType: IPv4 payload.
pub const ETHERTYPE_IPV4: u16 = 0x0800;
/// EtherType: ARP.
pub const ETHERTYPE_ARP: u16 = 0x0806;
/// EtherType: IPv6 payload.
pub const ETHERTYPE_IPV6: u16 = 0x86DD;

/// A parsed 14-byte Ethernet II header: destination MAC, source MAC, EtherType.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EthHeader {
    pub dst: MacAddr,
    pub src: MacAddr,
    pub ethertype: u16,
}

/// Length of an Ethernet II header in bytes: dst[6] + src[6] + ethertype[2].
pub const ETH_HEADER_LEN: usize = 14;

impl EthHeader {
    /// Serialize to the 14-byte on-wire layout: dst, src, then the EtherType big-endian.
    pub fn to_bytes(&self) -> [u8; ETH_HEADER_LEN] {
        let mut out = [0u8; ETH_HEADER_LEN];
        out[0..6].copy_from_slice(self.dst.bytes());
        out[6..12].copy_from_slice(self.src.bytes());
        out[12..14].copy_from_slice(&self.ethertype.to_be_bytes());
        out
    }

    /// Parse the 14-byte header off the front of `frame`, returning the header and the remaining
    /// payload slice. The EtherType is read big-endian (network byte order). Returns `None` if the
    /// frame is shorter than 14 bytes.
    pub fn parse(frame: &[u8]) -> Option<(EthHeader, &[u8])> {
        if frame.len() < ETH_HEADER_LEN {
            return None;
        }
        let mut dst = [0u8; 6];
        let mut src = [0u8; 6];
        dst.copy_from_slice(&frame[0..6]);
        src.copy_from_slice(&frame[6..12]);
        let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
        let header = EthHeader {
            dst: MacAddr(dst),
            src: MacAddr(src),
            ethertype,
        };
        Some((header, &frame[ETH_HEADER_LEN..]))
    }
}

/// Build a complete Ethernet II frame: 14-byte header (EtherType big-endian) followed by `payload`.
/// This is the TX-side counterpart of [`EthHeader::parse`] — what a driver hands to the NIC.
pub fn build_frame(dst: MacAddr, src: MacAddr, ethertype: u16, payload: &[u8]) -> Vec<u8> {
    let header = EthHeader { dst, src, ethertype };
    let mut out = Vec::with_capacity(ETH_HEADER_LEN + payload.len());
    out.extend_from_slice(&header.to_bytes());
    out.extend_from_slice(payload);
    out
}

/// A network device descriptor: its MAC, its MTU, and current link state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NetDevice {
    pub mac: MacAddr,
    pub mtu: u16,
    pub link_up: bool,
}

impl NetDevice {
    /// Construct a device with the given MAC and MTU; link starts down.
    pub fn new(mac: MacAddr, mtu: u16) -> NetDevice {
        NetDevice {
            mac,
            mtu,
            link_up: false,
        }
    }

    /// Set the link-up state (a driver calls this on link change).
    pub fn set_link(&mut self, up: bool) {
        self.link_up = up;
    }
}

/// A bounded FIFO queue of frames, used for a device's TX or RX ring. When full, `push` drops the
/// incoming frame rather than growing without bound.
pub struct FrameRing {
    frames: VecDeque<Vec<u8>>,
    capacity: usize,
}

impl FrameRing {
    /// Create a ring holding at most `capacity` frames.
    pub fn new(capacity: usize) -> FrameRing {
        FrameRing {
            frames: VecDeque::new(),
            capacity,
        }
    }

    /// Enqueue a frame at the back. Returns `false` (and drops the frame) if the ring is full.
    pub fn push(&mut self, frame: Vec<u8>) -> bool {
        if self.frames.len() >= self.capacity {
            return false;
        }
        self.frames.push_back(frame);
        true
    }

    /// Dequeue the oldest frame (FIFO), or `None` if empty.
    pub fn pop(&mut self) -> Option<Vec<u8>> {
        self.frames.pop_front()
    }

    /// The number of frames currently queued.
    pub fn len(&self) -> usize {
        self.frames.len()
    }

    /// True if no frames are queued.
    pub fn is_empty(&self) -> bool {
        self.frames.is_empty()
    }

    /// The maximum number of frames the ring can hold.
    pub fn capacity(&self) -> usize {
        self.capacity
    }
}

/// **K22 — carrier-loss recovery, as a pure edge detector.** (2026-09-25, lane DESKTOP1.)
///
/// # The defect this exists to close
///
/// Found live on the old desktop (KERN13/coordinator, 2026-09-25): after a cable move the switch
/// showed the port UP the whole time (and, on a second occasion, the box's MAC was even seen freshly
/// learned on it -- so the NIC transmitted something), yet the box answered nothing at all -- ARP,
/// ping, the signed remote channel -- for 44 minutes, until a power cycle. Nothing in `kernel_legacy`
/// ever looks at the PHY again once the boot-time bring-up finishes: `r8168_link_report` runs exactly
/// once, and every long-lived service loop (`net_service_8168`, `net_serve_8168` on the real RTL8168;
/// `net_service_rtl8139_run`/`net_serve_rtl8139`, the QEMU/no-8168-hardware fallback) just keeps
/// ticking the DHCP client and polling RX forever, blind to whether the physical link ever moved. A
/// carrier drop-then-restore -- a real cable reseat, or an internal PHY renegotiation the switch's own
/// link light never blinks for -- leaves the MAC/PHY and the software DHCP lease in whatever state
/// they were in when the link departed, and nothing ever revisits either. A power cycle "fixes" it
/// only because it repeats the whole bring-up from scratch.
///
/// # Why this lives in `synthyrion_netdev` and not `drv_rtl8168`
///
/// `drv_rtl8168` is optional (`kernel_legacy/Cargo.toml`: `rtl8168 = ["dep:drv_rtl8168"]`), and the QEMU
/// regression coverage for this exact mechanism has to run on the RTL8139 fallback path — QEMU has no
/// RTL8168 model at all — which builds under the `bigslot` feature ALONE, with `drv_rtl8168` absent
/// from its dependency graph (see that crate's own `Cargo.toml`: "the QEMU self-test configurations do
/// not [have drv_rtl8168] at all"). `synthyrion_netdev` is a plain, unconditional dependency of every
/// `kernel_legacy` configuration, so this is the one place both service-loop families can share it.
///
/// # What this type is, and is not
///
/// A two-state edge detector over successive `up: bool` readings, with NO MMIO, NO allocation and NO
/// notion of which NIC it watches -- `#![forbid(unsafe_code)]`, same as the rest of this crate, and
/// the same "pure decision, host-tested" shape as `drv_rtl8168::phy::verdict` and
/// `drv_rtl8168::desc`'s ring arithmetic. The kernel supplies the boolean each caller means by "up"
/// (BMSR/`PHYSts` for the RTL8168, the RTL8139's Media Status Register `LinkFail` bit for the RTL8139)
/// and runs the reinit-plus-fresh-DHCP recovery this type merely signals is due; see
/// `kernel_legacy::netsvc`'s `CARRIER_WATCH_ENABLED`/`CARRIER_POLL_TICKS` and the two service loops.
///
/// The very first reading is a BASELINE, never an edge: a driver that just finished bringing the link
/// up at boot must not immediately decide the (imaginary) prior state was "down" and treat its own
/// successful bring-up as a restore.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CarrierWatch {
    last_up: Option<bool>,
}

/// What changed (if anything) between the previous reading fed to [`CarrierWatch::note`] and this one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CarrierEvent {
    /// No transition: either the reading matches the last one, or this is the very first reading
    /// (there is no "previous state" to have transitioned from).
    Same,
    /// A link that was up is now down.
    WentDown,
    /// A link that was DOWN (an actual prior down reading, not merely "no reading yet") is now up --
    /// the moment K22's fix acts on: re-init the NIC and force a fresh DHCP negotiation, because
    /// whatever the MAC/PHY and the DHCP lease were doing before is not to be trusted after a carrier
    /// loss this driver never watched for until now.
    Restored,
}

impl CarrierWatch {
    /// A watch with no history yet -- its first [`note`](Self::note) call is always a baseline.
    pub const fn new() -> Self {
        CarrierWatch { last_up: None }
    }

    /// Feed one link-up reading (already latch-cleared/double-read by the caller, exactly as the
    /// kernel's own BMSR double-read or a raw `PHYSts`/MSR bit already is); returns the transition, if
    /// any, since the previous reading.
    pub fn note(&mut self, up: bool) -> CarrierEvent {
        let event = match self.last_up {
            None => CarrierEvent::Same,
            Some(true) if !up => CarrierEvent::WentDown,
            Some(false) if up => CarrierEvent::Restored,
            _ => CarrierEvent::Same,
        };
        self.last_up = Some(up);
        event
    }

    /// The last reading this watch was fed, or `None` before the first [`note`](Self::note) call.
    /// Diagnostic only -- no caller needs this to decide anything [`note`](Self::note) does not
    /// already decide.
    pub const fn last_known_up(&self) -> Option<bool> {
        self.last_up
    }
}

/// **RX LIVENESS** (SALVAGE-KERN, 2026-10-01). The GUI image went deaf on the old desktop's real RTL8168 a few
/// minutes after boot: the service loop took ONE frame per lap, repainting between laps, against a card whose
/// receive ring is four descriptors, and nothing noticed that the card had stopped delivering. This is the pure
/// decision half of the cure, host-tested: count what a lap delivered, and say when a link that is UP and
/// addressed has gone `stall_after` ticks without a single frame -- a LAN always carries some ARP/mDNS/DHCP, so
/// total silence on a live link means the receive engine, not the network.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxWatch {
    last_rx: u64,
    stall_after: u64,
    frames: u32,
    stalls: u32,
    max_lap: u32,
}

impl RxWatch {
    /// A watch that has just been (re)started at tick `now`: the clock for "nothing arrived" starts here.
    pub const fn new(now: u64, stall_after: u64) -> Self {
        RxWatch { last_rx: now, stall_after, frames: 0, stalls: 0, max_lap: 0 }
    }

    /// Record one lap of the service loop at tick `now` that drained `got` frames from the card.
    pub fn lap(&mut self, now: u64, got: u32) {
        if got > 0 {
            self.last_rx = now;
            self.frames = self.frames.wrapping_add(got);
            if got > self.max_lap {
                self.max_lap = got;
            }
        }
    }

    /// True exactly when the receive engine should be re-armed: the link is up, the host is addressed, and no frame
    /// has arrived for `stall_after` ticks. Acting on it restarts the silence clock, so a card that stays dead is
    /// retried once per `stall_after`, never in a tight loop; a down link or an unaddressed host never counts.
    pub fn stalled(&mut self, now: u64, link_up: bool, configured: bool) -> bool {
        if !link_up || !configured {
            // Not a stall: nothing was expected. Do not let the silence clock run through an outage.
            self.last_rx = now;
            return false;
        }
        if now.wrapping_sub(self.last_rx) >= self.stall_after {
            self.last_rx = now;
            self.stalls = self.stalls.saturating_add(1);
            return true;
        }
        false
    }

    /// Frames delivered since the watch started.
    pub const fn frames(&self) -> u32 {
        self.frames
    }
    /// Stalls declared since the watch started.
    pub const fn stalls(&self) -> u32 {
        self.stalls
    }
    /// The most frames any single lap drained (a ring of N descriptors can never exceed N per lap).
    pub const fn max_lap(&self) -> u32 {
        self.max_lap
    }
}

/// **TX PROGRESS** (KERNEL-15, 2026-10-15; found on silicon). After a 12-minute broadcast storm the old desktop's RTL8168 went
/// permanently SILENT -- link up, the switch never learned its MAC again -- until a power cycle: the single TX descriptor stayed
/// owned by the card, so every send found it busy and gave up, and nothing ever looked at that. The pure decision half of the cure:
/// count transmits that could not even be posted, IN A ROW; one that posts clears the count. `stuck` is true exactly when the run
/// reaches `after` and the NIC must be reset; acting on it restarts the count, so a card that stays dead is retried once per `after`
/// failures, never in a tight loop. A host that sends nothing never trips it (no send, no failure).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TxWatch {
    in_a_row: u32,
    after: u32,
    resets: u32,
}

impl TxWatch {
    /// A watch that declares the transmitter stuck after `after` failed posts in a row.
    pub const fn new(after: u32) -> Self {
        TxWatch { in_a_row: 0, after, resets: 0 }
    }

    /// Record one transmit attempt: `posted` is false when the descriptor never came back from the card.
    pub fn note(&mut self, posted: bool) {
        if posted {
            self.in_a_row = 0;
        } else {
            self.in_a_row = self.in_a_row.saturating_add(1);
        }
    }

    /// True exactly when the failed-post run has reached the limit: reset the NIC. Restarts the run.
    pub fn stuck(&mut self) -> bool {
        if self.in_a_row >= self.after {
            self.in_a_row = 0;
            self.resets = self.resets.saturating_add(1);
            return true;
        }
        false
    }

    /// Resets declared since the watch started.
    pub const fn resets(&self) -> u32 {
        self.resets
    }
}

/// The RTL8168's interrupt-status bits that mean the RECEIVER has fallen over under load (RDU bit 4: no descriptor free; FOVW bit 6:
/// RX FIFO overflow). Either one on an 8168 can leave the receive engine stopped until the part is reset (Realtek errata for the early
/// revisions; Linux r8169 resets on them), so the service loop treats a SET bit as "redo the bring-up".
pub const RTL8168_ISR_RX_OVERFLOW: u16 = 0x0010 | 0x0040;

/// True when an ISR reading shows an RX overflow.
pub const fn rx_overflowed(isr: u16) -> bool {
    isr & RTL8168_ISR_RX_OVERFLOW != 0
}

/// What a supervised NIC should do next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NicAction {
    /// Carry on.
    Nothing,
    /// Redo the full bring-up (soft reset, rings, receiver, transmitter): the card has stopped doing its job.
    Reset,
}

/// **THE NIC SUPERVISOR** (KERNEL-15, storm-hang fix). The one place that decides "this card is sick" from the two facts the RTL8168 service loops can observe:
/// how many transmits in a row could not even be posted (the single TX descriptor stayed owned by the card), and the interrupt-status register's RX-overflow
/// bits (no free descriptor / FIFO overflow, either of which can leave the receive engine stopped on the early revisions). Pure: the kernel feeds it the
/// numbers and performs the `Reset` it answers with; `tests/nic_supervisor.rs` drives it against a model NIC that goes dead exactly the way the desktop did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NicSupervisor {
    tx_after: u32,
    tx_resets: u32,
    rx_resets: u32,
    /// The receive-descriptor count at the previous tick, and how many ticks in a row an overflow bit was set while that count did not move.
    last_rx: u32,
    dead_ticks: u32,
}

/// Consecutive ticks with an RX-overflow bit AND no received frame before the receiver is called dead. (Silicon 2026-10-16: the first rule, "reset on any one
/// overflow bit", fired about once a second on the desktop's busy LAN -- 32 times in one boot, every one throwing away the DHCP exchange in progress -- while
/// frames were still arriving. An overflow with frames still flowing is load, not a dead receiver.)
pub const RX_DEAD_TICKS: u32 = 3;

impl NicSupervisor {
    /// Reset after `tx_after` failed transmit posts in a row, or after [`RX_DEAD_TICKS`] ticks in a row with an RX-overflow status bit and no frame received.
    pub const fn new(tx_after: u32) -> Self {
        NicSupervisor { tx_after, tx_resets: 0, rx_resets: 0, last_rx: 0, dead_ticks: 0 }
    }

    /// `tx_fail_streak`: failed posts since the last good one. `isr`: the interrupt-status register as read (0 when unknown). `rx_reaped`: a count of receive
    /// descriptors reaped so far (any value that moves whenever the receiver delivers; wraps).
    pub fn check(&mut self, tx_fail_streak: u32, isr: u16, rx_reaped: u32) -> NicAction {
        let moved = rx_reaped != self.last_rx;
        self.last_rx = rx_reaped;
        if tx_fail_streak >= self.tx_after {
            self.tx_resets = self.tx_resets.saturating_add(1);
            return NicAction::Reset;
        }
        if rx_overflowed(isr) && !moved {
            self.dead_ticks = self.dead_ticks.saturating_add(1);
            if self.dead_ticks >= RX_DEAD_TICKS {
                self.dead_ticks = 0;
                self.rx_resets = self.rx_resets.saturating_add(1);
                return NicAction::Reset;
            }
        } else if moved || !rx_overflowed(isr) {
            self.dead_ticks = 0;
        }
        NicAction::Nothing
    }

    /// Resets declared because the transmitter was stuck.
    pub const fn tx_resets(&self) -> u32 {
        self.tx_resets
    }
    /// Resets declared because of an RX overflow.
    pub const fn rx_resets(&self) -> u32 {
        self.rx_resets
    }
}

impl Default for CarrierWatch {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn broadcast_mac_detected() {
        let mac = MacAddr::BROADCAST;
        assert!(mac.is_broadcast());
        assert!(mac.is_multicast()); // broadcast is a multicast special case
        assert_eq!(mac.bytes(), &[0xFF; 6]);
        assert_eq!(MacAddr::new([0xFF; 6]), MacAddr::BROADCAST);
    }

    #[test]
    fn multicast_bit_detected() {
        // bit0 of the first octet set -> multicast
        let mac = MacAddr::new([0x01, 0x00, 0x5E, 0x00, 0x00, 0x01]);
        assert!(mac.is_multicast());
        assert!(!mac.is_broadcast());
    }

    #[test]
    fn unicast_mac_is_neither() {
        // first octet 0x00 -> bit0 clear -> unicast
        let mac = MacAddr::new([0x00, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E]);
        assert!(!mac.is_multicast());
        assert!(!mac.is_broadcast());
        assert_eq!(mac.bytes(), &[0x00, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E]);
    }

    #[test]
    fn parse_valid_frame_header_and_payload() {
        let payload = [0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x11, 0x22]; // N = 7
        let mut frame = Vec::new();
        frame.extend_from_slice(&[0x01, 0x00, 0x5E, 0x11, 0x22, 0x33]); // dst
        frame.extend_from_slice(&[0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]); // src
        frame.extend_from_slice(&[0x08, 0x00]); // ethertype big-endian = IPv4
        frame.extend_from_slice(&payload);

        let (header, rest) = EthHeader::parse(&frame).expect("header should parse");
        assert_eq!(header.dst, MacAddr::new([0x01, 0x00, 0x5E, 0x11, 0x22, 0x33]));
        assert_eq!(header.src, MacAddr::new([0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]));
        assert_eq!(header.ethertype, ETHERTYPE_IPV4);
        assert_eq!(header.ethertype, 0x0800); // big-endian decode, not 0x0008
        assert_eq!(rest.len(), payload.len()); // payload length N
        assert_eq!(rest, &payload);
    }

    #[test]
    fn parse_ethertype_variants_big_endian() {
        let mk = |et: [u8; 2]| {
            let mut f = Vec::new();
            f.extend_from_slice(&[0u8; 6]);
            f.extend_from_slice(&[0u8; 6]);
            f.extend_from_slice(&et);
            f
        };
        assert_eq!(EthHeader::parse(&mk([0x08, 0x06])).unwrap().0.ethertype, ETHERTYPE_ARP);
        assert_eq!(EthHeader::parse(&mk([0x86, 0xDD])).unwrap().0.ethertype, ETHERTYPE_IPV6);
    }

    #[test]
    fn parse_short_frame_returns_none() {
        let frame = [0u8; 10]; // < 14 bytes
        assert!(EthHeader::parse(&frame).is_none());
        // exactly 14 bytes (header only, zero payload) parses with empty payload
        let exact = [0u8; 14];
        let (_, rest) = EthHeader::parse(&exact).unwrap();
        assert!(rest.is_empty());
    }

    #[test]
    fn to_bytes_roundtrips_with_parse() {
        let h = EthHeader {
            dst: MacAddr::new([0x01, 0x00, 0x5E, 0x11, 0x22, 0x33]),
            src: MacAddr::new([0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE]),
            ethertype: ETHERTYPE_ARP,
        };
        let bytes = h.to_bytes();
        assert_eq!(bytes.len(), ETH_HEADER_LEN);
        // Byte-exact wire layout: dst[0..6], src[6..12], ethertype big-endian [12..14].
        assert_eq!(&bytes[0..6], h.dst.bytes());
        assert_eq!(&bytes[6..12], h.src.bytes());
        assert_eq!(bytes[12], 0x08);
        assert_eq!(bytes[13], 0x06);
        // parse recovers the header exactly, with empty payload.
        let (back, rest) = EthHeader::parse(&bytes).unwrap();
        assert_eq!(back, h);
        assert!(rest.is_empty());
    }

    #[test]
    fn build_frame_prepends_header_and_roundtrips() {
        let dst = MacAddr::BROADCAST;
        let src = MacAddr::new([0x52, 0x54, 0x00, 0x12, 0x34, 0x56]);
        let payload = [0xDE, 0xAD, 0xBE, 0xEF];
        let frame = build_frame(dst, src, ETHERTYPE_IPV4, &payload);

        assert_eq!(frame.len(), ETH_HEADER_LEN + payload.len());
        let (h, rest) = EthHeader::parse(&frame).unwrap();
        assert_eq!(h.dst, dst);
        assert_eq!(h.src, src);
        assert_eq!(h.ethertype, ETHERTYPE_IPV4);
        assert_eq!(rest, &payload);
    }

    #[test]
    fn build_frame_empty_payload_is_header_only() {
        let frame = build_frame(
            MacAddr::new([2, 0, 0, 0, 0, 1]),
            MacAddr::new([2, 0, 0, 0, 0, 2]),
            ETHERTYPE_IPV6,
            &[],
        );
        assert_eq!(frame.len(), ETH_HEADER_LEN);
        let (h, rest) = EthHeader::parse(&frame).unwrap();
        assert_eq!(h.ethertype, ETHERTYPE_IPV6);
        assert!(rest.is_empty());
    }

    #[test]
    fn netdevice_construct_and_link() {
        let mut dev = NetDevice::new(MacAddr::new([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]), 1500);
        assert_eq!(dev.mtu, 1500);
        assert!(!dev.link_up);
        dev.set_link(true);
        assert!(dev.link_up);
        dev.set_link(false);
        assert!(!dev.link_up);
    }

    #[test]
    fn frame_ring_push_until_full() {
        let mut ring = FrameRing::new(2);
        assert_eq!(ring.capacity(), 2);
        assert!(ring.is_empty());
        assert!(ring.push(alloc::vec![1, 2, 3]));
        assert!(ring.push(alloc::vec![4, 5]));
        assert_eq!(ring.len(), 2);
        // ring full -> extra push returns false and drops the frame
        assert!(!ring.push(alloc::vec![6]));
        assert_eq!(ring.len(), 2);
    }

    #[test]
    fn frame_ring_pop_fifo_order() {
        let mut ring = FrameRing::new(3);
        ring.push(alloc::vec![0xA]);
        ring.push(alloc::vec![0xB]);
        ring.push(alloc::vec![0xC]);
        assert_eq!(ring.len(), 3);
        assert_eq!(ring.pop(), Some(alloc::vec![0xA]));
        assert_eq!(ring.pop(), Some(alloc::vec![0xB]));
        assert_eq!(ring.len(), 1);
        // after popping two, a push fits again
        assert!(ring.push(alloc::vec![0xD]));
        assert_eq!(ring.pop(), Some(alloc::vec![0xC]));
        assert_eq!(ring.pop(), Some(alloc::vec![0xD]));
        assert_eq!(ring.pop(), None);
        assert!(ring.is_empty());
    }
}
