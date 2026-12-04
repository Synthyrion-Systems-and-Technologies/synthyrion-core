// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A tiny simulated network for the virtio-net device model: ONE gateway host on the wire that answers ARP requests for its address and ICMP echo requests sent to it. Written from the
//! protocol layouts (Ethernet II, RFC 826 ARP, RFC 791 IPv4, RFC 792 ICMP echo, RFC 1071 internet checksum): facts, not ported source. Every length, count and checksum in a frame is
//! GUEST-CONTROLLED: a short frame, a header length below 20 bytes, a total length past the frame, a bad header or ICMP checksum, a fragment, a non-echo ICMP type are each counted and
//! dropped, never a panic and never answered. All arithmetic on lengths is bounds-checked slicing or `checked_*`.

use alloc::vec::Vec;

pub const ETH_HLEN: usize = 14;
pub const ETHERTYPE_ARP: u16 = 0x0806;
pub const ETHERTYPE_IPV4: u16 = 0x0800;
const ARP_LEN: usize = 28;
const IP_MIN_HLEN: usize = 20;
const ICMP_ECHO_REQUEST: u8 = 8;
const ICMP_ECHO_REPLY: u8 = 0;

/// A defect to plant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GatewayPlant {
    None,
    /// ARP requests are not answered.
    NoArp,
    /// The ICMP echo reply carries a wrong ICMP checksum.
    BadReplyChecksum,
    /// The IPv4 header checksum of a request is not verified (a corrupt frame is answered).
    NoRequestChecksumCheck,
}

/// RFC 1071: the ones-complement sum of 16-bit big-endian words (an odd trailing byte is padded with zero), complemented. A buffer that already holds its own correct checksum sums to 0.
pub fn inet_checksum(data: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    let mut i = 0;
    while i + 1 < data.len() {
        sum += u32::from(u16::from_be_bytes([data[i], data[i + 1]]));
        i += 2;
    }
    if i < data.len() {
        sum += u32::from(data[i]) << 8;
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !(sum as u16)
}

#[derive(Clone, Debug)]
pub struct Gateway {
    pub mac: [u8; 6],
    pub ip: [u8; 4],
    plant: GatewayPlant,
    pub arp_replies: u64,
    pub echo_replies: u64,
    /// Well-formed frames that are not for this gateway or not something it answers (e.g. IPv6, DHCP, an ARP for another address).
    pub ignored: u64,
    /// Frames that are not well formed (too short, bad lengths, bad checksum).
    pub malformed: u64,
}

impl Gateway {
    pub fn new(mac: [u8; 6], ip: [u8; 4]) -> Gateway {
        Gateway { mac, ip, plant: GatewayPlant::None, arp_replies: 0, echo_replies: 0, ignored: 0, malformed: 0 }
    }

    pub fn with_plant(mut self, p: GatewayPlant) -> Gateway {
        self.plant = p;
        self
    }

    /// One frame from the guest; the frame to put on the wire back to it, if any.
    pub fn handle(&mut self, frame: &[u8]) -> Option<Vec<u8>> {
        if frame.len() < ETH_HLEN {
            self.malformed += 1;
            return None;
        }
        let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
        let body = &frame[ETH_HLEN..];
        match ethertype {
            ETHERTYPE_ARP => self.arp(frame, body),
            ETHERTYPE_IPV4 => self.ipv4(frame, body),
            _ => {
                self.ignored += 1;
                None
            }
        }
    }

    fn arp(&mut self, frame: &[u8], b: &[u8]) -> Option<Vec<u8>> {
        if b.len() < ARP_LEN {
            self.malformed += 1;
            return None;
        }
        // hardware type 1 (Ethernet), protocol 0x0800, hardware length 6, protocol length 4
        if b[0..2] != [0, 1] || b[2..4] != [8, 0] || b[4] != 6 || b[5] != 4 {
            self.malformed += 1;
            return None;
        }
        let oper = u16::from_be_bytes([b[6], b[7]]);
        let (sha, spa, tpa) = (&b[8..14], &b[14..18], &b[24..28]);
        if oper != 1 || tpa != self.ip || self.plant == GatewayPlant::NoArp {
            self.ignored += 1;
            return None;
        }
        let mut out = Vec::with_capacity(60);
        out.extend_from_slice(sha); // eth dst: the asker
        out.extend_from_slice(&self.mac);
        out.extend_from_slice(&ETHERTYPE_ARP.to_be_bytes());
        out.extend_from_slice(&[0, 1, 8, 0, 6, 4, 0, 2]); // reply
        out.extend_from_slice(&self.mac);
        out.extend_from_slice(&self.ip);
        out.extend_from_slice(sha);
        out.extend_from_slice(spa);
        out.resize(60, 0); // Ethernet minimum frame (without the FCS)
        let _ = frame;
        self.arp_replies += 1;
        Some(out)
    }

    fn ipv4(&mut self, frame: &[u8], b: &[u8]) -> Option<Vec<u8>> {
        if b.len() < IP_MIN_HLEN || b[0] >> 4 != 4 {
            self.malformed += 1;
            return None;
        }
        let ihl = usize::from(b[0] & 0xF) * 4;
        let total = usize::from(u16::from_be_bytes([b[2], b[3]]));
        if ihl < IP_MIN_HLEN || ihl > b.len() || total < ihl || total > b.len() {
            self.malformed += 1;
            return None;
        }
        if inet_checksum(&b[..ihl]) != 0 && self.plant != GatewayPlant::NoRequestChecksumCheck {
            self.malformed += 1;
            return None;
        }
        let frag = u16::from_be_bytes([b[6], b[7]]);
        let (proto, src, dst) = (b[9], &b[12..16], &b[16..20]);
        if dst != self.ip || proto != 1 || frag & 0x3FFF != 0 {
            self.ignored += 1;
            return None;
        }
        let icmp = &b[ihl..total];
        if icmp.len() < 8 {
            self.malformed += 1;
            return None;
        }
        if icmp[0] != ICMP_ECHO_REQUEST || icmp[1] != 0 {
            self.ignored += 1;
            return None;
        }
        if inet_checksum(icmp) != 0 {
            self.malformed += 1;
            return None;
        }
        // the reply: the same identifier, sequence and payload; addresses swapped; fresh checksums
        let mut reply_icmp = icmp.to_vec();
        reply_icmp[0] = ICMP_ECHO_REPLY;
        reply_icmp[2] = 0;
        reply_icmp[3] = 0;
        let mut ck = inet_checksum(&reply_icmp);
        if self.plant == GatewayPlant::BadReplyChecksum {
            ck ^= 0x5555;
        }
        reply_icmp[2..4].copy_from_slice(&ck.to_be_bytes());
        let mut ip = [0u8; IP_MIN_HLEN];
        ip[0] = 0x45;
        let total_len = (IP_MIN_HLEN + reply_icmp.len()) as u16;
        ip[2..4].copy_from_slice(&total_len.to_be_bytes());
        ip[4..6].copy_from_slice(&b[4..6]); // identification
        ip[8] = 64;
        ip[9] = 1;
        ip[12..16].copy_from_slice(&self.ip);
        ip[16..20].copy_from_slice(src);
        let hck = inet_checksum(&ip);
        ip[10..12].copy_from_slice(&hck.to_be_bytes());
        let mut out = Vec::with_capacity(ETH_HLEN + ip.len() + reply_icmp.len());
        out.extend_from_slice(&frame[6..12]); // eth dst: the sender
        out.extend_from_slice(&self.mac);
        out.extend_from_slice(&ETHERTYPE_IPV4.to_be_bytes());
        out.extend_from_slice(&ip);
        out.extend_from_slice(&reply_icmp);
        if out.len() < 60 {
            out.resize(60, 0);
        }
        self.echo_replies += 1;
        Some(out)
    }
}
