// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — network packet-parsing + checksum foundation (`synthyrion_net`).
//!
//! READ-ONLY header parsing for the internet stack: given a `&[u8]` frame payload this crate decodes
//! IPv4, TCP, and UDP headers and computes the standard internet (ones-complement 16-bit) checksum.
//! All multi-byte network fields are BIG-endian, decoded with `*::from_be_bytes`. Every read is
//! bounds-checked; a short slice yields `None` rather than panicking. Pure, allocation-free byte work.
//!
//! This is the FOUNDATION only — none of the stack above it lives here. It is no longer a *future* stack,
//! though: the capability-gated socket layer is `synthyrion_socket`, the TCP state machine is `synthyrion_tcp`, and
//! routing is `synthyrion_route`, all built on these parsers and composed into a working host by `synthyrion_iphost`.
//! Look there before adding anything above parsing to this crate.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

/// IANA protocol number for ICMP (in the IPv4 `protocol` field).
pub const PROTO_ICMP: u8 = 1;
/// IANA protocol number for TCP.
pub const PROTO_TCP: u8 = 6;
/// IANA protocol number for UDP.
pub const PROTO_UDP: u8 = 17;

/// TCP flag bit: FIN (no more data from sender).
pub const TCP_FIN: u8 = 0x01;
/// TCP flag bit: SYN (synchronize sequence numbers).
pub const TCP_SYN: u8 = 0x02;
/// TCP flag bit: RST (reset the connection).
pub const TCP_RST: u8 = 0x04;
/// TCP flag bit: PSH (push buffered data to the application).
pub const TCP_PSH: u8 = 0x08;
/// TCP flag bit: ACK (acknowledgement field is significant).
pub const TCP_ACK: u8 = 0x10;

/// An IPv4 address as its four octets, in network (big-endian) order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ipv4Addr([u8; 4]);

impl Ipv4Addr {
    /// The limited broadcast address `255.255.255.255`.
    pub const BROADCAST: Ipv4Addr = Ipv4Addr([255, 255, 255, 255]);

    /// Construct an address from its four octets, most-significant first (`a.b.c.d`).
    pub const fn new(a: u8, b: u8, c: u8, d: u8) -> Ipv4Addr {
        Ipv4Addr([a, b, c, d])
    }

    /// The four octets in network order (`a.b.c.d`).
    pub const fn octets(&self) -> [u8; 4] {
        self.0
    }
}

/// Compute the standard internet checksum (RFC 1071) over `data`.
///
/// Sums the buffer as big-endian 16-bit words (a trailing odd byte is padded with a zero low byte),
/// folds the carry bits back into the low 16 bits, and returns the one's-complement of the result.
/// When run over a header whose own checksum field already holds the correct value, the result is 0.
pub fn internet_checksum(data: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    let mut chunks = data.chunks_exact(2);
    for pair in &mut chunks {
        sum += u16::from_be_bytes([pair[0], pair[1]]) as u32;
    }
    // A trailing odd byte is the high byte of a word padded with a zero low byte.
    if let [last] = chunks.remainder() {
        sum += u16::from_be_bytes([*last, 0]) as u32;
    }
    // Fold carries out of the high 16 bits until none remain.
    while (sum >> 16) != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !sum as u16
}

/// A parsed IPv4 header (fixed 20-byte portion; options are not decoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipv4Header {
    /// IP version (high nibble of byte 0; 4 for IPv4).
    pub version: u8,
    /// Internet Header Length in 32-bit words (low nibble of byte 0; 5 = 20 bytes, no options).
    pub ihl: u8,
    /// Total length of the datagram (header + data) in bytes.
    pub total_length: u16,
    /// Time to live.
    pub ttl: u8,
    /// Encapsulated protocol (see [`PROTO_TCP`], [`PROTO_UDP`], [`PROTO_ICMP`]).
    pub protocol: u8,
    /// Header checksum as carried in the packet.
    pub checksum: u16,
    /// Source address.
    pub src: Ipv4Addr,
    /// Destination address.
    pub dst: Ipv4Addr,
}

impl Ipv4Header {
    /// Parse the fixed IPv4 header from the front of `data`.
    ///
    /// Requires at least 20 bytes, **version 4, and IHL ≥ 5**; returns `None` otherwise.
    ///
    /// # Why the version and IHL checks are here and not left to the caller
    ///
    /// RFC 791 fixes the minimum IHL at 5. A header claiming less is not a short header — it is a
    /// header whose [`header_len`](Self::header_len) is smaller than the twenty bytes this function
    /// just consumed, and every caller computes the start of the payload from that number. With
    /// `ihl = 0` the L4 header a caller then parses is *the IPv4 header's own bytes*: the attacker
    /// chooses the TCP ports out of the version, TOS and total-length fields, and the real TCP header
    /// becomes payload. Nothing panics and nothing is out of bounds, which is exactly why it survived
    /// a fuzz harness whose whole assertion was "must not panic".
    ///
    /// [`Ipv6Header::parse`] has always rejected a wrong version nibble. The v4 path — the one
    /// carrying every packet this OS has ever sent — did not. That asymmetry was the defect.
    pub fn parse(data: &[u8]) -> Option<Ipv4Header> {
        Self::parse_reasoned(data).ok()
    }

    /// [`Ipv4Header::parse`] with the refusal NAMED (census R14, lane KERN10 2026-09-23): `short`,
    /// `not-ipv4`, `ihl-below-5`. `parse` is this function's `.ok()`, so the two cannot disagree.
    pub fn parse_reasoned(data: &[u8]) -> Result<Ipv4Header, &'static str> {
        let hdr: &[u8; 20] = data.get(..20).and_then(|h| h.try_into().ok()).ok_or("short")?;
        if (hdr[0] >> 4) != 4 {
            return Err("not-ipv4");
        }
        if (hdr[0] & 0x0F) < 5 {
            return Err("ihl-below-5");
        }
        Ok(Ipv4Header {
            version: hdr[0] >> 4,
            ihl: hdr[0] & 0x0F,
            total_length: u16::from_be_bytes([hdr[2], hdr[3]]),
            ttl: hdr[8],
            protocol: hdr[9],
            checksum: u16::from_be_bytes([hdr[10], hdr[11]]),
            src: Ipv4Addr([hdr[12], hdr[13], hdr[14], hdr[15]]),
            dst: Ipv4Addr([hdr[16], hdr[17], hdr[18], hdr[19]]),
        })
    }

    /// Header length in bytes (`ihl * 4`).
    pub fn header_len(&self) -> usize {
        self.ihl as usize * 4
    }
}

/// A parsed TCP header (fixed 20-byte portion; options are not decoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpHeader {
    /// Source port.
    pub src_port: u16,
    /// Destination port.
    pub dst_port: u16,
    /// Sequence number.
    pub seq: u32,
    /// Acknowledgement number.
    pub ack: u32,
    /// Data offset in 32-bit words (high nibble of byte 12; 5 = 20 bytes, no options).
    pub data_offset: u8,
    /// Control flag bits (see [`TCP_SYN`], [`TCP_ACK`], [`TCP_FIN`], [`TCP_RST`], [`TCP_PSH`]).
    pub flags: u8,
    /// Advertised receive window.
    pub window: u16,
}

impl TcpHeader {
    /// Parse the fixed TCP header from the front of `data`.
    ///
    /// Requires at least 20 bytes and a **data offset of at least 5** (RFC 9293 §3.1); returns `None`
    /// otherwise. A smaller data offset places the start of the payload *inside* the header a caller
    /// has already parsed, so the sequence and acknowledgement numbers get counted as payload — the
    /// same header-confusion shape as an IPv4 IHL below 5.
    pub fn parse(data: &[u8]) -> Option<TcpHeader> {
        Self::parse_reasoned(data).ok()
    }

    /// [`TcpHeader::parse`] with the refusal NAMED (census R14): `short`, `data-offset-below-5`.
    pub fn parse_reasoned(data: &[u8]) -> Result<TcpHeader, &'static str> {
        let hdr: &[u8; 20] = data.get(..20).and_then(|h| h.try_into().ok()).ok_or("short")?;
        if (hdr[12] >> 4) < 5 {
            return Err("data-offset-below-5");
        }
        Ok(TcpHeader {
            src_port: u16::from_be_bytes([hdr[0], hdr[1]]),
            dst_port: u16::from_be_bytes([hdr[2], hdr[3]]),
            seq: u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]),
            ack: u32::from_be_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]),
            data_offset: hdr[12] >> 4,
            flags: hdr[13],
            window: u16::from_be_bytes([hdr[14], hdr[15]]),
        })
    }

    /// True when the SYN flag is set.
    pub fn syn(&self) -> bool {
        self.flags & TCP_SYN != 0
    }
    /// True when the ACK flag is set.
    pub fn ack_flag(&self) -> bool {
        self.flags & TCP_ACK != 0
    }
    /// True when the FIN flag is set.
    pub fn fin(&self) -> bool {
        self.flags & TCP_FIN != 0
    }
    /// True when the RST flag is set.
    pub fn rst(&self) -> bool {
        self.flags & TCP_RST != 0
    }
}

/// A parsed UDP header (the full 8-byte header).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpHeader {
    /// Source port.
    pub src_port: u16,
    /// Destination port.
    pub dst_port: u16,
    /// Length of the UDP header plus payload in bytes.
    pub length: u16,
    /// Checksum as carried in the packet (0 means "not computed").
    pub checksum: u16,
}

impl UdpHeader {
    /// Parse the UDP header from the front of `data`.
    ///
    /// Requires at least 8 bytes and a **length field of at least 8** (RFC 768: the length covers the
    /// header itself); returns `None` otherwise. A declared length below 8 makes `length - 8` — the
    /// payload size every caller computes — underflow or go negative.
    pub fn parse(data: &[u8]) -> Option<UdpHeader> {
        Self::parse_reasoned(data).ok()
    }

    /// [`UdpHeader::parse`] with the refusal NAMED (census R14): `short`, `udp-length-below-8`.
    pub fn parse_reasoned(data: &[u8]) -> Result<UdpHeader, &'static str> {
        let hdr: &[u8; 8] = data.get(..8).and_then(|h| h.try_into().ok()).ok_or("short")?;
        if u16::from_be_bytes([hdr[4], hdr[5]]) < 8 {
            return Err("udp-length-below-8");
        }
        Ok(UdpHeader {
            src_port: u16::from_be_bytes([hdr[0], hdr[1]]),
            dst_port: u16::from_be_bytes([hdr[2], hdr[3]]),
            length: u16::from_be_bytes([hdr[4], hdr[5]]),
            checksum: u16::from_be_bytes([hdr[6], hdr[7]]),
        })
    }
}

// ============================================================ emission (building packets to send) ==
// Parsing alone can only receive. These build the outbound side, and stay allocation-free by writing
// into caller-supplied fixed arrays — a no_std kernel path should not need a heap to send a packet.

/// Fold a running ones-complement sum and invert it into a checksum field value.
fn fold_checksum(mut sum: u32) -> u16 {
    while (sum >> 16) != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !sum as u16
}

/// Accumulate `data` into a running ones-complement sum.
///
/// Split from [`internet_checksum`] because the TCP checksum spans two non-contiguous regions (a
/// synthetic pseudo-header and the real segment) and a kernel should not have to copy them together
/// just to add them up. Safe to chain ONLY while each piece is even-length except the last: an odd
/// piece shifts every subsequent byte into the wrong half of its 16-bit word.
fn sum16(data: &[u8], mut sum: u32) -> u32 {
    let mut chunks = data.chunks_exact(2);
    for pair in &mut chunks {
        sum += u16::from_be_bytes([pair[0], pair[1]]) as u32;
    }
    if let [last] = chunks.remainder() {
        sum += u16::from_be_bytes([*last, 0]) as u32;
    }
    sum
}

impl Ipv4Header {
    /// Serialise into a 20-byte buffer, computing the header checksum.
    ///
    /// `identification`, flags, and fragment offset are written as zero: this stack does not fragment,
    /// and DF/MF both clear is the correct encoding for a single unfragmented datagram.
    pub fn emit(&self, out: &mut [u8; 20]) {
        out[0] = (4 << 4) | 5; // IPv4, 5 words = 20 bytes, no options
        out[1] = 0; // DSCP/ECN
        out[2..4].copy_from_slice(&self.total_length.to_be_bytes());
        out[4..6].copy_from_slice(&0u16.to_be_bytes()); // identification
        out[6..8].copy_from_slice(&0u16.to_be_bytes()); // flags + fragment offset
        out[8] = self.ttl;
        out[9] = self.protocol;
        out[10..12].copy_from_slice(&0u16.to_be_bytes()); // checksum field zero WHILE computing it
        out[12..16].copy_from_slice(&self.src.octets());
        out[16..20].copy_from_slice(&self.dst.octets());
        let ck = internet_checksum(&out[..]);
        out[10..12].copy_from_slice(&ck.to_be_bytes());
    }
}

impl TcpHeader {
    /// Serialise into a 20-byte buffer, leaving the checksum field ZERO.
    ///
    /// The checksum is deliberately not computed here: it covers the payload too, which this function
    /// cannot see. Call [`set_tcp_checksum`] once header and payload are laid out contiguously.
    pub fn emit(&self, out: &mut [u8; 20]) {
        out[0..2].copy_from_slice(&self.src_port.to_be_bytes());
        out[2..4].copy_from_slice(&self.dst_port.to_be_bytes());
        out[4..8].copy_from_slice(&self.seq.to_be_bytes());
        out[8..12].copy_from_slice(&self.ack.to_be_bytes());
        out[12] = 5 << 4; // data offset 5 words = 20 bytes, no options
        out[13] = self.flags;
        out[14..16].copy_from_slice(&self.window.to_be_bytes());
        out[16..18].copy_from_slice(&0u16.to_be_bytes()); // checksum, filled in later
        out[18..20].copy_from_slice(&0u16.to_be_bytes()); // urgent pointer
    }
}

/// Compute the TCP checksum over `segment` (header + payload) for the given addresses.
///
/// TCP's checksum covers a PSEUDO-HEADER — source address, destination address, protocol, and TCP
/// length — that is never transmitted. It exists so a segment delivered to the wrong host or wrong
/// protocol is detected rather than silently accepted: without it, corruption of the IP addresses
/// would go unnoticed by TCP. Omitting the pseudo-header is the classic way to produce a checksum
/// that looks plausible and is rejected by every real peer.
///
/// `segment` must have its own checksum field already zeroed (as [`TcpHeader::emit`] leaves it).
pub fn tcp_checksum(src: Ipv4Addr, dst: Ipv4Addr, segment: &[u8]) -> u16 {
    let mut pseudo = [0u8; 12];
    pseudo[0..4].copy_from_slice(&src.octets());
    pseudo[4..8].copy_from_slice(&dst.octets());
    pseudo[8] = 0;
    pseudo[9] = PROTO_TCP;
    pseudo[10..12].copy_from_slice(&(segment.len() as u16).to_be_bytes());
    // Pseudo-header is 12 bytes (even), so chaining keeps every later byte in the right half-word.
    fold_checksum(sum16(segment, sum16(&pseudo, 0)))
}

/// Write the correct TCP checksum into a laid-out segment (header + payload) in place.
pub fn set_tcp_checksum(segment: &mut [u8], src: Ipv4Addr, dst: Ipv4Addr) {
    if segment.len() < 20 {
        return;
    }
    segment[16..18].copy_from_slice(&0u16.to_be_bytes());
    let ck = tcp_checksum(src, dst, segment);
    segment[16..18].copy_from_slice(&ck.to_be_bytes());
}

/// Verify a received TCP segment's checksum.
///
/// Summing a segment that already carries its correct checksum yields zero — that identity is what
/// makes verification the same operation as generation.
pub fn tcp_checksum_valid(src: Ipv4Addr, dst: Ipv4Addr, segment: &[u8]) -> bool {
    tcp_checksum(src, dst, segment) == 0
}

// ── ICMP echo (ping) — the diagnostic that answers "can I reach this machine?" ────────────────────

/// ICMP type for an echo REQUEST (what `ping` sends).
pub const ICMP_ECHO_REQUEST: u8 = 8;
/// ICMP type for an echo REPLY (what a reachable host sends back).
pub const ICMP_ECHO_REPLY: u8 = 0;

/// A parsed ICMP echo message — the fields a ping exchange carries. Borrows its payload from the input.
pub struct IcmpEcho<'a> {
    /// True for an echo request (type 8), false for a reply (type 0).
    pub is_request: bool,
    /// Opaque identifier the sender uses to match replies to requests (usually its PID).
    pub identifier: u16,
    /// Sequence number, incremented per ping.
    pub sequence: u16,
    /// The echoed payload — a reply must return it byte-for-byte.
    pub payload: &'a [u8],
}

impl<'a> IcmpEcho<'a> {
    /// Parse an ICMP echo request/reply from the ICMP portion of a packet. Rejects anything that is not a
    /// well-formed echo with a VALID checksum — a corrupted or non-echo message returns `None`, never a
    /// half-parsed reply.
    pub fn parse(data: &'a [u8]) -> Option<IcmpEcho<'a>> {
        Self::parse_reasoned(data).ok()
    }

    /// [`IcmpEcho::parse`] with the refusal NAMED (census R14): `short`, `not-echo`, `nonzero-code`,
    /// `bad-checksum`.
    pub fn parse_reasoned(data: &'a [u8]) -> Result<IcmpEcho<'a>, &'static str> {
        if data.len() < 8 {
            return Err("short"); // type+code+checksum+id+seq is 8 bytes minimum
        }
        let typ = data[0];
        if typ != ICMP_ECHO_REQUEST && typ != ICMP_ECHO_REPLY {
            return Err("not-echo"); // only echo request/reply
        }
        if data[1] != 0 {
            return Err("nonzero-code"); // ... with code 0
        }
        // A correct ICMP message sums (with its checksum field) to zero — same identity as generation.
        if internet_checksum(data) != 0 {
            return Err("bad-checksum");
        }
        Ok(IcmpEcho {
            is_request: typ == ICMP_ECHO_REQUEST,
            identifier: u16::from_be_bytes([data[4], data[5]]),
            sequence: u16::from_be_bytes([data[6], data[7]]),
            payload: &data[8..],
        })
    }

    /// Lay out the ICMP echo REPLY to this request into `out`, returning its length. The reply echoes the
    /// identifier, sequence and payload unchanged, with type 0 and a freshly computed checksum — exactly
    /// what `ping` verifies on the way back. `None` if `out` is too small.
    pub fn build_reply(&self, out: &mut [u8]) -> Option<usize> {
        let len = 8 + self.payload.len();
        if out.len() < len {
            return None;
        }
        out[0] = ICMP_ECHO_REPLY;
        out[1] = 0;
        out[2] = 0; // checksum computed after the body is laid out
        out[3] = 0;
        out[4..6].copy_from_slice(&self.identifier.to_be_bytes());
        out[6..8].copy_from_slice(&self.sequence.to_be_bytes());
        out[8..len].copy_from_slice(self.payload);
        let ck = internet_checksum(&out[..len]);
        out[2..4].copy_from_slice(&ck.to_be_bytes());
        Some(len)
    }
}

// ── IPv6 — 128-bit addressing + the fixed 40-byte header ──────────────────────────────────────────

/// A 128-bit IPv6 address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ipv6Addr([u8; 16]);

impl Ipv6Addr {
    /// The unspecified address `::`.
    pub const UNSPECIFIED: Ipv6Addr = Ipv6Addr([0; 16]);
    /// The loopback address `::1`.
    pub const LOOPBACK: Ipv6Addr = Ipv6Addr([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);

    pub const fn new(octets: [u8; 16]) -> Ipv6Addr {
        Ipv6Addr(octets)
    }
    pub const fn octets(&self) -> [u8; 16] {
        self.0
    }
    /// Whether this is a link-local address (`fe80::/10`) — the scope NDP/autoconf uses.
    pub fn is_link_local(&self) -> bool {
        self.0[0] == 0xFE && (self.0[1] & 0xC0) == 0x80
    }
    /// Whether this is a multicast address (`ff00::/8`).
    pub fn is_multicast(&self) -> bool {
        self.0[0] == 0xFF
    }
}

/// A parsed IPv6 fixed header (40 bytes). Extension headers, if any, begin at `payload` and are chained
/// via `next_header`; this parses the base header the whole stack pivots on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipv6Header {
    /// Traffic class (DSCP + ECN).
    pub traffic_class: u8,
    /// 20-bit flow label.
    pub flow_label: u32,
    /// Length of everything after this 40-byte header.
    pub payload_length: u16,
    /// The protocol of the next header (`PROTO_TCP`/`PROTO_UDP`/`PROTO_ICMPV6`/an extension header).
    pub next_header: u8,
    /// Hops remaining (the IPv6 TTL) — decremented by each router.
    pub hop_limit: u8,
    pub src: Ipv6Addr,
    pub dst: Ipv6Addr,
}

impl Ipv6Header {
    /// The fixed IPv6 header length.
    pub const LEN: usize = 40;

    /// Parse the 40-byte base header. `None` if too short or the version nibble is not 6.
    pub fn parse(data: &[u8]) -> Option<Ipv6Header> {
        Self::parse_reasoned(data).ok()
    }

    /// [`Ipv6Header::parse`] with the refusal NAMED (census R14): `short`, `not-ipv6`.
    pub fn parse_reasoned(data: &[u8]) -> Result<Ipv6Header, &'static str> {
        if data.len() < Self::LEN {
            return Err("short");
        }
        if (data[0] >> 4) != 6 {
            return Err("not-ipv6");
        }
        let traffic_class = ((data[0] & 0x0F) << 4) | (data[1] >> 4);
        let flow_label = ((data[1] as u32 & 0x0F) << 16) | ((data[2] as u32) << 8) | data[3] as u32;
        let mut src = [0u8; 16];
        let mut dst = [0u8; 16];
        src.copy_from_slice(&data[8..24]);
        dst.copy_from_slice(&data[24..40]);
        Ok(Ipv6Header {
            traffic_class,
            flow_label,
            payload_length: u16::from_be_bytes([data[4], data[5]]),
            next_header: data[6],
            hop_limit: data[7],
            src: Ipv6Addr(src),
            dst: Ipv6Addr(dst),
        })
    }
}

impl Ipv6Header {
    /// Serialise into a 40-byte buffer. The exact inverse of [`Ipv6Header::parse`]'s bit-packing: byte 0's
    /// low nibble + byte 1's high nibble hold `traffic_class`, byte 1's low nibble + bytes 2-3 hold the
    /// 20-bit `flow_label` — see `parse`'s doc comment for the packing this undoes.
    pub fn emit(&self, out: &mut [u8; 40]) {
        out[0] = (6 << 4) | (self.traffic_class >> 4);
        out[1] = ((self.traffic_class & 0x0F) << 4) | (((self.flow_label >> 16) & 0x0F) as u8);
        out[2] = ((self.flow_label >> 8) & 0xFF) as u8;
        out[3] = (self.flow_label & 0xFF) as u8;
        out[4..6].copy_from_slice(&self.payload_length.to_be_bytes());
        out[6] = self.next_header;
        out[7] = self.hop_limit;
        out[8..24].copy_from_slice(&self.src.octets());
        out[24..40].copy_from_slice(&self.dst.octets());
    }
}

/// IANA protocol number for ICMPv6 (the IPv6 `next_header` value for it).
pub const PROTO_ICMPV6: u8 = 58;
/// ICMPv6 echo request type (IPv6 `ping`).
pub const ICMPV6_ECHO_REQUEST: u8 = 128;
/// ICMPv6 echo reply type.
pub const ICMPV6_ECHO_REPLY: u8 = 129;

/// Compute the ICMPv6 checksum, which — unlike ICMPv4 — covers an IPv6 pseudo-header (src, dst, length,
/// next-header) as well as the ICMPv6 message. Callers building a reply zero the checksum field first.
pub fn icmpv6_checksum(src: Ipv6Addr, dst: Ipv6Addr, icmp: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    let addfold = |s: &mut u32, hi: u8, lo: u8| *s += u16::from_be_bytes([hi, lo]) as u32;
    for a in [&src.0, &dst.0] {
        for pair in a.chunks_exact(2) {
            addfold(&mut sum, pair[0], pair[1]);
        }
    }
    // pseudo-header: upper-layer packet length (32-bit) + next-header (as a 32-bit field: 3 zero + proto)
    let len = icmp.len() as u32;
    sum += (len >> 16) & 0xFFFF;
    sum += len & 0xFFFF;
    sum += PROTO_ICMPV6 as u32;
    // the ICMPv6 message itself
    let mut chunks = icmp.chunks_exact(2);
    for pair in &mut chunks {
        addfold(&mut sum, pair[0], pair[1]);
    }
    if let [last] = chunks.remainder() {
        addfold(&mut sum, *last, 0);
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !sum as u16
}

/// Build the ICMPv6 echo REPLY to a request `icmp` (its full ICMPv6 bytes) from `src`->`dst` of the
/// request (the reply swaps them: reply src = request dst, reply dst = request src). Returns the reply
/// length, or `None` on a malformed/short request or too-small `out`.
pub fn icmpv6_echo_reply(req_src: Ipv6Addr, req_dst: Ipv6Addr, icmp: &[u8], out: &mut [u8]) -> Option<usize> {
    if icmp.len() < 8 || icmp[0] != ICMPV6_ECHO_REQUEST {
        return None;
    }
    if out.len() < icmp.len() {
        return None;
    }
    out[..icmp.len()].copy_from_slice(icmp);
    out[0] = ICMPV6_ECHO_REPLY;
    out[2] = 0; // zero checksum before recomputing
    out[3] = 0;
    // reply travels from the request's destination back to its source
    let ck = icmpv6_checksum(req_dst, req_src, &out[..icmp.len()]);
    out[2..4].copy_from_slice(&ck.to_be_bytes());
    Some(icmp.len())
}

#[cfg(test)]
mod ipv6_tests {
    use super::*;

    #[test]
    fn ipv6_header_parses_and_addresses_classify() {
        let mut pkt = [0u8; 40];
        pkt[0] = 0x60; // version 6, traffic class 0
        pkt[4] = 0x00;
        pkt[5] = 0x08; // payload length 8
        pkt[6] = PROTO_ICMPV6;
        pkt[7] = 64; // hop limit
        pkt[8] = 0xFE;
        pkt[9] = 0x80; // src fe80:: (link-local)
        pkt[24] = 0xFF; // dst ff00:: (multicast)
        let h = Ipv6Header::parse(&pkt).expect("valid IPv6 header");
        assert_eq!(h.payload_length, 8);
        assert_eq!(h.next_header, PROTO_ICMPV6);
        assert_eq!(h.hop_limit, 64);
        assert!(h.src.is_link_local());
        assert!(h.dst.is_multicast());
        // a non-6 version is rejected
        let mut bad = pkt;
        bad[0] = 0x40;
        assert!(Ipv6Header::parse(&bad).is_none());
        assert!(Ipv6Header::parse(&pkt[..20]).is_none());
    }

    #[test]
    fn ipv6_header_round_trips_through_emit_including_traffic_class_and_flow_label() {
        // Traffic class and flow label are packed across a nibble boundary (parse's doc comment
        // explains why); use non-zero, non-symmetric values in both so a transposed nibble would be
        // caught rather than accidentally cancelling out.
        let h = Ipv6Header {
            traffic_class: 0xB7, // 1011_0111 -- distinguishable high/low nibbles
            flow_label: 0x8_3C5, // 20 bits, top nibble 0x8 non-zero so it isn't lost in the packing
            payload_length: 1234,
            next_header: PROTO_ICMPV6,
            hop_limit: 64,
            src: Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
            dst: Ipv6Addr::new([0xFF, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        };
        let mut buf = [0u8; 40];
        h.emit(&mut buf);
        assert_eq!(buf[0] >> 4, 6, "version nibble must read back as 6");
        let back = Ipv6Header::parse(&buf).expect("emitted header must parse");
        assert_eq!(back, h);
    }

    #[test]
    fn icmpv6_ping_reply_swaps_addresses_and_checksums_over_the_pseudo_header() {
        let src = Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        let dst = Ipv6Addr::new([0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
        // an echo request: type 128, code 0, checksum(2), id(2), seq(2), payload
        let mut req = [0u8; 12];
        req[0] = ICMPV6_ECHO_REQUEST;
        req[4] = 0x12;
        req[5] = 0x34; // id
        req[6] = 0x00;
        req[7] = 0x05; // seq
        req[8..12].copy_from_slice(b"ping");
        let ck = icmpv6_checksum(src, dst, &req);
        req[2..4].copy_from_slice(&ck.to_be_bytes());

        let mut rep = [0u8; 12];
        let n = icmpv6_echo_reply(src, dst, &req, &mut rep).expect("reply built");
        assert_eq!(n, 12);
        assert_eq!(rep[0], ICMPV6_ECHO_REPLY);
        // the reply's checksum must validate under the SWAPPED pseudo-header (dst->src)
        assert_eq!(icmpv6_checksum(dst, src, &rep), 0, "reply checksum must be valid");
        // id/seq/payload echoed
        assert_eq!(&rep[4..12], &req[4..12]);
    }
}

#[cfg(test)]
mod icmp_tests {
    use super::*;

    /// Build a valid echo request into a buffer (helper mirroring what a pinging host sends).
    fn make_request(id: u16, seq: u16, payload: &[u8], out: &mut [u8]) -> usize {
        let len = 8 + payload.len();
        out[0] = ICMP_ECHO_REQUEST;
        out[1] = 0;
        out[2] = 0;
        out[3] = 0;
        out[4..6].copy_from_slice(&id.to_be_bytes());
        out[6..8].copy_from_slice(&seq.to_be_bytes());
        out[8..len].copy_from_slice(payload);
        let ck = internet_checksum(&out[..len]);
        out[2..4].copy_from_slice(&ck.to_be_bytes());
        len
    }

    #[test]
    fn a_ping_request_is_answered_with_a_matching_reply() {
        let mut req = [0u8; 64];
        let n = make_request(0xABCD, 7, b"synt-ping", &mut req);
        let echo = IcmpEcho::parse(&req[..n]).expect("valid request must parse");
        assert!(echo.is_request);
        assert_eq!(echo.identifier, 0xABCD);
        assert_eq!(echo.sequence, 7);
        assert_eq!(echo.payload, b"synt-ping");

        // build the reply and confirm it is a VALID reply echoing id/seq/payload
        let mut rep = [0u8; 64];
        let m = echo.build_reply(&mut rep).unwrap();
        let back = IcmpEcho::parse(&rep[..m]).expect("our reply must be well-formed");
        assert!(!back.is_request, "reply must be type 0");
        assert_eq!(back.identifier, 0xABCD);
        assert_eq!(back.sequence, 7);
        assert_eq!(back.payload, b"synt-ping");
    }

    #[test]
    fn a_corrupted_echo_is_rejected_not_half_parsed() {
        let mut req = [0u8; 32];
        let n = make_request(1, 1, b"data", &mut req);
        // flip a payload byte without fixing the checksum -> must fail the checksum check
        req[10] ^= 0xFF;
        assert!(IcmpEcho::parse(&req[..n]).is_none(), "bad checksum must be rejected");
        // a non-echo type is rejected too
        let mut other = req;
        other[0] = 3; // destination-unreachable, not an echo
        assert!(IcmpEcho::parse(&other[..n]).is_none());
        // truncated is rejected
        assert!(IcmpEcho::parse(&req[..4]).is_none());
    }

    #[test]
    fn an_empty_payload_ping_still_round_trips() {
        let mut req = [0u8; 8];
        let n = make_request(5, 99, b"", &mut req);
        let echo = IcmpEcho::parse(&req[..n]).unwrap();
        let mut rep = [0u8; 8];
        let m = echo.build_reply(&mut rep).unwrap();
        assert_eq!(m, 8);
        assert!(IcmpEcho::parse(&rep[..m]).is_some());
    }
}

#[cfg(test)]
mod emit_tests {
    use super::*;

    const A: Ipv4Addr = Ipv4Addr::new(192, 168, 1, 10);
    const B: Ipv4Addr = Ipv4Addr::new(192, 168, 1, 20);

    #[test]
    fn ipv4_header_round_trips_through_parse() {
        let h = Ipv4Header {
            version: 4,
            ihl: 5,
            total_length: 40,
            ttl: 64,
            protocol: PROTO_TCP,
            checksum: 0,
            src: A,
            dst: B,
        };
        let mut buf = [0u8; 20];
        h.emit(&mut buf);
        let back = Ipv4Header::parse(&buf).unwrap();
        assert_eq!(back.version, 4);
        assert_eq!(back.ihl, 5);
        assert_eq!(back.total_length, 40);
        assert_eq!(back.ttl, 64);
        assert_eq!(back.protocol, PROTO_TCP);
        assert_eq!(back.src, A);
        assert_eq!(back.dst, B);
    }

    #[test]
    fn emitted_ipv4_checksum_verifies_to_zero() {
        // Summing a header that carries its own correct checksum yields 0 — the identity every
        // receiver relies on.
        let h = Ipv4Header {
            version: 4, ihl: 5, total_length: 40, ttl: 64,
            protocol: PROTO_TCP, checksum: 0, src: A, dst: B,
        };
        let mut buf = [0u8; 20];
        h.emit(&mut buf);
        assert_eq!(internet_checksum(&buf), 0);
    }

    #[test]
    fn corrupting_one_bit_breaks_the_ipv4_checksum() {
        let h = Ipv4Header {
            version: 4, ihl: 5, total_length: 40, ttl: 64,
            protocol: PROTO_TCP, checksum: 0, src: A, dst: B,
        };
        let mut buf = [0u8; 20];
        h.emit(&mut buf);
        buf[15] ^= 0x01; // flip a bit in the source address
        assert_ne!(internet_checksum(&buf), 0, "corruption must be detected");
    }

    fn segment(payload: &[u8]) -> ([u8; 20], usize) {
        let t = TcpHeader {
            src_port: 5000, dst_port: 80, seq: 1000, ack: 2000,
            data_offset: 5, flags: TCP_SYN | TCP_ACK, window: 65535,
        };
        let mut hdr = [0u8; 20];
        t.emit(&mut hdr);
        (hdr, payload.len())
    }

    #[test]
    fn tcp_header_round_trips_and_leaves_checksum_zero() {
        let (hdr, _) = segment(&[]);
        let back = TcpHeader::parse(&hdr).unwrap();
        assert_eq!(back.src_port, 5000);
        assert_eq!(back.dst_port, 80);
        assert_eq!(back.seq, 1000);
        assert_eq!(back.ack, 2000);
        assert!(back.syn() && back.ack_flag());
        assert_eq!(u16::from_be_bytes([hdr[16], hdr[17]]), 0, "emit must leave checksum for later");
    }

    #[test]
    fn tcp_checksum_verifies_with_and_without_payload() {
        // Odd-length payload included on purpose: the trailing byte must be padded into the high
        // half of its word, not dropped.
        for payload in [&b""[..], &b"hello"[..], &b"abcdef"[..]] {
            let (hdr, _) = segment(payload);
            let mut seg = [0u8; 64];
            seg[..20].copy_from_slice(&hdr);
            seg[20..20 + payload.len()].copy_from_slice(payload);
            let n = 20 + payload.len();
            set_tcp_checksum(&mut seg[..n], A, B);
            assert!(tcp_checksum_valid(A, B, &seg[..n]), "payload len {}", payload.len());
        }
    }

    #[test]
    fn tcp_checksum_is_bound_to_the_addresses() {
        // This is the whole point of the pseudo-header: a segment that arrives at the wrong host
        // must fail, even though its bytes are untouched.
        let (hdr, _) = segment(&[]);
        let mut seg = hdr;
        set_tcp_checksum(&mut seg, A, B);
        assert!(tcp_checksum_valid(A, B, &seg));
        let elsewhere = Ipv4Addr::new(10, 9, 9, 9);
        assert!(!tcp_checksum_valid(A, elsewhere, &seg), "wrong destination must not validate");
        assert!(!tcp_checksum_valid(elsewhere, B, &seg), "wrong source must not validate");
    }

    #[test]
    fn corrupting_payload_breaks_the_tcp_checksum() {
        let (hdr, _) = segment(b"hello");
        let mut seg = [0u8; 25];
        seg[..20].copy_from_slice(&hdr);
        seg[20..].copy_from_slice(b"hello");
        set_tcp_checksum(&mut seg, A, B);
        assert!(tcp_checksum_valid(A, B, &seg));
        seg[22] ^= 0x20; // flip a bit in the payload
        assert!(!tcp_checksum_valid(A, B, &seg), "payload corruption must be detected");
    }

    #[test]
    fn set_tcp_checksum_ignores_a_runt_segment() {
        // Shorter than a TCP header: there is no checksum field to write, and writing anyway would
        // corrupt whatever the caller's buffer actually holds.
        let mut tiny = [0u8; 8];
        let before = tiny;
        set_tcp_checksum(&mut tiny, A, B);
        assert_eq!(tiny, before);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The classic RFC 1071 / textbook 20-byte IPv4 header example. The checksum field (bytes 10..12)
    /// is set to 0xB861, which is the correct checksum for the rest of the header.
    fn example_ipv4_header() -> [u8; 20] {
        [
            0x45, 0x00, 0x00, 0x73, 0x00, 0x00, 0x40, 0x00, 0x40, 0x11, 0xB8, 0x61, 0xC0, 0xA8,
            0x00, 0x01, 0xC0, 0xA8, 0x00, 0xC7,
        ]
    }

    #[test]
    fn checksum_matches_known_value_and_folds_to_zero() {
        let hdr = example_ipv4_header();
        // Over the header with the checksum field zeroed, we must reproduce the known 0xB861.
        let mut zeroed = hdr;
        zeroed[10] = 0;
        zeroed[11] = 0;
        assert_eq!(internet_checksum(&zeroed), 0xB861);
        // Over the full header (checksum field included and correct) the result folds to 0.
        assert_eq!(internet_checksum(&hdr), 0);
    }

    #[test]
    fn checksum_pads_trailing_odd_byte() {
        // Odd-length buffer: the lone trailing byte is the high byte of a zero-padded word.
        // sum = 0x0100 + 0xFF00 = 0xFF? -> 0x0100 + 0xFF00 = 0x10000 -> fold -> 0x0001 -> !0x0001 = 0xFFFE
        let buf = [0x01u8, 0x00, 0xFF];
        assert_eq!(internet_checksum(&buf), 0xFFFE);
    }

    #[test]
    fn parse_ipv4_header_fields() {
        let hdr = example_ipv4_header();
        let ip = Ipv4Header::parse(&hdr).expect("20-byte header must parse");
        assert_eq!(ip.version, 4);
        assert_eq!(ip.ihl, 5);
        assert_eq!(ip.header_len(), 20);
        assert_eq!(ip.total_length, 0x0073);
        assert_eq!(ip.ttl, 0x40);
        assert_eq!(ip.protocol, PROTO_UDP);
        assert_eq!(ip.checksum, 0xB861);
        assert_eq!(ip.src, Ipv4Addr::new(192, 168, 0, 1));
        assert_eq!(ip.dst, Ipv4Addr::new(192, 168, 0, 199));
    }

    #[test]
    fn ipv4_slice_too_short_is_none() {
        let hdr = example_ipv4_header();
        assert!(Ipv4Header::parse(&hdr[..19]).is_none());
        assert!(Ipv4Header::parse(&[]).is_none());
    }

    #[test]
    fn parse_tcp_header_syn_ack() {
        let hdr = [
            0x00, 0x50, // src_port = 80
            0x1F, 0x90, // dst_port = 8080
            0x00, 0x00, 0x00, 0x01, // seq = 1
            0x00, 0x00, 0x00, 0x02, // ack = 2
            0x50, // data_offset = 5 (high nibble), reserved low nibble
            TCP_SYN | TCP_ACK, // flags = 0x12
            0x72, 0x10, // window = 0x7210
            0x00, 0x00, // checksum
            0x00, 0x00, // urgent pointer
        ];
        let tcp = TcpHeader::parse(&hdr).expect("20-byte header must parse");
        assert_eq!(tcp.src_port, 80);
        assert_eq!(tcp.dst_port, 8080);
        assert_eq!(tcp.seq, 1);
        assert_eq!(tcp.ack, 2);
        assert_eq!(tcp.data_offset, 5);
        assert_eq!(tcp.window, 0x7210);
        assert!(tcp.syn());
        assert!(tcp.ack_flag());
        assert!(!tcp.fin());
        assert!(!tcp.rst());
    }

    #[test]
    fn tcp_slice_too_short_is_none() {
        assert!(TcpHeader::parse(&[0u8; 19]).is_none());
    }

    #[test]
    fn parse_udp_header_fields() {
        let hdr = [
            0x30, 0x39, // src_port = 12345
            0x00, 0x35, // dst_port = 53
            0x00, 0x1C, // length = 28
            0xAB, 0xCD, // checksum
        ];
        let udp = UdpHeader::parse(&hdr).expect("8-byte header must parse");
        assert_eq!(udp.src_port, 12345);
        assert_eq!(udp.dst_port, 53);
        assert_eq!(udp.length, 28);
        assert_eq!(udp.checksum, 0xABCD);
    }

    #[test]
    fn udp_slice_too_short_is_none() {
        assert!(UdpHeader::parse(&[0u8; 7]).is_none());
    }

    #[test]
    fn ipv4addr_octets_round_trip() {
        let a = Ipv4Addr::new(10, 0, 5, 191);
        assert_eq!(a.octets(), [10, 0, 5, 191]);
        assert_eq!(Ipv4Addr::from(a.octets()).octets(), [10, 0, 5, 191]);
        assert_eq!(Ipv4Addr::BROADCAST.octets(), [255, 255, 255, 255]);
    }
}

impl From<[u8; 4]> for Ipv4Addr {
    fn from(octets: [u8; 4]) -> Ipv4Addr {
        Ipv4Addr(octets)
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// THE INBOUND UDP DEMUX — moved here from `boot_legacy/kernel_legacy/src/main.rs` on 2026-09-08.
//
// It was 30 lines of pure, allocation-free parsing sitting inside a `no_main`, `x86_64-unknown-none`
// binary with NO test target of any kind, and it is fed frames off the wire by anyone who can reach
// the box. Its four callers are the netboot admission path (:9001, which decides whether to run
// ML-DSA-87 over what arrives) and three receive loops on the remote-command channel (:9999). It
// decided, untested, where an attacker-supplied payload STARTS AND ENDS inside a frame.
//
// The crate header above says "FOUNDATION only — none of the stack above it lives here. Look there
// before adding anything above parsing." This IS parsing: an Ethernet/IPv4/UDP demux that returns
// BOUNDS and copies nothing. It composes the three parsers already in this file and adds no state,
// no sockets and no policy. `boot_legacy/kernel_legacy` now calls it instead of carrying it.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// Everything a receiver needs about one UDP datagram addressed to it: who sent it, and where its
/// payload sits inside the frame.
///
/// Fields rather than a tuple because a reply needs FOUR of them, and a four-tuple at the call site
/// is how the source MAC and the source IP end up swapped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpIn {
    /// The sender's Ethernet address, for a reply that does not need ARP.
    pub src_mac: [u8; 6],
    /// The sender's IPv4 address.
    pub src_ip: Ipv4Addr,
    /// The sender's UDP port.
    pub src_port: u16,
    /// Payload bounds into the ORIGINAL frame slice, so nothing is copied to look at a packet.
    pub start: usize,
    /// One past the last payload byte. See [`udp_in`] on why this is derived from the IPv4 header's
    /// `total_length` and not from the frame's length.
    pub end: usize,
}

/// Parse an Ethernet frame carrying a UDP datagram addressed to `our_ip` on `port`. Returns `None`
/// if it is not one.
///
/// # The trim to `total_length` is load-bearing
///
/// A NIC's received length INCLUDES the 4-byte Ethernet FCS and any padding added to reach the
/// 60-byte minimum frame. Those trailing bytes are not payload, and handing them to a parser as
/// though the sender had sent them is how a 1-byte datagram becomes an 18-byte one. `end` is
/// therefore derived from the IPv4 header's `total_length`, clamped to the frame — clamped, because
/// `total_length` is attacker-controlled and a header claiming 60,000 bytes must not produce bounds
/// past the slice.
///
/// # What it refuses
///
/// A frame too short to hold an Ethernet header; a non-IPv4 ethertype; anything that is not UDP;
/// anything not addressed to `our_ip`; a datagram whose claimed total length cannot hold its own
/// IPv4 header plus a UDP header; and any port but `port`. `start <= end <= eth.len()` holds on
/// every returned value — see `crates/synthyrion_net/tests/udp_in.rs`, which sweeps that invariant over a
/// mutated corpus rather than asserting it on the one frame somebody wrote down.
/// `#[inline]` IS A SIZE DECISION AND IT WAS MEASURED — 2026-09-08.
///
/// ⚠ CORRECTED: MY FIRST EXPLANATION FOR THIS WAS WRONG. I wrote "kernel_legacy is its own workspace
/// with no cross-crate LTO". It HAS cross-crate LTO — `[profile.release]` in
/// `boot_legacy/kernel_legacy/Cargo.toml` carries `lto = true`, and I asserted the opposite without
/// reading four lines up from the profile I was already quoting. The measurement was right and the
/// reason was invented.
///
/// THE REAL REASON, isolated by a third build: `opt-level = "z"`. Removing the `Debug`/`PartialEq`/
/// `Eq` derives from `UdpIn` — the other candidate explanation — produced a BYTE-IDENTICAL image
/// (`__bss_end` 0x83858 either way), so the whole 176 bytes is the call itself. Under `-Oz` LLVM's
/// inliner declines a function of this size at four call sites even with fat LTO available;
/// `#[inline]` is what raises it. A plain `pub fn` in a dependency
/// is therefore a REAL CALL from the bare-metal image: moving this function out of `main.rs` cost the
/// ceiling-bound disk slot **+176 bytes** (`__bss_end` 0x837A8 -> 0x83858, both PSK-absent, measured
/// in an isolated worktree at 3d808096 against a local copy of the identical body). With `#[inline]`
/// it lands at 0x837A0 — **8 bytes SMALLER than keeping the copy in the binary**.
///
/// That is the general rule for pulling logic out of `proofs/` so a host test can reach it: the
/// extraction is free only if the compiler can still see the body. Without this attribute, making
/// the OS testable would buy coverage with slot budget the disk image does not have.
#[inline]
pub fn udp_in(eth: &[u8], our_ip: Ipv4Addr, port: u16) -> Option<UdpIn> {
    if eth.len() < 14 || u16::from_be_bytes([eth[12], eth[13]]) != 0x0800 {
        return None;
    }
    let ip = Ipv4Header::parse(&eth[14..])?;
    if ip.protocol != PROTO_UDP || ip.dst.octets() != our_ip.octets() {
        return None;
    }
    let l4 = 14 + ip.header_len();
    // A FRAME SHORTER THAN ITS OWN CLAIMED LENGTH IS A PREFIX, AND A PREFIX IS NOT A DATAGRAM.
    //
    // 2026-09-08: this line was `let ip_end = (14 + ip.total_length as usize).min(eth.len())` — it
    // CLAMPED. Measured consequence, caught by `everything_it_is_supposed_to_refuse` the first time
    // this function was ever driven by a test: a 42-byte prefix of a 46-byte datagram parsed
    // successfully and reported an EMPTY payload, so a receiver was handed "a valid datagram
    // carrying nothing" when what had actually happened was that four bytes went missing. On the
    // netboot port that decides what ML-DSA-87 runs over. It is the same defect the RTL8168 receive
    // path was fixed for on the other side of the wire — folding "arrived short" into "arrived" and
    // throwing away the only evidence of the difference — and it is fixed the same way: refuse.
    //
    // The frame may be LONGER than `total_length` and routinely is: the NIC's received length
    // includes the Ethernet FCS and the padding to the 60-byte minimum. That is the trim below.
    let ip_end = 14 + ip.total_length as usize;
    if ip_end > eth.len() || ip_end < l4 + 8 {
        return None;
    }
    let udp = UdpHeader::parse(&eth[l4..ip_end])?;
    if udp.dst_port != port {
        return None;
    }
    Some(UdpIn {
        src_mac: [eth[6], eth[7], eth[8], eth[9], eth[10], eth[11]],
        src_ip: ip.src,
        src_port: udp.src_port,
        start: l4 + 8,
        end: ip_end,
    })
}
