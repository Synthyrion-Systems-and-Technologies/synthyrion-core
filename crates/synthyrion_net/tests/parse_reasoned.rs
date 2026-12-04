// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Census R14 (`proofs/HOSTILE_INPUT_CENSUS.md`), lane KERN10 2026-09-23: every header parser's
//! refusal has a NAME. `parse` is `parse_reasoned(..).ok()`, so these tests also pin that the two can
//! never disagree about WHETHER a frame is refused -- only the reasoned twin says WHY.
#![forbid(unsafe_code)]

use synthyrion_net::{internet_checksum, IcmpEcho, Ipv4Header, Ipv6Header, TcpHeader, UdpHeader};

fn ipv4() -> [u8; 20] {
    let mut h = [0u8; 20];
    h[0] = 0x45;
    h
}

#[test]
fn ipv4_names_each_refusal() {
    assert!(Ipv4Header::parse_reasoned(&ipv4()).is_ok());
    assert_eq!(Ipv4Header::parse_reasoned(&ipv4()[..19]), Err("short"));
    let mut v6 = ipv4();
    v6[0] = 0x65;
    assert_eq!(Ipv4Header::parse_reasoned(&v6), Err("not-ipv4"));
    let mut ihl = ipv4();
    ihl[0] = 0x44;
    assert_eq!(Ipv4Header::parse_reasoned(&ihl), Err("ihl-below-5"));
}

#[test]
fn tcp_names_each_refusal() {
    let mut t = [0u8; 20];
    t[12] = 0x50;
    assert!(TcpHeader::parse_reasoned(&t).is_ok());
    assert_eq!(TcpHeader::parse_reasoned(&t[..19]), Err("short"));
    t[12] = 0x40;
    assert_eq!(TcpHeader::parse_reasoned(&t), Err("data-offset-below-5"));
}

#[test]
fn udp_names_each_refusal() {
    let mut u = [0u8; 8];
    u[5] = 8;
    assert!(UdpHeader::parse_reasoned(&u).is_ok());
    assert_eq!(UdpHeader::parse_reasoned(&u[..7]), Err("short"));
    u[5] = 7;
    assert_eq!(UdpHeader::parse_reasoned(&u), Err("udp-length-below-8"));
}

fn echo(typ: u8, code: u8) -> [u8; 8] {
    let mut e = [typ, code, 0, 0, 0, 1, 0, 2];
    let c = internet_checksum(&e);
    e[2..4].copy_from_slice(&c.to_be_bytes());
    e
}

#[test]
fn icmp_names_each_refusal() {
    assert!(IcmpEcho::parse_reasoned(&echo(8, 0)).is_ok());
    assert_eq!(IcmpEcho::parse_reasoned(&echo(8, 0)[..7]).err(), Some("short"));
    assert_eq!(IcmpEcho::parse_reasoned(&echo(3, 0)).err(), Some("not-echo"));
    assert_eq!(IcmpEcho::parse_reasoned(&echo(8, 1)).err(), Some("nonzero-code"));
    let mut bad = echo(0, 0);
    bad[7] ^= 1;
    assert_eq!(IcmpEcho::parse_reasoned(&bad).err(), Some("bad-checksum"));
}

#[test]
fn ipv6_names_each_refusal() {
    let mut h = [0u8; 40];
    h[0] = 0x60;
    assert!(Ipv6Header::parse_reasoned(&h).is_ok());
    assert_eq!(Ipv6Header::parse_reasoned(&h[..39]), Err("short"));
    h[0] = 0x40;
    assert_eq!(Ipv6Header::parse_reasoned(&h), Err("not-ipv6"));
}

/// Every one-byte value in every header's discriminating byte, and every length: `parse` refuses
/// exactly when `parse_reasoned` does.
#[test]
fn parse_is_exactly_the_reasoned_twins_ok() {
    for b in 0..=255u8 {
        let mut v4 = ipv4();
        v4[0] = b;
        assert_eq!(Ipv4Header::parse(&v4), Ipv4Header::parse_reasoned(&v4).ok());
        let mut t = [0u8; 20];
        t[12] = b;
        assert_eq!(TcpHeader::parse(&t), TcpHeader::parse_reasoned(&t).ok());
        let mut u = [0u8; 8];
        u[5] = b;
        assert_eq!(UdpHeader::parse(&u), UdpHeader::parse_reasoned(&u).ok());
        let e = echo(b, 0);
        assert_eq!(IcmpEcho::parse(&e).is_some(), IcmpEcho::parse_reasoned(&e).is_ok());
        let mut v6 = [0u8; 40];
        v6[0] = b;
        assert_eq!(Ipv6Header::parse(&v6), Ipv6Header::parse_reasoned(&v6).ok());
    }
    for n in 0..48usize {
        let buf = [0x45u8; 48];
        assert_eq!(Ipv4Header::parse(&buf[..n]), Ipv4Header::parse_reasoned(&buf[..n]).ok());
        assert_eq!(Ipv6Header::parse(&buf[..n]), Ipv6Header::parse_reasoned(&buf[..n]).ok());
    }
}
