// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Proofs for [`super`] — every refusal in the module table driven by a planted field, each beside
//! the untouched reply that is accepted, and the offset arithmetic checked against a known round trip.

use super::*;

const NONCE: [u8; 8] = [0xA5, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77];
/// 2026-09-16T00:00:00.250Z.
const T: u64 = 1_789_516_800_250;

fn good() -> [u8; PACKET_LEN] {
    server_reply(&request(NONCE), 2, T, T + 3)
}

#[test]
fn a_request_is_version_4_client_mode_carrying_only_the_nonce() {
    let q = request(NONCE);
    assert_eq!(q[0], 0x23);
    assert_eq!(&q[40..48], &NONCE);
    assert!(q[1..40].iter().all(|b| *b == 0), "nothing but the nonce leaves this station");
}

#[test]
fn a_well_formed_reply_parses_to_the_servers_timestamps() {
    let rep = parse_reply(&good(), NONCE).expect("CONTROL: the untouched reply is accepted");
    assert_eq!(rep.stratum, 2);
    assert_eq!(rep.receive_ms, T);
    assert_eq!(rep.transmit_ms, T + 3);
    assert_eq!(rep.root_delay_ms, 16, "1024/65536 s rounded up");
    assert_eq!(rep.root_dispersion_ms, 8);
}

/// The offset: request sent at mono 1 000, reply received at mono 1 043, the server held it 3 ms, so
/// 40 ms of network, 20 each way. Unix time at T4 is T3 + 20.
#[test]
fn the_reading_is_the_transmit_time_plus_half_the_network_round_trip() {
    let rep = parse_reply(&good(), NONCE).unwrap();
    let r = rep.reading(Source::TestsrvNtp, 1_000, 1_043, 1).unwrap();
    assert_eq!(r.unix_ms, T + 3 + 20);
    assert_eq!(r.mono_ms, 1_043);
    // 20 (half network) + 8 (half root delay) + 8 (dispersion) + 1 (resolution) + 1 (rounding)
    assert_eq!(r.uncertainty_ms, 38);
    assert_eq!(r.source, Source::TestsrvNtp);
}

#[test]
fn every_planted_field_is_refused_by_name() {
    let base = good();
    type Case = (&'static str, fn(&mut [u8; PACKET_LEN]), SntpError);
    let cases: [Case; 8] = [
        ("mode 3 echoed", |p| p[0] = 4 << 3 | 3, SntpError::NotServerMode(3)),
        ("version 2", |p| p[0] = 2 << 3 | 4, SntpError::BadVersion(2)),
        ("origin spoofed", |p| p[31] ^= 1, SntpError::OriginMismatch),
        ("kiss-o'-death", |p| {
            p[1] = 0;
            p[12..16].copy_from_slice(b"RATE");
        }, SntpError::KissOfDeath(*b"RATE")),
        ("stratum 16", |p| p[1] = 16, SntpError::Unsynchronized { stratum: 16, leap: 0 }),
        ("leap alarm", |p| p[0] |= 3 << 6, SntpError::Unsynchronized { stratum: 2, leap: 3 }),
        ("zero transmit", |p| p[40..48].fill(0), SntpError::ZeroTransmit),
        ("transmit before receive", |p| p[36..40].fill(0xFF), SntpError::ServerTimestampsInverted),
    ];
    for (name, plant, want) in cases {
        let mut p = base;
        plant(&mut p);
        assert_eq!(parse_reply(&p, NONCE), Err(want), "{name}");
    }
    assert_eq!(parse_reply(&base[..47], NONCE), Err(SntpError::Short(47)));
    let mut pre1970 = base;
    pre1970[32..36].copy_from_slice(&(0x8000_0000u32).to_be_bytes());
    assert_eq!(parse_reply(&pre1970, NONCE), Err(SntpError::BeforeUnixEpoch));
    assert!(parse_reply(&base, NONCE).is_ok(), "CONTROL: the base reply was valid all along");
}

#[test]
fn a_server_hold_longer_than_the_round_trip_is_inconsistent() {
    let rep = parse_reply(&server_reply(&request(NONCE), 2, T, T + 50), NONCE).unwrap();
    assert_eq!(rep.reading(Source::IndependentNtp, 0, 49, 1), Err(SntpError::Inconsistent { rtt_ms: 49, hold_ms: 50 }));
    assert!(rep.reading(Source::IndependentNtp, 0, 50, 1).is_ok(), "CONTROL: equal is possible");
    assert_eq!(rep.reading(Source::IndependentNtp, 10, 9, 1), Err(SntpError::MonotonicWentBackwards));
    assert_eq!(rep.reading(Source::ForgeSigned, 0, 60, 1), Err(SntpError::NotAnNtpSource));
}

/// The 2036 rollover: a server in era 1 sends small seconds values, and they read as after 2036.
#[test]
fn an_era_one_timestamp_reads_as_after_2036() {
    let after_2036 = 2_150_000_000_000u64; // 2038-02-17, past the NTP wrap
    let p = server_reply(&request(NONCE), 1, after_2036, after_2036);
    assert!(u32::from_be_bytes([p[40], p[41], p[42], p[43]]) < 1 << 31, "the wire value did wrap");
    let rep = parse_reply(&p, NONCE).unwrap();
    assert_eq!(rep.transmit_ms, after_2036);
}

/// The whole pipe: two NTP replies and a planted third reading, through the agreement rule.
#[test]
fn two_sntp_readings_agree_through_the_trusted_clock() {
    use crate::wallclock::TrustedClock;
    let a = parse_reply(&good(), NONCE).unwrap().reading(Source::TestsrvNtp, 0, 43, 1).unwrap();
    let b = parse_reply(&server_reply(&request(NONCE), 3, T + 5, T + 6), NONCE)
        .unwrap()
        .reading(Source::IndependentNtp, 0, 43, 1)
        .unwrap();
    let liar = Reading { source: Source::ForgeSigned, unix_ms: T - 86_400_000, uncertainty_ms: 1, mono_ms: 43 };
    let agreed = TrustedClock::new().decide(&[a, b, liar], 43).unwrap();
    assert!(agreed.unix_ms().abs_diff(T + 25) <= 5, "agreed {}", agreed.unix_ms());
    assert_eq!(agreed.outlier().map(|o| o.0), Some(Source::ForgeSigned));
}
