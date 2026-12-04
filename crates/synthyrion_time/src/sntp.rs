// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SNTP client** (RFC 5905 client mode / RFC 4330) — the packet half, with no socket.
//!
//! Two callers had no Unix clock: `synthyrion_hostnode::onionudp` (a since-start counter) and the bare-metal
//! `kernel_legacy` onion scene (none). Both can move a UDP datagram; neither could turn one into a
//! time. This module builds the 48-byte request and judges the reply; the caller owns the socket and
//! the monotonic clock, so the whole exchange is testable with no network.
//!
//! # What a reply must prove before it becomes a [`Reading`]
//!
//! | check | refusal |
//! |---|---|
//! | at least 48 bytes | [`SntpError::Short`] |
//! | mode 4 (server) | [`SntpError::NotServerMode`] |
//! | version 3 or 4 | [`SntpError::BadVersion`] |
//! | origin timestamp == the request's transmit field | [`SntpError::OriginMismatch`] |
//! | stratum 0 is a Kiss-o'-Death | [`SntpError::KissOfDeath`] |
//! | stratum ≥ 16 or leap indicator 3 | [`SntpError::Unsynchronized`] |
//! | transmit timestamp non-zero | [`SntpError::ZeroTransmit`] |
//! | transmit ≥ receive | [`SntpError::ServerTimestampsInverted`] |
//! | server hold ≤ measured round trip | [`SntpError::Inconsistent`] |
//!
//! **The transmit field is a random nonce, not our clock.** A client with no wall clock has nothing
//! honest to put there, and the NTP data-minimisation guidance (draft-ietf-ntp-data-minimization) says to
//! send random bits there anyway: the
//! server echoes it as the origin timestamp, so an off-path attacker who cannot see the request
//! cannot forge an acceptable reply without guessing 64 random bits. The offset is then computed
//! from the round trip on the caller's MONOTONIC clock, never from a wall clock this station lacks:
//! `unix_at_T4 = T3 + (rtt − (T3 − T2)) / 2`, uncertainty `= (rtt − (T3 − T2)) / 2 + root_delay / 2 +
//! root_dispersion + resolution`. That is the RFC's synchronisation distance, bounded by what this
//! station measured itself.
//!
//! # Stated limits
//!
//! * **Unauthenticated.** Plain NTP has no PQ authentication (NTS is TLS/classical). An on-path
//!   attacker can answer. That is exactly why one NTP reading is never trusted alone — see
//!   `crate::wallclock`: two sources must agree, and the third is ML-DSA-87-signed.
//! * **The 2036 era.** NTP seconds wrap on 2036-02-07. A seconds field below `2^31` is read as era 1,
//!   the standard pivot; valid until 2104.

use core::fmt;

use crate::wallclock::{Reading, Source};

/// A request/reply is 48 bytes (no extension fields, no MAC).
pub const PACKET_LEN: usize = 48;
/// The NTP server port.
pub const PORT: u16 = 123;
/// Seconds from the NTP epoch (1900-01-01) to the Unix epoch (1970-01-01).
pub const NTP_UNIX_OFFSET: u64 = 2_208_988_800;

/// Build a client request whose transmit timestamp is `nonce` — 8 bytes from a CSPRNG.
pub fn request(nonce: [u8; 8]) -> [u8; PACKET_LEN] {
    let mut p = [0u8; PACKET_LEN];
    p[0] = 4 << 3 | 3; // LI 0, version 4, mode 3 (client)
    p[40..48].copy_from_slice(&nonce);
    p
}

/// Why a reply was not a usable time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SntpError {
    Short(usize),
    NotServerMode(u8),
    BadVersion(u8),
    /// The reply does not echo our nonce: spoofed, stale, or for another request.
    OriginMismatch,
    /// Stratum 0: the server's refusal code (e.g. `RATE`, `DENY`).
    KissOfDeath([u8; 4]),
    /// The server says it is not synchronised (stratum ≥ 16 or leap indicator 3).
    Unsynchronized { stratum: u8, leap: u8 },
    ZeroTransmit,
    /// A timestamp between 1968 and 1970.
    BeforeUnixEpoch,
    ServerTimestampsInverted,
    /// The server claims to have held the packet longer than the whole round trip took.
    Inconsistent { rtt_ms: u64, hold_ms: u64 },
    /// `t4_mono_ms < t1_mono_ms`.
    MonotonicWentBackwards,
    /// [`Source::ForgeSigned`] is not an NTP source.
    NotAnNtpSource,
}

impl fmt::Display for SntpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SntpError::Short(n) => write!(f, "ntp reply refused: {n} bytes, need {PACKET_LEN}"),
            SntpError::NotServerMode(m) => write!(f, "ntp reply refused: mode {m}, not 4 (server)"),
            SntpError::BadVersion(v) => write!(f, "ntp reply refused: version {v}"),
            SntpError::OriginMismatch => {
                write!(f, "ntp reply refused: origin timestamp does not echo our nonce (spoofed or stale)")
            }
            SntpError::KissOfDeath(code) => {
                let c = core::str::from_utf8(code).unwrap_or("????");
                write!(f, "ntp reply refused: kiss-o'-death {c}")
            }
            SntpError::Unsynchronized { stratum, leap } => {
                write!(f, "ntp reply refused: server unsynchronised (stratum {stratum}, leap {leap})")
            }
            SntpError::ZeroTransmit => write!(f, "ntp reply refused: zero transmit timestamp"),
            SntpError::BeforeUnixEpoch => write!(f, "ntp reply refused: a timestamp before 1970"),
            SntpError::ServerTimestampsInverted => {
                write!(f, "ntp reply refused: transmit timestamp before receive timestamp")
            }
            SntpError::Inconsistent { rtt_ms, hold_ms } => write!(
                f,
                "ntp reply refused: server held the request {hold_ms} ms but the round trip took {rtt_ms} ms"
            ),
            SntpError::MonotonicWentBackwards => write!(f, "ntp reply refused: monotonic clock went backwards"),
            SntpError::NotAnNtpSource => write!(f, "ntp reply refused: forge-signed is not an NTP source"),
        }
    }
}

/// A reply that passed every packet check. Times are Unix milliseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reply {
    pub stratum: u8,
    pub leap: u8,
    pub root_delay_ms: u64,
    pub root_dispersion_ms: u64,
    /// T2: when the server received the request.
    pub receive_ms: u64,
    /// T3: when the server sent the reply.
    pub transmit_ms: u64,
}

fn be32(b: &[u8]) -> u32 {
    u32::from_be_bytes([b[0], b[1], b[2], b[3]])
}

/// An NTP 32.32 timestamp as Unix milliseconds, with the era-1 pivot. `None` for an instant between
/// 1968 and 1970 — before the Unix epoch, and never a real server's answer.
fn ntp_ts_to_unix_ms(b: &[u8]) -> Option<u64> {
    let secs = be32(&b[0..4]) as u64;
    let frac = be32(&b[4..8]) as u64;
    let unix_secs = if secs >= NTP_UNIX_OFFSET {
        secs - NTP_UNIX_OFFSET
    } else if secs < 1 << 31 {
        secs + (1u64 << 32) - NTP_UNIX_OFFSET
    } else {
        return None;
    };
    Some(unix_secs * 1_000 + ((frac * 1_000) >> 32))
}

/// A 16.16 NTP short value as milliseconds, rounded UP (it is an error bound).
fn short_to_ms_ceil(b: &[u8]) -> u64 {
    let v = be32(b) as u64;
    (v * 1_000).div_ceil(1 << 16)
}

/// Judge a reply to the request built with `nonce`.
pub fn parse_reply(buf: &[u8], nonce: [u8; 8]) -> Result<Reply, SntpError> {
    if buf.len() < PACKET_LEN {
        return Err(SntpError::Short(buf.len()));
    }
    let leap = buf[0] >> 6;
    let version = (buf[0] >> 3) & 7;
    let mode = buf[0] & 7;
    if mode != 4 {
        return Err(SntpError::NotServerMode(mode));
    }
    if version != 3 && version != 4 {
        return Err(SntpError::BadVersion(version));
    }
    if buf[24..32] != nonce {
        return Err(SntpError::OriginMismatch);
    }
    let stratum = buf[1];
    if stratum == 0 {
        return Err(SntpError::KissOfDeath([buf[12], buf[13], buf[14], buf[15]]));
    }
    if stratum >= 16 || leap == 3 {
        return Err(SntpError::Unsynchronized { stratum, leap });
    }
    if buf[40..48].iter().all(|b| *b == 0) {
        return Err(SntpError::ZeroTransmit);
    }
    let (Some(receive_ms), Some(transmit_ms)) = (ntp_ts_to_unix_ms(&buf[32..40]), ntp_ts_to_unix_ms(&buf[40..48]))
    else {
        return Err(SntpError::BeforeUnixEpoch);
    };
    if transmit_ms < receive_ms {
        return Err(SntpError::ServerTimestampsInverted);
    }
    Ok(Reply {
        stratum,
        leap,
        root_delay_ms: short_to_ms_ceil(&buf[4..8]),
        root_dispersion_ms: short_to_ms_ceil(&buf[8..12]),
        receive_ms,
        transmit_ms,
    })
}

impl Reply {
    /// Turn this reply into a [`Reading`] using the round trip the caller measured on its monotonic
    /// clock: `t1_mono_ms` just before sending, `t4_mono_ms` just after receiving. `resolution_ms` is
    /// that clock's tick (1 on a host OS, ~55 on a firmware PIT) and is added to the uncertainty.
    pub fn reading(
        &self,
        source: Source,
        t1_mono_ms: u64,
        t4_mono_ms: u64,
        resolution_ms: u64,
    ) -> Result<Reading, SntpError> {
        if source == Source::ForgeSigned {
            return Err(SntpError::NotAnNtpSource);
        }
        if t4_mono_ms < t1_mono_ms {
            return Err(SntpError::MonotonicWentBackwards);
        }
        let rtt = t4_mono_ms - t1_mono_ms;
        let hold = self.transmit_ms - self.receive_ms;
        if hold > rtt {
            return Err(SntpError::Inconsistent { rtt_ms: rtt, hold_ms: hold });
        }
        let network = rtt - hold;
        let unix_ms = self.transmit_ms.saturating_add(network / 2);
        let uncertainty_ms = network
            .div_ceil(2)
            .saturating_add(self.root_delay_ms.div_ceil(2))
            .saturating_add(self.root_dispersion_ms)
            .saturating_add(resolution_ms)
            .saturating_add(1);
        Ok(Reading { source, unix_ms, uncertainty_ms, mono_ms: t4_mono_ms })
    }
}

/// Build a server reply — the test double for this module and for a station's own fixtures. It is
/// the byte layout only (no clock, no socket), so a test can plant every field a real server could.
pub fn server_reply(request: &[u8; PACKET_LEN], stratum: u8, receive_unix_ms: u64, transmit_unix_ms: u64) -> [u8; PACKET_LEN] {
    fn put_ts(out: &mut [u8], unix_ms: u64) {
        let secs = (unix_ms / 1_000 + NTP_UNIX_OFFSET) as u32; // wraps into era 1 after 2036, as NTP does
        // Rounded UP so the reader's floor recovers the exact millisecond.
        let frac = ((unix_ms % 1_000) << 32).div_ceil(1_000) as u32;
        out[0..4].copy_from_slice(&secs.to_be_bytes());
        out[4..8].copy_from_slice(&frac.to_be_bytes());
    }
    let mut p = [0u8; PACKET_LEN];
    p[0] = 4 << 3 | 4;
    p[1] = stratum;
    p[2] = 6;
    p[3] = 0xE9; // precision 2^-23 s
    p[4..8].copy_from_slice(&(1u32 << 10).to_be_bytes()); // root delay 1024/65536 s ≈ 16 ms
    p[8..12].copy_from_slice(&(1u32 << 9).to_be_bytes()); // root dispersion ≈ 8 ms
    p[12..16].copy_from_slice(b"GPS\0");
    put_ts(&mut p[16..24], transmit_unix_ms);
    p[24..32].copy_from_slice(&request[40..48]);
    put_ts(&mut p[32..40], receive_unix_ms);
    put_ts(&mut p[40..48], transmit_unix_ms);
    p
}

#[cfg(test)]
#[path = "sntp_tests.rs"]
mod tests;
