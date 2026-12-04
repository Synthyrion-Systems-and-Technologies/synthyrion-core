// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`synthyrion_guestlink`: the message protocol SYNTHYRION speaks as a GUEST over a virtio-console port** (KERNEL-API-1 / B21).
//!
//! A hypervisor (QEMU, a hypervisor host) gives a guest a virtio-console (virtio-serial) port; on the host side it is a character device (a socket, a pipe, a pty). This crate defines
//! what travels over it so a host-side tool can talk to SYNTHYRION without a network: FRAMES (a fixed header, a bounded payload, a CRC-32 over both) carrying a small set of
//! messages -- HELLO (version negotiation, with the identity of the ABI table the peer was built from), PING, GET_ABI / GET_CALL (enumerate the kernel's calls from the one ABI
//! definition, `synthyrion_abi::def`), and COMMAND (an OPAQUE signed envelope forwarded unchanged to the guest's existing verifier; this layer neither signs nor interprets it).
//!
//! WHAT IT IS NOT. The CRC detects corruption, it authenticates nothing: a COMMAND is authorised only by the signature inside its envelope, checked by the guest's
//! command sink exactly as for `synthyrion_ctl` over the network; every other message is read-only information. The guest-side virtio-console DRIVER (the virtqueues) is a separate
//! piece: this crate is the byte-stream protocol above it, with a `no_std`, allocation-free guest [`Responder`] and (feature `std`) the host-side reference [`client`].
#![no_std]
#![forbid(unsafe_code)]

use synthyrion_abi::def;

#[cfg(feature = "std")]
extern crate std;
#[cfg(feature = "remotecmd")]
extern crate alloc;
/// The guest-side COMMAND sink over `synthyrion_remotecmd` (feature `remotecmd`).
#[cfg(feature = "remotecmd")]
pub mod sink;
/// The proof-only trust anchor (feature `proof_anchor`): a PUBLIC key derived from a PUBLIC seed. A build with this feature accepts commands from anyone who knows the seed; it is a TEST anchor and is never in a shipped set.
#[cfg(feature = "proof_anchor")]
pub mod proof_anchor;
/// The PUBLIC release anchor the default image trusts (feature `remotecmd`); a public key only, no private material.
#[cfg(feature = "remotecmd")]
pub mod release_anchor;

/// First two bytes of every frame: `A`, `G`.
pub const MAGIC: [u8; 2] = *b"AG";
/// The wire version of this framing.
pub const WIRE_VERSION: u8 = 1;
/// Largest payload a frame may carry. 1032 = one signature chunk of `synthyrion_remotecmd` (1024 bytes) plus its tag, index and slack: a signed COMMAND carries an ML-DSA-87 signature (4627 bytes)
/// in five such chunks (F28d, 2026-11-02; it was 1024, which cannot hold a 1024-byte chunk plus its two header bytes). Every frame still fits one 2048-byte virtio buffer.
pub const MAX_PAYLOAD: usize = 1032;
/// Header: magic(2) version(1) kind(1) seq(4) len(2).
pub const HEADER_LEN: usize = 10;
/// Trailer: CRC-32 (IEEE) over header + payload, little endian.
pub const TRAILER_LEN: usize = 4;
/// Largest encoded frame.
pub const MAX_FRAME: usize = HEADER_LEN + MAX_PAYLOAD + TRAILER_LEN;

/// Message kinds.
pub mod kind {
    pub const HELLO: u8 = 1;
    pub const HELLO_ACK: u8 = 2;
    pub const PING: u8 = 3;
    pub const PONG: u8 = 4;
    pub const GET_ABI: u8 = 5;
    pub const ABI_INFO: u8 = 6;
    pub const GET_CALL: u8 = 7;
    pub const CALL_INFO: u8 = 8;
    pub const COMMAND: u8 = 9;
    pub const COMMAND_REPLY: u8 = 10;
    pub const ERROR: u8 = 15;
}

/// `ERROR` codes.
pub mod err {
    pub const BAD_KIND: u16 = 1;
    pub const BAD_PAYLOAD: u16 = 2;
    pub const VERSION: u16 = 3;
    pub const NO_SUCH_CALL: u16 = 4;
    pub const NO_COMMAND_SINK: u16 = 5;
    pub const SINK_REFUSED: u16 = 6;
}

/// CRC-32 (IEEE 802.3, reflected, init/xorout 0xFFFFFFFF), bitwise.
pub fn crc32(data: &[u8]) -> u32 {
    let mut c: u32 = 0xFFFF_FFFF;
    for &b in data {
        c ^= u32::from(b);
        for _ in 0..8 {
            c = if c & 1 != 0 { (c >> 1) ^ 0xEDB8_8320 } else { c >> 1 };
        }
    }
    !c
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EncodeError {
    PayloadTooLong,
    OutputTooSmall,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DecodeError {
    /// Not enough bytes yet: at least this many more are needed.
    NeedMore(usize),
    BadMagic,
    BadVersion(u8),
    TooLong(usize),
    BadCrc,
}

/// A decoded frame, borrowing its payload from the input.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Frame<'a> {
    pub kind: u8,
    pub seq: u32,
    pub payload: &'a [u8],
}

/// Encode a frame into `out`; returns its length.
pub fn encode(kind: u8, seq: u32, payload: &[u8], out: &mut [u8]) -> Result<usize, EncodeError> {
    if payload.len() > MAX_PAYLOAD {
        return Err(EncodeError::PayloadTooLong);
    }
    let n = HEADER_LEN + payload.len() + TRAILER_LEN;
    if out.len() < n {
        return Err(EncodeError::OutputTooSmall);
    }
    out[0] = MAGIC[0];
    out[1] = MAGIC[1];
    out[2] = WIRE_VERSION;
    out[3] = kind;
    out[4..8].copy_from_slice(&seq.to_le_bytes());
    out[8..10].copy_from_slice(&(payload.len() as u16).to_le_bytes());
    out[HEADER_LEN..HEADER_LEN + payload.len()].copy_from_slice(payload);
    let crc = crc32(&out[..HEADER_LEN + payload.len()]);
    out[HEADER_LEN + payload.len()..n].copy_from_slice(&crc.to_le_bytes());
    Ok(n)
}

/// Decode the frame at the start of `buf`; returns it and the number of bytes it occupied. Never panics on any input.
pub fn decode(buf: &[u8]) -> Result<(Frame<'_>, usize), DecodeError> {
    if buf.len() < HEADER_LEN {
        // a wrong first byte is reported at once rather than after waiting for a whole header
        if !buf.is_empty() && buf[0] != MAGIC[0] || buf.len() >= 2 && buf[1] != MAGIC[1] {
            return Err(DecodeError::BadMagic);
        }
        return Err(DecodeError::NeedMore(HEADER_LEN - buf.len()));
    }
    if buf[0] != MAGIC[0] || buf[1] != MAGIC[1] {
        return Err(DecodeError::BadMagic);
    }
    if buf[2] != WIRE_VERSION {
        return Err(DecodeError::BadVersion(buf[2]));
    }
    let len = usize::from(u16::from_le_bytes([buf[8], buf[9]]));
    if len > MAX_PAYLOAD {
        return Err(DecodeError::TooLong(len));
    }
    let n = HEADER_LEN + len + TRAILER_LEN;
    if buf.len() < n {
        return Err(DecodeError::NeedMore(n - buf.len()));
    }
    let want = u32::from_le_bytes([buf[n - 4], buf[n - 3], buf[n - 2], buf[n - 1]]);
    if crc32(&buf[..n - 4]) != want {
        return Err(DecodeError::BadCrc);
    }
    Ok((Frame { kind: buf[3], seq: u32::from_le_bytes([buf[4], buf[5], buf[6], buf[7]]), payload: &buf[HEADER_LEN..HEADER_LEN + len] }, n))
}

// ---- payload layouts ----

/// HELLO / HELLO_ACK payload: `abi_major u16, abi_minor u16, table_id u64`.
pub fn hello_payload(abi: (u16, u16), table_id: u64) -> [u8; 12] {
    let mut p = [0u8; 12];
    p[0..2].copy_from_slice(&abi.0.to_le_bytes());
    p[2..4].copy_from_slice(&abi.1.to_le_bytes());
    p[4..12].copy_from_slice(&table_id.to_le_bytes());
    p
}

pub fn parse_hello(p: &[u8]) -> Option<((u16, u16), u64)> {
    if p.len() != 12 {
        return None;
    }
    Some(((u16::from_le_bytes([p[0], p[1]]), u16::from_le_bytes([p[2], p[3]])), u64::from_le_bytes([p[4], p[5], p[6], p[7], p[8], p[9], p[10], p[11]])))
}

/// ABI_INFO payload: HELLO's twelve bytes plus `count u16`.
pub fn abi_info_payload(abi: (u16, u16), table_id: u64, count: u16) -> [u8; 14] {
    let mut p = [0u8; 14];
    p[..12].copy_from_slice(&hello_payload(abi, table_id));
    p[12..14].copy_from_slice(&count.to_le_bytes());
    p
}

/// One call as the CALL_INFO message carries it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallInfo<'a> {
    pub gate: u8,
    pub selector: u32,
    pub argc: u8,
    pub name: &'a [u8],
}

fn call_info_payload(c: &def::CallDef, out: &mut [u8; 64]) -> usize {
    out[0] = c.gate.id();
    out[1..5].copy_from_slice(&c.selector.to_le_bytes());
    out[5] = c.args.len() as u8;
    let name = c.name.as_bytes();
    let n = name.len().min(40);
    out[6] = n as u8;
    out[7..7 + n].copy_from_slice(&name[..n]);
    7 + n
}

pub fn parse_call_info(p: &[u8]) -> Option<CallInfo<'_>> {
    if p.len() < 7 {
        return None;
    }
    let n = usize::from(p[6]);
    if p.len() != 7 + n {
        return None;
    }
    Some(CallInfo { gate: p[0], selector: u32::from_le_bytes([p[1], p[2], p[3], p[4]]), argc: p[5], name: &p[7..7 + n] })
}

// ---- the guest side ----

/// What the guest does with a COMMAND envelope: it is forwarded UNCHANGED to the guest's existing verifier (the same signed-command path `synthyrion_ctl` uses). The sink writes the
/// reply into `reply` and returns its length, or an `err::*` code.
pub trait CommandSink {
    fn command(&mut self, envelope: &[u8], reply: &mut [u8]) -> Result<usize, u16>;
}

/// No command is accepted (the default): a COMMAND answers `ERROR(NO_COMMAND_SINK)`.
pub struct NoCommands;

impl CommandSink for NoCommands {
    fn command(&mut self, _envelope: &[u8], _reply: &mut [u8]) -> Result<usize, u16> {
        Err(err::NO_COMMAND_SINK)
    }
}

/// The guest-side protocol engine: one request frame in, at most one reply frame out. Allocation-free.
pub struct Responder<S: CommandSink> {
    abi: (u16, u16),
    table_id: u64,
    sink: S,
}

impl<S: CommandSink> Responder<S> {
    /// A responder for this build's ABI definition.
    pub fn new(sink: S) -> Self {
        Responder { abi: def::ABI_VERSION, table_id: def::table_id(), sink }
    }

    /// PROOF/TEST: a responder claiming another ABI (a guest built from a different definition).
    pub fn with_abi(abi: (u16, u16), table_id: u64, sink: S) -> Self {
        Responder { abi, table_id, sink }
    }

    /// The command sink (the image reads its counters).
    pub fn sink(&self) -> &S {
        &self.sink
    }

    fn error(code: u16, seq: u32, out: &mut [u8]) -> Option<usize> {
        encode(kind::ERROR, seq, &code.to_le_bytes(), out).ok()
    }

    /// Handle one decoded request; `out` must hold [`MAX_FRAME`] bytes. `None` = nothing to send (the reply did not fit, which cannot happen with a `MAX_FRAME` buffer).
    pub fn handle(&mut self, req: &Frame<'_>, out: &mut [u8]) -> Option<usize> {
        match req.kind {
            kind::HELLO => {
                let Some((peer, _id)) = parse_hello(req.payload) else { return Self::error(err::BAD_PAYLOAD, req.seq, out) };
                if peer.0 != self.abi.0 {
                    return Self::error(err::VERSION, req.seq, out);
                }
                encode(kind::HELLO_ACK, req.seq, &hello_payload(self.abi, self.table_id), out).ok()
            }
            kind::PING => {
                if req.payload.len() > 64 {
                    return Self::error(err::BAD_PAYLOAD, req.seq, out);
                }
                encode(kind::PONG, req.seq, req.payload, out).ok()
            }
            kind::GET_ABI => {
                if !req.payload.is_empty() {
                    return Self::error(err::BAD_PAYLOAD, req.seq, out);
                }
                encode(kind::ABI_INFO, req.seq, &abi_info_payload(self.abi, self.table_id, def::CALLS.len() as u16), out).ok()
            }
            kind::GET_CALL => {
                if req.payload.len() != 2 {
                    return Self::error(err::BAD_PAYLOAD, req.seq, out);
                }
                let i = usize::from(u16::from_le_bytes([req.payload[0], req.payload[1]]));
                let Some(c) = def::CALLS.get(i) else { return Self::error(err::NO_SUCH_CALL, req.seq, out) };
                let mut p = [0u8; 64];
                let n = call_info_payload(c, &mut p);
                encode(kind::CALL_INFO, req.seq, &p[..n], out).ok()
            }
            kind::COMMAND => {
                let mut reply = [0u8; MAX_PAYLOAD];
                match self.sink.command(req.payload, &mut reply) {
                    Ok(n) if n <= MAX_PAYLOAD => encode(kind::COMMAND_REPLY, req.seq, &reply[..n], out).ok(),
                    Ok(_) => Self::error(err::SINK_REFUSED, req.seq, out),
                    Err(code) => Self::error(code, req.seq, out),
                }
            }
            _ => Self::error(err::BAD_KIND, req.seq, out),
        }
    }

    /// Feed raw bytes from the console port; every complete valid request in `input` is answered through `emit`. Returns how many input bytes were consumed (the rest is an
    /// incomplete frame to be completed by the next read). A corrupt frame is skipped one byte at a time until a valid one starts (resynchronisation), and is never answered:
    /// a frame whose CRC fails cannot be trusted for its sequence number.
    pub fn feed(&mut self, input: &[u8], mut emit: impl FnMut(&[u8])) -> usize {
        let mut pos = 0;
        let mut out = [0u8; MAX_FRAME];
        while pos < input.len() {
            match decode(&input[pos..]) {
                Ok((f, n)) => {
                    if let Some(k) = self.handle(&f, &mut out) {
                        emit(&out[..k]);
                    }
                    pos += n;
                }
                Err(DecodeError::NeedMore(_)) => break,
                Err(_) => pos += 1,
            }
        }
        pos
    }
}

#[cfg(feature = "std")]
pub mod client;
