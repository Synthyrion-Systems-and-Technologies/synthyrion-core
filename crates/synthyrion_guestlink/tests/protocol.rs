// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-API-1 / B21: the guest-link protocol. The host-side reference client talks to the guest-side responder through an in-memory byte stream, so the whole path (encode,
//! CRC, decode, negotiation, enumeration of the ABI table, command forwarding) runs; each check has a plant that makes it red (a flipped bit, a guest built from another ABI,
//! a missing command sink, a truncated stream).
#![forbid(unsafe_code)]
use synthyrion_abi::def;
use synthyrion_guestlink::client::{Client, ClientError};
use synthyrion_guestlink::*;
use std::collections::VecDeque;
use std::io::{Read, Write};

/// A byte stream whose far end is a guest `Responder`: whatever the client writes is fed to the responder, and its replies queue up to be read.
struct Wire<S: CommandSink> {
    guest: Responder<S>,
    to_client: VecDeque<u8>,
    pending: Vec<u8>,
    /// PLANT: flip one bit of the n-th byte the client sends (None = clean wire).
    corrupt_at: Option<usize>,
    sent: usize,
    /// PLANT: deliver only the first n bytes of each reply.
    truncate_replies: Option<usize>,
}

impl<S: CommandSink> Wire<S> {
    fn new(guest: Responder<S>) -> Self {
        Wire { guest, to_client: VecDeque::new(), pending: Vec::new(), corrupt_at: None, sent: 0, truncate_replies: None }
    }
}

impl<S: CommandSink> Write for Wire<S> {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        let mut bytes = b.to_vec();
        if let Some(at) = self.corrupt_at {
            if at >= self.sent && at < self.sent + bytes.len() {
                bytes[at - self.sent] ^= 0x01;
            }
        }
        self.sent += b.len();
        self.pending.extend_from_slice(&bytes);
        let mut replies: Vec<Vec<u8>> = Vec::new();
        let used = self.guest.feed(&self.pending, |r| replies.push(r.to_vec()));
        self.pending.drain(..used);
        for r in replies {
            let n = self.truncate_replies.map_or(r.len(), |t| t.min(r.len()));
            self.to_client.extend(r[..n].iter().copied());
        }
        Ok(b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl<S: CommandSink> Read for Wire<S> {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        let n = out.len().min(self.to_client.len());
        for o in out.iter_mut().take(n) {
            *o = self.to_client.pop_front().unwrap();
        }
        Ok(n) // 0 = the stream is dry
    }
}

struct Echo;
impl CommandSink for Echo {
    fn command(&mut self, envelope: &[u8], reply: &mut [u8]) -> Result<usize, u16> {
        let n = envelope.len().min(reply.len());
        reply[..n].copy_from_slice(&envelope[..n]);
        Ok(n)
    }
}

// ---- the framing ----

#[test]
fn crc32_matches_the_standard_check_value() {
    assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
}

#[test]
fn a_frame_round_trips() {
    let mut out = [0u8; MAX_FRAME];
    let n = encode(kind::PING, 7, b"hello", &mut out).unwrap();
    let (f, used) = decode(&out[..n]).unwrap();
    assert_eq!((f.kind, f.seq, f.payload, used), (kind::PING, 7, &b"hello"[..], n));
}

#[test]
fn every_prefix_of_a_frame_needs_more_and_never_decodes() {
    let mut out = [0u8; MAX_FRAME];
    let n = encode(kind::PING, 1, b"abc", &mut out).unwrap();
    for k in 0..n {
        assert!(matches!(decode(&out[..k]), Err(DecodeError::NeedMore(_))), "prefix {k} decoded or failed otherwise: {:?}", decode(&out[..k]));
    }
}

#[test]
fn every_single_bit_flip_is_refused() {
    let mut out = [0u8; MAX_FRAME];
    let n = encode(kind::GET_CALL, 9, &[3, 0], &mut out).unwrap();
    for byte in 0..n {
        for bit in 0..8 {
            let mut f = out[..n].to_vec();
            f[byte] ^= 1 << bit;
            // a flip in the length field can make the frame look longer (NeedMore) -- never a successful decode of different content
            match decode(&f) {
                Ok((fr, _)) => panic!("a flipped bit ({byte}.{bit}) still decoded: {fr:?}"),
                Err(_) => {}
            }
        }
    }
}

#[test]
fn hostile_input_never_panics() {
    let mut x: u64 = 0x1234_5678_9abc_def0;
    let mut buf = [0u8; 64];
    for _ in 0..200_000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        for (i, b) in buf.iter_mut().enumerate() {
            *b = (x >> ((i % 8) * 8)) as u8;
        }
        if x & 3 == 0 {
            buf[0] = MAGIC[0];
            buf[1] = MAGIC[1];
            buf[2] = WIRE_VERSION;
        }
        let k = (x >> 20) as usize % 65;
        let _ = decode(&buf[..k]);
    }
}

#[test]
fn oversize_and_short_buffers_are_refused_at_encode() {
    let mut out = [0u8; MAX_FRAME];
    assert_eq!(encode(1, 0, &[0u8; MAX_PAYLOAD + 1], &mut out), Err(EncodeError::PayloadTooLong));
    assert_eq!(encode(1, 0, b"abc", &mut out[..HEADER_LEN]), Err(EncodeError::OutputTooSmall));
    let mut f = [0u8; MAX_FRAME];
    let n = encode(1, 0, b"", &mut f).unwrap();
    f[8] = 0xFF;
    f[9] = 0xFF; // a length of 65535
    assert_eq!(decode(&f[..n]), Err(DecodeError::TooLong(65535)));
}

// ---- host client <-> guest responder ----

#[test]
fn hello_ping_abi_and_the_whole_call_table_round_trip() {
    let mut c = Client::new(Wire::new(Responder::new(NoCommands)));
    let h = c.hello().unwrap();
    assert!(h.same_table, "{h:?}");
    assert_eq!(h.abi, def::ABI_VERSION);
    assert_eq!(c.ping(b"synt").unwrap(), b"synt");
    let (abi, id, n) = c.abi_info().unwrap();
    assert_eq!((abi, id, usize::from(n)), (def::ABI_VERSION, def::table_id(), def::CALLS.len()));
    let rows = c.list_calls().unwrap();
    assert_eq!(rows.len(), def::CALLS.len());
    for (r, d) in rows.iter().zip(def::CALLS) {
        assert_eq!((r.gate, r.selector, r.name.as_str(), usize::from(r.argc)), (d.gate.id(), d.selector, d.name, d.args.len()));
    }
}

#[test]
fn a_command_envelope_is_forwarded_unchanged_to_the_sink() {
    let mut c = Client::new(Wire::new(Responder::new(Echo)));
    let env = [0xA5u8; 300];
    assert_eq!(c.command(&env).unwrap(), env);
}

#[test]
fn plant_no_command_sink_refuses_a_command_by_code() {
    let mut c = Client::new(Wire::new(Responder::new(NoCommands)));
    assert!(matches!(c.command(b"x"), Err(ClientError::Remote(err::NO_COMMAND_SINK))));
}

#[test]
fn plant_a_guest_built_from_another_abi_major_is_refused() {
    let mut c = Client::new(Wire::new(Responder::with_abi((def::ABI_VERSION.0 + 1, 0), 0xDEAD, NoCommands)));
    assert!(matches!(c.hello(), Err(ClientError::Remote(err::VERSION))));
}

#[test]
fn plant_a_guest_with_another_table_is_noticed_not_silently_accepted() {
    let mut c = Client::new(Wire::new(Responder::with_abi(def::ABI_VERSION, def::table_id() ^ 1, NoCommands)));
    let h = c.hello().unwrap();
    assert!(!h.same_table, "a different table id must be reported");
}

#[test]
fn plant_a_corrupted_request_is_dropped_and_the_client_sees_a_dry_stream() {
    let mut w = Wire::new(Responder::new(NoCommands));
    w.corrupt_at = Some(11); // inside the first request's payload
    let mut c = Client::new(w);
    assert!(matches!(c.hello(), Err(ClientError::Eof)), "a request with a bad CRC must not be answered");
}

#[test]
fn plant_a_truncated_reply_is_an_eof_not_a_wrong_answer() {
    let mut w = Wire::new(Responder::new(NoCommands));
    w.truncate_replies = Some(9);
    let mut c = Client::new(w);
    assert!(matches!(c.ping(b"x"), Err(ClientError::Eof)));
}

#[test]
fn the_responder_resynchronises_after_garbage() {
    let mut g = Responder::new(NoCommands);
    let mut stream = vec![0xFFu8, 0x00, 0x41, 0x13, 0x77]; // garbage, including a stray 'A'
    let mut out = [0u8; MAX_FRAME];
    let n = encode(kind::PING, 5, b"ok", &mut out).unwrap();
    stream.extend_from_slice(&out[..n]);
    let mut replies = 0;
    let used = g.feed(&stream, |r| {
        let (f, _) = decode(r).unwrap();
        assert_eq!((f.kind, f.seq, f.payload), (kind::PONG, 5, &b"ok"[..]));
        replies += 1;
    });
    assert_eq!((replies, used), (1, stream.len()));
}

#[test]
fn an_unknown_call_index_and_an_unknown_kind_are_errors_by_code() {
    let mut c = Client::new(Wire::new(Responder::new(NoCommands)));
    // reach past the table with a hand-built GET_CALL through the same wire
    let mut out = [0u8; MAX_FRAME];
    let n = encode(kind::GET_CALL, 1, &(def::CALLS.len() as u16).to_le_bytes(), &mut out).unwrap();
    let mut g = Responder::new(NoCommands);
    let mut got = Vec::new();
    g.feed(&out[..n], |r| got.extend_from_slice(r));
    let (f, _) = decode(&got).unwrap();
    assert_eq!((f.kind, f.payload), (kind::ERROR, &err::NO_SUCH_CALL.to_le_bytes()[..]));
    let n = encode(99, 2, b"", &mut out).unwrap();
    let mut got = Vec::new();
    g.feed(&out[..n], |r| got.extend_from_slice(r));
    let (f, _) = decode(&got).unwrap();
    assert_eq!((f.kind, f.payload), (kind::ERROR, &err::BAD_KIND.to_le_bytes()[..]));
    let _ = &mut c;
}
