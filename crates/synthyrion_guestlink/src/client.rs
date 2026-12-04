// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The host-side REFERENCE CLIENT of the guest-link protocol: speaks to a guest over any `Read + Write` byte stream (a TCP socket to QEMU's `-chardev socket`, a named pipe,
//! a pty) with one request in flight and the reply checked (CRC, sequence number, kind). `std`.
use super::*;
use std::io::{Read, Write};
use std::string::String;
use std::vec::Vec;

#[derive(Debug)]
pub enum ClientError {
    Io(std::io::Error),
    Decode(DecodeError),
    /// The stream ended before a whole reply arrived.
    Eof,
    /// The guest answered `ERROR(code)`.
    Remote(u16),
    /// A reply of the wrong kind or sequence number.
    Unexpected { kind: u8, seq: u32 },
    Malformed,
}

impl From<std::io::Error> for ClientError {
    fn from(e: std::io::Error) -> Self {
        ClientError::Io(e)
    }
}

/// What HELLO learned about the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hello {
    pub abi: (u16, u16),
    pub table_id: u64,
    /// The guest was built from the same ABI table as this client.
    pub same_table: bool,
}

/// One row of the guest's call table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallRow {
    pub gate: u8,
    pub selector: u32,
    pub argc: u8,
    pub name: String,
}

pub struct Client<T: Read + Write> {
    io: T,
    seq: u32,
    buf: Vec<u8>,
}

impl<T: Read + Write> Client<T> {
    pub fn new(io: T) -> Self {
        Client { io, seq: 0, buf: Vec::new() }
    }

    fn request(&mut self, kind: u8, payload: &[u8], expect: u8) -> Result<Vec<u8>, ClientError> {
        self.seq = self.seq.wrapping_add(1);
        let mut out = [0u8; MAX_FRAME];
        let n = encode(kind, self.seq, payload, &mut out).map_err(|_| ClientError::Malformed)?;
        self.io.write_all(&out[..n])?;
        self.io.flush()?;
        loop {
            match decode(&self.buf) {
                Ok((f, used)) => {
                    let (k, s, p) = (f.kind, f.seq, f.payload.to_vec());
                    self.buf.drain(..used);
                    if s != self.seq {
                        return Err(ClientError::Unexpected { kind: k, seq: s });
                    }
                    if k == kind::ERROR {
                        return Err(ClientError::Remote(if p.len() == 2 { u16::from_le_bytes([p[0], p[1]]) } else { 0 }));
                    }
                    if k != expect {
                        return Err(ClientError::Unexpected { kind: k, seq: s });
                    }
                    return Ok(p);
                }
                Err(DecodeError::NeedMore(_)) => {
                    let mut chunk = [0u8; 512];
                    let got = self.io.read(&mut chunk)?;
                    if got == 0 {
                        return Err(ClientError::Eof);
                    }
                    self.buf.extend_from_slice(&chunk[..got]);
                }
                Err(e) => return Err(ClientError::Decode(e)),
            }
        }
    }

    pub fn hello(&mut self) -> Result<Hello, ClientError> {
        let p = self.request(kind::HELLO, &hello_payload(def::ABI_VERSION, def::table_id()), kind::HELLO_ACK)?;
        let (abi, table_id) = parse_hello(&p).ok_or(ClientError::Malformed)?;
        Ok(Hello { abi, table_id, same_table: table_id == def::table_id() && abi == def::ABI_VERSION })
    }

    pub fn ping(&mut self, data: &[u8]) -> Result<Vec<u8>, ClientError> {
        self.request(kind::PING, data, kind::PONG)
    }

    /// `(abi, table id, number of calls)`.
    pub fn abi_info(&mut self) -> Result<((u16, u16), u64, u16), ClientError> {
        let p = self.request(kind::GET_ABI, &[], kind::ABI_INFO)?;
        if p.len() != 14 {
            return Err(ClientError::Malformed);
        }
        let (abi, id) = parse_hello(&p[..12]).ok_or(ClientError::Malformed)?;
        Ok((abi, id, u16::from_le_bytes([p[12], p[13]])))
    }

    /// Enumerate the guest's whole call table.
    pub fn list_calls(&mut self) -> Result<Vec<CallRow>, ClientError> {
        let (_, _, count) = self.abi_info()?;
        let mut rows = Vec::new();
        for i in 0..count {
            let p = self.request(kind::GET_CALL, &i.to_le_bytes(), kind::CALL_INFO)?;
            let c = parse_call_info(&p).ok_or(ClientError::Malformed)?;
            rows.push(CallRow { gate: c.gate, selector: c.selector, argc: c.argc, name: String::from_utf8_lossy(c.name).into_owned() });
        }
        Ok(rows)
    }

    /// Forward an opaque signed envelope to the guest's command sink; returns the reply bytes.
    pub fn command(&mut self, envelope: &[u8]) -> Result<Vec<u8>, ClientError> {
        self.request(kind::COMMAND, envelope, kind::COMMAND_REPLY)
    }
}

// ---- signed commands (feature `remotecmd`) ----
//
// The host side of `sink::RemoteCmdSink`: the `synthyrion_remotecmd` handshake carried in COMMAND envelopes. The client holds the signing key and asks the BOX for the challenge; it never
// chooses one. `prepare_signed` builds the packet series (CMD, five SIG chunks, EXEC) so a test can send it, tamper with it, or REPLAY it after the box has retired the challenge.
#[cfg(feature = "remotecmd")]
pub use signed::*;

#[cfg(feature = "remotecmd")]
mod signed {
    use super::*;
    use synthyrion_remotecmd::{Session, CHALLENGE_LEN, CTX, SIG_CHUNK, SIG_CHUNKS, TAG_CHALLENGE, TAG_CMD, TAG_EXEC, TAG_HELLO, TAG_OUT, TAG_REFUSED, TAG_SIG};

    /// What the box answered to the last packet of a signed command.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum CmdReply {
        /// The command was authorised and run; its output.
        Output(Vec<u8>),
        /// The box REFUSED: the verdict code (`synthyrion_remotecmd::Verdict::code`) and its reason text.
        Refused { code: u8, reason: String },
        /// A packet was staged (an intermediate reply).
        Staged,
    }

    /// How to damage a signed command on purpose (the hostile cases of the proof).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Damage {
        /// Send it as signed.
        None,
        /// Sign `cmd` but send a command whose last byte differs.
        TamperedCommand,
        /// Send the command and EXEC with no signature chunks at all.
        Unsigned,
    }

    impl<T: Read + Write> Client<T> {
        /// Ask the box for a challenge (it chose it; this client never does).
        pub fn challenge(&mut self) -> Result<[u8; CHALLENGE_LEN], ClientError> {
            let r = self.command(&[TAG_HELLO])?;
            if r.len() == 1 + CHALLENGE_LEN && r[0] == TAG_CHALLENGE {
                let mut c = [0u8; CHALLENGE_LEN];
                c.copy_from_slice(&r[1..]);
                Ok(c)
            } else {
                Err(ClientError::Malformed)
            }
        }

        /// The packets of one signed command over `challenge`: `[CMD, SIG0.., EXEC]`, signed with `sk` (ML-DSA-87, context `SYNTHYRION-REMOTE-COMMAND-v1`), damaged as asked.
        pub fn prepare_signed(challenge: [u8; CHALLENGE_LEN], sk: &[u8], cmd: &[u8], damage: Damage) -> Option<Vec<Vec<u8>>> {
            let mut s = Session::new(challenge);
            if !s.stage_command(cmd) {
                return None;
            }
            let sig = synthyrion_mldsa::sign(sk, &s.signed_preimage()?, CTX, &[9u8; 32])?;
            let mut sent = cmd.to_vec();
            if damage == Damage::TamperedCommand {
                let last = sent.len() - 1;
                sent[last] ^= 0x01;
            }
            let mut packets: Vec<Vec<u8>> = Vec::new();
            let mut p = std::vec![TAG_CMD];
            p.extend_from_slice(&(sent.len() as u16).to_be_bytes());
            p.extend_from_slice(&sent);
            packets.push(p);
            if damage != Damage::Unsigned {
                for k in 0..SIG_CHUNKS {
                    let lo = k * SIG_CHUNK;
                    let hi = (lo + SIG_CHUNK).min(sig.len());
                    let mut c = std::vec![TAG_SIG, k as u8];
                    c.extend_from_slice(&sig[lo..hi]);
                    packets.push(c);
                }
            }
            packets.push(std::vec![TAG_EXEC]);
            Some(packets)
        }

        /// Send `packets` in order; the reply to the last one (EXEC) is the decision.
        pub fn run_packets(&mut self, packets: &[Vec<u8>]) -> Result<CmdReply, ClientError> {
            let mut last = CmdReply::Staged;
            for p in packets {
                let r = self.command(p)?;
                last = match r.first().copied() {
                    Some(TAG_OUT) if r.len() >= 4 => CmdReply::Output(r[4..].to_vec()),
                    Some(TAG_REFUSED) if r.len() >= 2 => CmdReply::Refused { code: r[1], reason: String::from_utf8_lossy(&r[2..]).into_owned() },
                    _ => CmdReply::Staged,
                };
            }
            Ok(last)
        }

        /// The whole exchange: get the box's challenge, sign, send, return the decision.
        pub fn signed_command(&mut self, sk: &[u8], cmd: &[u8], damage: Damage) -> Result<CmdReply, ClientError> {
            let ch = self.challenge()?;
            let packets = Self::prepare_signed(ch, sk, cmd, damage).ok_or(ClientError::Malformed)?;
            self.run_packets(&packets)
        }
    }
}
