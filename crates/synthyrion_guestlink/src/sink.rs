// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The guest-side COMMAND sink: a signed COMMAND over the guest link is judged by the box's own remote-command admission decision (`synthyrion_remotecmd`), never by this layer.**
//!
//! F28d (2026-11-02). Until now the guest `Responder` was built with `NoCommands`, so every COMMAND answered `ERROR(NO_COMMAND_SINK)`. This sink carries `synthyrion_remotecmd`'s datagram
//! protocol inside the COMMAND envelope, unchanged: HELLO asks for a challenge the BOX chose; CMD stages the command line; SIG stages one of the five signature chunks (an ML-DSA-87
//! signature is 4627 bytes, so it cannot ride one frame); EXEC decides. The decision is `synthyrion_remotecmd::Session::decide`, the one place an `Authorized` is produced, against trust anchors
//! the BUILD supplies (a packet cannot name a key). Post-quantum only (ML-DSA-87, context `SYNTHYRION-REMOTE-COMMAND-v1`), SHA-512 preimage, no classical or hybrid path.
//!
//! * a challenge is SPENT by the first accepted decision and replaced after EVERY decision (accepting or refusing), so a recorded valid exchange cannot be replayed;
//! * an image with no anchor (all-zero slots, the shipped default) answers every EXEC `REFUSED(NoAnchor)`: it cannot authenticate anything and says so;
//! * the accepted command runs through `exec`, a fixed allow-list the image supplies (this layer never interprets a command line).
//!
//! Reply bytes (`COMMAND_REPLY` payload): `[TAG_CHALLENGE][32]` for HELLO; `[TAG_STAGED][tag][index]` for a staged CMD / SIG; `[TAG_OUT][u16be 0][0][bytes]` for an accepted command's output;
//! `[TAG_REFUSED][verdict code][reason text]` for a refused decision. A malformed packet is `ERROR(BAD_PAYLOAD)`.
//!
//! PLANT (feature `plant_sink_unverified`, never shipped): EXEC runs the staged command WITHOUT deciding. The host tests and the VM proof must turn RED.
use crate::err;
use crate::CommandSink;
use alloc::vec::Vec;
use synthyrion_remotecmd::{classify, Packet, Session, ANCHOR_SLOTS, TAG_CHALLENGE, TAG_OUT, TAG_REFUSED};
pub use synthyrion_remotecmd::{CHALLENGE_LEN, PK_LEN};

/// Box to client: `[tag][request tag][index]`, "that packet was staged".
pub const TAG_STAGED: u8 = 0x84;

/// A command line the image runs once it is authorised: writes its output into `out`, returns the length. `None` = not a command this image has.
pub type Exec = fn(&str, &mut [u8]) -> Option<usize>;

/// A fresh challenge from the caller's entropy source (the box chooses; a packet never does).
pub type Entropy = fn() -> [u8; CHALLENGE_LEN];

pub struct RemoteCmdSink {
    session: Session,
    anchors: Vec<[u8; PK_LEN]>,
    entropy: Entropy,
    exec: Exec,
    /// Decisions that accepted / refused, for the image's own report.
    pub accepted: u32,
    pub refused: u32,
}

impl RemoteCmdSink {
    /// `anchors` is the build's trust root (up to [`ANCHOR_SLOTS`]; an all-zero slot is "not provisioned"). It is a parameter of the BUILD and there is no path to it from a received packet.
    pub fn new(anchors: &[[u8; PK_LEN]], entropy: Entropy, exec: Exec) -> Self {
        let n = anchors.len().min(ANCHOR_SLOTS);
        RemoteCmdSink { session: Session::new(entropy()), anchors: anchors[..n].to_vec(), entropy, exec, accepted: 0, refused: 0 }
    }

    /// Whether any anchor is provisioned (an all-zero slot is not).
    pub fn has_anchor(&self) -> bool {
        self.anchors.iter().any(|a| a.iter().any(|&b| b != 0))
    }

    fn put(reply: &mut [u8], bytes: &[u8]) -> Result<usize, u16> {
        let dst = reply.get_mut(..bytes.len()).ok_or(err::SINK_REFUSED)?;
        dst.copy_from_slice(bytes);
        Ok(bytes.len())
    }

    fn output(reply: &mut [u8], text: &[u8]) -> Result<usize, u16> {
        let n = text.len().min(reply.len().saturating_sub(4));
        let dst = reply.get_mut(..4 + n).ok_or(err::SINK_REFUSED)?;
        dst[0] = TAG_OUT;
        dst[1] = 0;
        dst[2] = 0;
        dst[3] = 0;
        dst[4..].copy_from_slice(&text[..n]);
        Ok(4 + n)
    }

    fn refused(reply: &mut [u8], code: u8, reason: &str) -> Result<usize, u16> {
        let n = reason.len().min(reply.len().saturating_sub(2));
        let dst = reply.get_mut(..2 + n).ok_or(err::SINK_REFUSED)?;
        dst[0] = TAG_REFUSED;
        dst[1] = code;
        dst[2..].copy_from_slice(&reason.as_bytes()[..n]);
        Ok(2 + n)
    }

    fn decide(&mut self, reply: &mut [u8]) -> Result<usize, u16> {
        let exec = self.exec;
        let mut out = [0u8; 256];
        #[cfg(feature = "plant_sink_unverified")]
        let result: Result<usize, (u8, &'static str)> = {
            // THE PLANT: the staged command is run without any decision.
            match self.session.signed_preimage() {
                Some(p) if p.len() > CHALLENGE_LEN + 2 => match core::str::from_utf8(&p[CHALLENGE_LEN + 2..]) {
                    Ok(cmd) => Ok(exec(cmd, &mut out).unwrap_or(0)),
                    Err(_) => Err((3, "not UTF-8")),
                },
                _ => Err((2, "no command staged")),
            }
        };
        #[cfg(not(feature = "plant_sink_unverified"))]
        let result: Result<usize, (u8, &'static str)> = match self.session.decide(&self.anchors) {
            Ok(auth) => Ok(exec(auth.command(), &mut out).unwrap_or(0)),
            Err(v) => Err((v.code(), v.reason())),
        };
        // every decision, accepting or refusing, retires the challenge: nothing staged under it survives
        self.session.rechallenge((self.entropy)());
        match result {
            Ok(n) => {
                self.accepted = self.accepted.saturating_add(1);
                Self::output(reply, &out[..n.min(out.len())])
            }
            Err((code, reason)) => {
                self.refused = self.refused.saturating_add(1);
                Self::refused(reply, code, reason)
            }
        }
    }
}

impl CommandSink for RemoteCmdSink {
    fn command(&mut self, envelope: &[u8], reply: &mut [u8]) -> Result<usize, u16> {
        match classify(envelope) {
            Packet::Hello => {
                let mut r = [0u8; 1 + CHALLENGE_LEN];
                r[0] = TAG_CHALLENGE;
                r[1..].copy_from_slice(self.session.challenge());
                Self::put(reply, &r)
            }
            Packet::Cmd(bytes) => {
                if self.session.stage_command(bytes) {
                    Self::put(reply, &[TAG_STAGED, synthyrion_remotecmd::TAG_CMD, 0])
                } else {
                    Err(err::BAD_PAYLOAD)
                }
            }
            Packet::SigChunk { index, bytes } => {
                if self.session.stage_sig_chunk(index, bytes) {
                    Self::put(reply, &[TAG_STAGED, synthyrion_remotecmd::TAG_SIG, index as u8])
                } else {
                    Err(err::BAD_PAYLOAD)
                }
            }
            Packet::Exec => self.decide(reply),
            Packet::Malformed => Err(err::BAD_PAYLOAD),
        }
    }
}
