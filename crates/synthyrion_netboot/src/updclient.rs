// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The DEVICE side of SYNTHYRION's pull-model update (AUTO-UPDATE-1): a pure, time-injected state machine. It owns no socket, no clock and no
//! disk, so the kernel plumbs datagrams in and out and a host test drives it against the REAL `synthyrion_updated` decision core.
//!
//! Protocol (matches `tools/synthyrion_netbootsign/src/bin/synthyrion_updated.rs`; every datagram is one ASCII line, optionally a binary tail):
//!
//! * `HELLO <dev> <idx> <total>\n<chunk>`            -- send my raw ML-DSA-87 public key (chunked: it does not fit one Ethernet frame)
//!                                                       -> `MORE` | `ENROLLED` | `PENDING` | `BAD`
//! * `REQ <dev> <have>`                              -> `GRANT <v>` | `WAIT` | `NOTYET` | `UPTODATE` | `QUARANTINED` | `UNENROLLED`
//! * TFTP `manifest.bin`, `manifest.sgn`, `image.bin` (blksize 1024; the server answers from its own transfer port)
//! * `DONE <dev>`                                    -> `OK`
//! * `HEALTH <dev> <ver> <ok> <idx> <total>\n<chunk>` -- the signature over `HEALTH <dev> <ver> <ok>` (context [`HEALTH_CTX`]), chunked
//!                                                       -> `MORE` | `OK` | `REFUSED`
//!
//! Nothing here trusts the network: the manifest must verify under a baked-in anchor ([`Manifest::verify`]), its version must be the one
//! GRANTed and newer than what runs, and the image must match the manifest's length and digest before it is ever handed to the caller.
//! Every failure is a named [`Event::Rejected`] and the device stays on what it has.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use crate::update::{DeviceId, Manifest};
use crate::PK_LEN;

/// Context for a device's signed health report (must equal the server's).
pub const HEALTH_CTX: &[u8] = b"SYNT-UPDATE-HEALTH-v1";
/// The update server's control port.
pub const CTL_PORT: u16 = 6970;
/// The update server's TFTP request port.
pub const TFTP_PORT: u16 = 69;
/// Our local port for control traffic.
pub const LOCAL_CTL: u16 = 40970;
/// Our local ports for TFTP, ONE PER FILE (manifest.bin, manifest.sgn, image.bin). A late or duplicated packet of an EARLIER transfer is
/// addressed to a port that is no longer the one in use, so it cannot be mistaken for a block of this transfer. (Found in the two-VM QEMU
/// run: with one port and a fixed server transfer port, a retransmitted last block of manifest.bin ended manifest.sgn after 42 bytes.)
pub const LOCAL_TFTP: [u16; 3] = [40969, 40968, 40967];
/// Bytes of a key/signature per chunk datagram (well under one Ethernet frame).
pub const CHUNK: usize = 1000;
/// TFTP block size we ask for (the largest that still fits a frame with headers).
pub const BLKSIZE: usize = 1024;
/// Retransmissions before a transaction or transfer is abandoned.
pub const MAX_TRIES: u8 = 6;
/// Upper bound on any fetched small file (`manifest.sgn` is the largest at 4627 bytes).
const SMALL_CAP: usize = 8192;

/// The device id is the first 8 bytes of SHA3-512 of the raw public key (ruling 42: identity is the raw key, never X.509).
pub fn device_id_of(pk: &[u8]) -> DeviceId {
    let h = synthyrion_crypto::keccak::sha3_512(pk);
    let mut d = [0u8; 8];
    d.copy_from_slice(&h[..8]);
    d
}

/// 16 lowercase hex digits.
pub fn dev_hex(d: &DeviceId) -> String {
    let mut s = String::new();
    for b in d {
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// The exact bytes a device signs for a health report.
pub fn health_line(id: &DeviceId, version: u32, ok: bool) -> Vec<u8> {
    let mut s = String::new();
    let _ = write!(s, "HEALTH {} {} {}", dev_hex(id), version, u8::from(ok));
    s.into_bytes()
}

/// One datagram to send to the update server.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tx {
    /// Our source port.
    pub src_port: u16,
    /// The server's destination port.
    pub dst_port: u16,
    /// The payload.
    pub data: Vec<u8>,
}

/// What the client tells its owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// A fully verified image: signed manifest checked, length and digest matched. Write it to the INACTIVE slot.
    Image {
        /// The verified manifest.
        manifest: Manifest,
        /// The image bytes.
        image: Vec<u8>,
    },
    /// Something was refused or abandoned; the device keeps what it has.
    Rejected(&'static str),
    /// Informational: where the client is (for the serial log).
    Note(&'static str),
    /// The server answered a health report.
    HealthAnswered(bool),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum File {
    ManifestBin,
    ManifestSgn,
    ImageBin,
}

impl File {
    fn port(self) -> u16 {
        match self {
            File::ManifestBin => LOCAL_TFTP[0],
            File::ManifestSgn => LOCAL_TFTP[1],
            File::ImageBin => LOCAL_TFTP[2],
        }
    }

    fn name(self) -> &'static str {
        match self {
            File::ManifestBin => "manifest.bin",
            File::ManifestSgn => "manifest.sgn",
            File::ImageBin => "image.bin",
        }
    }
}

#[derive(Clone, Debug)]
struct Fetch {
    file: File,
    buf: Vec<u8>,
    tid: Option<u16>,
    /// The server's OACK has been seen (the transfer proper may start). DATA before it is a stale packet and is ignored.
    negotiated: bool,
    next_blk: u16,
    blksize: usize,
    last: Tx,
    last_tx: u64,
    tries: u8,
}

#[derive(Clone, Debug)]
struct Txn {
    msgs: Vec<Vec<u8>>,
    idx: usize,
    last_tx: u64,
    tries: u8,
}

impl Txn {
    fn new(msgs: Vec<Vec<u8>>) -> Txn {
        Txn { msgs, idx: 0, last_tx: 0, tries: 0 }
    }
    fn current(&self) -> Tx {
        Tx { src_port: LOCAL_CTL, dst_port: CTL_PORT, data: self.msgs[self.idx].clone() }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum After {
    /// Install the verified image (emit [`Event::Image`]).
    Install,
    /// Just go back to idle.
    Idle,
}

#[derive(Debug)]
enum Phase {
    Hello(Txn),
    Idle,
    Req(Txn),
    Fetch(Fetch),
    Done(Txn, After),
    Installing,
    Health(Txn),
}

/// The client. `now` is any monotonic count (the kernel passes timer ticks); intervals are in the same unit.
#[derive(Debug)]
pub struct Client {
    id: DeviceId,
    pk: Vec<u8>,
    have: u32,
    anchors: Vec<[u8; PK_LEN]>,
    phase: Phase,
    next_poll: u64,
    /// Time units between polls.
    pub poll_every: u64,
    /// Time units before a datagram is retransmitted.
    pub retry_after: u64,
    enrolled_hint: bool,
    granted: u32,
    manifest_bytes: Vec<u8>,
    manifest_sig: Vec<u8>,
    manifest: Option<Manifest>,
    pending_health: Option<Vec<Vec<u8>>>,
    pending_image: Vec<u8>,
    outbox: Vec<Tx>,
    events: Vec<Event>,
}

fn chunked(head: &str, tail_prefix_fields: &str, data: &[u8]) -> Vec<Vec<u8>> {
    let total = data.len().div_ceil(CHUNK).max(1);
    let mut out = Vec::new();
    for i in 0..total {
        let s = i * CHUNK;
        let e = (s + CHUNK).min(data.len());
        let mut line = String::new();
        let _ = write!(line, "{head}{tail_prefix_fields} {i} {total}\n");
        let mut m = line.into_bytes();
        m.extend_from_slice(&data[s..e]);
        out.push(m);
    }
    out
}

impl Client {
    /// A client for the device whose raw ML-DSA-87 public key is `pk`, currently running image version `have`. `anchors` are the baked-in
    /// manifest-signing keys.
    pub fn new(pk: Vec<u8>, have: u32, anchors: Vec<[u8; PK_LEN]>, now: u64) -> Client {
        let id = device_id_of(&pk);
        Client {
            id,
            pk,
            have,
            anchors,
            phase: Phase::Idle,
            next_poll: now,
            poll_every: 546,
            retry_after: 36,
            enrolled_hint: false,
            granted: 0,
            manifest_bytes: Vec::new(),
            manifest_sig: Vec::new(),
            manifest: None,
            pending_health: None,
            pending_image: Vec::new(),
            outbox: Vec::new(),
            events: Vec::new(),
        }
    }

    /// This device's id.
    pub fn id(&self) -> DeviceId {
        self.id
    }

    /// Version the device believes it is running.
    pub fn have(&self) -> u32 {
        self.have
    }

    /// Take (and clear) the events produced since the last call.
    pub fn take_events(&mut self) -> Vec<Event> {
        core::mem::take(&mut self.events)
    }

    /// True while the client is doing something other than waiting for the next poll.
    pub fn busy(&self) -> bool {
        !matches!(self.phase, Phase::Idle)
    }

    /// The owner finished (or failed) writing the image the client handed over via [`Event::Image`].
    pub fn install_result(&mut self, now: u64, ok: bool) {
        if matches!(self.phase, Phase::Installing) {
            self.phase = Phase::Idle;
            self.next_poll = now + if ok { u64::MAX / 4 } else { self.poll_every };
        }
    }

    /// Queue a signed health report for the next free moment. `sig` is the device's signature over [`health_line`].
    pub fn report_health(&mut self, version: u32, ok: bool, sig: &[u8]) {
        let head = {
            let mut s = String::new();
            let _ = write!(s, "HEALTH {} {} {}", dev_hex(&self.id), version, u8::from(ok));
            s
        };
        self.pending_health = Some(chunked(&head, "", sig));
    }

    fn start_fetch(&mut self, now: u64, file: File) -> Tx {
        let mut p = Vec::new();
        p.extend_from_slice(&[0, 1]);
        p.extend_from_slice(file.name().as_bytes());
        p.push(0);
        p.extend_from_slice(b"octet\0blksize\0");
        let mut n = String::new();
        let _ = write!(n, "{BLKSIZE}");
        p.extend_from_slice(n.as_bytes());
        p.push(0);
        let tx = Tx { src_port: file.port(), dst_port: TFTP_PORT, data: p };
        let cap = if file == File::ImageBin { self.manifest.map(|m| m.len as usize).unwrap_or(0) } else { 0 };
        self.phase = Phase::Fetch(Fetch { file, buf: Vec::with_capacity(cap), tid: None, negotiated: false, next_blk: 1, blksize: 512, last: tx.clone(), last_tx: now, tries: 0 });
        tx
    }

    fn begin(&mut self, now: u64, mut t: Txn) -> Tx {
        t.last_tx = now;
        t.tries = 0;
        t.current()
    }

    fn abandon(&mut self, now: u64, why: &'static str, free_slot: bool) -> Option<Tx> {
        self.events.push(Event::Rejected(why));
        self.manifest = None;
        if free_slot {
            let mut s = String::new();
            let _ = write!(s, "DONE {}", dev_hex(&self.id));
            let t = Txn::new(alloc::vec![s.into_bytes()]);
            let tx = self.begin(now, t.clone());
            self.phase = Phase::Done(Txn { last_tx: now, ..t }, After::Idle);
            self.next_poll = now + self.poll_every;
            Some(tx)
        } else {
            self.phase = Phase::Idle;
            self.next_poll = now + self.poll_every;
            None
        }
    }

    /// Drive timers. Returns a datagram to send, if any.
    pub fn tick(&mut self, now: u64) -> Option<Tx> {
        if !self.outbox.is_empty() {
            return Some(self.outbox.remove(0));
        }
        match &mut self.phase {
            Phase::Idle => {
                if now < self.next_poll {
                    return None;
                }
                if let Some(h) = self.pending_health.take() {
                    let t = Txn::new(h);
                    let tx = self.begin(now, t.clone());
                    self.phase = Phase::Health(Txn { last_tx: now, ..t });
                    return Some(tx);
                }
                if !self.enrolled_hint {
                    let head = {
                        let mut s = String::new();
                        let _ = write!(s, "HELLO {}", dev_hex(&self.id));
                        s
                    };
                    let t = Txn::new(chunked(&head, "", &self.pk.clone()));
                    let tx = self.begin(now, t.clone());
                    self.phase = Phase::Hello(Txn { last_tx: now, ..t });
                    return Some(tx);
                }
                let mut s = String::new();
                let _ = write!(s, "REQ {} {}", dev_hex(&self.id), self.have);
                let t = Txn::new(alloc::vec![s.into_bytes()]);
                let tx = self.begin(now, t.clone());
                self.phase = Phase::Req(Txn { last_tx: now, ..t });
                Some(tx)
            }
            Phase::Hello(t) | Phase::Req(t) | Phase::Health(t) | Phase::Done(t, _) => {
                if now.wrapping_sub(t.last_tx) < self.retry_after {
                    return None;
                }
                t.tries += 1;
                if t.tries > MAX_TRIES {
                    let was_done_install = matches!(self.phase, Phase::Done(_, After::Install));
                    if was_done_install {
                        // The image is verified; the server's lease will free the slot by itself. Install anyway.
                        return self.finish_done(now, After::Install);
                    }
                    self.events.push(Event::Rejected("no-answer-from-update-server"));
                    self.phase = Phase::Idle;
                    self.next_poll = now + self.poll_every;
                    return None;
                }
                t.last_tx = now;
                Some(t.current())
            }
            Phase::Fetch(f) => {
                if now.wrapping_sub(f.last_tx) < self.retry_after {
                    return None;
                }
                f.tries += 1;
                if f.tries > MAX_TRIES {
                    return self.abandon(now, "tftp-timeout", true);
                }
                f.last_tx = now;
                Some(f.last.clone())
            }
            Phase::Installing => None,
        }
    }

    fn finish_done(&mut self, now: u64, after: After) -> Option<Tx> {
        self.phase = Phase::Idle;
        self.next_poll = now + self.poll_every;
        if after == After::Install {
            if let Some(m) = self.manifest.take() {
                let image = core::mem::take(&mut self.pending_image);
                self.events.push(Event::Image { manifest: m, image });
                self.phase = Phase::Installing;
            }
        }
        None
    }

    /// A datagram arrived from the update server. Returns the next datagram to send, if any.
    pub fn on_rx(&mut self, now: u64, src_port: u16, dst_port: u16, data: &[u8]) -> Option<Tx> {
        if LOCAL_TFTP.contains(&dst_port) {
            return self.on_tftp(now, src_port, dst_port, data);
        }
        if dst_port != LOCAL_CTL || src_port != CTL_PORT {
            return None;
        }
        let text = core::str::from_utf8(data).ok()?.trim();
        match &mut self.phase {
            Phase::Hello(t) | Phase::Req(t) | Phase::Health(t) | Phase::Done(t, _) => {
                if let Some(i) = text.strip_prefix("MORE ") {
                    // The reply to chunk `idx`. A duplicate of an EARLIER chunk's reply (the chunk was retransmitted) must not skip ahead.
                    if i.trim().parse::<usize>().ok() == Some(t.idx) && t.idx + 1 < t.msgs.len() {
                        t.idx += 1;
                        t.last_tx = now;
                        t.tries = 0;
                        return Some(t.current());
                    }
                    return None;
                }
            }
            _ => return None,
        }
        // Only an answer that makes sense for the question in flight is taken; anything else is a late reply to an earlier one.
        let plausible = match &self.phase {
            Phase::Hello(_) => matches!(text, "ENROLLED" | "PENDING" | "BAD"),
            Phase::Req(_) => text.starts_with("GRANT ") || matches!(text, "WAIT" | "NOTYET" | "UPTODATE" | "QUARANTINED" | "UNENROLLED" | "BAD"),
            Phase::Health(_) => matches!(text, "OK" | "REFUSED" | "BAD"),
            Phase::Done(..) => matches!(text, "OK" | "BAD"),
            _ => false,
        };
        if !plausible {
            return None;
        }
        let phase = core::mem::replace(&mut self.phase, Phase::Idle);
        match phase {
            Phase::Hello(_) => {
                match text {
                    "ENROLLED" => {
                        self.enrolled_hint = true;
                        self.events.push(Event::Note("enrolled"));
                        self.next_poll = now;
                    }
                    "PENDING" => {
                        self.events.push(Event::Note("enrollment-pending-owner-approval"));
                        self.next_poll = now + self.poll_every;
                    }
                    _ => {
                        self.events.push(Event::Rejected("hello-refused"));
                        self.next_poll = now + self.poll_every;
                    }
                }
                None
            }
            Phase::Req(_) => {
                self.next_poll = now + self.poll_every;
                if let Some(v) = text.strip_prefix("GRANT ").and_then(|v| v.trim().parse::<u32>().ok()) {
                    if v <= self.have {
                        return self.abandon(now, "grant-not-newer-than-running", true);
                    }
                    self.granted = v;
                    self.events.push(Event::Note("granted"));
                    return Some(self.start_fetch(now, File::ManifestBin));
                }
                match text {
                    "UNENROLLED" => {
                        self.enrolled_hint = false;
                        self.next_poll = now;
                    }
                    "UPTODATE" => self.events.push(Event::Note("up-to-date")),
                    "WAIT" => self.events.push(Event::Note("wait-another-device-downloading")),
                    "NOTYET" => self.events.push(Event::Note("not-yet-canary-has-not-reported")),
                    "QUARANTINED" => self.events.push(Event::Note("quarantined-this-version-failed-on-the-canary")),
                    _ => self.events.push(Event::Rejected("unrecognised-answer-to-request")),
                }
                None
            }
            Phase::Health(_) => {
                self.events.push(Event::HealthAnswered(text == "OK"));
                self.next_poll = now;
                None
            }
            Phase::Done(_, after) => self.finish_done(now, after),
            other => {
                self.phase = other;
                None
            }
        }
    }

    fn on_tftp(&mut self, now: u64, src_port: u16, dst_port: u16, data: &[u8]) -> Option<Tx> {
        let Phase::Fetch(f) = &mut self.phase else { return None };
        if dst_port != f.file.port() || data.len() < 4 {
            return None; // not the port of the file now being fetched: a late packet of an earlier transfer
        }
        let op = u16::from_be_bytes([data[0], data[1]]);
        match f.tid {
            // Before the server's OACK only the OACK (or an ERROR) can start the transfer; a DATA block here is stale.
            None if op == 5 || op == 6 => f.tid = Some(src_port),
            None => return None,
            Some(t) if t != src_port => return None, // a different transfer id: ignore (RFC 1350)
            _ => {}
        }
        let tid = f.tid.unwrap_or(src_port);
        let my_port = f.file.port();
        let ack = |blk: u16| Tx { src_port: my_port, dst_port: tid, data: alloc::vec![0, 4, (blk >> 8) as u8, blk as u8] };
        match op {
            5 => return self.abandon(now, "tftp-error-from-server", true),
            6 => {
                if f.negotiated {
                    // a duplicate OACK: our ACK 0 was lost -- say it again, but only while nothing has arrived yet
                    if f.next_blk == 1 && f.buf.is_empty() {
                        return Some(ack(0));
                    }
                    return None;
                }
                // OACK: take the block size if it is one we asked for.
                let mut it = data[2..].split(|b| *b == 0);
                while let (Some(k), Some(v)) = (it.next(), it.next()) {
                    if k.eq_ignore_ascii_case(b"blksize") {
                        let n = core::str::from_utf8(v).ok().and_then(|s| s.parse::<usize>().ok());
                        match n {
                            Some(n) if (8..=BLKSIZE).contains(&n) => f.blksize = n,
                            _ => return self.abandon(now, "tftp-bad-blksize", true),
                        }
                    }
                }
                f.negotiated = true;
                let tx = ack(0);
                f.last = tx.clone();
                f.last_tx = now;
                f.tries = 0;
                return Some(tx);
            }
            3 => {}
            _ => return None,
        }
        let blk = u16::from_be_bytes([data[2], data[3]]);
        let payload = &data[4..];
        if blk != f.next_blk {
            if blk == f.next_blk.wrapping_sub(1) {
                let tx = ack(blk);
                f.last = tx.clone();
                return Some(tx); // our ACK was lost: say it again
            }
            return None;
        }
        if payload.len() > f.blksize {
            return self.abandon(now, "tftp-oversize-block", true);
        }
        let cap = match f.file {
            File::ImageBin => self.manifest.map(|m| m.len as usize).unwrap_or(0),
            _ => SMALL_CAP,
        };
        if f.buf.len() + payload.len() > cap {
            return self.abandon(now, "tftp-file-larger-than-announced", true);
        }
        f.buf.extend_from_slice(payload);
        f.next_blk = f.next_blk.wrapping_add(1);
        let tx = ack(blk);
        f.last = tx.clone();
        f.last_tx = now;
        f.tries = 0;
        if payload.len() >= f.blksize {
            return Some(tx);
        }
        // Short block: the file is complete. Send the final ACK, then move on.
        let file = f.file;
        let buf = core::mem::take(&mut f.buf);
        self.file_complete(now, file, buf, tx)
    }

    fn file_complete(&mut self, now: u64, file: File, buf: Vec<u8>, final_ack: Tx) -> Option<Tx> {
        match file {
            File::ManifestBin => {
                self.manifest_bytes = buf;
                self.start_next(now, File::ManifestSgn, final_ack)
            }
            File::ManifestSgn => {
                self.manifest_sig = buf;
                match Manifest::verify(&self.manifest_bytes, &self.manifest_sig, &self.anchors) {
                    None => self.abandon_after_ack(now, "manifest-signature-not-valid-under-any-anchor", final_ack),
                    Some(m) if m.version != self.granted => self.abandon_after_ack(now, "manifest-version-is-not-the-granted-version", final_ack),
                    Some(m) if m.version <= self.have => self.abandon_after_ack(now, "manifest-not-newer-than-running", final_ack),
                    Some(m) => {
                        self.manifest = Some(m);
                        self.start_next(now, File::ImageBin, final_ack)
                    }
                }
            }
            File::ImageBin => {
                let m = self.manifest?;
                if buf.len() != m.len as usize {
                    return self.abandon_after_ack(now, "image-length-differs-from-manifest", final_ack);
                }
                if crate::wire_digest(&buf) != m.digest {
                    return self.abandon_after_ack(now, "image-digest-differs-from-manifest", final_ack);
                }
                self.pending_image = buf;
                let mut s = String::new();
                let _ = write!(s, "DONE {}", dev_hex(&self.id));
                let t = Txn::new(alloc::vec![s.into_bytes()]);
                let tx = self.begin(now, t.clone());
                self.phase = Phase::Done(Txn { last_tx: now, ..t }, After::Install);
                // The transfer's last ACK goes out first (the server's single transfer loop waits for it), DONE follows on the next tick.
                self.outbox.push(tx);
                Some(final_ack)
            }
        }
    }

    /// Send the transfer's final ACK now and the next file's request right behind it.
    fn start_next(&mut self, now: u64, file: File, final_ack: Tx) -> Option<Tx> {
        let rrq = self.start_fetch(now, file);
        self.outbox.push(rrq);
        Some(final_ack)
    }

    /// Send the final ACK now and the DONE that frees the server's download slot right behind it.
    fn abandon_after_ack(&mut self, now: u64, why: &'static str, final_ack: Tx) -> Option<Tx> {
        if let Some(done) = self.abandon(now, why, true) {
            self.outbox.push(done);
        }
        Some(final_ack)
    }
}
