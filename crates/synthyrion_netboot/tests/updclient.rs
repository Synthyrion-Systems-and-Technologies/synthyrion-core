// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The device-side update client (`synthyrion_netboot::updclient`) driven against a faithful model of `synthyrion_updated`: the REAL decision core
//! (`update::Server`), the real ML-DSA-87 verify for enrollment and health, and a TFTP responder with its own transfer port, option
//! negotiation and a final short block. Every refusal has a case that fails if the check is removed.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use synthyrion_netboot::update::{DeviceId, Manifest, Reply, Server, MANIFEST_CTX};
use synthyrion_netboot::updclient::*;
use synthyrion_netboot::{wire_digest, PK_LEN};

const SERVER_TID: u16 = 6971;

struct Keys {
    pk: Vec<u8>,
    sk: Vec<u8>,
}

fn keys(seed: u8) -> Keys {
    let (pk, sk) = synthyrion_mldsa::keygen_internal(&[seed; 32]);
    Keys { pk, sk }
}

fn image(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 31 + 7) as u8).collect()
}

struct Session {
    client_port: u16,
    data: Vec<u8>,
    blk: usize,
    sent: usize,
}

struct World {
    server: Server,
    enrolled: BTreeSet<DeviceId>,
    pending: BTreeMap<DeviceId, Vec<u8>>,
    parts: BTreeMap<(String, DeviceId), BTreeMap<usize, Vec<u8>>>,
    holder: Option<DeviceId>,
    manifest_bytes: Vec<u8>,
    manifest_sig: Vec<u8>,
    image: Vec<u8>,
    session: Option<Session>,
    done_seen: usize,
    drop_every: usize,
    seen: usize,
    health_keys: BTreeMap<DeviceId, Vec<u8>>,
}

type Rx = (u16, u16, Vec<u8>); // (src, dst, data) as the client sees it

fn parse_dev(s: &str) -> DeviceId {
    let mut d = [0u8; 8];
    for i in 0..8 {
        d[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap();
    }
    d
}

impl World {
    fn new(anchor_sk: &[u8], version: u32, img: Vec<u8>) -> World {
        let m = Manifest { version, len: img.len() as u32, digest: wire_digest(&img), health_secs: 120 };
        let bytes = m.to_bytes().to_vec();
        let sig = synthyrion_mldsa::sign(anchor_sk, &bytes, MANIFEST_CTX, &[0u8; 32]).unwrap();
        let mut server = Server::new(600);
        assert!(server.publish(m));
        World {
            server,
            enrolled: BTreeSet::new(),
            pending: BTreeMap::new(),
            parts: BTreeMap::new(),
            holder: None,
            manifest_bytes: bytes,
            manifest_sig: sig,
            image: img,
            session: None,
            done_seen: 0,
            drop_every: 0,
            seen: 0,
            health_keys: BTreeMap::new(),
        }
    }

    fn lossy(&mut self) -> bool {
        self.seen += 1;
        self.drop_every != 0 && self.seen % self.drop_every == 0
    }

    fn handle(&mut self, now: u64, tx: &Tx) -> Vec<Rx> {
        if self.lossy() {
            return vec![]; // the request never arrived
        }
        let out = if tx.dst_port == CTL_PORT { self.ctl(now, &tx.data) } else { self.tftp(tx) };
        out.into_iter().filter(|_| !self.lossy()).collect()
    }

    fn ctl(&mut self, now: u64, msg: &[u8]) -> Vec<Rx> {
        let nl = msg.iter().position(|b| *b == b'\n');
        let (line, tail) = match nl {
            Some(i) => (&msg[..i], &msg[i + 1..]),
            None => (msg, &msg[msg.len()..]),
        };
        let text = std::str::from_utf8(line).unwrap();
        let p: Vec<&str> = text.split_whitespace().collect();
        let reply = |s: &str| vec![(CTL_PORT, LOCAL_CTL, s.as_bytes().to_vec())];
        match p.as_slice() {
            ["HELLO", dev, idx, total] => {
                let id = parse_dev(dev);
                let (idx, total): (usize, usize) = (idx.parse().unwrap(), total.parse().unwrap());
                let e = self.parts.entry(("hello".into(), id)).or_default();
                e.insert(idx, tail.to_vec());
                if e.len() < total {
                    return reply(&format!("MORE {idx}"));
                }
                let pk: Vec<u8> = e.values().flatten().copied().collect();
                self.parts.remove(&("hello".into(), id));
                if pk.len() != PK_LEN || device_id_of(&pk) != id {
                    return reply("BAD");
                }
                if self.enrolled.contains(&id) {
                    self.health_keys.insert(id, pk);
                    reply("ENROLLED")
                } else {
                    self.pending.insert(id, pk);
                    reply("PENDING")
                }
            }
            ["REQ", dev, have] => {
                let id = parse_dev(dev);
                if !self.enrolled.contains(&id) {
                    return reply("UNENROLLED");
                }
                match self.server.request(id, have.parse().unwrap(), now) {
                    Reply::Grant(v) => {
                        self.holder = Some(id);
                        reply(&format!("GRANT {v}"))
                    }
                    Reply::Wait => reply("WAIT"),
                    Reply::NotYet => reply("NOTYET"),
                    Reply::UpToDate => reply("UPTODATE"),
                    Reply::Quarantined => reply("QUARANTINED"),
                }
            }
            ["DONE", dev] => {
                self.server.done(parse_dev(dev));
                self.holder = None;
                self.done_seen += 1;
                reply("OK")
            }
            ["HEALTH", dev, ver, ok, idx, total] => {
                let id = parse_dev(dev);
                let (idx, total): (usize, usize) = (idx.parse().unwrap(), total.parse().unwrap());
                let e = self.parts.entry(("health".into(), id)).or_default();
                e.insert(idx, tail.to_vec());
                if e.len() < total {
                    return reply(&format!("MORE {idx}"));
                }
                let sig: Vec<u8> = e.values().flatten().copied().collect();
                self.parts.remove(&("health".into(), id));
                let signed = format!("HEALTH {dev} {ver} {ok}");
                let Some(pk) = self.health_keys.get(&id) else { return reply("REFUSED") };
                if !synthyrion_mldsa::verify(pk, signed.as_bytes(), HEALTH_CTX, &sig) {
                    return reply("REFUSED");
                }
                self.server.health(id, ver.parse().unwrap(), *ok == "1");
                reply("OK")
            }
            _ => reply("BAD"),
        }
    }

    fn tftp(&mut self, tx: &Tx) -> Vec<Rx> {
        let d = &tx.data;
        let op = u16::from_be_bytes([d[0], d[1]]);
        let data_pkt = |s: &Session, b: usize| -> Rx {
            let start = ((b - 1) * s.blk).min(s.data.len());
            let end = (start + s.blk).min(s.data.len());
            let mut p = vec![0, 3, (b >> 8) as u8, b as u8];
            p.extend_from_slice(&s.data[start..end]);
            (SERVER_TID, s.client_port, p)
        };
        if op == 1 {
            let parts: Vec<&[u8]> = d[2..].split(|b| *b == 0).collect();
            let name = std::str::from_utf8(parts[0]).unwrap();
            let mut blk = 512;
            let mut oack = Vec::new();
            let mut i = 2;
            while i + 1 < parts.len() {
                if parts[i] == b"blksize" {
                    blk = std::str::from_utf8(parts[i + 1]).unwrap().parse().unwrap();
                    oack.extend_from_slice(b"blksize\0");
                    oack.extend_from_slice(parts[i + 1]);
                    oack.push(0);
                }
                i += 2;
            }
            let data = match name {
                "manifest.bin" => self.manifest_bytes.clone(),
                "manifest.sgn" => self.manifest_sig.clone(),
                "image.bin" if self.holder.is_some() => self.image.clone(),
                _ => return vec![(69, tx.src_port, vec![0, 5, 0, 2, b'n', b'o', 0])],
            };
            let s = Session { client_port: tx.src_port, data, blk, sent: 0 };
            let first = if oack.is_empty() {
                data_pkt(&s, 1)
            } else {
                let mut p = vec![0, 6];
                p.extend_from_slice(&oack);
                (SERVER_TID, s.client_port, p)
            };
            self.session = Some(s);
            return vec![first];
        }
        if op == 4 {
            let acked = u16::from_be_bytes([d[2], d[3]]) as usize;
            let Some(s) = self.session.as_mut() else { return vec![] };
            let total = s.data.len() / s.blk + 1;
            if acked >= total {
                self.session = None; // final ACK
                return vec![];
            }
            s.sent = acked + 1;
            let s = self.session.as_ref().unwrap();
            return vec![data_pkt(s, acked + 1)];
        }
        vec![]
    }
}

/// Run until the client has nothing more to send at this instant.
fn pump(c: &mut Client, w: &mut World, now: u64) {
    let mut q: VecDeque<Tx> = VecDeque::new();
    for _ in 0..200_000 {
        if q.is_empty() {
            match c.tick(now) {
                Some(t) => q.push_back(t),
                None => return,
            }
        }
        let t = q.pop_front().unwrap();
        for (sp, dp, data) in w.handle(now, &t) {
            if let Some(n) = c.on_rx(now, sp, dp, &data) {
                q.push_back(n);
            }
        }
    }
    panic!("pump did not settle");
}

/// Advance time in small steps (so retransmit timers fire) until `done` or the budget runs out.
fn run_until(c: &mut Client, w: &mut World, now: &mut u64, budget: u64, mut done: impl FnMut(&mut Client, &World) -> bool) {
    for _ in 0..budget {
        pump(c, w, *now);
        if done(c, w) {
            return;
        }
        *now += 1;
    }
}

fn setup(version: u32, len: usize) -> (Keys, Keys, World, Client) {
    let anchor = keys(1);
    let dev = keys(2);
    let w = World::new(&anchor.sk, version, image(len));
    let mut anchors = [0u8; PK_LEN];
    anchors.copy_from_slice(&anchor.pk);
    let c = Client::new(dev.pk.clone(), 1, vec![anchors], 0);
    (anchor, dev, w, c)
}

fn image_event(ev: &[Event]) -> Option<(&Manifest, &Vec<u8>)> {
    ev.iter().find_map(|e| if let Event::Image { manifest, image } = e { Some((manifest, image)) } else { None })
}

#[test]
fn an_unenrolled_device_is_held_pending_and_gets_no_image_until_the_owner_approves() {
    let (_a, dev, mut w, mut c) = setup(2, 5000);
    let id = device_id_of(&dev.pk);
    let mut now = 0;
    run_until(&mut c, &mut w, &mut now, 3000, |_, w| w.pending.contains_key(&id));
    assert_eq!(w.pending.get(&id), Some(&dev.pk), "the server holds the device's raw public key for the owner to approve");
    let ev = c.take_events();
    assert!(image_event(&ev).is_none(), "no image to an unapproved device");
    assert!(ev.contains(&Event::Note("enrollment-pending-owner-approval")), "{ev:?}");
    assert_eq!(w.done_seen, 0);
    assert!(w.holder.is_none(), "an unenrolled device never holds the download slot (or the canary role)");
}

#[test]
fn an_enrolled_device_pulls_verifies_installs_and_reports_signed_health() {
    // 3 * 1024 exactly: the transfer ends with an EMPTY final block, the classic off-by-one.
    for len in [5000usize, 3 * 1024, 1] {
        let (_a, dev, mut w, mut c) = setup(2, len);
        let id = device_id_of(&dev.pk);
        w.enrolled.insert(id);
        let mut now = 0;
        run_until(&mut c, &mut w, &mut now, 3000, |_, w| w.done_seen > 0);
        let ev = c.take_events();
        let (m, img) = image_event(&ev).unwrap_or_else(|| panic!("len {len}: no image event: {ev:?}"));
        assert_eq!(img, &w.image, "len {len}");
        assert_eq!(m.version, 2);
        assert_eq!(w.done_seen, 1, "the download slot is freed with DONE");
        assert!(w.holder.is_none());
        // after the reboot the new kernel reports health, signed with the device key
        c.install_result(now, true);
        let sig = synthyrion_mldsa::sign(&dev.sk, &health_line(&id, 2, true), HEALTH_CTX, &[0u8; 32]).unwrap();
        c.report_health(2, true, &sig);
        // the post-install client is quiescent; a fresh client (as after a reboot) carries the health report
        let mut anchors = [0u8; PK_LEN];
        anchors.copy_from_slice(&keys(1).pk);
        let mut c2 = Client::new(dev.pk.clone(), 2, vec![anchors], now);
        c2.report_health(2, true, &sig);
        run_until(&mut c2, &mut w, &mut now, 3000, |c, _| c.take_events().iter().any(|e| matches!(e, Event::HealthAnswered(_))));
        assert_eq!(w.server.healthy_count(), 1, "len {len}: the signed report was accepted");
    }
}

#[test]
fn a_manifest_signed_by_the_wrong_key_is_refused_and_the_slot_is_freed() {
    let (_a, dev, mut w, mut c) = setup(2, 5000);
    let id = device_id_of(&dev.pk);
    w.enrolled.insert(id);
    // re-sign the manifest with a key that is NOT the device's anchor
    w.manifest_sig = synthyrion_mldsa::sign(&keys(9).sk, &w.manifest_bytes, MANIFEST_CTX, &[0u8; 32]).unwrap();
    let mut now = 0;
    run_until(&mut c, &mut w, &mut now, 3000, |_, w| w.done_seen > 0);
    let ev = c.take_events();
    assert!(image_event(&ev).is_none(), "a forged manifest must never produce an image");
    assert!(ev.contains(&Event::Rejected("manifest-signature-not-valid-under-any-anchor")), "{ev:?}");
    assert_eq!(w.done_seen, 1, "the slot is freed so a bad manifest cannot wedge the queue");
}

#[test]
fn an_image_that_does_not_match_the_signed_digest_is_refused() {
    let (_a, dev, mut w, mut c) = setup(2, 5000);
    w.enrolled.insert(device_id_of(&dev.pk));
    w.image[2500] ^= 0x40; // a flipped bit in transit or at rest
    let mut now = 0;
    run_until(&mut c, &mut w, &mut now, 3000, |_, w| w.done_seen > 0);
    let ev = c.take_events();
    assert!(image_event(&ev).is_none(), "a corrupted image must never reach the slot writer");
    assert!(ev.contains(&Event::Rejected("image-digest-differs-from-manifest")), "{ev:?}");
}

#[test]
fn a_shorter_or_longer_image_than_announced_is_refused() {
    for delta in [-1i64, 1] {
        let (_a, dev, mut w, mut c) = setup(2, 5000);
        w.enrolled.insert(device_id_of(&dev.pk));
        if delta < 0 {
            w.image.pop();
        } else {
            w.image.push(0);
        }
        let mut now = 0;
        run_until(&mut c, &mut w, &mut now, 3000, |_, w| w.done_seen > 0);
        let ev = c.take_events();
        assert!(image_event(&ev).is_none(), "delta {delta}: {ev:?}");
        assert!(ev.iter().any(|e| matches!(e, Event::Rejected(_))), "delta {delta}: {ev:?}");
    }
}

#[test]
fn the_update_completes_over_a_lossy_link() {
    let (_a, dev, mut w, mut c) = setup(2, 20_000);
    w.enrolled.insert(device_id_of(&dev.pk));
    w.drop_every = 7; // every 7th datagram, either direction, vanishes
    let mut now = 0;
    let mut got = None;
    for _ in 0..200_000 {
        pump(&mut c, &mut w, now);
        let ev = c.take_events();
        if let Some((_, img)) = image_event(&ev) {
            got = Some(img.clone());
            break;
        }
        now += 1;
    }
    assert_eq!(got.as_deref(), Some(&w.image[..]), "retransmission must carry the transfer through loss");
}

#[test]
fn a_datagram_from_a_foreign_transfer_id_cannot_inject_data() {
    let (_a, dev, mut w, mut c) = setup(2, 5000);
    w.enrolled.insert(device_id_of(&dev.pk));
    let mut now = 0;
    let mut injected = false;
    let mut q: VecDeque<Tx> = VecDeque::new();
    let mut got = None;
    for _ in 0..100_000 {
        if q.is_empty() {
            if let Some(t) = c.tick(now) {
                q.push_back(t);
            } else {
                let ev = c.take_events();
                if let Some((_, img)) = image_event(&ev) {
                    got = Some(img.clone());
                    break;
                }
                now += 1;
                continue;
            }
        }
        let t = q.pop_front().unwrap();
        for (sp, dp, data) in w.handle(now, &t) {
            if let Some(n) = c.on_rx(now, sp, dp, &data) {
                q.push_back(n);
            }
            if !injected && sp == SERVER_TID && dp == LOCAL_TFTP[2] && data.len() > 1000 && data[0..2] == [0, 3] {
                injected = true;
                // an attacker on the LAN sends a bogus "next block" from ANOTHER port
                let mut evil = vec![0, 3, data[2], data[3].wrapping_add(1)];
                evil.extend_from_slice(&[0xEE; 600]);
                assert!(c.on_rx(now, 7777, LOCAL_TFTP[2], &evil).is_none(), "a foreign TID is ignored, not even ACKed");
            }
        }
    }
    assert!(injected);
    assert_eq!(got.as_deref(), Some(&w.image[..]));
}

#[test]
fn a_health_report_signed_by_another_devices_key_is_refused_and_the_gate_stays_shut() {
    let (_a, dev, mut w, _c) = setup(2, 5000);
    let id = device_id_of(&dev.pk);
    w.enrolled.insert(id);
    w.health_keys.insert(id, dev.pk.clone());
    assert_eq!(w.server.request(id, 1, 0), Reply::Grant(2)); // the canary
    let mut anchors = [0u8; PK_LEN];
    anchors.copy_from_slice(&keys(1).pk);
    let intruder = keys(5);
    let forged = synthyrion_mldsa::sign(&intruder.sk, &health_line(&id, 2, true), HEALTH_CTX, &[0u8; 32]).unwrap();
    let mut c = Client::new(dev.pk.clone(), 2, vec![anchors], 0);
    c.report_health(2, true, &forged);
    let mut now = 0;
    run_until(&mut c, &mut w, &mut now, 3000, |c, _| c.take_events().iter().any(|e| matches!(e, Event::HealthAnswered(_))));
    assert_eq!(w.server.healthy_count(), 0, "a forged report must not open the fleet gate");
}

#[test]
fn a_duplicate_chunk_reply_does_not_skip_a_chunk_and_a_late_reply_of_another_kind_is_not_an_answer() {
    let (_a, dev, _w, mut c) = setup(2, 5000);
    let hex = dev_hex(&device_id_of(&dev.pk));
    let t0 = c.tick(0).unwrap();
    assert!(t0.data.starts_with(format!("HELLO {hex} 0 3\n").as_bytes()), "the key goes out in 3 chunks");
    let t1 = c.on_rx(0, CTL_PORT, LOCAL_CTL, b"MORE 0").unwrap();
    assert!(t1.data.starts_with(format!("HELLO {hex} 1 3\n").as_bytes()));
    assert!(c.on_rx(0, CTL_PORT, LOCAL_CTL, b"MORE 0").is_none(), "a DUPLICATE of chunk 0's reply must not advance past chunk 1");
    assert!(c.on_rx(0, CTL_PORT, LOCAL_CTL, b"OK").is_none(), "a late DONE/HEALTH answer is not an answer to HELLO");
    assert!(c.on_rx(0, CTL_PORT, LOCAL_CTL, b"GRANT 2").is_none(), "nor is a late REQ answer");
    let t2 = c.on_rx(0, CTL_PORT, LOCAL_CTL, b"MORE 1").unwrap();
    assert!(t2.data.starts_with(format!("HELLO {hex} 2 3\n").as_bytes()));
    assert!(c.on_rx(0, CTL_PORT, LOCAL_CTL, b"MORE 2").is_none(), "MORE to the FINAL chunk is not a verdict; the client waits (and retransmits)");
    assert!(c.take_events().iter().all(|e| !matches!(e, Event::Rejected(_))), "none of the above may reject anything");
}

#[test]
fn a_block_that_arrives_before_the_servers_oack_or_on_another_files_port_is_stale_and_ignored() {
    let (_a, dev, mut w, mut c) = setup(2, 5000);
    w.enrolled.insert(device_id_of(&dev.pk));
    let mut now = 0;
    let mut q: VecDeque<Tx> = VecDeque::new();
    let mut probed = false;
    let mut got = None;
    for _ in 0..100_000 {
        if q.is_empty() {
            match c.tick(now) {
                Some(t) => q.push_back(t),
                None => {
                    let ev = c.take_events();
                    if let Some((_, img)) = image_event(&ev) {
                        got = Some(img.clone());
                        break;
                    }
                    now += 1;
                    continue;
                }
            }
        }
        let t = q.pop_front().unwrap();
        if !probed && t.dst_port == 69 && t.data.get(1) == Some(&1) && t.src_port == LOCAL_TFTP[0] {
            probed = true;
            // the retransmitted last block of a PREVIOUS transfer, from the very port the server will use, arriving before the OACK
            let mut stale = vec![0, 3, 0, 1];
            stale.extend_from_slice(&[0xAA; 42]);
            assert!(c.on_rx(now, SERVER_TID, LOCAL_TFTP[0], &stale).is_none(), "DATA before the OACK is stale");
            assert!(c.on_rx(now, SERVER_TID, LOCAL_TFTP[1], &stale).is_none(), "and a packet for another file's port is not this transfer's");
        }
        for (sp, dp, data) in w.handle(now, &t) {
            if let Some(n) = c.on_rx(now, sp, dp, &data) {
                q.push_back(n);
            }
        }
    }
    assert!(probed);
    assert_eq!(got.as_deref(), Some(&w.image[..]), "the stale packets did not corrupt anything");
}
