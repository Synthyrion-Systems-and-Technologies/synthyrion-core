// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE INBOX DELIVERY AS WORDS** (HEAP-1 stage 1a, lane SCHED-STATE, 2026-11-03). A task's inbox is a `VecDeque<Delivery>` in the kernel heap. To keep it in the frames the task object was
//! charged (seL4's property), each queued delivery must be a fixed number of words that an object-memory window can hold. This is that encoding, as pure functions with no state and no
//! caller yet (stage 1b moves the inbox onto a ring of these records); it is added first, on its own, because it carries sealed capabilities and so is a security surface.
//!
//! Layout (`DELIVERY_WORDS` words): word 0 the tag (low byte) and, for a rich delivery, the number of transfer records (byte 1); then `from`, `msg`, `reply`, `badge`; then
//! `MAX_XFER_CAPS` capabilities of `SEALED_CAP_WORDS` words each (the inert filler in the places a list does not use); then `MAX_XFER_CAPS` `(src, rights)` transfer pairs. Words a variant does
//! not use are ZERO and are checked to be zero on decode: a corrupted word is refused, never ignored.
//!
//! Decoding rebuilds values and nothing more: a capability comes back with the MAC it was stored with, so a forged MAC decodes to a capability `CapAuthority::verify` refuses
//! (`synthyrion_capauth/tests/words.rs`); words that describe no delivery decode to `None`.
use crate::ipcx::{CapList, Rich, XferCap, XferList, MAX_XFER_CAPS};
use crate::Delivery;
use synthyrion_capauth::{SealedCap, SEALED_CAP_WORDS};
use synthyrion_caps::Rights;

/// Words of the fixed head: tag, from, msg, reply, badge.
const HEAD_WORDS: usize = 5;
/// Words of one delivery record.
pub(crate) const DELIVERY_WORDS: usize = 35;
const _: () = assert!(DELIVERY_WORDS == HEAD_WORDS + MAX_XFER_CAPS * SEALED_CAP_WORDS + 2 * MAX_XFER_CAPS, "DELIVERY_WORDS is written as a literal (the WCET loop-row binding reads it); it must equal its formula");

const TAG_MSG: u64 = 0;
const TAG_BOUNCE: u64 = 1;
const TAG_RICH_MSG: u64 = 2;
const TAG_RICH_CALL: u64 = 3;

const W_FROM: usize = 1;
const W_MSG: usize = 2;
const W_REPLY: usize = 3;
const W_BADGE: usize = 4;
const W_CAPS: usize = HEAD_WORDS;
// the WCET loop rows of this codec are stated at the widest sealed data width of the tree: a delivery is held under it here
const _: () = assert!(DELIVERY_WORDS <= crate::chainstore::SEAL_MAX_D, "a delivery wider than SEAL_MAX_D: the loop rows over its words would be understated");
const W_XFER: usize = HEAD_WORDS + MAX_XFER_CAPS * SEALED_CAP_WORDS;

fn put(out: &mut [u64; DELIVERY_WORDS], at: usize, v: u64) {
    if let Some(s) = out.get_mut(at) {
        *s = v;
    }
}

fn get(w: &[u64; DELIVERY_WORDS], at: usize) -> u64 {
    w.get(at).copied().unwrap_or(0)
}

/// The delivery as words.
#[allow(dead_code)] // used by the inbox ring (HEAP-1 stage 1b)
pub(crate) fn encode_delivery(d: &Delivery) -> [u64; DELIVERY_WORDS] {
    let mut out = [0u64; DELIVERY_WORDS];
    match d {
        Delivery::Msg { from, msg } => {
            put(&mut out, 0, TAG_MSG);
            put(&mut out, W_FROM, *from);
            put(&mut out, W_MSG, *msg);
        }
        Delivery::Bounce { msg } => {
            put(&mut out, 0, TAG_BOUNCE);
            put(&mut out, W_MSG, *msg);
        }
        Delivery::Rich(r) => {
            let (tag, from, msg, reply, caps, xfer, badge) = match r {
                Rich::Msg { from, msg, caps, xfer, badge } => (TAG_RICH_MSG, *from, *msg, 0, caps, xfer, *badge),
                Rich::Call { from, msg, reply, caps, xfer, badge } => (TAG_RICH_CALL, *from, *msg, *reply, caps, xfer, *badge),
            };
            put(&mut out, 0, tag | ((xfer.len() as u64) << 8));
            put(&mut out, W_FROM, from);
            put(&mut out, W_MSG, msg);
            put(&mut out, W_REPLY, reply);
            put(&mut out, W_BADGE, badge);
            for i in 0..MAX_XFER_CAPS {
                let words = match caps.nth(i) {
                    Some(c) => c.to_words(),
                    None => SealedCap::FILLER.to_words(),
                };
                for k in 0..SEALED_CAP_WORDS {
                    put(&mut out, W_CAPS.saturating_add(i.saturating_mul(SEALED_CAP_WORDS)).saturating_add(k), words.get(k).copied().unwrap_or(0));
                }
            }
            for i in 0..MAX_XFER_CAPS {
                if let Some(x) = xfer.as_slice().get(i) {
                    put(&mut out, W_XFER.saturating_add(i.saturating_mul(2)), x.src());
                    // HEAPROW-INBOX unit 6 (found by node_ids once the boot tasks were frame rows): the list is good only in the purge epoch it was made in (`cspace/nodeid.rs`). The words used to drop it, so a transfer
                    // queued in a frame ring decoded with epoch 0 and, once ANY purge had happened, installed nothing. The epoch rides in bits 32..47 of the FIRST pair's rights word.
                    // WIDTH: the kernel's purge epoch is a u16 (`cspace/nodeid.rs`, bumped with wrapping_add), and all 16 bits are carried, so the words add no aliasing of their own. The kernel's epoch itself wraps after
                    // 65,536 purges (one per 2^N installs, `nodeid.rs` purge()); that is the existing design, and a list can live in a ring across at most a handful of them.
                    // PLANT (feature `plant_xfer_epoch_dropped`): the epoch is not written.
                    let epoch = if i == 0 && !cfg!(feature = "plant_xfer_epoch_dropped") { u64::from(xfer.epoch()) << 32 } else { 0 };
                    put(&mut out, W_XFER.saturating_add(i.saturating_mul(2)).saturating_add(1), u64::from(x.rights().bits()) | epoch);
                }
            }
        }
    }
    out
}

/// The capability list in the delivery's cap places: capabilities first, then only fillers; `None` for a non-canonical list or words that are no capability.
fn decode_caps(w: &[u64; DELIVERY_WORDS]) -> Option<CapList> {
    let mut list = CapList::EMPTY;
    let mut seen_filler = false;
    for i in 0..MAX_XFER_CAPS {
        let mut words = [0u64; SEALED_CAP_WORDS];
        for k in 0..SEALED_CAP_WORDS {
            if let Some(s) = words.get_mut(k) {
                *s = get(w, W_CAPS.saturating_add(i.saturating_mul(SEALED_CAP_WORDS)).saturating_add(k));
            }
        }
        let Some(cap) = SealedCap::from_words(&words) else { return None };
        if cap.is_filler() {
            seen_filler = true;
        } else {
            if seen_filler {
                return None;
            }
            match list.push(cap) {
                Ok(()) => {}
                Err(_) => return None,
            }
        }
    }
    Some(list)
}

/// The transfer records: `n` pairs, every other pair all zero; `None` for `n` past the list or a stray word.
fn decode_xfer(w: &[u64; DELIVERY_WORDS], n: usize) -> Option<XferList> {
    if n > MAX_XFER_CAPS {
        return None;
    }
    let mut list = XferList::EMPTY;
    let mut epoch = 0u16;
    for i in 0..MAX_XFER_CAPS {
        let src = get(w, W_XFER.saturating_add(i.saturating_mul(2)));
        let rw = get(w, W_XFER.saturating_add(i.saturating_mul(2)).saturating_add(1));
        if i < n {
            // bits 32..47 of the FIRST pair carry the purge epoch; everything above bit 47, and bits 32..63 of every other pair, are zero
            if i == 0 {
                epoch = ((rw >> 32) & 0xFFFF) as u16;
                if rw >> 48 != 0 {
                    return None;
                }
            } else if rw > 0xFFFF_FFFF {
                return None;
            }
            let b = rw as u32;
            let rights = Rights::from_bits_truncate(b);
            if rights.bits() != b {
                return None;
            }
            if !list.push(XferCap::new(src, rights)) {
                return None;
            }
        } else if src != 0 || rw != 0 {
            return None;
        }
    }
    list.set_epoch(epoch);
    Some(list)
}

/// Whether every word from `from_word` on is zero.
fn tail_zero(w: &[u64; DELIVERY_WORDS], from_word: usize) -> bool {
    for i in from_word..DELIVERY_WORDS {
        if get(w, i) != 0 {
            return false;
        }
    }
    true
}

/// The delivery a record describes, or `None` for words that describe none (an unknown tag, a byte or word that must be zero and is not, a capability that is no capability, a
/// non-canonical list).
#[allow(dead_code)] // used by the inbox ring (HEAP-1 stage 1b)
pub(crate) fn decode_delivery(w: &[u64; DELIVERY_WORDS]) -> Option<Delivery> {
    let head = get(w, 0);
    let tag = head & 0xFF;
    let n = ((head >> 8) & 0xFF) as usize;
    if head >> 16 != 0 {
        return None;
    }
    let (from, msg, reply, badge) = (get(w, W_FROM), get(w, W_MSG), get(w, W_REPLY), get(w, W_BADGE));
    match tag {
        TAG_MSG => {
            if n != 0 || reply != 0 || badge != 0 || !tail_zero(w, HEAD_WORDS) {
                return None;
            }
            Some(Delivery::Msg { from, msg })
        }
        TAG_BOUNCE => {
            if n != 0 || from != 0 || reply != 0 || badge != 0 || !tail_zero(w, HEAD_WORDS) {
                return None;
            }
            Some(Delivery::Bounce { msg })
        }
        TAG_RICH_MSG | TAG_RICH_CALL => {
            if tag == TAG_RICH_MSG && reply != 0 {
                return None;
            }
            let Some(caps) = decode_caps(w) else { return None };
            let Some(xfer) = decode_xfer(w, n) else { return None };
            Some(Delivery::Rich(if tag == TAG_RICH_MSG { Rich::Msg { from, msg, caps, xfer, badge } } else { Rich::Call { from, msg, reply, caps, xfer, badge } }))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_capauth::CapAuthority;
    use synthyrion_caps::ObjKind;

    fn auth() -> CapAuthority {
        CapAuthority::new(*b"synt.microkernel.inbox.codec.k01")
    }

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    fn caps(a: &CapAuthority, n: usize, seed: &mut u64) -> CapList {
        let kinds = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification];
        let mut l = CapList::EMPTY;
        for _ in 0..n {
            let k = kinds[(next(seed) % 6) as usize];
            let max = Rights::from_bits_truncate(next(seed) as u32 | 1);
            let c = a.mint(k, next(seed) | 1, max).attenuate(Rights::from_bits_truncate(next(seed) as u32));
            assert!(l.push(c).is_ok() || c.is_filler());
        }
        l
    }

    fn xfer(n: usize, seed: &mut u64) -> XferList {
        let mut l = XferList::EMPTY;
        // a non-empty list carries the purge epoch it was made in (an empty one has nowhere to carry it, and installs nothing in any epoch)
        if n > 0 {
            l.set_epoch((next(seed) & 0xFFFF) as u16);
        }
        for _ in 0..n {
            assert!(l.push(XferCap::new(next(seed) | 1, Rights::from_bits_truncate(next(seed) as u32))));
        }
        l
    }

    fn sample(a: &CapAuthority, seed: &mut u64) -> Delivery {
        match next(seed) % 4 {
            0 => Delivery::Msg { from: next(seed), msg: next(seed) },
            1 => Delivery::Bounce { msg: next(seed) },
            2 => Delivery::Rich(Rich::Msg { from: next(seed), msg: next(seed), caps: caps(a, (next(seed) % 4) as usize, seed), xfer: xfer((next(seed) % 4) as usize, seed), badge: next(seed) }),
            _ => Delivery::Rich(Rich::Call { from: next(seed), msg: next(seed), reply: next(seed), caps: caps(a, (next(seed) % 4) as usize, seed), xfer: xfer((next(seed) % 4) as usize, seed), badge: next(seed) }),
        }
    }

    /// **Every delivery survives its words unchanged.** Every variant, every capability count 0 to 3 and transfer count 0 to 3, extreme field values, then 30,000 random deliveries.
    /// Planted fault: the reply id is dropped when encoding -> this goes RED.
    #[test]
    fn every_delivery_survives_its_words() {
        let a = auth();
        let mut seed = 0xC0FF_EE00_1234_5678u64;
        for d in [Delivery::Msg { from: 0, msg: 0 }, Delivery::Msg { from: u64::MAX, msg: u64::MAX }, Delivery::Bounce { msg: 0 }, Delivery::Bounce { msg: u64::MAX }] {
            assert_eq!(decode_delivery(&encode_delivery(&d)), Some(d.clone()), "{d:?}");
        }
        for nc in 0..=MAX_XFER_CAPS {
            for nx in 0..=MAX_XFER_CAPS {
                let (c, x) = (caps(&a, nc, &mut seed), xfer(nx, &mut seed));
                let m = Delivery::Rich(Rich::Msg { from: u64::MAX, msg: 7, caps: c, xfer: x, badge: u64::MAX });
                let k = Delivery::Rich(Rich::Call { from: 1, msg: u64::MAX, reply: u64::MAX, caps: c, xfer: x, badge: 3 });
                for d in [m, k] {
                    assert_eq!(decode_delivery(&encode_delivery(&d)), Some(d.clone()), "caps {nc} xfer {nx}: {d:?}");
                }
            }
        }
        for _ in 0..30_000 {
            let d = sample(&a, &mut seed);
            assert_eq!(decode_delivery(&encode_delivery(&d)), Some(d.clone()));
        }
    }

    /// **Words that describe no delivery are refused.** An unknown tag, bits above the head, a non-zero byte or word a variant does not use (every bit of every such word), a
    /// transfer count past the list, a transfer record beyond the count, an undeclared rights bit in a transfer, and a capability list that is not capabilities-then-fillers.
    /// Planted faults: padding is not checked / a capability after a filler is accepted / a transfer count past the list is accepted -> this goes RED.
    #[test]
    fn words_that_describe_no_delivery_are_refused() {
        let a = auth();
        let mut seed = 77u64;
        let base = encode_delivery(&Delivery::Msg { from: 1, msg: 2 });
        for tag in 4u64..256 {
            let mut w = base;
            w[0] = tag;
            assert_eq!(decode_delivery(&w), None, "tag {tag}");
        }
        let mut w = base;
        w[0] |= 1 << 16;
        assert_eq!(decode_delivery(&w), None, "bits above the head");
        // a plain message uses words 0 to 2 only; a bounce words 0 and 2 only
        for (d, used) in [(Delivery::Msg { from: 1, msg: 2 }, [0usize, 1, 2].as_slice()), (Delivery::Bounce { msg: 2 }, [0usize, 2].as_slice())] {
            let w0 = encode_delivery(&d);
            for word in 0..DELIVERY_WORDS {
                if used.contains(&word) {
                    continue;
                }
                for bit in 0..64 {
                    let mut w = w0;
                    w[word] ^= 1u64 << bit;
                    assert_eq!(decode_delivery(&w), None, "{d:?}: a stray bit {bit} in unused word {word}");
                }
            }
        }
        // a rich message with ONE capability and ONE transfer record: the two filler places, the unused transfer pairs and the reply word take no flipped bit
        let rich = Delivery::Rich(Rich::Msg { from: 5, msg: 6, caps: caps(&a, 1, &mut seed), xfer: xfer(1, &mut seed), badge: 9 });
        let w0 = encode_delivery(&rich);
        let mut unused: Vec<usize> = (W_CAPS + SEALED_CAP_WORDS..W_XFER).collect();
        unused.extend(W_XFER + 2..DELIVERY_WORDS);
        unused.push(W_REPLY);
        for word in unused {
            for bit in 0..64 {
                let mut w = w0;
                w[word] ^= 1u64 << bit;
                assert_eq!(decode_delivery(&w), None, "a stray bit {bit} in unused word {word}");
            }
        }
        // a capability list that is not capabilities-then-fillers: swap place 0 and place 1 (a filler first, a capability after)
        let mut w = w0;
        for k in 0..SEALED_CAP_WORDS {
            w.swap(W_CAPS + k, W_CAPS + SEALED_CAP_WORDS + k);
        }
        assert_eq!(decode_delivery(&w), None, "a capability after a filler");
        // transfer count past the list, a record beyond the count, an undeclared rights bit
        let mut w = w0;
        w[0] = (w[0] & !0xFF00) | (4 << 8);
        assert_eq!(decode_delivery(&w), None, "four transfer records");
        let mut w = w0;
        w[0] &= !0xFF00;
        assert_eq!(decode_delivery(&w), None, "a transfer record beyond the count of zero");
        let mut w = w0;
        w[W_XFER + 1] |= 1 << 31;
        assert_eq!(decode_delivery(&w), None, "an undeclared rights bit in a transfer");
        // HEAPROW-INBOX unit 6: bits 32..47 of the FIRST pair's rights word are the purge epoch (the list is good only in the epoch it was made in); everything above bit 47 is still refused there,
        // and every other pair keeps the old rule (no bit above 31)
        let mut w = w0;
        w[W_XFER + 1] |= 1 << 60;
        assert_eq!(decode_delivery(&w), None, "rights bits above the epoch of the first pair");
        let mut w = w0;
        w[W_XFER + 1] |= 1 << 40;
        assert!(decode_delivery(&w).is_some(), "a bit in the epoch field of the first pair is an epoch, not a stray bit");
        let rich2 = Delivery::Rich(Rich::Msg { from: 5, msg: 6, caps: caps(&a, 1, &mut seed), xfer: xfer(2, &mut seed), badge: 9 });
        let mut w = encode_delivery(&rich2);
        w[W_XFER + 3] |= 1 << 40;
        assert_eq!(decode_delivery(&w), None, "rights bits above 32 in a pair other than the first");
    }

    /// **A forged MAC in a stored delivery is refused after decode.** The delivery still decodes (the words describe a capability) but the capability it hands the receiver does not verify, and the
    /// genuine one does. Decoding a queued message never turns a forged capability into an authentic one.
    /// Planted fault: a MAC word is dropped when a capability is encoded -> the genuine capability fails to verify and this goes RED.
    #[test]
    fn a_forged_mac_in_a_stored_delivery_does_not_verify_after_decode() {
        let a = auth();
        let cap = a.mint(ObjKind::Endpoint, 11, Rights::READ.union(Rights::WRITE));
        let mut l = CapList::EMPTY;
        assert!(l.push(cap).is_ok());
        let d = Delivery::Rich(Rich::Msg { from: 1, msg: 2, caps: l, xfer: XferList::EMPTY, badge: 0 });
        let w0 = encode_delivery(&d);
        let Some(Delivery::Rich(Rich::Msg { caps: got, .. })) = decode_delivery(&w0) else { panic!("the delivery decodes") };
        assert_eq!(got.len(), 1);
        assert!(a.verify(got.nth(0).expect("the capability")), "the genuine capability verifies after the round trip");
        for bit in 0..256u32 {
            let mut w = w0;
            w[W_CAPS + 4 + (bit / 64) as usize] ^= 1u64 << (bit % 64);
            let Some(Delivery::Rich(Rich::Msg { caps: got, .. })) = decode_delivery(&w) else { panic!("a flipped MAC bit still describes a delivery") };
            assert!(!a.verify(got.nth(0).expect("a capability")), "MAC bit {bit}: a forged capability must not verify");
        }
    }

    /// The size of a record against what the inbox is charged today (a report for stage 1b, which moves the inbox onto records of this size).
    #[test]
    fn the_record_size_is_reported_against_the_present_inbox_charge() {
        let words_bytes = DELIVERY_WORDS * 8;
        let now = core::mem::size_of::<Delivery>();
        println!("DELIVERY_WORDS {DELIVERY_WORDS} = {words_bytes} B per record; size_of::<Delivery>() = {now} B; inbox of {} slots: {} B as records, {} B as the in-memory enum", crate::INBOX_SLOTS, crate::INBOX_SLOTS * words_bytes, crate::INBOX_BYTES);
        assert!(words_bytes >= 8 * HEAD_WORDS);
    }

    /// **The epoch is exactly 16 bits wide, the kernel's own width** (EPOCH-XFER-1 wrap): a list from epoch 0xFFFF comes back as 0xFFFF, NOT as 0 (the epoch it wraps to one purge later), and a list from epoch 0 comes back as 0; the install compares the two exactly, so a list made one purge before the wrap is refused after it.
    #[test]
    fn the_epoch_of_a_transfer_list_is_the_kernels_own_width_at_the_wrap() {
        let a = auth();
        let mut seed = 0x5EED_0002_u64;
        for e in [0xFFFFu16, 0u16, 0xFFFFu16.wrapping_add(1)] {
            let mut l = xfer(1, &mut seed);
            l.set_epoch(e);
            let d = Delivery::Rich(Rich::Msg { from: 1, msg: 2, caps: caps(&a, 0, &mut seed), xfer: l, badge: 0 });
            let back = decode_delivery(&encode_delivery(&d)).expect("decodes");
            let Delivery::Rich(Rich::Msg { xfer, .. }) = back else { panic!("not the same delivery") };
            assert_eq!(xfer.epoch(), e);
            assert_ne!(xfer.epoch(), e.wrapping_add(1), "the epoch is not off by one across the wrap");
        }
    }

    /// **The purge epoch survives the words** (HEAPROW-INBOX unit 6; found by `tests/node_ids.rs` the moment boot tasks became frame rows). A transfer list made in epoch `e` comes back from its words with epoch `e`:
    /// otherwise a list queued in a frame ring decodes as epoch 0 and, after ANY stamp purge, installs nothing. Every epoch 0..=u16::MAX at the edges and 2,000 random ones, with 1, 2 and 3 pairs.
    /// Planted fault (feature `plant_xfer_epoch_dropped`): the epoch is not written -> this goes RED by name.
    #[test]
    fn the_purge_epoch_of_a_transfer_list_survives_its_words() {
        let a = auth();
        let mut seed = 0x5EED_0001_u64;
        let mut epochs: Vec<u16> = vec![0, 1, 2, 0x7FFF, 0x8000, 0xFFFE, 0xFFFF];
        for _ in 0..2000 {
            epochs.push((next(&mut seed) & 0xFFFF) as u16);
        }
        for e in epochs {
            for n in 1..=3usize {
                let mut l = xfer(n, &mut seed);
                l.set_epoch(e);
                let d = Delivery::Rich(Rich::Msg { from: 1, msg: 2, caps: caps(&a, 0, &mut seed), xfer: l, badge: 0 });
                let back = decode_delivery(&encode_delivery(&d)).expect("a well-formed delivery decodes");
                match back {
                    Delivery::Rich(Rich::Msg { xfer, .. }) => assert_eq!(xfer.epoch(), e, "the epoch of a {n}-pair list survives the words"),
                    other => panic!("not the same delivery: {other:?}"),
                }
            }
        }
    }
}
