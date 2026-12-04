// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! IEEE 802.1Q VLAN tag handling (`synthyrion_netdev::vlan`) -- OS-NET gap 4, 2026-10-14.
//!
//! Pure functions over a received Ethernet frame: say what tag it carries ([`parse`]), take the tag off ([`untag`]) and put one on
//! ([`tag`]). Nothing here decides POLICY -- which VIDs are allowed, what a frame with no tag means -- that belongs to the caller
//! (`synthyrion_iphost::router_service`), which owns the allowlist. What this module owns is the one thing that must not be wrong: the
//! bytes.
//!
//! # The strictness that is here, and why it is here and not at the caller
//!
//! * A frame is `Tagged` only when the outer ethertype is exactly `0x8100` and the 4 tag bytes AND a following ethertype are present.
//!   A frame that claims `0x8100` and stops short is [`Parsed::Truncated`], never "tagged with a zero VID".
//! * A SECOND tag (outer `0x88A8` S-tag, or `0x8100` followed by `0x8100`/`0x88A8`) is [`Parsed::Stacked`]: this stack does not
//!   process stacked tags, and silently peeling one layer would turn a frame the sender meant for one VLAN into traffic on another
//!   (the classic double-tag VLAN hop). The caller drops and counts it.
//! * The VID is the low 12 bits of the TCI and nothing else; PCP and DEI are returned, never folded into the VID.

use alloc::vec::Vec;

use crate::{MacAddr, ETHERTYPE_IPV4};

/// The C-tag TPID (802.1Q).
pub const ETHERTYPE_VLAN: u16 = 0x8100;
/// The S-tag TPID (802.1ad, "QinQ").
pub const ETHERTYPE_QINQ: u16 = 0x88A8;
/// The largest usable VID; 0 (priority tag) and 4095 (reserved) are NOT usable VLAN identifiers.
pub const MAX_VID: u16 = 4094;
/// Bytes a tag adds to a frame.
pub const TAG_LEN: usize = 4;

/// What a received frame carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parsed {
    /// No 802.1Q tag: the ethertype at offset 12 is something else.
    Untagged,
    /// Exactly one C-tag; the ethertype after it is not a tag TPID.
    Tagged { vid: u16, pcp: u8, dei: bool, inner_ethertype: u16 },
    /// A second tag (S-tag, or a C-tag followed by another tag). Never processed.
    Stacked,
    /// Fewer bytes than a tagged header needs (or shorter than an Ethernet header).
    Truncated,
}

/// Classify the tag state of `eth`.
pub fn parse(eth: &[u8]) -> Parsed {
    if eth.len() < 14 {
        return Parsed::Truncated;
    }
    let outer = u16::from_be_bytes([eth[12], eth[13]]);
    match outer {
        ETHERTYPE_QINQ => Parsed::Stacked,
        ETHERTYPE_VLAN => {
            if eth.len() < 18 {
                return Parsed::Truncated;
            }
            let tci = u16::from_be_bytes([eth[14], eth[15]]);
            let inner = u16::from_be_bytes([eth[16], eth[17]]);
            if inner == ETHERTYPE_VLAN || inner == ETHERTYPE_QINQ {
                return Parsed::Stacked;
            }
            Parsed::Tagged { vid: tci & 0x0FFF, pcp: (tci >> 13) as u8, dei: tci & 0x1000 != 0, inner_ethertype: inner }
        }
        _ => Parsed::Untagged,
    }
}

/// `eth` with its single C-tag removed (destination and source MACs, then the inner ethertype and payload). `None` unless
/// [`parse`] says `Tagged`.
pub fn untag(eth: &[u8]) -> Option<Vec<u8>> {
    match parse(eth) {
        Parsed::Tagged { .. } => {
            let mut f = Vec::with_capacity(eth.len() - TAG_LEN);
            f.extend_from_slice(&eth[..12]);
            f.extend_from_slice(&eth[16..]);
            Some(f)
        }
        _ => None,
    }
}

/// `eth` (an untagged frame) with a C-tag for `vid` inserted. `None` if `eth` is not an untagged frame or `vid` is not in `1..=MAX_VID`.
pub fn tag(eth: &[u8], vid: u16, pcp: u8) -> Option<Vec<u8>> {
    if parse(eth) != Parsed::Untagged || vid == 0 || vid > MAX_VID {
        return None;
    }
    let tci = (u16::from(pcp & 7) << 13) | vid;
    let mut f = Vec::with_capacity(eth.len() + TAG_LEN);
    f.extend_from_slice(&eth[..12]);
    f.extend_from_slice(&ETHERTYPE_VLAN.to_be_bytes());
    f.extend_from_slice(&tci.to_be_bytes());
    f.extend_from_slice(&eth[12..]);
    Some(f)
}

/// Destination MAC of a frame (convenience for callers that have only the bytes).
pub fn dst_mac(eth: &[u8]) -> Option<MacAddr> {
    (eth.len() >= 6).then(|| MacAddr([eth[0], eth[1], eth[2], eth[3], eth[4], eth[5]]))
}

#[allow(dead_code)]
const _IPV4_IS_NOT_A_TAG: () = assert!(ETHERTYPE_IPV4 != ETHERTYPE_VLAN);

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(et: u16) -> Vec<u8> {
        let mut f = vec![0xAA; 6];
        f.extend_from_slice(&[0xBB; 6]);
        f.extend_from_slice(&et.to_be_bytes());
        f.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
        f
    }

    #[test]
    fn tag_then_parse_round_trips_vid_pcp_and_the_inner_ethertype() {
        let t = tag(&frame(0x0800), 123, 5).unwrap();
        assert_eq!(t.len(), frame(0x0800).len() + 4);
        assert_eq!(parse(&t), Parsed::Tagged { vid: 123, pcp: 5, dei: false, inner_ethertype: 0x0800 });
        assert_eq!(untag(&t).unwrap(), frame(0x0800));
    }

    #[test]
    fn the_vid_is_twelve_bits_and_pcp_and_dei_never_leak_into_it() {
        let mut t = tag(&frame(0x0806), 4094, 7).unwrap();
        t[14] |= 0x10; // DEI
        assert_eq!(parse(&t), Parsed::Tagged { vid: 4094, pcp: 7, dei: true, inner_ethertype: 0x0806 });
    }

    #[test]
    fn untagged_frames_are_untagged_and_cannot_be_untagged() {
        assert_eq!(parse(&frame(0x0800)), Parsed::Untagged);
        assert_eq!(untag(&frame(0x0800)), None);
    }

    #[test]
    fn a_stacked_tag_is_stacked_never_peeled() {
        let once = tag(&frame(0x0800), 11, 0).unwrap();
        let twice = tag_raw_outer(&once, ETHERTYPE_VLAN, 12);
        assert_eq!(parse(&twice), Parsed::Stacked);
        assert_eq!(untag(&twice), None);
        assert_eq!(parse(&frame(ETHERTYPE_QINQ)), Parsed::Stacked);
    }

    fn tag_raw_outer(f: &[u8], tpid: u16, vid: u16) -> Vec<u8> {
        let mut o = f[..12].to_vec();
        o.extend_from_slice(&tpid.to_be_bytes());
        o.extend_from_slice(&vid.to_be_bytes());
        o.extend_from_slice(&f[12..]);
        o
    }

    #[test]
    fn a_frame_that_claims_a_tag_and_stops_is_truncated_not_vid_zero() {
        let mut f = frame(ETHERTYPE_VLAN);
        f.truncate(16);
        assert_eq!(parse(&f), Parsed::Truncated);
        assert_eq!(parse(&[0u8; 13]), Parsed::Truncated);
    }

    #[test]
    fn tag_refuses_unusable_vids_and_already_tagged_frames() {
        assert_eq!(tag(&frame(0x0800), 0, 0), None);
        assert_eq!(tag(&frame(0x0800), 4095, 0), None);
        assert_eq!(tag(&frame(0x0800), 5000, 0), None);
        let t = tag(&frame(0x0800), 7, 0).unwrap();
        assert_eq!(tag(&t, 8, 0), None, "a tagged frame is not tagged a second time");
    }
}
