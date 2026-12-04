// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it. `forbid` — unlike `deny` — cannot be lifted by an inner
// `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! TIER 4 — EXHAUSTIVE PROOFS for `synthyrion_tpm`, through `synthyrion_verify`, over closed domains.
//!
//! `src/tests.rs` drives the driver with one simulator and `tests/grouping.rs` with a second, each at the
//! values its author chose. This file asks the questions a sample cannot close: **every** vendor and
//! device id `probe` could read, **every** digest length and PCR index `pcr_extend` could be handed,
//! **every** PCR index byte `pcr_read_sha512` could select, **every** response size and response code
//! `transact` could be told, **every** truncation point of a capability response.
//!
//! The simulator here is a THIRD one, deliberately minimal: an honest TIS that records the command it
//! executes and counts every bus access, lent to the driver as `&Sim` so the test can read it back. The
//! register map and the TPM 2.0 encodings are restated by hand from the TCG PC Client PTP and TPM 2.0
//! Parts 2/3 — the crate keeps its own copies private — so a transcription error in the driver cannot
//! also be the oracle.
//!
//!   K1 `probe` refuses EXACTLY the two floating-bus readings, and splits every other id correctly.
//!   K2 `pcr_extend`'s argument gate: length refused before index, NO bus access on either refusal, and
//!      every accepted call puts the byte-exact TPM2_PCR_Extend on the wire.
//!   K3 `pcr_read_sha512` over all 256 index bytes: refused above 23 without the bus; below, the command
//!      selects exactly one bit, at the PCR asked for, and the digest comes back whole.
//!   K4 `transact`'s response header: every declared size 0..=300 lands in exactly one of malformed / too
//!      large / accepted, every response code 0..=0xFFF is surfaced exactly when non-zero, and the
//!      locality is given back on every one of those paths.
//!   K5 `pcr_banks`: the full (algorithm × select width × allocation) grid, and a two-bank capability
//!      response cut at every byte is TruncatedResponse until it is whole.

use std::cell::RefCell;
use std::collections::VecDeque;

use synthyrion_tpm::{PcrBanks, Timeouts, Tis, TisBus, TpmError, TpmId, ALG_SHA1, ALG_SHA256, ALG_SHA512, SHA512_LEN};
use synthyrion_verify::{for_all, for_all_in};

// ── the register map, restated (TCG PC Client PTP, FIFO interface, offsets within a locality) ───────────
const ACCESS: usize = 0x00;
const STS: usize = 0x18;
const FIFO: usize = 0x24;
const DID_VID: usize = 0xF00;
const RID: usize = 0xF04;
const A_REQUEST_USE: u8 = 1 << 1;
const A_ACTIVE_LOCALITY: u8 = 1 << 5;
const A_VALID: u8 = 1 << 7;
const S_EXPECT: u8 = 1 << 3;
const S_DATA_AVAIL: u8 = 1 << 4;
const S_GO: u8 = 1 << 5;
const S_COMMAND_READY: u8 = 1 << 6;
const S_VALID: u8 = 1 << 7;
const REVISION: u8 = 0x4E;
/// Response buffer sizes the driver uses, restated from its source: `pcr_read_sha512` 128, `pcr_banks` 256.
const K4_CAPACITY: usize = 128;

#[derive(Default)]
struct State {
    did_vid: u32,
    granted: bool,
    ready: bool,
    cmd: Vec<u8>,
    executed: Vec<u8>,
    out: VecDeque<u8>,
    response: Vec<u8>,
    bus_ops: u64,
}

/// An honest TIS: grants on request, is ready when told, wants exactly `commandSize` bytes (parsed from
/// what it has received), answers GO with the preset response, and moves 8 bytes per burst.
#[derive(Default)]
struct Sim(RefCell<State>);

impl Sim {
    fn with_response(response: Vec<u8>) -> Self {
        let s = Sim::default();
        s.0.borrow_mut().response = response;
        s
    }
    fn with_did(did_vid: u32) -> Self {
        let s = Sim::default();
        s.0.borrow_mut().did_vid = did_vid;
        s
    }
    fn bus_ops(&self) -> u64 {
        self.0.borrow().bus_ops
    }
    fn executed(&self) -> Vec<u8> {
        self.0.borrow().executed.clone()
    }
    fn locality_held(&self) -> bool {
        self.0.borrow().granted
    }
}

impl TisBus for &Sim {
    fn read8(&self, off: usize) -> u8 {
        let mut s = self.0.borrow_mut();
        s.bus_ops += 1;
        match off {
            ACCESS => A_VALID | if s.granted { A_ACTIVE_LOCALITY } else { 0 },
            FIFO => s.out.pop_front().unwrap_or(0),
            RID => REVISION,
            _ => 0,
        }
    }
    fn write8(&self, off: usize, value: u8) {
        let mut s = self.0.borrow_mut();
        s.bus_ops += 1;
        match off {
            ACCESS if value & A_REQUEST_USE != 0 => s.granted = true,
            ACCESS if value & A_ACTIVE_LOCALITY != 0 => s.granted = false,
            STS if value & S_COMMAND_READY != 0 => {
                s.ready = true;
                s.cmd.clear();
                s.out.clear();
            }
            STS if value & S_GO != 0 => {
                s.executed = s.cmd.clone();
                s.out = s.response.iter().copied().collect();
            }
            FIFO => s.cmd.push(value),
            _ => {}
        }
    }
    fn read32(&self, off: usize) -> u32 {
        let mut s = self.0.borrow_mut();
        s.bus_ops += 1;
        match off {
            STS => {
                let declared =
                    (s.cmd.len() >= 6).then(|| u32::from_be_bytes([s.cmd[2], s.cmd[3], s.cmd[4], s.cmd[5]]) as usize);
                let mut f = S_VALID;
                if s.ready {
                    f |= S_COMMAND_READY;
                }
                if declared.is_none_or(|d| s.cmd.len() < d) {
                    f |= S_EXPECT;
                }
                if !s.out.is_empty() {
                    f |= S_DATA_AVAIL;
                }
                u32::from(f) | (8 << 8)
            }
            DID_VID => s.did_vid,
            _ => 0,
        }
    }
    fn delay_us(&self, _us: u32) {}
}

fn quick() -> Timeouts {
    Timeouts { ready_us: 300, burst_us: 300, response_us: 300, poll_us: 100 }
}

/// A response: tag, the given `responseSize`, the given `responseCode`, then `body`.
fn response(size: u32, rc: u32, body: &[u8]) -> Vec<u8> {
    let mut r = Vec::with_capacity(10 + body.len());
    r.extend_from_slice(&0x8001u16.to_be_bytes());
    r.extend_from_slice(&size.to_be_bytes());
    r.extend_from_slice(&rc.to_be_bytes());
    r.extend_from_slice(body);
    r
}

fn ok_response(body: &[u8]) -> Vec<u8> {
    response((10 + body.len()) as u32, 0, body)
}

/// K1 — `probe` refuses exactly all-zeroes and all-ones, and every other `TPM_DID_VID` splits into vendor
/// (low half) and device (high half). Swept over every vendor with the device fixed, every device with the
/// vendor fixed, and the sentinels' immediate neighbours.
#[test]
fn proof_k1_probe_refuses_exactly_the_floating_bus_and_splits_every_other_id() {
    let vendors = for_all_in(0, 0xFFFF, |v| {
        let sim = Sim::with_did(0x5A5A_0000 | v as u32);
        Tis::new(&sim, quick()).probe() == Ok(TpmId { vendor: v as u16, device: 0x5A5A, revision: REVISION })
    });
    assert!(vendors.is_proven_nonvacuous(), "K1 vendor half: {vendors:?}");
    assert_eq!(vendors.cases(), 0x1_0000);

    let devices = for_all_in(0, 0xFFFF, |d| {
        let sim = Sim::with_did(((d as u32) << 16) | 0x1014);
        Tis::new(&sim, quick()).probe() == Ok(TpmId { vendor: 0x1014, device: d as u16, revision: REVISION })
    });
    assert!(devices.is_proven_nonvacuous(), "K1 device half: {devices:?}");
    assert_eq!(devices.cases(), 0x1_0000);

    let edges: [(u32, bool); 6] = [
        (0x0000_0000, false),
        (0xFFFF_FFFF, false),
        (0x0000_0001, true),
        (0xFFFF_FFFE, true),
        (0x0001_0000, true),
        (0xFFFE_FFFF, true),
    ];
    let e = for_all(edges.iter().copied(), |&(did, present)| {
        let sim = Sim::with_did(did);
        let r = Tis::new(&sim, quick()).probe();
        if present {
            r.is_ok()
        } else {
            r == Err(TpmError::NoDevice)
        }
    });
    assert!(e.is_proven_nonvacuous(), "K1 sentinels and their neighbours: {e:?}");
    assert_eq!(e.cases(), 6);
}

/// TPM2_PCR_Extend under an empty password session, marshalled by hand (TPM 2.0 Part 3 §22.2).
fn hand_extend(pcr: u32, digest: &[u8]) -> Vec<u8> {
    let mut c = Vec::new();
    c.extend_from_slice(&0x8002u16.to_be_bytes()); // TPM_ST_SESSIONS
    c.extend_from_slice(&97u32.to_be_bytes()); // 10 + handle 4 + authSize 4 + auth 9 + count 4 + alg 2 + 64
    c.extend_from_slice(&0x0000_0182u32.to_be_bytes()); // TPM_CC_PCR_Extend
    c.extend_from_slice(&pcr.to_be_bytes());
    c.extend_from_slice(&9u32.to_be_bytes());
    c.extend_from_slice(&0x4000_0009u32.to_be_bytes()); // TPM_RS_PW
    c.extend_from_slice(&[0, 0, 0, 0, 0]); // nonce size 0, attributes 0, hmac size 0
    c.extend_from_slice(&1u32.to_be_bytes());
    c.extend_from_slice(&0x000Du16.to_be_bytes()); // TPM_ALG_SHA512
    c.extend_from_slice(digest);
    c
}

/// K2 — every digest length 0..=128 against PCR indices 0..=40, 1,000 and u32::MAX: a wrong length is
/// refused FIRST whatever the index, an index above 23 next, neither refusal touches the bus, and every
/// accepted call executes exactly the hand-marshalled command and gives the locality back.
#[test]
fn proof_k2_pcr_extend_refuses_before_the_bus_and_marshals_every_accepted_call_exactly() {
    let mut domain: Vec<(usize, u32)> = Vec::new();
    for len in 0..=128usize {
        for pcr in (0..=40u32).chain([1_000, u32::MAX]) {
            domain.push((len, pcr));
        }
    }
    let v = for_all(domain.iter().copied(), |&(len, pcr)| {
        let digest: Vec<u8> = (0..len).map(|i| (i as u8) ^ 0xA5).collect();
        let sim = Sim::with_response(ok_response(&[]));
        let got = Tis::new(&sim, quick()).pcr_extend(pcr, &digest);
        if len != SHA512_LEN {
            got == Err(TpmError::DigestLength(len)) && sim.bus_ops() == 0
        } else if pcr > 23 {
            got == Err(TpmError::BadPcrIndex(pcr)) && sim.bus_ops() == 0
        } else {
            got == Ok(()) && sim.executed() == hand_extend(pcr, &digest) && !sim.locality_held()
        }
    });
    assert!(v.is_proven_nonvacuous(), "K2: {v:?}");
    assert_eq!(v.cases(), 129 * 43);
}

/// TPM2_PCR_Read of one SHA-512 PCR, marshalled by hand (TPM 2.0 Part 3 §22.4).
fn hand_read(pcr: u32) -> Vec<u8> {
    let mut c = Vec::new();
    c.extend_from_slice(&0x8001u16.to_be_bytes()); // TPM_ST_NO_SESSIONS
    c.extend_from_slice(&20u32.to_be_bytes()); // 10 + count 4 + alg 2 + sizeofSelect 1 + select 3
    c.extend_from_slice(&0x0000_017Eu32.to_be_bytes()); // TPM_CC_PCR_Read
    c.extend_from_slice(&1u32.to_be_bytes());
    c.extend_from_slice(&0x000Du16.to_be_bytes());
    c.push(3);
    let mut sel = [0u8; 3];
    sel[(pcr / 8) as usize] = 1 << (pcr % 8);
    c.extend_from_slice(&sel);
    c
}

/// K3 — every PCR index byte 0..=255: above 23 refused with no bus access; 0..=23 execute the hand-built
/// read (exactly one select bit set, at the index asked for) and return the 64-byte digest the TPM sent.
#[test]
fn proof_k3_pcr_read_selects_exactly_the_pcr_asked_for_and_returns_its_digest_whole() {
    let v = for_all_in(0, 255, |p| {
        let pcr = p as u32;
        let digest = [(p as u8) ^ 0x3C; SHA512_LEN];
        let mut body = Vec::new();
        body.extend_from_slice(&7u32.to_be_bytes()); // pcrUpdateCounter
        body.extend_from_slice(&1u32.to_be_bytes()); // TPML_PCR_SELECTION count
        body.extend_from_slice(&0x000Du16.to_be_bytes());
        body.push(3);
        body.extend_from_slice(&[0, 0, 0]);
        body.extend_from_slice(&1u32.to_be_bytes()); // TPML_DIGEST count
        body.extend_from_slice(&(SHA512_LEN as u16).to_be_bytes());
        body.extend_from_slice(&digest);
        let sim = Sim::with_response(ok_response(&body));
        let got = Tis::new(&sim, quick()).pcr_read_sha512(pcr);
        if pcr > 23 {
            return got == Err(TpmError::BadPcrIndex(pcr)) && sim.bus_ops() == 0;
        }
        let cmd = sim.executed();
        let bits: u32 = cmd.get(17..20).map_or(99, |s| s.iter().map(|b| b.count_ones()).sum());
        got == Ok(digest) && cmd == hand_read(pcr) && bits == 1 && !sim.locality_held()
    });
    assert!(v.is_proven_nonvacuous(), "K3: {v:?}");
    assert_eq!(v.cases(), 256);
}

/// The smallest well-formed command `transact` will send: a 10-byte header whose `commandSize` is 10.
fn bare_command() -> Vec<u8> {
    let mut c = Vec::new();
    c.extend_from_slice(&0x8001u16.to_be_bytes());
    c.extend_from_slice(&10u32.to_be_bytes());
    c.extend_from_slice(&0x0000_017Au32.to_be_bytes());
    c
}

/// K4 — every declared response size 0..=300 into a 128-byte buffer, and every response code 0..=0xFFF.
#[test]
fn proof_k4_every_response_size_and_code_lands_in_exactly_one_outcome_and_the_locality_comes_back() {
    let sizes = for_all_in(0, 300, |declared| {
        let d = declared as usize;
        let body = vec![0u8; d.saturating_sub(10)];
        let sim = Sim::with_response(response(declared as u32, 0, &body));
        let mut buf = [0u8; K4_CAPACITY];
        let got = Tis::new(&sim, quick()).transact(&bare_command(), &mut buf);
        let want = if d < 10 {
            Err(TpmError::MalformedResponse)
        } else if d > K4_CAPACITY {
            Err(TpmError::ResponseTooLarge { declared: d, capacity: K4_CAPACITY })
        } else {
            Ok(d)
        };
        got == want && !sim.locality_held()
    });
    assert!(sizes.is_proven_nonvacuous(), "K4 sizes: {sizes:?}");
    assert_eq!(sizes.cases(), 301);

    let codes = for_all_in(0, 0xFFF, |rc| {
        let sim = Sim::with_response(response(10, rc as u32, &[]));
        let mut buf = [0u8; K4_CAPACITY];
        let got = Tis::new(&sim, quick()).transact(&bare_command(), &mut buf);
        let want = if rc == 0 { Ok(10) } else { Err(TpmError::TpmRc(rc as u32)) };
        got == want && !sim.locality_held()
    });
    assert!(codes.is_proven_nonvacuous(), "K4 codes: {codes:?}");
    assert_eq!(codes.cases(), 0x1000);
}

/// TPM2_GetCapability(TPM_CAP_PCRS, 0, 16), marshalled by hand (TPM 2.0 Part 3 §30.2).
fn hand_get_capability() -> Vec<u8> {
    let mut c = Vec::new();
    c.extend_from_slice(&0x8001u16.to_be_bytes());
    c.extend_from_slice(&22u32.to_be_bytes());
    c.extend_from_slice(&0x0000_017Au32.to_be_bytes());
    c.extend_from_slice(&5u32.to_be_bytes());
    c.extend_from_slice(&0u32.to_be_bytes());
    c.extend_from_slice(&16u32.to_be_bytes());
    c
}

fn capability_body(banks: &[(u16, Vec<u8>)]) -> Vec<u8> {
    let mut b = vec![0u8]; // moreData
    b.extend_from_slice(&5u32.to_be_bytes()); // capability echoed
    b.extend_from_slice(&(banks.len() as u32).to_be_bytes());
    for (alg, bitmap) in banks {
        b.extend_from_slice(&alg.to_be_bytes());
        b.push(bitmap.len() as u8);
        b.extend_from_slice(bitmap);
    }
    b
}

/// K5 — the bank grid: six algorithm ids (the three known, 0x0000, 0x0012, 0xFFFF) × select widths 0..=4
/// × allocation (all-zero or one bit): a known bank counts only when allocated, anything else counts as
/// unrecognised whatever its bitmap. Then a two-bank response cut at every byte of its body.
#[test]
fn proof_k5_pcr_banks_reads_every_bank_shape_and_refuses_every_truncation() {
    let algs = [ALG_SHA1, ALG_SHA256, ALG_SHA512, 0x0000, 0x0012, 0xFFFF];
    let mut grid: Vec<(u16, usize, bool)> = Vec::new();
    for &alg in &algs {
        for width in 0..=4usize {
            grid.push((alg, width, false));
            if width > 0 {
                grid.push((alg, width, true));
            }
        }
    }
    let g = for_all(grid.iter().copied(), |&(alg, width, allocated)| {
        let mut bitmap = vec![0u8; width];
        if allocated {
            bitmap[width - 1] = 0x80;
        }
        let sim = Sim::with_response(ok_response(&capability_body(&[(alg, bitmap)])));
        let got = Tis::new(&sim, quick()).pcr_banks();
        let known = [ALG_SHA1, ALG_SHA256, ALG_SHA512].contains(&alg);
        let want = PcrBanks {
            sha512: alg == ALG_SHA512 && allocated,
            sha256: alg == ALG_SHA256 && allocated,
            sha1: alg == ALG_SHA1 && allocated,
            unrecognised: u32::from(!known),
        };
        got == Ok(want) && sim.executed() == hand_get_capability()
    });
    assert!(g.is_proven_nonvacuous(), "K5 grid: {g:?}");
    assert_eq!(g.cases(), 6 * 9);

    let full = capability_body(&[(ALG_SHA256, vec![0xFF, 0xFF, 0xFF]), (ALG_SHA512, vec![0x01, 0x00, 0x00])]);
    let cuts = for_all_in(0, full.len() as u64, |cut| {
        let body = &full[..cut as usize];
        let sim = Sim::with_response(ok_response(body));
        let got = Tis::new(&sim, quick()).pcr_banks();
        if cut as usize == full.len() {
            got == Ok(PcrBanks { sha512: true, sha256: true, sha1: false, unrecognised: 0 })
        } else {
            got == Err(TpmError::TruncatedResponse) && !sim.locality_held()
        }
    });
    assert!(cuts.is_proven_nonvacuous(), "K5 truncation: {cuts:?}");
    assert_eq!(cuts.cases(), full.len() as u64 + 1);
}
