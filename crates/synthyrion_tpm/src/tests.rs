// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! An ADVERSARIAL TPM simulator, and the proofs it carries.
//!
//! The point of this module is that it can say NO. A simulator that answers every request politely
//! would let a driver which ignores `burstCount`, mishandles `Expect`, or treats a non-zero
//! `responseCode` as success pass every test — and each of those bugs is invisible until it is a
//! wedged TPM in someone's boot. So the simulator enforces the protocol against the driver:
//!
//! * it records a VIOLATION if more bytes are written or read between two `TPM_STS` reads than the
//!   `burstCount` it last reported;
//! * it drives `Expect` exactly as the PTP spec defines it, from the `commandSize` the driver
//!   itself marshalled;
//! * it can withhold locality, withhold `commandReady`, withhold `dataAvail`, stall `burstCount` at
//!   zero, return a TPM error code, or truncate a response mid-structure.
//!
//! Every one of those is a test below, and each is proven to FAIL when the corresponding check in
//! the driver is removed — see `PROBES` at the end of this file for the exact planted edits and what
//! turned red.

use super::*;
use core::cell::RefCell;

/// What the simulated part should do instead of behaving.
#[derive(Default, Clone, Copy)]
struct Faults {
    deny_locality: bool,
    never_ready: bool,
    no_data_avail: bool,
    burst_stall: bool,
    /// Assert `Expect` even after the final byte — the TPM wants more than `commandSize` said.
    expect_extra: bool,
    /// Clear `Expect` before the final byte — the TPM parsed a shorter command than we marshalled.
    expect_early: bool,
    /// Return this `responseCode` instead of `TPM_RC_SUCCESS`.
    rc: u32,
    /// Chop this many bytes off the END of the response body while leaving `responseSize` intact,
    /// so the header lies about the length.
    ///
    /// A real TPM cannot hand over bytes it does not have: when its FIFO is empty it reports
    /// `burstCount` 0, so this surfaces as [`TpmError::BurstStalled`], NOT as a parse error. The
    /// simulator models that faithfully — the first version of it returned zeroes for the missing
    /// bytes, and the driver duly parsed a digest of all zeroes and called it a success. That is the
    /// exact shape of a measurement that cannot fail, and it was caught here rather than on a box.
    truncate_body: usize,
    /// A response whose `responseSize` is HONEST but whose structure ends early — a `TPM2_PCR_Read`
    /// that announces a digest and then stops. This is what actually exercises the reader's bounds,
    /// because unlike `truncate_body` the transport is behaving perfectly.
    short_structure: bool,
}

struct Sim {
    st: RefCell<SimState>,
}

struct SimState {
    access: u8,
    /// **A `requestUse` that has been written and neither granted nor withdrawn.**
    ///
    /// Modelled separately from [`SimState::access`] because a locality *request* and a locality
    /// *grant* are different states of the arbiter and the existing tests could only see the
    /// second. Under `deny_locality` the grant never happens, so `access` stays 0 whether or not
    /// the driver cleans up — which made `access == 0` a measurement that cannot fail on exactly
    /// the path that had the bug. This flag is what can fail.
    ///
    /// A real arbiter holds the claim until it can be satisfied: if the driver returns without
    /// withdrawing, locality 0 is later handed to nobody and every subsequent transaction is
    /// denied. `pending_request` staying `true` after a refused `transact` IS that outcome.
    pending_request: bool,
    command_ready: bool,
    data_avail: bool,
    cmd: Vec<u8>,
    /// The command as it stood when `tpmGo` was written. `cmd` itself is cleared by the
    /// `commandReady` write the driver correctly issues on the way out, so a test that inspected
    /// `cmd` would be inspecting an empty buffer and would pass for the wrong reason.
    last_cmd: Vec<u8>,
    resp: Vec<u8>,
    resp_at: usize,
    /// Bytes the TPM said it could take/give at the last `TPM_STS` read.
    burst: u16,
    /// Bytes moved since that read. If this exceeds `burst`, the driver overran the FIFO.
    moved: u16,
    violations: Vec<String>,
    faults: Faults,
    /// PCRs the driver extended, in order: (index, digest).
    extended: Vec<(u32, [u8; SHA512_LEN])>,
    /// What `TPM2_PCR_Read` should hand back.
    pcr_value: [u8; SHA512_LEN],
    /// (alg, allocated) pairs `TPM2_GetCapability(TPM_CAP_PCRS)` reports.
    banks: Vec<(u16, bool)>,
    /// Bytes the FIFO grants per burst.
    burst_size: u16,
}

impl Sim {
    fn new() -> Self {
        Self {
            st: RefCell::new(SimState {
                access: 0,
                pending_request: false,
                command_ready: false,
                data_avail: false,
                cmd: Vec::new(),
                last_cmd: Vec::new(),
                resp: Vec::new(),
                resp_at: 0,
                burst: 0,
                moved: 0,
                violations: Vec::new(),
                faults: Faults::default(),
                extended: Vec::new(),
                pcr_value: [0u8; SHA512_LEN],
                banks: vec![(ALG_SHA1, true), (ALG_SHA256, true), (ALG_SHA512, true)],
                // Deliberately SMALL and not a divisor of any command length, so a driver that
                // happens to work at 64 or 1024 bytes does not happen to work here.
                burst_size: 13,
            }),
        }
    }
    fn faults(self, f: Faults) -> Self {
        self.st.borrow_mut().faults = f;
        self
    }
    fn banks(self, b: Vec<(u16, bool)>) -> Self {
        self.st.borrow_mut().banks = b;
        self
    }
    fn pcr_value(self, v: [u8; SHA512_LEN]) -> Self {
        self.st.borrow_mut().pcr_value = v;
        self
    }
}

/// The declared `commandSize` of whatever is in the command buffer so far, if the header has
/// arrived. This is how the simulator drives `Expect` from the DRIVER's own marshalling rather than
/// from a number the test hard-codes.
fn declared_size(cmd: &[u8]) -> Option<usize> {
    if cmd.len() < 6 {
        return None;
    }
    Some(be32(&cmd[2..6]) as usize)
}

impl SimState {
    fn expect(&self) -> bool {
        if self.faults.expect_extra {
            return true;
        }
        if self.faults.expect_early {
            return false;
        }
        match declared_size(&self.cmd) {
            None => true,
            Some(n) => self.cmd.len() < n,
        }
    }

    fn note_move(&mut self, n: u16) {
        self.moved += n;
        if self.moved > self.burst {
            self.violations.push(format!(
                "FIFO overrun: {} bytes moved against a burstCount of {}",
                self.moved, self.burst
            ));
        }
    }

    /// Run the command in `cmd` and fill `resp`.
    fn execute(&mut self) {
        let cmd = self.cmd.clone();
        self.last_cmd = cmd.clone();
        let cc = if cmd.len() >= 10 { be32(&cmd[6..10]) } else { 0 };
        let mut body: Vec<u8> = Vec::new();
        match cc {
            CC_PCR_EXTEND => {
                // tag(2) size(4) cc(4) handle(4) authSize(4) auth(9) count(4) alg(2) digest(64)
                let pcr = be32(&cmd[10..14]);
                let auth_size = be32(&cmd[14..18]) as usize;
                let at = 18 + auth_size;
                let count = be32(&cmd[at..at + 4]);
                assert_eq!(count, 1, "one digest value expected");
                let alg = ((cmd[at + 4] as u16) << 8) | cmd[at + 5] as u16;
                assert_eq!(alg, ALG_SHA512, "the driver must only ever extend SHA-512");
                let mut d = [0u8; SHA512_LEN];
                d.copy_from_slice(&cmd[at + 6..at + 6 + SHA512_LEN]);
                self.extended.push((pcr, d));
            }
            CC_PCR_READ => {
                body.extend_from_slice(&1u32.to_be_bytes()); // pcrUpdateCounter
                body.extend_from_slice(&1u32.to_be_bytes()); // selection count
                body.extend_from_slice(&ALG_SHA512.to_be_bytes());
                body.push(3);
                body.extend_from_slice(&[0, 0, 0]);
                body.extend_from_slice(&1u32.to_be_bytes()); // digest count
                if !self.faults.short_structure {
                    body.extend_from_slice(&(SHA512_LEN as u16).to_be_bytes());
                    body.extend_from_slice(&self.pcr_value);
                }
            }
            CC_GET_CAPABILITY => {
                body.push(0); // moreData
                body.extend_from_slice(&CAP_PCRS.to_be_bytes());
                body.extend_from_slice(&(self.banks.len() as u32).to_be_bytes());
                for (alg, allocated) in self.banks.clone() {
                    body.extend_from_slice(&alg.to_be_bytes());
                    body.push(3);
                    body.extend_from_slice(&if allocated { [1u8, 0, 0] } else { [0u8, 0, 0] });
                }
            }
            _ => panic!("simulator got an unknown command code {cc:#x}"),
        }

        let size = HEADER_LEN + body.len();
        let mut r = Vec::new();
        r.extend_from_slice(&ST_NO_SESSIONS.to_be_bytes());
        // responseSize is written from the FULL body even when the body is then truncated: that is
        // the whole point of the `truncate_body` fault — a header that lies.
        r.extend_from_slice(&(size as u32).to_be_bytes());
        r.extend_from_slice(&self.faults.rc.to_be_bytes());
        r.extend_from_slice(&body);
        for _ in 0..self.faults.truncate_body {
            r.pop();
        }
        self.resp = r;
        self.resp_at = 0;
        self.data_avail = !self.faults.no_data_avail;
    }
}

impl TisBus for Sim {
    fn read8(&self, off: usize) -> u8 {
        let mut st = self.st.borrow_mut();
        match off {
            REG_ACCESS => {
                if st.faults.deny_locality {
                    0
                } else {
                    st.access
                }
            }
            REG_RID => 0x01,
            REG_DATA_FIFO => {
                st.note_move(1);
                match st.resp.get(st.resp_at).copied() {
                    Some(b) => {
                        st.resp_at += 1;
                        b
                    }
                    None => {
                        // The driver read past the end of what the TPM had. It should never get
                        // here: `burstCount` went to 0 above. Record it rather than invent a byte.
                        st.violations.push("read past the end of the response FIFO".into());
                        0
                    }
                }
            }
            _ => 0,
        }
    }

    fn write8(&self, off: usize, value: u8) {
        let mut st = self.st.borrow_mut();
        match off {
            REG_ACCESS => {
                if value & ACCESS_REQUEST_USE != 0 {
                    // The claim is recorded whether or not the part is willing to grant it. That
                    // asymmetry is the whole finding: a denied request is still a request, and the
                    // arbiter is still holding it.
                    st.pending_request = true;
                    if !st.faults.deny_locality {
                        st.access = ACCESS_ACTIVE_LOCALITY | ACCESS_VALID;
                    }
                }
                if value & ACCESS_ACTIVE_LOCALITY != 0 && value & ACCESS_REQUEST_USE == 0 {
                    // PTP `TPM_ACCESS.activeLocality`: a write of 1 relinquishes an active locality
                    // AND aborts a pending `requestUse`. Both are modelled here, because the driver
                    // is entitled to rely on one write covering both and does.
                    st.access = 0; // relinquished
                    st.pending_request = false; // request withdrawn
                }
            }
            REG_STS => {
                if value & STS_COMMAND_READY != 0 && !st.faults.never_ready {
                    st.command_ready = true;
                    st.data_avail = false;
                    st.cmd.clear();
                    st.resp.clear();
                    st.resp_at = 0;
                }
                if value & STS_GO != 0 {
                    st.execute();
                }
            }
            REG_DATA_FIFO => {
                st.note_move(1);
                st.cmd.push(value);
            }
            _ => {}
        }
    }

    fn read32(&self, off: usize) -> u32 {
        let mut st = self.st.borrow_mut();
        match off {
            // `TPM_DID_VID` is vendor in the low half and device in the high half. The device id
            // is 0x0000 for this fixture, so it contributes nothing and is NOT written as a shifted
            // zero: `| (0x0000 << 16)` reads as documentation and is an identity operation clippy
            // correctly refuses. The layout is stated in the comment instead of in dead arithmetic.
            REG_DID_VID => 0x0FFF_0000 | 0x0000_1014,
            REG_STS => {
                // Reading STS re-grants a burst allowance; that is exactly the contract the driver
                // must respect and the simulator measures against.
                let empty_fifo = st.data_avail && st.resp_at >= st.resp.len();
                let burst = if st.faults.burst_stall || empty_fifo { 0 } else { st.burst_size };
                st.burst = burst;
                st.moved = 0;
                let mut flags = 0u8;
                if st.command_ready {
                    flags |= STS_COMMAND_READY;
                }
                if st.data_avail {
                    flags |= STS_DATA_AVAIL;
                }
                if st.expect() {
                    flags |= STS_EXPECT;
                }
                flags |= STS_VALID;
                (flags as u32) | ((burst as u32) << 8)
            }
            _ => 0,
        }
    }

    fn delay_us(&self, _us: u32) {}
}

/// Timeouts scaled down so a failing-path test is not 20,000 iterations of nothing.
fn quick() -> Timeouts {
    Timeouts { ready_us: 1_000, burst_us: 1_000, response_us: 1_000, poll_us: 100 }
}

fn no_violations(t: &Tis<Sim>) {
    let v = &t.bus.st.borrow().violations;
    assert!(v.is_empty(), "the simulator caught the driver breaking the protocol: {v:?}");
}

// ═══ the driver does the right thing ══════════════════════════════════════════════════════════════

#[test]
fn probe_reads_the_vendor_id() {
    let t = Tis::new(Sim::new(), quick());
    let id = t.probe().expect("a decoding bus must probe");
    assert_eq!(id.revision, 0x01);
}

#[test]
fn a_floating_bus_is_not_a_tpm() {
    struct Floating;
    impl TisBus for Floating {
        fn read8(&self, _: usize) -> u8 {
            0xFF
        }
        fn write8(&self, _: usize, _: u8) {}
        fn read32(&self, _: usize) -> u32 {
            0xFFFF_FFFF
        }
        fn delay_us(&self, _: u32) {}
    }
    let t = Tis::new(Floating, quick());
    assert_eq!(t.probe(), Err(TpmError::NoDevice));

    struct Dead;
    impl TisBus for Dead {
        fn read8(&self, _: usize) -> u8 {
            0
        }
        fn write8(&self, _: usize, _: u8) {}
        fn read32(&self, _: usize) -> u32 {
            0
        }
        fn delay_us(&self, _: u32) {}
    }
    assert_eq!(Tis::new(Dead, quick()).probe(), Err(TpmError::NoDevice));
}

#[test]
fn pcr_extend_marshals_a_spec_shaped_command_and_respects_burst_count() {
    let t = Tis::new(Sim::new(), quick());
    let digest = [0xABu8; SHA512_LEN];
    t.pcr_extend(7, &digest).expect("extend must succeed against a healthy part");
    no_violations(&t);

    let st = t.bus.st.borrow();
    assert_eq!(st.extended, vec![(7, digest)]);
}

#[test]
fn the_command_the_driver_writes_is_byte_exact() {
    // A golden vector. TPM2_PCR_Extend of PCR 7 with a SHA-512 digest of 0xAB:
    //   8002                       TPM_ST_SESSIONS
    //   00000061                   commandSize = 10 + 4 + 4 + 9 + 4 + 2 + 64 = 97
    //
    //   (This line first read "= 93", which is what the sum comes to if you forget that
    //   authorizationSize is itself a 4-byte field. The test failed against the driver, the driver
    //   was right and the hand-computed vector was wrong. Recorded because a golden vector copied
    //   from the implementation it is checking would not have caught anything.)
    //   00000182                   TPM2_PCR_Extend
    //   00000007                   pcrHandle = PCR 7
    //   00000009                   authorizationSize
    //   40000009 0000 00 0000      TPM_RS_PW, empty nonce, no attributes, empty hmac
    //   00000001                   TPML_DIGEST_VALUES count
    //   000D                       TPM_ALG_SHA512
    //   AB * 64
    let t = Tis::new(Sim::new(), quick());
    t.pcr_extend(7, &[0xABu8; SHA512_LEN]).unwrap();
    let st = t.bus.st.borrow();
    let cmd = &st.last_cmd;
    assert_eq!(cmd.len(), 97, "commandSize and the bytes actually sent must agree");
    assert_eq!(&cmd[0..2], &[0x80, 0x02]);
    assert_eq!(&cmd[2..6], &[0x00, 0x00, 0x00, 0x61]);
    assert_eq!(&cmd[6..10], &[0x00, 0x00, 0x01, 0x82]);
    assert_eq!(&cmd[10..14], &[0x00, 0x00, 0x00, 0x07]);
    assert_eq!(&cmd[14..18], &[0x00, 0x00, 0x00, 0x09]);
    assert_eq!(&cmd[18..22], &[0x40, 0x00, 0x00, 0x09]);
    assert_eq!(&cmd[22..27], &[0x00, 0x00, 0x00, 0x00, 0x00]);
    assert_eq!(&cmd[27..31], &[0x00, 0x00, 0x00, 0x01]);
    assert_eq!(&cmd[31..33], &[0x00, 0x0D]);
    assert!(cmd[33..].iter().all(|&b| b == 0xAB));
}

#[test]
fn pcr_read_round_trips_a_sha512_digest() {
    let mut want = [0u8; SHA512_LEN];
    for (i, b) in want.iter_mut().enumerate() {
        *b = i as u8;
    }
    let t = Tis::new(Sim::new().pcr_value(want), quick());
    assert_eq!(t.pcr_read_sha512(11).unwrap(), want);
    no_violations(&t);
}

#[test]
fn pcr_banks_reports_what_the_part_implements() {
    let t = Tis::new(Sim::new(), quick());
    let b = t.pcr_banks().unwrap();
    assert!(b.has_sha512() && b.sha256 && b.sha1);
    assert_eq!(b.unrecognised, 0);
    no_violations(&t);
}

// ═══ the driver refuses ═══════════════════════════════════════════════════════════════════════════

/// THE CRYPTO-FLOOR REFUSAL. A part with SHA-1 + SHA-256 only cannot carry this project's chain, and
/// the code makes that a decision rather than a silent downgrade.
#[test]
fn a_part_without_a_sha512_bank_is_refused_not_downgraded() {
    let t = Tis::new(
        Sim::new().banks(vec![(ALG_SHA1, true), (ALG_SHA256, true)]),
        quick(),
    );
    assert!(!t.pcr_banks().unwrap().has_sha512());
    assert_eq!(t.pcr_extend_checked(0, &[0u8; SHA512_LEN]), Err(TpmError::NoSha512Bank));
    // and nothing was extended.
    assert!(t.bus.st.borrow().extended.is_empty());
}

/// A bank the TPM lists but has allocated no PCRs to cannot record anything, so it is ABSENT.
#[test]
fn a_sha512_bank_with_no_pcrs_allocated_does_not_count() {
    let t = Tis::new(Sim::new().banks(vec![(ALG_SHA512, false)]), quick());
    assert!(!t.pcr_banks().unwrap().has_sha512());
}

#[test]
fn an_unknown_bank_is_counted_not_ignored() {
    let t = Tis::new(Sim::new().banks(vec![(0x0027, true), (ALG_SHA512, true)]), quick());
    let b = t.pcr_banks().unwrap();
    assert_eq!(b.unrecognised, 1, "a bank we cannot name must still be visible");
    assert!(b.has_sha512());
}

#[test]
fn a_short_digest_is_refused_before_any_bus_traffic() {
    let t = Tis::new(Sim::new(), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; 32]), Err(TpmError::DigestLength(32)));
    assert!(t.bus.st.borrow().cmd.is_empty(), "nothing may reach the FIFO");
}

#[test]
fn a_pcr_index_past_23_is_refused() {
    let t = Tis::new(Sim::new(), quick());
    assert_eq!(t.pcr_extend(24, &[0u8; SHA512_LEN]), Err(TpmError::BadPcrIndex(24)));
    assert_eq!(t.pcr_read_sha512(99), Err(TpmError::BadPcrIndex(99)));
}

#[test]
fn locality_never_granted_is_a_named_refusal() {
    let t = Tis::new(Sim::new().faults(Faults { deny_locality: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::LocalityDenied));
}

/// **A DENIED REQUEST IS STILL A REQUEST, AND IT MUST BE WITHDRAWN.** (2026-08-31)
///
/// Drives the PUBLIC entry point — `pcr_extend` → `transact` → `request_locality` — because the
/// defect lived in the relationship between them: `transact`'s comment promised the locality was
/// released "on EVERY path, including the error paths" while sitting UNDER a `?` that skipped it.
///
/// The assertion is on `pending_request` and not on `access`, and that distinction is the reason
/// the bug survived a suite that already contained
/// `no_response_is_a_timeout_and_the_locality_is_still_released`. Under `deny_locality` the grant
/// never happens, so `access` is 0 whether the driver cleans up or leaks — **that assertion could
/// not have failed here.** The outstanding CLAIM is the thing that can.
#[test]
fn a_denied_locality_request_is_withdrawn_not_left_standing() {
    let t = Tis::new(Sim::new().faults(Faults { deny_locality: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::LocalityDenied));
    let st = t.bus.st.borrow();
    assert!(
        !st.pending_request,
        "the driver returned LocalityDenied with a `requestUse` still outstanding. The arbiter \
         will grant locality 0 to a caller that has already returned, nothing will ever relinquish \
         it, and every later measurement on this platform is denied"
    );
    assert_eq!(st.access, 0, "and nothing may be left holding the locality either");
}

/// The same discipline on the paths that DID reach the release, so this proof is not a special case
/// for one error: a success and a mid-transaction timeout must both end with no claim outstanding.
#[test]
fn every_transaction_ends_with_no_claim_on_the_arbiter() {
    let ok = Tis::new(Sim::new(), quick());
    ok.pcr_extend(0, &[0xAB; SHA512_LEN]).expect("the happy path must complete");
    assert!(!ok.bus.st.borrow().pending_request, "a completed transaction must leave no claim");

    let slow = Tis::new(Sim::new().faults(Faults { no_data_avail: true, ..Default::default() }), quick());
    assert_eq!(slow.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::Timeout));
    assert!(!slow.bus.st.borrow().pending_request, "a timeout must leave no claim either");
}

/// **THE PLATFORM CONSEQUENCE, MODELLED: one abandoned claim wedges everyone else, forever.**
///
/// The two tests above check the driver's own register traffic. This one checks the thing that
/// traffic is FOR, against an arbiter that behaves the way TCG specifies one does: requests queue,
/// a grant goes to the head of the queue, and a locality stays granted until its holder writes
/// `activeLocality`. Nothing here inspects the driver's internals.
///
/// `slow` times out because the arbiter needs more polls than its timeout allows. What happens to
/// the NEXT agent depends entirely on whether `slow` withdrew:
///
///   * withdrew → the queue is empty, `other` is granted;
///   * did not → the arbiter grants to `slow`, which has already returned and will never
///     relinquish, and `other` — and every agent after it — is denied for the life of the platform.
///
/// It calls `request_locality` directly rather than `transact` on purpose: it is proving a property
/// of the ARBITRATION, and a full command exchange would add three more failure modes that could
/// mask the one under test. The public-entry-point proof is
/// `a_denied_locality_request_is_withdrawn_not_left_standing` above; this is the consequence, and
/// the two are deliberately not the same test.
#[test]
fn an_abandoned_request_wedges_the_next_agent_out_of_the_tpm() {
    /// Localities sharing one arbiter, as they do on a real part.
    struct Arbiter {
        /// Who holds the locality, if anyone.
        owner: Option<u8>,
        /// Outstanding `requestUse` claims, oldest first.
        queue: Vec<u8>,
        /// Polls the arbiter takes to service its queue. Set above `slow`'s timeout budget and
        /// below `other`'s, so the FIRST agent necessarily times out and the second need not.
        polls_before_grant: u32,
        polled: u32,
    }

    impl Arbiter {
        fn service(&mut self) {
            self.polled += 1;
            if self.owner.is_none() && self.polled >= self.polls_before_grant && !self.queue.is_empty()
            {
                self.owner = Some(self.queue.remove(0));
            }
        }
    }

    struct Agent<'a> {
        id: u8,
        arb: &'a RefCell<Arbiter>,
    }

    impl TisBus for Agent<'_> {
        fn read8(&self, off: usize) -> u8 {
            if off != REG_ACCESS {
                return 0;
            }
            let mut a = self.arb.borrow_mut();
            a.service();
            if a.owner == Some(self.id) {
                ACCESS_ACTIVE_LOCALITY | ACCESS_VALID
            } else {
                ACCESS_VALID
            }
        }
        fn write8(&self, off: usize, value: u8) {
            if off != REG_ACCESS {
                return;
            }
            let mut a = self.arb.borrow_mut();
            if value & ACCESS_REQUEST_USE != 0 && !a.queue.contains(&self.id) && a.owner != Some(self.id)
            {
                a.queue.push(self.id);
            }
            if value & ACCESS_ACTIVE_LOCALITY != 0 && value & ACCESS_REQUEST_USE == 0 {
                if a.owner == Some(self.id) {
                    a.owner = None;
                }
                a.queue.retain(|&q| q != self.id);
            }
        }
        fn read32(&self, _: usize) -> u32 {
            0
        }
        fn delay_us(&self, _: u32) {}
    }

    let arb = RefCell::new(Arbiter { owner: None, queue: Vec::new(), polls_before_grant: 40, polled: 0 });

    // 100 us of budget at 100 us per poll = ONE poll. The arbiter needs 40. `slow` cannot win.
    let slow = Tis::new(
        Agent { id: 0, arb: &arb },
        Timeouts { ready_us: 100, burst_us: 100, response_us: 100, poll_us: 100 },
    );
    assert_eq!(slow.request_locality(), Err(TpmError::LocalityDenied));

    // A generous budget: 100 polls, against an arbiter that services in 40. The ONLY thing that can
    // deny this agent is a claim `slow` left behind.
    let other = Tis::new(
        Agent { id: 1, arb: &arb },
        Timeouts { ready_us: 10_000, burst_us: 10_000, response_us: 10_000, poll_us: 100 },
    );
    assert_eq!(
        other.request_locality(),
        Ok(()),
        "the next agent was denied the TPM because a previous one timed out without withdrawing \
         its `requestUse`. That is a wedged platform, not a failed transaction"
    );
    other.release_locality();
}

#[test]
fn command_ready_never_asserting_is_a_named_refusal() {
    let t = Tis::new(Sim::new().faults(Faults { never_ready: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::NotReady));
}

#[test]
fn a_burst_count_stuck_at_zero_is_a_named_refusal() {
    let t = Tis::new(Sim::new().faults(Faults { burst_stall: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::BurstStalled));
}

#[test]
fn no_response_is_a_timeout_and_the_locality_is_still_released() {
    let t = Tis::new(Sim::new().faults(Faults { no_data_avail: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::Timeout));
    assert_eq!(t.bus.st.borrow().access, 0, "a timeout must not leave locality 0 held");
}

#[test]
fn expect_still_set_after_the_last_byte_is_a_violation() {
    let t = Tis::new(Sim::new().faults(Faults { expect_extra: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::ExpectViolation));
}

#[test]
fn expect_cleared_before_the_last_byte_is_a_violation() {
    let t = Tis::new(Sim::new().faults(Faults { expect_early: true, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::ExpectViolation));
}

/// A TPM that RAN the command and said no is not a transport failure and must not read as success.
#[test]
fn a_non_zero_response_code_is_surfaced_verbatim() {
    let t = Tis::new(Sim::new().faults(Faults { rc: 0x0000_012B, ..Default::default() }), quick());
    assert_eq!(t.pcr_extend(0, &[0u8; SHA512_LEN]), Err(TpmError::TpmRc(0x0000_012B)));
}

/// A response header that declares more than the FIFO can deliver.
///
/// This is NOT a parse failure and asserting that it were would be asserting something false: the
/// TPM simply stops having bytes, `burstCount` goes to zero, and the transport says so. The value of
/// the test is that the driver WAITS and then names it, rather than reading zeroes forever — which
/// is precisely what it did against the first, too-polite version of this simulator, producing an
/// all-zero digest and calling it a successful measurement.
#[test]
fn a_header_that_lies_about_the_length_stalls_the_fifo_and_is_named() {
    let t = Tis::new(
        Sim::new().faults(Faults { truncate_body: 40, ..Default::default() }),
        quick(),
    );
    assert_eq!(t.pcr_read_sha512(0), Err(TpmError::BurstStalled));
}

/// A response that is honest about its length and short in its STRUCTURE. The transport behaves
/// perfectly; only the parser can catch this, and it must refuse rather than read adjacent bytes.
#[test]
fn a_structurally_short_response_is_truncation_not_a_panic() {
    let t = Tis::new(
        Sim::new().faults(Faults { short_structure: true, ..Default::default() }),
        quick(),
    );
    assert_eq!(t.pcr_read_sha512(0), Err(TpmError::TruncatedResponse));
    no_violations(&t);
}

#[test]
fn a_response_larger_than_the_buffer_is_refused_by_name() {
    // A minimal compliant bus: it drives `Expect` from the declared command size, exactly as the
    // real part must, so the driver reaches the buffer check instead of tripping on the protocol.
    struct Tiny {
        written: core::cell::Cell<usize>,
    }
    impl TisBus for Tiny {
        fn read8(&self, off: usize) -> u8 {
            if off == REG_ACCESS {
                ACCESS_ACTIVE_LOCALITY | ACCESS_VALID
            } else {
                0
            }
        }
        fn write8(&self, off: usize, _: u8) {
            if off == REG_DATA_FIFO {
                self.written.set(self.written.get() + 1);
            }
        }
        fn read32(&self, off: usize) -> u32 {
            if off == REG_STS {
                let mut f = STS_COMMAND_READY | STS_VALID | STS_DATA_AVAIL;
                if self.written.get() < 10 {
                    f |= STS_EXPECT;
                }
                (f as u32) | (64 << 8)
            } else {
                0
            }
        }
        fn delay_us(&self, _: u32) {}
    }
    let t = Tis::new(Tiny { written: core::cell::Cell::new(0) }, quick());
    let mut small = [0u8; 4];
    let r = t.transact(&[0x80, 0x01, 0, 0, 0, 10, 0, 0, 0, 0], &mut small);
    assert_eq!(r, Err(TpmError::ResponseTooLarge { declared: HEADER_LEN, capacity: 4 }));
}

/// The writer is sticky-overflow, so an over-long command becomes EMPTY rather than truncated — and
/// an empty command is refused instead of being half-parsed by a TPM.
#[test]
fn an_overlong_command_becomes_empty_not_truncated() {
    let mut buf = [0u8; 12];
    let mut w = Writer::new(&mut buf);
    w.u16(1);
    w.u32(0);
    w.u32(2);
    w.u32(0xDEAD_BEEF); // does not fit
    assert_eq!(w.finish_with_size(), 0);
}

// ═══ PROBES — what was planted, what turned red, RUN not asserted ═════════════════════════════════
//
// Recorded because "a check you did not make fail is not a check". Each probe below was applied to
// `lib.rs`, `cargo test -p synthyrion_tpm` was RUN, and the file was restored; the results are the actual
// output, not the expected output. Baseline before and after: 22 passed, 0 failed.
//
//   1. `Tis::probe`: `if did_vid == 0xFFFF_FFFF || did_vid == 0` -> `if false`
//        => a_floating_bus_is_not_a_tpm FAILED (21 passed, 1 failed)
//
//   2. FIFO write: `let n = burst.min(body.len() - sent)` -> `let n = body.len() - sent`
//        => FOUR tests FAILED, all on the simulator's own overrun assertion at tests.rs:315:
//           pcr_extend_marshals_a_spec_shaped_command_and_respects_burst_count,
//           pcr_read_round_trips_a_sha512_digest, pcr_banks_reports_what_the_part_implements,
//           a_structurally_short_response_is_truncation_not_a_panic
//        The blast radius is the finding: ignoring `burstCount` breaks every command, which is why a
//        simulator that tolerated it would have been worse than no simulator at all.
//
//   3. the post-last-byte `Expect` check deleted
//        => expect_still_set_after_the_last_byte_is_a_violation FAILED (21 passed, 1 failed)
//
//   4. `if rc != 0` -> `if false`
//        => a_non_zero_response_code_is_surfaced_verbatim FAILED (21 passed, 1 failed)
//
//   5. `Reader::take`'s `if end > self.buf.len()` bounds check deleted
//        => a_structurally_short_response_is_truncation_not_a_panic PANICKED at lib.rs:655 (a slice
//           range panic) instead of returning TruncatedResponse. In a `no_std` kernel that panic is
//           the whole box, not a failed measurement.
//
//   6. `pcr_extend_checked`'s `has_sha512` gate deleted
//        => a_part_without_a_sha512_bank_is_refused_not_downgraded FAILED (21 passed, 1 failed) —
//           i.e. without the gate the driver silently extends into a part that has no SHA-512 bank.
//
// WHAT NO PROBE HERE CAN REACH: `synthyrion_hal::tpm`'s three MMIO accessors. They are not exercised by
// anything in this tree and cannot be on this machine — it boots legacy firmware and `measured_boot`
// records `chain 0/3, legacy firmware`. The procedure that WOULD exercise them is in the crate doc.
