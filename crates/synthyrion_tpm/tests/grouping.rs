// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it. `forbid` — unlike `deny` — cannot be lifted by an inner
// `#[allow(unsafe_code)]`.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING for `synthyrion_tpm`: **the TIS state machine driven as one circuit, against a
//! SECOND simulator written independently of the one in `src/tests.rs`.**
//!
//! # Why a second simulator rather than a reuse
//!
//! `src/tests.rs`'s `Sim` is `#[cfg(test)]` and unreachable from an integration target, which is a
//! constraint that turns out to be the point. A driver checked only against the simulator that
//! grew up beside it is checked against its own assumptions: every register offset, every bit
//! position and every handshake ordering is agreed by construction. This file's simulator is
//! written from the TCG PC Client Platform TPM Profile's register map — `TPM_ACCESS` at `0x00`,
//! `TPM_STS` at `0x18` with `burstCount` in bits 8..23, `TPM_DATA_FIFO` at `0x24` — which are
//! facts, not somebody's expression, and it is deliberately shaped differently: it decides
//! `Expect` from the `commandSize` field it parses out of the bytes it has received, rather than
//! from a script. **Two independent answers, failing on disagreement.**
//!
//! # What this file asks that thirty per-fault unit tests cannot
//!
//! * **P1 — IS THE LOCALITY RELEASED ON *EVERY* EXIT?** `src/tests.rs` asserts it on exactly one
//!   path (`no_response_is_a_timeout_and_the_locality_is_still_released`). P1 asks it of all of
//!   them at once. 🚨 **It found the one that does not — see the finding.**
//! * **P2 — DOES THE DRIVER RECOVER?** Every existing fault test ends at the error. None asks
//!   whether the interface is still usable afterwards. On a shared TIS window that is the question
//!   that decides whether one failed measurement costs one measurement or the whole boot.
//! * **P3 — DOES THE `burstCount` DISCIPLINE HOLD AT EVERY BURST WIDTH?** The unit tests drive one
//!   width. P3 sweeps 1..=80 against a simulator that treats an over-run as a violation, so the
//!   FIFO-overrun bug is checked at the widths where an off-by-one lives rather than at one
//!   comfortable value.
//! * **P4 — IS THE REFUSAL VOCABULARY INJECTIVE?** `TpmError` is documented as a closed enum with
//!   no catch-all "so a new failure mode cannot be silently folded into an existing one." P4 drives
//!   every bus-level fault and requires the variants to be pairwise distinct — the property that
//!   claim is actually about, which no per-fault test can state.
//!
//! # ✅ FINDING — P1: **FIXED 2026-08-31 (lane MC).** THE ONE EXIT THAT DID NOT RELEASE WAS THE ONE
//! WHERE THE DRIVER HAD ALREADY ASKED FOR THE LOCALITY
//!
//! **The account below is kept in the past tense rather than deleted, because the reasoning is the
//! reason the fix has the shape it has.** What landed:
//! [`synthyrion_tpm::Tis::request_locality`] now issues the relinquish write itself, on its own timeout
//! path, before returning `LocalityDenied` — NOT `self.release_locality()` bolted onto `transact`.
//! The `?` in `transact` is still above the release and always will be; a caller handed an `Err`
//! has no way to know a claim was left standing, so the claim has to be withdrawn by the function
//! that made it. `p1`'s leaking set is now EMPTY, and `p1` asserts that on every cell.
//!
//! **THE BLAST RADIUS, MEASURED BEFORE THE CHANGE (as of `9b6747a8`, a floor and not a timestamp).**
//! The caution in the original report — *"a behaviour change in a driver crate `boot_uefi`
//! reaches"* — was right to raise and turned out to be narrower than it reads:
//! `Tis::transact`, `Tis::pcr_extend`, `Tis::pcr_read_sha512`, `Tis::pcr_banks`, `Tis::probe` and
//! `Tis::new` have **NO caller anywhere in the tree outside `synthyrion_tpm` itself**. What `boot_uefi`
//! reaches is the *bus*, not the driver: `boot_uefi::probe_tpm_locality` →
//! `synthyrion_hal::record_locality`, whose entire body is two `bus.read32` calls (`TPM_DID_VID`,
//! `TPM_INTERFACE_ID`). It never touches `TPM_ACCESS`, never requests a locality and never enters
//! the TIS state machine, so **no register write on the changed path is reachable from
//! `boot_uefi`** — one of the seven declared-unsafe crates, which is why this was checked before
//! the edit and not after. The change is one extra `write8(TPM_ACCESS, activeLocality)` on the
//! timeout path; every caller still sees the same `Err(TpmError::LocalityDenied)`.
//!
//! ---
//!
//! ## The original report, verbatim
//!
//! `Tis::transact` carries this comment, immediately above the release:
//!
//! > *"Return the TPM to `commandReady` and give the locality back on **EVERY** path, including the
//! > error paths. A driver that leaves locality 0 held after a timeout has not failed, it has taken
//! > the TPM away from everything else on the platform."*
//!
//! **The comment sits below a `?` that skips it.** The first statement of `transact` is
//! `self.request_locality()?;` — and `request_locality` opens by writing `requestUse` to
//! `TPM_ACCESS` and then polls. When it times out, `transact` returns `Err(LocalityDenied)`
//! immediately, and the release two lines further down never runs. **The `requestUse` write has
//! been issued and is never withdrawn.**
//!
//! Per the PTP, `requestUse` is a standing claim: the TPM grants it when the current owner releases.
//! A driver that asserts it, gives up after 2 s and walks away leaves a claim the TPM will honour
//! to nobody. On a platform where firmware or another locality holds the interface for longer than
//! `ready_us` — the exact case this timeout exists for — locality 0 is then granted to a driver
//! that is no longer there, and every later measurement sees `LocalityDenied` forever. That is the
//! failure the comment describes, on the path the comment does not cover.
//!
//! `p1` drives it: after `LocalityDenied`, `requestUse` has been written and no release write has
//! been issued, while on all six other fault paths a release write has. ⚠ **The fix is one line —
//! `self.release_locality()` on the `LocalityDenied` arm — but it is a behaviour change in a
//! driver crate `boot_uefi` reaches, so this lane REPORTS it rather than making it. The test is
//! written to assert what the code DOES; when the line lands, `p1` fails and says so.**
//!
//! ⬆ **END OF THE ORIGINAL REPORT.** It did exactly what it said: the line landed, `p1` failed, and
//! its failure message named which of the two possible movements had happened. **A test that
//! predicts its own obsolescence and tells the next lane how to retire it is the pattern to copy.**
//!
//! # ✅ WHAT IS DEFENCE AND NOT COVERAGE
//!
//! **`p3` cannot fail through the `burstCount` path alone on the READ side.** The simulator counts
//! an over-run on writes to `TPM_DATA_FIFO`, which is where the classic TIS bug lives; on the read
//! side a driver that read past `burstCount` would simply get whatever the simulator had, and this
//! simulator — like real silicon — has no way to signal "you read too much". So `p3`'s read arm
//! measures that the RESPONSE is correct, not that the read discipline was respected. Said here
//! rather than implied by the test's name.
//!
//! **`p2` does not credit the `commandReady` write on `transact`'s exit.** Deleting it leaves every
//! recovery cell green, because `make_ready` writes `commandReady` again on the way IN. The two are
//! complementary and neither is individually falsifiable from here; what `p2` measures is the
//! outcome — the interface is usable again — and the exit write's real value is for whatever
//! touches the TIS window NEXT, which by definition is not this driver and not this test.
//!
//! # ⚠ PLANT LEDGER — 6 of 7 caught, and the one that is not is named above
//!
//! `p1` ← the fix landing on the `LocalityDenied` arm / the exit release removed / a folded
//! response code / `make_ready` accepting an unread status. `p2` ← `burstCount` ignored / a folded
//! response code / `make_ready` accepting an unread status. `p3` ← `burstCount` ignored.
//! `p4` ← a folded response code / a caller fault reaching the bus / `make_ready` accepting an
//! unread status. **Not caught:** the exit `commandReady` write, for the reason directly above.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use synthyrion_tpm::{Timeouts, Tis, TisBus, TpmError, HEADER_LEN, SHA512_LEN};

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// A SECOND TIS SIMULATOR — written from the PTP register map, not from `src/tests.rs`
// ─────────────────────────────────────────────────────────────────────────────────────────────────

// TCG PC Client PTP, TPM_ACCESS / TPM_STS / TPM_DATA_FIFO offsets within a locality window. These
// are restated from the specification rather than imported, so the driver and the simulator do not
// share one transcription — a shared constant cannot disagree with itself.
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

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Faults {
    deny_locality: bool,
    never_ready: bool,
    burst_zero: bool,
    no_data_avail: bool,
    /// The TPM keeps asking for more after the last byte.
    expect_stuck: bool,
    /// The TPM stops asking one byte early.
    expect_early: bool,
    /// Non-zero `responseCode`.
    rc: u32,
    /// Declare a response size the TPM will not deliver / that is nonsense.
    lie_size: Option<u32>,
}

struct State {
    faults: Faults,
    burst: u16,
    /// Every value ever written to `TPM_ACCESS`, in order. This is the locality ledger.
    access_writes: Vec<u8>,
    requested: bool,
    granted: bool,
    ready: bool,
    cmd: Vec<u8>,
    /// The command as it stood when `tpmGo` was written. `cmd` itself is cleared when the
    /// driver returns the TPM to `commandReady`, which it correctly does on the way out — so an
    /// assertion made after a SUCCESSFUL transaction has to look at this, not at `cmd`.
    executed: Vec<u8>,
    out: VecDeque<u8>,
    /// Bytes written to the FIFO since the last `TPM_STS` read, and the burst that read reported.
    since_burst_read: u16,
    allowed_by_last_read: u16,
    /// Set if the driver ever pushed more bytes than the burst it had just been told.
    overrun: bool,
}

#[derive(Clone)]
struct Sim(Rc<RefCell<State>>);

impl Sim {
    fn new(faults: Faults, burst: u16) -> Self {
        Sim(Rc::new(RefCell::new(State {
            faults,
            burst,
            access_writes: Vec::new(),
            requested: false,
            granted: false,
            ready: false,
            cmd: Vec::new(),
            executed: Vec::new(),
            out: VecDeque::new(),
            since_burst_read: 0,
            allowed_by_last_read: 0,
            overrun: false,
        })))
    }

    /// The command size the TPM has parsed out of what it has received so far, if it has the field.
    fn declared_of(cmd: &[u8]) -> Option<usize> {
        (cmd.len() >= 6).then(|| u32::from_be_bytes([cmd[2], cmd[3], cmd[4], cmd[5]]) as usize)
    }

    fn declared(s: &State) -> Option<usize> {
        Self::declared_of(&s.cmd)
    }

    /// `Expect` — "the TPM wants more data". Decided from the parsed `commandSize`, which is a
    /// different mechanism from a script and is why this simulator can disagree with the other one.
    fn expect(s: &State) -> bool {
        if s.faults.expect_stuck {
            return true;
        }
        match Self::declared(s) {
            None => true,
            Some(d) if s.faults.expect_early => s.cmd.len() + 1 < d,
            Some(d) => s.cmd.len() < d,
        }
    }

    fn execute(s: &mut State) {
        s.executed = s.cmd.clone();
        let rc = s.faults.rc;
        let body_len = 0usize;
        let real = (HEADER_LEN + body_len) as u32;
        let declared = s.faults.lie_size.unwrap_or(real);
        let mut r = Vec::new();
        r.extend_from_slice(&0x8002u16.to_be_bytes());
        r.extend_from_slice(&declared.to_be_bytes());
        r.extend_from_slice(&rc.to_be_bytes());
        s.out = r.into_iter().collect();
    }
}

impl TisBus for Sim {
    fn read8(&self, off: usize) -> u8 {
        let s = self.0.borrow();
        match off {
            ACCESS => {
                let mut v = A_VALID;
                if s.granted && !s.faults.deny_locality {
                    v |= A_ACTIVE_LOCALITY;
                }
                v
            }
            FIFO => {
                drop(s);
                self.0.borrow_mut().out.pop_front().unwrap_or(0)
            }
            RID => 0x01,
            _ => 0,
        }
    }

    fn write8(&self, off: usize, value: u8) {
        let mut s = self.0.borrow_mut();
        match off {
            ACCESS => {
                s.access_writes.push(value);
                if value & A_REQUEST_USE != 0 {
                    s.requested = true;
                    s.granted = true;
                }
                if value & A_ACTIVE_LOCALITY != 0 {
                    s.granted = false;
                    s.requested = false;
                }
            }
            STS => {
                if value & S_COMMAND_READY != 0 {
                    s.ready = true;
                    s.cmd.clear();
                    s.out.clear();
                }
                if value & S_GO != 0 {
                    Sim::execute(&mut s);
                }
            }
            FIFO => {
                s.since_burst_read += 1;
                if s.since_burst_read > s.allowed_by_last_read {
                    s.overrun = true;
                }
                s.cmd.push(value);
            }
            _ => {}
        }
    }

    fn read32(&self, off: usize) -> u32 {
        let mut s = self.0.borrow_mut();
        match off {
            STS => {
                let mut flags = S_VALID;
                if s.ready && !s.faults.never_ready {
                    flags |= S_COMMAND_READY;
                }
                if Sim::expect(&s) {
                    flags |= S_EXPECT;
                }
                if !s.out.is_empty() && !s.faults.no_data_avail {
                    flags |= S_DATA_AVAIL;
                }
                let burst = if s.faults.burst_zero { 0 } else { s.burst };
                s.since_burst_read = 0;
                s.allowed_by_last_read = burst;
                u32::from(flags) | (u32::from(burst) << 8)
            }
            DID_VID => 0x0000_1014,
            _ => 0,
        }
    }

    fn delay_us(&self, _us: u32) {}
}

fn quick() -> Timeouts {
    Timeouts { ready_us: 400, burst_us: 400, response_us: 400, poll_us: 100 }
}

/// Every bus-level fault, named. `None` is the honest TPM and is in the list on purpose: a sweep
/// with no passing cell proves nothing.
fn faults() -> Vec<(&'static str, Faults, Option<TpmError>)> {
    vec![
        ("honest", Faults::default(), None),
        ("deny_locality", Faults { deny_locality: true, ..Default::default() }, Some(TpmError::LocalityDenied)),
        ("never_ready", Faults { never_ready: true, ..Default::default() }, Some(TpmError::NotReady)),
        ("burst_zero", Faults { burst_zero: true, ..Default::default() }, Some(TpmError::BurstStalled)),
        ("no_data_avail", Faults { no_data_avail: true, ..Default::default() }, Some(TpmError::Timeout)),
        ("expect_stuck", Faults { expect_stuck: true, ..Default::default() }, Some(TpmError::ExpectViolation)),
        ("expect_early", Faults { expect_early: true, ..Default::default() }, Some(TpmError::ExpectViolation)),
        ("rc_nonzero", Faults { rc: 0x0000_0101, ..Default::default() }, Some(TpmError::TpmRc(0x0000_0101))),
        ("size_below_header", Faults { lie_size: Some(4), ..Default::default() }, Some(TpmError::MalformedResponse)),
    ]
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P1 — the locality ledger across every exit
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// **CLOSED 2026-08-31.** This test was written as
/// `p1_every_exit_but_one_gives_the_locality_back_and_the_exception_is_the_one_that_asked_for_it`
/// and its central assertion was `leaked == ["deny_locality"]` — it PINNED the defect, and its own
/// failure message named the two ways the set could legitimately move. It has moved the way that
/// message said meant the fix landed: `request_locality` now withdraws its `requestUse` before
/// returning `LocalityDenied`, so the leaking set is EMPTY.
///
/// The name changed with the property; the old name is left in this comment so the finding it
/// carried is still findable by the string it was reported under.
#[test]
fn p1_every_exit_gives_the_locality_back_including_the_one_that_only_asked_for_it() {
    let digest = [0x5Au8; SHA512_LEN];
    let mut leaked = Vec::new();

    for (name, f, expect) in faults() {
        let sim = Sim::new(f, 32);
        let state = sim.0.clone();
        let t = Tis::new(sim, quick());
        let got = t.pcr_extend(0, &digest);

        match expect {
            None => assert_eq!(got, Ok(()), "{name}: the honest cell must SUCCEED"),
            Some(e) => assert_eq!(got, Err(e), "{name}: wrong refusal"),
        }

        let s = state.borrow();
        let requested = s.access_writes.iter().any(|v| v & A_REQUEST_USE != 0);
        let released = s.access_writes.iter().any(|v| v & A_ACTIVE_LOCALITY != 0);
        assert!(requested, "{name}: the driver never even asked for the locality");
        if !released {
            leaked.push(name);
        }
        // Whatever else happened, the TPM must not still be holding a claim for a driver that
        // returned. This is now asserted on EVERY cell, with no exception carved out for the one
        // that used to fail it.
        assert!(!s.granted, "{name}: the driver returned while still holding locality 0");
        assert!(!s.requested, "{name}: the standing requestUse survived the exit");
    }

    // ✅ THE FINDING, CLOSED. The set of exits that ask for the locality and never give it back is
    // EMPTY. `transact` returns through `self.request_locality()?`, which is still ABOVE the
    // release — the fix is that `request_locality` withdraws its own claim rather than that the `?`
    // was moved, because a caller handed an `Err` has no way to know a claim was left standing.
    assert!(
        leaked.is_empty(),
        "these exits ask for the locality and never write TPM_ACCESS.activeLocality: {leaked:?}. \
         A `requestUse` is a STANDING CLAIM — the arbiter will grant locality 0 to a driver that \
         has already returned, and every later measurement on the platform is denied"
    );

    // …and the specific cell that used to leak, asserted on its own rather than only inside the
    // sweep, so a future change to `faults()` cannot quietly drop the regression that mattered.
    let sim = Sim::new(Faults { deny_locality: true, ..Default::default() }, 32);
    let state = sim.0.clone();
    let t = Tis::new(sim, quick());
    assert_eq!(t.pcr_extend(0, &digest), Err(TpmError::LocalityDenied));
    assert!(
        !state.borrow().requested,
        "LocalityDenied returned with the requestUse still outstanding — the exact leak this test \
         was written to pin, back again"
    );
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P2 — does the interface survive its own failures?
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn p2_after_any_fault_the_same_bus_still_completes_a_measurement() {
    // Every existing fault test ends at the error. This one asks the question a boot path cares
    // about: is the TIS window still usable, or did one failed measurement cost the platform its
    // TPM? The fault is injected, observed, cleared, and the SAME simulator state is driven again.
    let digest = [0xA5u8; SHA512_LEN];

    for (name, f, expect) in faults() {
        let Some(e) = expect else { continue };
        let sim = Sim::new(f, 24);
        let state = sim.0.clone();
        {
            let t = Tis::new(sim.clone(), quick());
            assert_eq!(t.pcr_extend(3, &digest), Err(e), "{name}: setup");
        }
        // The transient clears — the firmware let go, the part woke up, the glitch passed.
        state.borrow_mut().faults = Faults::default();
        let t = Tis::new(sim, quick());
        assert_eq!(
            t.pcr_extend(3, &digest),
            Ok(()),
            "{name}: the interface did not recover — a transient cost the platform its TPM"
        );
        assert!(!state.borrow().overrun, "{name}: the recovery run overran burstCount");
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P3 — the burst discipline at every width. ⚠ The READ arm is defence — see the header.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn p3_the_driver_never_writes_more_bytes_than_the_burst_it_was_just_told_at_any_width() {
    let digest = [0x33u8; SHA512_LEN];
    let mut widths = 0usize;

    // 1 is the width where a driver that writes `burst + 1` is caught immediately; the command is
    // ~128 bytes, so widths through 80 cross the "one burst is not enough" boundary in both
    // directions and land on it exactly at least once.
    for burst in 1u16..=80 {
        let sim = Sim::new(Faults::default(), burst);
        let state = sim.0.clone();
        let t = Tis::new(sim, quick());
        assert_eq!(t.pcr_extend(1, &digest), Ok(()), "burst={burst}: the honest path must succeed");
        let s = state.borrow();
        assert!(
            !s.overrun,
            "burst={burst}: the driver pushed more bytes into TPM_DATA_FIFO than burstCount \
             allowed. On real silicon that does not fault — it silently drops bytes and the TPM \
             then rejects the command on a length check nobody can see from here."
        );
        // The whole command really did arrive, so the absence of an overrun is not the absence of
        // traffic. An empty population is a finding, never a pass.
        assert!(s.executed.len() > HEADER_LEN, "burst={burst}: nothing was written at all");
        assert_eq!(
            Sim::declared_of(&s.executed),
            Some(s.executed.len()),
            "burst={burst}: the bytes delivered and the commandSize marshalled disagree"
        );
        widths += 1;
    }
    assert_eq!(widths, 80, "the sweep did not run");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P4 — is the refusal vocabulary injective?
// ─────────────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn p4_distinct_bus_faults_never_collapse_into_one_refusal() {
    // `TpmError`'s own doc: "A closed enum with no catch-all, so a new failure mode cannot be
    // silently folded into an existing one." That is a claim about the RELATIONSHIP between faults,
    // and no per-fault test can state it — each one only checks that its own fault has A name.
    let digest = [0x77u8; SHA512_LEN];
    let mut seen: Vec<(&str, TpmError)> = Vec::new();

    for (name, f, expect) in faults() {
        let Some(_) = expect else { continue };
        let t = Tis::new(Sim::new(f, 16), quick());
        let got = t.pcr_extend(0, &digest).unwrap_err();
        if let Some((prev, _)) = seen.iter().find(|(_, e)| *e == got) {
            // `expect_stuck` and `expect_early` are the deliberate exception and the crate says so:
            // both are "the marshalled length and the TPM disagree", which is ONE operator
            // response. Anything else sharing a variant is a fold.
            let pair = [*prev, name];
            assert!(
                pair.contains(&"expect_stuck") && pair.contains(&"expect_early"),
                "{name} and {prev} both refuse as {got:?} — two different bus faults, one name"
            );
        }
        seen.push((name, got));
    }
    assert!(seen.len() >= 8, "the fault table shrank: {}", seen.len());

    // The caller-fault variants are raised BEFORE any bus traffic, which is what keeps them
    // separate from the platform-capability ones — the distinction `TpmError::DigestLength`'s own
    // doc draws against `NoSha512Bank`. Driven here against a bus that would otherwise succeed.
    let sim = Sim::new(Faults::default(), 32);
    let state = sim.0.clone();
    let t = Tis::new(sim, quick());
    assert_eq!(t.pcr_extend(0, &[0u8; 63]), Err(TpmError::DigestLength(63)));
    assert_eq!(t.pcr_extend(24, &digest), Err(TpmError::BadPcrIndex(24)));
    assert!(
        state.borrow().access_writes.is_empty(),
        "a caller fault must be refused before the driver touches TPM_ACCESS"
    );
    // …and the same bus does complete a real extend, so the silence above is a refusal and not a
    // dead simulator.
    assert_eq!(t.pcr_extend(23, &digest), Ok(()));
    assert!(!state.borrow().access_writes.is_empty());
}
