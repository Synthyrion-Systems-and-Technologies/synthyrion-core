// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — TPM 2.0 over the TIS/FIFO interface (`synthyrion_tpm`).
//!
//! # What this closes
//!
//! `synthyrion_dice` (DICE layered attestation, ML-DSA-87), `synthyrion_boot` (chain composition) and
//! `measured_boot` are all built and proven, and until this crate existed they were **anchored to
//! nothing**. `synthyrion_dice`'s own doc said it plainly: *"No code in this repository talks to it.
//! Searched, not remembered: there is no TIS driver, no CRB driver, no MMIO at `0xFED4_0000`, no
//! `EFI_TCG2_PROTOCOL` use, and no `TPM2_PCR_Extend`."* Re-checked 2026-08-15 before writing a line:
//! `grep -rniE "0xFED4|TPM2_|TIS_|EFI_TCG2|PCR_Extend"` over every `.rs` in the tree matched nothing
//! but an unrelated `enum Locality` in `synthyrion_airouter`. The claim was true.
//!
//! The consequence was two green lines and zero measured boot: `boot` PASSES while reporting
//! `chain 0/3 measured`, and `tcglog` PASSES with *"532 digests verified, secure boot enabled"* —
//! **which is the Windows host's own TPM event log and says nothing whatsoever about SYNTHYRION OS.**
//! `synthyrion_tcglog` is honest about this in its own manifest entry ("WITHOUT a TPM driver"); the trap is
//! reading the two lines together and concluding the kernel is measured. It is not.
//!
//! **CLOSED IN THE CHECKS ON 2026-08-16.** The paragraph above described the trap correctly and
//! nothing could fail on it, which is the same defect one level up. There is now a check whose whole
//! subject is this question — `synthyrion_suitectl attest` — and on this machine it returns **DID NOT
//! RUN**, which blocks. It substantiates every measurement claim before counting it (a
//! `measured_boot::` inside a Python file is a string, not a call, and `boot_chain` counted those),
//! it identifies WHOSE boot a log describes rather than trusting its path, and it measures the anchor
//! by counting constructions of `synthyrion_hal::TpmMmio::locality` outside `synthyrion_hal` — **one, since
//! V-274 on 2026-08-20: `boot_uefi::probe_tpm_locality`.** And `attest` no longer decides ROOTING
//! from that count, which is the more important half: V-275 made the count a DENOMINATOR (what this
//! tree CAN drive) and moved the answer onto a recorded reading judged by `kernel::tpm::tpm_anchor`.
//! A construction site is not a device. The recorded reading off a real OVMF boot is all-zeroes at
//! locality 0 — the window decodes and no TPM answered — so the chain is still UNROOTED, and now it
//! is unrooted because a boot LOOKED rather than because nobody did.
//! `tcglog` now leads with `HOST FIRMWARE, NOT SYNTHYRION` and runs a planted-byte self-test every pass, so
//! its clean content audit is a result rather than a silence.
//!
//! # What this crate is, and what it deliberately is not
//!
//! It is the **whole driver except the three memory accesses**. The TIS handshake, the burst-count
//! discipline, the `Expect` protocol, the timeouts, TPM 2.0 command marshalling and response parsing
//! all live here under `#![forbid(unsafe_code)]`, driven through the [`TisBus`] trait. `synthyrion_hal`
//! supplies one implementation of that trait — `read8`/`write8`/`read32` against physical
//! `0xFED4_0000` — and that is the only new `unsafe` anywhere, in the one crate that may hold it.
//!
//! The split is not tidiness. **This machine has no TPM reachable from SYNTHYRION** — it boots legacy firmware
//! and `measured_boot` records `chain 0/3, legacy firmware`. So the MMIO half CANNOT BE EXERCISED HERE
//! and nothing in this tree should pretend otherwise. What the split buys is that everything which
//! can be wrong *in a way that is not about the physical address* — every field offset, every state
//! transition, every length check, every refusal — is exercised against a simulated TPM in this
//! crate's tests, on the host, today. See [`the test module`](self#testing-without-a-tpm).
//!
//! # Testing without a TPM
//!
//! The tests implement [`TisBus`] over a register file plus a scripted TPM. That simulator is
//! ADVERSARIAL, not accommodating: it asserts that the driver never writes more bytes than the
//! current `burstCount` allows, it drives `Expect` exactly as the PTP spec requires and reports a
//! violation rather than tolerating it, and it can be told to withhold `dataAvail`, to hand back a
//! non-zero `responseCode`, or to truncate a response mid-structure. A driver that "works" by
//! ignoring `burstCount` fails here, which is the point: on real silicon that same driver would
//! overrun the FIFO and the failure would be a wedged TPM in someone's boot path.
//!
//! # What would test the hardware half, exactly
//!
//! Stated as a procedure rather than an aspiration, because the honest deliverable is "written, not
//! runnable here":
//!
//! 1. A machine whose TPM is reachable by SYNTHYRION: either UEFI boot (`boot_uefi`) on a box with a
//!    discrete TPM or Intel PTT enabled in firmware, or QEMU with `swtpm` — `-chardev socket,id=chrtpm
//!    -tpmdev emulator,id=tpm0,chardev=chrtpm -device tpm-tis,tpmdev=tpm0`. **QEMU's `tpm-tis` device
//!    presents exactly the register interface this crate drives**, so the emulator is a real test of
//!    the MMIO half and not a stand-in for it. Note that this is a NEGATIVE-CAPABLE check in a way
//!    the NIC work was not: unlike the RTL8168 (which QEMU has no model of, so `no 8168 NIC found`
//!    proved nothing), QEMU *does* model TIS, so "no TPM found" under `-device tpm-tis` would be a
//!    real finding about this code.
//! 2. Read [`TpmId`] first. A `vendor` of `0xFFFF` or `0x0000` means nothing is decoding at that
//!    address, and [`Tis::probe`] returns [`TpmError::NoDevice`] rather than proceeding — a driver
//!    that "succeeds" against a floating bus is the failure mode to design against.
//! 3. Call [`Tis::pcr_banks`] BEFORE extending anything. The project floor is SHA-512, and many
//!    TPM 2.0 parts ship SHA-1 + SHA-256 banks only. If [`PcrBanks::has_sha512`] is false, this crate
//!    REFUSES to extend ([`TpmError::NoSha512Bank`]) instead of quietly accepting a SHA-256 quote.
//!    That is the owner's decision to make, and the code makes him make it.
//! 4. Only then does `measured_boot::Quote::from_tpm` become callable honestly, and `chain 0/3`
//!    becomes a number that can move.
//!
//! # WHAT THIS MACHINE ACTUALLY HAS — measured 2026-08-16, and it changes the answer above
//!
//! The step above says "a box with a discrete TPM or Intel PTT enabled". **PTT was the wrong half of
//! that sentence, and the measurement says so.** Read without elevation, on this workstation:
//!
//! | Read | Command | Answer |
//! |---|---|---|
//! | Board / CPU | `Win32_BaseBoard`, `Win32_Processor` | ASRock **B760M-C**, **13th Gen Intel Core i5-13400F** |
//! | TPM device | `Win32_PnPEntity` | `ACPI\MSFT0101\1` — "Trusted Platform Module 2.0" |
//! | TPM vendor | **`tpmtool getdeviceinformation`** | **`INTC` / Intel**, firmware `600.18.1040.2765`, spec 1.38 |
//! | Active PCR banks | `synthyrion_tcglog` over the firmware log | **SHA-256, SHA-384, SM3-256 — NO SHA-512** |
//!
//! **`tpmtool getdeviceinformation` WORKS UNELEVATED.** `Get-Tpm` and `Win32_Tpm` return Access
//! Denied and were recorded as the whole story; they were not. That is a real correction to a
//! recorded fact, and it is how the vendor above was established rather than guessed.
//!
//! `INTC` on a 13th-gen desktop part is **Intel PTT — a FIRMWARE TPM, and firmware TPMs present the
//! CRB interface, not TIS/FIFO.** Three consequences, none of them a keyboard change:
//!
//! 1. **This driver cannot drive this machine's TPM even once every other blocker is gone.** The
//!    `synthyrion_hal` module doc already anticipated exactly this — *"A CRB part reports InterfaceType 1
//!    in `TPM_INTERFACE_ID` (offset 0x30) and will not respond to this driver — `Tis::probe` will
//!    still read a plausible `TPM_DID_VID`, so a CRB machine is a KNOWN UNHANDLED CASE and not a
//!    silent one."* It was written as a caveat about some hypothetical box. It is about THIS box.
//!    Closing it means a **second `TisBus`-shaped transport for CRB**, not a change to any logic here.
//! 2. **Even a working CRB transport would REFUSE to extend on this hardware**, and correctly: the
//!    active banks are SHA-256/SHA-384/SM3-256, `PcrBanks::has_sha512` is false, and this crate
//!    returns [`TpmError::NoSha512Bank`] rather than quietly accepting a weaker quote. The project
//!    floor is SHA-512 at the PCR and no Intel PTT part offers one. **That is the owner's decision to
//!    make** — accept SHA-384 at the PCR for this machine only, or treat a hardware root here as
//!    unreachable and anchor elsewhere — and the code makes him make it rather than deciding quietly.
//! 3. **SYNTHYRION boots legacy firmware on this box**, so it never gets a mapped, uncached window at
//!    `0xFED4_0000` in the first place. Nothing in `boot_uefi` is wired to a TPM either.
//!
//! So the honest ordering of work, and it is what `attest` prints every run:
//! **QEMU `-device tpm-tis` + `swtpm` is the ONLY path that exercises this driver today**, and it is a
//! real test rather than a stand-in because QEMU models TIS. Hardware exercise on THIS machine needs
//! either a CRB transport or a discrete TPM module in the B760M-C's TPM header. Nothing here should
//! be reported as a measured boot until one of those exists.
//!
//! `#![forbid(unsafe_code)]`, `no_std`, zero dependencies.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

// ═══ TIS / PTP REGISTER MAP ═══════════════════════════════════════════════════════════════════════
// TCG PC Client Platform TPM Profile (PTP) Specification, "FIFO Interface Locality Usage per
// Register". Offsets are from the base of a LOCALITY, and locality N is at BASE + N * 0x1000.

/// Physical base of locality 0's TIS register block. Architecturally fixed on x86.
pub const TIS_BASE: usize = 0xFED4_0000;
/// Bytes per locality window.
pub const LOCALITY_STRIDE: usize = 0x1000;

/// `TPM_ACCESS` (1 byte) — locality arbitration.
const REG_ACCESS: usize = 0x00;
/// `TPM_STS` (4 bytes, byte-addressable) — status and `burstCount`.
const REG_STS: usize = 0x18;
/// `TPM_DATA_FIFO` (1 byte) — command in, response out.
const REG_DATA_FIFO: usize = 0x24;
/// `TPM_DID_VID` (4 bytes) — device and vendor id.
const REG_DID_VID: usize = 0xF00;
/// `TPM_RID` (1 byte) — revision id.
const REG_RID: usize = 0xF04;

// TPM_ACCESS bits.
const ACCESS_REQUEST_USE: u8 = 1 << 1;
const ACCESS_ACTIVE_LOCALITY: u8 = 1 << 5;
const ACCESS_VALID: u8 = 1 << 7;

// TPM_STS bits (byte 0).
const STS_DATA_AVAIL: u8 = 1 << 4;
const STS_GO: u8 = 1 << 5;
const STS_COMMAND_READY: u8 = 1 << 6;
const STS_VALID: u8 = 1 << 7;
const STS_EXPECT: u8 = 1 << 3;

// ═══ TPM 2.0 CONSTANTS ════════════════════════════════════════════════════════════════════════════

/// `TPM_ST_NO_SESSIONS`.
const ST_NO_SESSIONS: u16 = 0x8001;
/// `TPM_ST_SESSIONS`.
const ST_SESSIONS: u16 = 0x8002;
/// `TPM_RS_PW` — the password session handle, used with an empty auth.
const RS_PW: u32 = 0x4000_0009;

const CC_PCR_EXTEND: u32 = 0x0000_0182;
const CC_PCR_READ: u32 = 0x0000_017E;
const CC_GET_CAPABILITY: u32 = 0x0000_017A;

/// `TPM_CAP_PCRS` — enumerate the implemented PCR banks.
const CAP_PCRS: u32 = 0x0000_0005;

/// `TPM_ALG_SHA512`. The ONLY algorithm this crate will extend with — see [`TpmError::NoSha512Bank`].
pub const ALG_SHA512: u16 = 0x000D;
/// `TPM_ALG_SHA256`, recognised only so [`PcrBanks`] can REPORT its presence. Never extended with.
pub const ALG_SHA256: u16 = 0x000B;
/// `TPM_ALG_SHA1`, recognised only so [`PcrBanks`] can report it.
pub const ALG_SHA1: u16 = 0x0004;

/// Bytes in a SHA-512 digest.
pub const SHA512_LEN: usize = 64;

/// TPM 2.0 command/response header length: tag(2) + size(4) + code(4).
pub const HEADER_LEN: usize = 10;

/// Largest command this crate builds: header + handle + auth area + one SHA-512 digest value.
pub const MAX_COMMAND: usize = 128;

/// Every way this driver refuses. A closed enum with no catch-all, so a new failure mode cannot be
/// silently folded into an existing one — the same discipline `synthyrion_netboot::Verdict` uses for the
/// network kexec decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TpmError {
    /// Nothing is decoding at the TIS base: `TPM_DID_VID` read back all-ones or all-zeroes. A
    /// floating bus reads 0xFFFFFFFF, and a driver that treats that as a device is a driver that
    /// reports success against absent hardware.
    NoDevice,
    /// The TPM never granted locality 0 within the timeout.
    LocalityDenied,
    /// `commandReady` never asserted.
    NotReady,
    /// The TPM never asserted `dataAvail` — no response within the timeout.
    Timeout,
    /// `burstCount` stayed zero for the whole timeout, so no byte could be moved.
    BurstStalled,
    /// The TPM asserted `Expect` after the final command byte (it wants more than `commandSize`
    /// said) or cleared it early. Either way the marshalled length and the TPM disagree.
    ExpectViolation,
    /// The response header is shorter than 10 bytes, or declares a size that is smaller than the
    /// header or larger than the caller's buffer.
    MalformedResponse,
    /// A well-formed response whose body is shorter than the structure being parsed out of it.
    TruncatedResponse,
    /// The TPM executed the command and returned a non-zero `responseCode`.
    TpmRc(u32),
    /// The caller's response buffer is too small for the response the TPM declared.
    ResponseTooLarge {
        /// Bytes the TPM declared.
        declared: usize,
        /// Bytes the caller offered.
        capacity: usize,
    },
    /// The digest handed to [`Tis::pcr_extend`] is not 64 bytes.
    ///
    /// It is a separate variant from [`NoSha512Bank`](TpmError::NoSha512Bank) on purpose: one is the
    /// caller passing the wrong thing, the other is the hardware not offering the right thing, and
    /// collapsing them would make a platform-capability finding look like a programming error.
    DigestLength(usize),
    /// The TPM implements no SHA-512 PCR bank. The project floor is SHA-512, so this crate refuses
    /// rather than falling back to SHA-256 — a fallback here would be a silent downgrade of the
    /// measured-boot chain to a strength the project has ruled out.
    NoSha512Bank,
    /// The PCR index is outside the 24 PCRs a PC Client TPM implements.
    BadPcrIndex(u32),
}

/// The bus a TPM is reached over. **This is the entire hardware surface of the driver**: three
/// accessor methods and a delay. `synthyrion_hal` implements it against physical MMIO; the tests in this
/// crate implement it against a simulator.
///
/// Offsets are relative to the base of the locality being driven — an implementation is free to fold
/// `TIS_BASE + locality * LOCALITY_STRIDE` into its own base, and `synthyrion_hal`'s does.
pub trait TisBus {
    /// Volatile 8-bit read.
    fn read8(&self, off: usize) -> u8;
    /// Volatile 8-bit write.
    fn write8(&self, off: usize, value: u8);
    /// Volatile 32-bit read. Used for `TPM_STS` (burst count) and `TPM_DID_VID`.
    fn read32(&self, off: usize) -> u32;
    /// Busy-wait. Called only between status polls; the driver never sleeps holding a locality it
    /// has not requested.
    fn delay_us(&self, us: u32);
}

/// What `TPM_DID_VID` / `TPM_RID` reported.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TpmId {
    /// TCG-assigned vendor id.
    pub vendor: u16,
    /// Vendor-assigned device id.
    pub device: u16,
    /// Revision id.
    pub revision: u8,
}

/// Which PCR banks the TPM actually implements. **A disclosure, not a score** — the SHA-1 and
/// SHA-256 fields exist so a platform that cannot meet the project floor says so out loud instead of
/// being quietly accommodated.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PcrBanks {
    /// A SHA-512 bank is implemented and has at least one PCR selected.
    pub sha512: bool,
    /// A SHA-256 bank is implemented. Reported, never used.
    pub sha256: bool,
    /// A SHA-1 bank is implemented. Reported, never used.
    pub sha1: bool,
    /// Banks whose algorithm id this crate does not recognise. Counted rather than dropped, so
    /// "we found nothing" and "we did not understand what we found" are different answers.
    pub unrecognised: u32,
}

impl PcrBanks {
    /// Whether the platform can carry a measured-boot chain at the project's crypto floor.
    pub const fn has_sha512(&self) -> bool {
        self.sha512
    }
}

/// Timeouts, in microseconds. Defaults are the PTP spec's TIMEOUT_A/B/C/D at their maxima; a real
/// part is far faster, and a part that needs longer than this is a part that is not answering.
#[derive(Debug, Clone, Copy)]
pub struct Timeouts {
    /// Waiting for `commandReady` / locality (TIMEOUT_B, 2 s).
    pub ready_us: u32,
    /// Waiting for `burstCount` to become non-zero (TIMEOUT_A, 750 ms).
    pub burst_us: u32,
    /// Waiting for `dataAvail` after `tpmGo` (TIMEOUT_B, 2 s).
    pub response_us: u32,
    /// Microseconds per poll iteration.
    pub poll_us: u32,
}

impl Default for Timeouts {
    fn default() -> Self {
        Self { ready_us: 2_000_000, burst_us: 750_000, response_us: 2_000_000, poll_us: 100 }
    }
}

/// The driver. Generic over the bus so the hardware access is a parameter and not an assumption.
pub struct Tis<B: TisBus> {
    bus: B,
    timeouts: Timeouts,
}

impl<B: TisBus> Tis<B> {
    /// Wrap a bus. No I/O happens here — call [`Tis::probe`] to find out whether anything is there.
    pub const fn new(bus: B, timeouts: Timeouts) -> Self {
        Self { bus, timeouts }
    }

    /// Read `TPM_DID_VID` / `TPM_RID` and REFUSE a bus that is not decoding.
    ///
    /// An unmapped or unpopulated MMIO address reads back all-ones on x86; some chipsets return
    /// zero. Both are rejected, because the alternative is a driver whose probe cannot fail.
    pub fn probe(&self) -> Result<TpmId, TpmError> {
        let did_vid = self.bus.read32(REG_DID_VID);
        if did_vid == 0xFFFF_FFFF || did_vid == 0 {
            return Err(TpmError::NoDevice);
        }
        Ok(TpmId {
            vendor: (did_vid & 0xFFFF) as u16,
            device: (did_vid >> 16) as u16,
            revision: self.bus.read8(REG_RID),
        })
    }

    // ── the TIS handshake ─────────────────────────────────────────────────────────────────────────

    fn sts(&self) -> u32 {
        self.bus.read32(REG_STS)
    }

    /// `burstCount` is `TPM_STS` bits 8..23 — the number of bytes the FIFO can accept or supply
    /// RIGHT NOW. Writing more than this is the classic TIS driver bug: it does not fault, it
    /// silently drops bytes, and the command then fails a length check inside the TPM.
    fn burst(&self) -> u16 {
        ((self.sts() >> 8) & 0xFFFF) as u16
    }

    fn wait_burst(&self) -> Result<u16, TpmError> {
        let mut waited = 0;
        loop {
            let b = self.burst();
            if b != 0 {
                return Ok(b);
            }
            if waited >= self.timeouts.burst_us {
                return Err(TpmError::BurstStalled);
            }
            self.bus.delay_us(self.timeouts.poll_us);
            waited += self.timeouts.poll_us;
        }
    }

    /// Write `requestUse` and wait for the grant — **and withdraw the request if it never comes.**
    ///
    /// # The bug this shape exists to prevent (fixed 2026-08-31)
    ///
    /// A `requestUse` write is not a question, it is a **STANDING CLAIM**. The TPM's locality
    /// arbiter holds it until it can be satisfied. The previous version of this function returned
    /// [`TpmError::LocalityDenied`] on timeout with that claim still outstanding, and
    /// [`Tis::transact`] reached it through a `?` that sits ABOVE its release — so the one exit
    /// that never released the locality was the exact exit where the driver had already asked for
    /// it. The consequence is not a lost transaction: the arbiter later grants locality 0 to a
    /// driver that has ALREADY RETURNED, nothing ever relinquishes it, and **every subsequent
    /// measurement on the platform sees `LocalityDenied` forever.** A wedged TPM, from a timeout.
    ///
    /// # Why ONE write covers both outcomes
    ///
    /// There is an unavoidable race: the TPM may grant the locality between the last poll and the
    /// withdrawal write. Writing `activeLocality` handles both sides of it — per the PTP's
    /// `TPM_ACCESS` definition, a write of 1 to `activeLocality` relinquishes the locality if this
    /// locality holds it, and aborts the outstanding `requestUse` if it does not. So the driver
    /// does not have to know which of the two happened, and it must not: re-reading to find out
    /// would open the same race one level down. This is the same single write [`release_locality`]
    /// issues, deliberately, so there is one relinquish mechanism and not two.
    ///
    /// The error is returned AFTER the withdrawal, not before, so no `?` can ever be inserted
    /// between the claim and its release again.
    fn request_locality(&self) -> Result<(), TpmError> {
        self.bus.write8(REG_ACCESS, ACCESS_REQUEST_USE);
        let mut waited = 0;
        loop {
            let a = self.bus.read8(REG_ACCESS);
            // BOTH bits. `activeLocality` alone is not enough: until `tpmRegValidSts` is set the
            // register's contents are not defined by the spec, so believing `activeLocality` early
            // is believing a value the TPM has not promised.
            if a & (ACCESS_ACTIVE_LOCALITY | ACCESS_VALID) == (ACCESS_ACTIVE_LOCALITY | ACCESS_VALID) {
                return Ok(());
            }
            if waited >= self.timeouts.ready_us {
                // The request is withdrawn HERE rather than by the caller, because a caller that
                // has been handed an `Err` has no way to know a claim was left standing, and the
                // one that existed reached this path through a `?`.
                self.release_locality();
                return Err(TpmError::LocalityDenied);
            }
            self.bus.delay_us(self.timeouts.poll_us);
            waited += self.timeouts.poll_us;
        }
    }

    /// Give locality 0 back — **or cancel an outstanding request for it.**
    ///
    /// One write, two jobs, and that is the PTP's design rather than this driver's shortcut: a
    /// write of 1 to `TPM_ACCESS.activeLocality` relinquishes an active locality and aborts a
    /// pending `requestUse`. Both callers ([`Tis::transact`]'s exit and
    /// [`request_locality`](Tis::request_locality)'s timeout) therefore issue the same write, so
    /// there is exactly one place in the driver that lets a locality go.
    fn release_locality(&self) {
        self.bus.write8(REG_ACCESS, ACCESS_ACTIVE_LOCALITY);
    }

    fn make_ready(&self) -> Result<(), TpmError> {
        self.bus.write8(REG_STS, STS_COMMAND_READY);
        let mut waited = 0;
        loop {
            let s = self.sts() as u8;
            if s & STS_COMMAND_READY != 0 {
                return Ok(());
            }
            if waited >= self.timeouts.ready_us {
                return Err(TpmError::NotReady);
            }
            self.bus.delay_us(self.timeouts.poll_us);
            waited += self.timeouts.poll_us;
        }
    }

    /// Send one command and read one response. The whole TIS state machine, in order, with every
    /// exit either a `Result` or the locality being released.
    ///
    /// ⚠ **The `?` on the first line is the one exit that does NOT reach the release below**, and
    /// for two months the comment under it claimed otherwise. It is correct now only because
    /// [`request_locality`](Tis::request_locality) withdraws its own request before returning
    /// [`TpmError::LocalityDenied`] — see that function's docs for what a standing `requestUse`
    /// costs. **Do not add another fallible call above the release without giving it the same
    /// treatment**: a claim on the arbiter outlives the stack frame that made it.
    pub fn transact(&self, cmd: &[u8], resp: &mut [u8]) -> Result<usize, TpmError> {
        self.request_locality()?;
        let out = self.transact_inner(cmd, resp);
        // Return the TPM to `commandReady` and give the locality back on EVERY path, including the
        // error paths. A driver that leaves locality 0 held after a timeout has not failed, it has
        // taken the TPM away from everything else on the platform.
        self.bus.write8(REG_STS, STS_COMMAND_READY);
        self.release_locality();
        out
    }

    fn transact_inner(&self, cmd: &[u8], resp: &mut [u8]) -> Result<usize, TpmError> {
        self.make_ready()?;

        // ── write the command, all but the last byte ──
        // The final byte is held back deliberately: the spec defines `Expect` as "the TPM wants more
        // data", so it must be 1 before the last byte and 0 after it. Writing everything and then
        // checking gives up the ability to tell "the TPM read what I sent" from "the TPM read fewer
        // bytes and is waiting".
        let (body, last) = match cmd.split_last() {
            Some((l, b)) => (b, *l),
            None => return Err(TpmError::MalformedResponse),
        };
        let mut sent = 0;
        while sent < body.len() {
            let burst = self.wait_burst()? as usize;
            let n = burst.min(body.len() - sent);
            for &byte in &body[sent..sent + n] {
                self.bus.write8(REG_DATA_FIFO, byte);
            }
            sent += n;
        }
        if self.sts() as u8 & STS_EXPECT == 0 {
            // The TPM says it has everything, and we have not sent the last byte. The command we
            // marshalled and the command the TPM parsed are different lengths.
            return Err(TpmError::ExpectViolation);
        }
        self.wait_burst()?;
        self.bus.write8(REG_DATA_FIFO, last);
        if self.sts() as u8 & STS_EXPECT != 0 {
            // Still wants more after the byte our own `commandSize` said was the last one.
            return Err(TpmError::ExpectViolation);
        }

        // ── execute ──
        self.bus.write8(REG_STS, STS_GO);
        let mut waited = 0;
        loop {
            let s = self.sts() as u8;
            if s & (STS_VALID | STS_DATA_AVAIL) == (STS_VALID | STS_DATA_AVAIL) {
                break;
            }
            if waited >= self.timeouts.response_us {
                return Err(TpmError::Timeout);
            }
            self.bus.delay_us(self.timeouts.poll_us);
            waited += self.timeouts.poll_us;
        }

        // ── read the header, learn the length, read the rest ──
        if resp.len() < HEADER_LEN {
            return Err(TpmError::ResponseTooLarge { declared: HEADER_LEN, capacity: resp.len() });
        }
        self.read_fifo(&mut resp[..HEADER_LEN])?;
        let declared = be32(&resp[2..6]) as usize;
        if declared < HEADER_LEN {
            return Err(TpmError::MalformedResponse);
        }
        if declared > resp.len() {
            return Err(TpmError::ResponseTooLarge { declared, capacity: resp.len() });
        }
        if declared > HEADER_LEN {
            self.read_fifo(&mut resp[HEADER_LEN..declared])?;
        }

        let rc = be32(&resp[6..10]);
        if rc != 0 {
            // A TPM that ran the command and said no is NOT a transport failure, and must not be
            // reported as one. `TPM_RC_SUCCESS` is the only zero.
            return Err(TpmError::TpmRc(rc));
        }
        Ok(declared)
    }

    fn read_fifo(&self, out: &mut [u8]) -> Result<(), TpmError> {
        let mut got = 0;
        while got < out.len() {
            let burst = self.wait_burst()? as usize;
            let n = burst.min(out.len() - got);
            for slot in out[got..got + n].iter_mut() {
                *slot = self.bus.read8(REG_DATA_FIFO);
            }
            got += n;
        }
        Ok(())
    }

    // ── TPM 2.0 commands ──────────────────────────────────────────────────────────────────────────

    /// `TPM2_PCR_Extend` with a **SHA-512** digest, under an empty password session.
    ///
    /// This is the operation that turns `synthyrion_dice`'s chain from a computation into a measurement:
    /// the digest goes into hardware that will not un-extend it, so a later stage cannot forge the
    /// value a earlier stage recorded.
    ///
    /// Refuses a digest that is not 64 bytes ([`TpmError::DigestLength`]) and a PCR index above 23
    /// ([`TpmError::BadPcrIndex`]). It does NOT check that a SHA-512 bank exists — call
    /// [`Tis::pcr_banks`] for that, once, at bring-up; re-querying per extend would cost a full
    /// command round trip on the hot path and would still be a check, not a guarantee.
    pub fn pcr_extend(&self, pcr: u32, digest: &[u8]) -> Result<(), TpmError> {
        if digest.len() != SHA512_LEN {
            return Err(TpmError::DigestLength(digest.len()));
        }
        if pcr > 23 {
            return Err(TpmError::BadPcrIndex(pcr));
        }
        let mut cmd = [0u8; MAX_COMMAND];
        let mut w = Writer::new(&mut cmd);
        w.u16(ST_SESSIONS);
        w.u32(0); // commandSize, back-filled
        w.u32(CC_PCR_EXTEND);
        w.u32(pcr); // pcrHandle
        // authorizationSize, then one TPMS_AUTH_COMMAND: handle(4) + nonce(2,empty) +
        // attributes(1) + hmac(2,empty) = 9 bytes.
        w.u32(9);
        w.u32(RS_PW);
        w.u16(0);
        w.u8(0);
        w.u16(0);
        // TPML_DIGEST_VALUES: one entry.
        w.u32(1);
        w.u16(ALG_SHA512);
        w.bytes(digest);
        let len = w.finish_with_size();

        let mut resp = [0u8; HEADER_LEN];
        self.transact(&cmd[..len], &mut resp)?;
        Ok(())
    }

    /// `TPM2_PCR_Read` of one PCR from the SHA-512 bank.
    ///
    /// Returns the digest. A TPM that answers with a different length than SHA-512 is a
    /// [`TpmError::TruncatedResponse`] rather than a short copy — a partially-filled digest that
    /// compares unequal is a confusing failure; a named one is not.
    pub fn pcr_read_sha512(&self, pcr: u32) -> Result<[u8; SHA512_LEN], TpmError> {
        if pcr > 23 {
            return Err(TpmError::BadPcrIndex(pcr));
        }
        let mut cmd = [0u8; MAX_COMMAND];
        let mut w = Writer::new(&mut cmd);
        w.u16(ST_NO_SESSIONS);
        w.u32(0);
        w.u32(CC_PCR_READ);
        w.u32(1); // TPML_PCR_SELECTION count
        w.u16(ALG_SHA512);
        w.u8(3); // sizeofSelect
        let mut sel = [0u8; 3];
        sel[(pcr / 8) as usize] = 1 << (pcr % 8);
        w.bytes(&sel);
        let len = w.finish_with_size();

        // header + pcrUpdateCounter(4) + selectionOut(4+2+1+3) + digest count(4) + size(2) + 64.
        let mut resp = [0u8; 128];
        let n = self.transact(&cmd[..len], &mut resp)?;
        let mut r = Reader::new(&resp[HEADER_LEN..n]);
        r.skip(4)?; // pcrUpdateCounter
        let sel_count = r.u32()?;
        for _ in 0..sel_count {
            r.skip(2)?; // hash
            let size_of_select = r.u8()? as usize;
            r.skip(size_of_select)?;
        }
        let digest_count = r.u32()?;
        if digest_count == 0 {
            // The TPM answered with no digest — the selection matched nothing. Not a transport
            // failure and not a zero digest either.
            return Err(TpmError::TruncatedResponse);
        }
        let size = r.u16()? as usize;
        if size != SHA512_LEN {
            return Err(TpmError::TruncatedResponse);
        }
        let bytes = r.take(SHA512_LEN)?;
        let mut out = [0u8; SHA512_LEN];
        out.copy_from_slice(bytes);
        Ok(out)
    }

    /// `TPM2_GetCapability(TPM_CAP_PCRS)` — WHICH BANKS THIS PART ACTUALLY HAS.
    ///
    /// Call this before trusting any measurement. The project floor is SHA-512 and a great many
    /// TPM 2.0 parts implement SHA-1 + SHA-256 only; on such a part [`PcrBanks::has_sha512`] is
    /// false and [`Tis::pcr_extend_checked`] refuses. A bank whose `pcrSelect` bitmap is all zero is
    /// counted as ABSENT even though the algorithm is listed: an implemented bank with no PCRs
    /// allocated to it cannot record anything.
    pub fn pcr_banks(&self) -> Result<PcrBanks, TpmError> {
        let mut cmd = [0u8; MAX_COMMAND];
        let mut w = Writer::new(&mut cmd);
        w.u16(ST_NO_SESSIONS);
        w.u32(0);
        w.u32(CC_GET_CAPABILITY);
        w.u32(CAP_PCRS);
        w.u32(0); // property (ignored for TPM_CAP_PCRS)
        w.u32(16); // propertyCount — more banks than any shipping part has
        let len = w.finish_with_size();

        let mut resp = [0u8; 256];
        let n = self.transact(&cmd[..len], &mut resp)?;
        let mut r = Reader::new(&resp[HEADER_LEN..n]);
        r.skip(1)?; // moreData
        r.skip(4)?; // capability, echoed
        let count = r.u32()?;
        let mut banks = PcrBanks::default();
        for _ in 0..count {
            let alg = r.u16()?;
            let size_of_select = r.u8()? as usize;
            let bitmap = r.take(size_of_select)?;
            let allocated = bitmap.iter().any(|&b| b != 0);
            match alg {
                ALG_SHA512 => banks.sha512 |= allocated,
                ALG_SHA256 => banks.sha256 |= allocated,
                ALG_SHA1 => banks.sha1 |= allocated,
                _ => banks.unrecognised += 1,
            }
        }
        Ok(banks)
    }

    /// [`Tis::pcr_extend`] with the platform-capability question asked first.
    ///
    /// The two are separate so the round trip is a choice: bring-up code calls this, a hot path
    /// calls [`Tis::pcr_banks`] once and then [`Tis::pcr_extend`].
    pub fn pcr_extend_checked(&self, pcr: u32, digest: &[u8]) -> Result<(), TpmError> {
        if !self.pcr_banks()?.has_sha512() {
            return Err(TpmError::NoSha512Bank);
        }
        self.pcr_extend(pcr, digest)
    }
}

// ═══ marshalling helpers — panic-free by construction ══════════════════════════════════════════════

fn be32(b: &[u8]) -> u32 {
    ((b[0] as u32) << 24) | ((b[1] as u32) << 16) | ((b[2] as u32) << 8) | (b[3] as u32)
}

/// A bounded big-endian writer. `overflow` is sticky: once a write does not fit, every later write
/// is dropped and [`Writer::finish_with_size`] returns 0, so an over-long command becomes an empty
/// slice (which `transact` refuses) rather than a truncated one the TPM would half-parse.
struct Writer<'a> {
    buf: &'a mut [u8],
    at: usize,
    overflow: bool,
}

impl<'a> Writer<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, at: 0, overflow: false }
    }
    fn bytes(&mut self, v: &[u8]) {
        if self.overflow || self.at + v.len() > self.buf.len() {
            self.overflow = true;
            return;
        }
        self.buf[self.at..self.at + v.len()].copy_from_slice(v);
        self.at += v.len();
    }
    fn u8(&mut self, v: u8) {
        self.bytes(&[v]);
    }
    fn u16(&mut self, v: u16) {
        self.bytes(&v.to_be_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.bytes(&v.to_be_bytes());
    }
    /// Back-fill the `commandSize` field at offset 2 and return the total length.
    fn finish_with_size(self) -> usize {
        if self.overflow || self.at < HEADER_LEN {
            return 0;
        }
        let n = self.at;
        self.buf[2..6].copy_from_slice(&(n as u32).to_be_bytes());
        n
    }
}

/// A bounded big-endian reader. Every accessor returns `Result`, so a response that ends early is
/// [`TpmError::TruncatedResponse`] and never a panic or a read of adjacent bytes.
struct Reader<'a> {
    buf: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, at: 0 }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], TpmError> {
        let end = self.at.checked_add(n).ok_or(TpmError::TruncatedResponse)?;
        if end > self.buf.len() {
            return Err(TpmError::TruncatedResponse);
        }
        let s = &self.buf[self.at..end];
        self.at = end;
        Ok(s)
    }
    fn skip(&mut self, n: usize) -> Result<(), TpmError> {
        self.take(n).map(|_| ())
    }
    fn u8(&mut self) -> Result<u8, TpmError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, TpmError> {
        let b = self.take(2)?;
        Ok(((b[0] as u16) << 8) | b[1] as u16)
    }
    fn u32(&mut self) -> Result<u32, TpmError> {
        Ok(be32(self.take(4)?))
    }
}

#[cfg(test)]
mod tests;
