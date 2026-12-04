// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the first-party **CRYPTOGRAPHIC** random number generator.
//!
//! # This is not `synthyrion_rng`, and the difference is the whole point
//!
//! | crate | what it is | what it is for |
//! |---|---|---|
//! | [`synthyrion_rng`](../synthyrion_rng/index.html) | PCG32 — a 64-bit LCG with an output permutation | **REPRODUCIBLE BY DESIGN.** Dithering, sampling, procedural generation, fuzz corpora, test fixtures. Same seed ⇒ same stream, forever, on every platform. |
//! | `synthyrion_csprng` (this crate) | SHAKE256 sponge over a 512-bit state, seeded from live hardware | **CRYPTOGRAPHIC.** Key seeds, nonces, signature hedging. Two calls must never agree, and its state must not be recoverable from its output. |
//!
//! Neither supersedes the other and neither is being retired. Reaching for the wrong one is the
//! defect this table exists to make loud: `synthyrion_rng` in a key derivation is a key-recovery bug, and
//! `synthyrion_csprng` in a fuzz harness destroys the reproduction the harness exists to give you.
//!
//! # Construction
//!
//! ```text
//! seed:  key ← SHAKE256( "synthyrion-csprng/seed/v1" ‖ "HW" ‖ hw[64] ‖ "JT" ‖ jitter[64] )   → 64 bytes
//! draw:  (key', out) ← SHAKE256( "synthyrion-csprng/gen/v1" ‖ key ‖ counter ‖ len )
//!        the NEW key is squeezed FIRST and the caller's bytes come after it in the same stream
//! ```
//!
//! Two properties fall out of that shape and neither is asserted anywhere else:
//!
//! * **Absorbing, not XOR-ing, the two sources.** `hw ⊕ jitter` lets a source that KNOWS the other
//!   cancel it exactly. Absorbing both into one sponge does not: to steer the output you would have
//!   to invert SHAKE256. XOR is the floor the ruling named; this is above it.
//! * **The state ratchets forward on every draw.** The new key is a different slice of the same
//!   squeezed stream as the output, so recovering the key from the bytes handed out, or the old key
//!   from the new one, both require inverting SHAKE256. A state compromise does not retro-actively
//!   expose everything already generated.
//!
//! # The crypto floor
//!
//! SHAKE256 (FIPS 202), from `synthyrion_crypto::keccak`. The floor on this project is a POST-QUANTUM
//! security level, not the literal number 512: SHA-256 is refused because Grover halves preimage
//! resistance to ~128 bits, not because 256 < 512. SHAKE256's capacity is 512 bits, giving 256-bit
//! collision and preimage resistance classically and ~128-bit under Grover for preimage — the same
//! level ML-DSA-87 and SHA3-512 sit at, and the level this tree's floor is defined by. The state is
//! **64 bytes / 512 bits**, wider than the 32 bytes any current consumer draws.
//!
//! # Refusal is the default
//!
//! [`Csprng::from_hardware`] returns [`Refusal`] — it does not return a generator — when:
//!
//! * the CPU implements neither `RDSEED` nor `RDRAND` ([`Refusal::HardwareAbsent`]);
//! * every retry of the entropy instruction drained ([`Refusal::HardwareDrained`]);
//! * either source repeated one value long enough to be wedged ([`Refusal::SourceStuck`]) —
//!   and the two ceilings are DIFFERENT numbers derived from each source's own per-sample entropy,
//!   because one shared ceiling made the hardware test unable to fire at all (see
//!   [`HW_STUCK_RUN_CEILING`]);
//! * the jitter source measured below its entropy floor ([`Refusal::BelowEntropyFloor`]);
//! * the target architecture has no such instruction at all ([`Refusal::UnsupportedArchitecture`]).
//!
//! **There is no single-source path.** Not a feature flag, not a `force` argument, not a fallback
//! constant. A machine without `RDSEED`/`RDRAND` gets an error out of this crate and the caller must
//! decide, in the open, what to do about it — see `WHAT A CPU WITHOUT RDSEED GETS`, below.
//!
//! # WHAT A CPU WITHOUT RDSEED GETS
//!
//! Nothing. [`Csprng::from_hardware`] returns `Err(Refusal::HardwareAbsent)` and no bit is produced.
//! `RDRAND` (Ivy Bridge, 2012) and `RDSEED` (Broadwell, 2014) mean every x86-64 part since roughly
//! 2014 satisfies this; a pre-2012 x86-64, a hypervisor configured to mask CPUID leaf 1 ECX bit 30
//! and leaf 7 EBX bit 18, and every non-x86-64 target do not. Those machines do not get a degraded
//! generator from this crate. That is the ruling, and it is deliberately strict; what it does NOT do
//! is brick them, because this crate refuses rather than panicking and the existing labelled
//! bring-up paths (`boot_uefi::RootSource::CompiledInConstant`, `kernel::SecretSource::BringUpConstant`)
//! are untouched and still report themselves as not-a-boundary.
//!
//! # What this crate does NOT claim
//!
//! * **It does not verify RDSEED.** That the on-die source is unbiased and unbackdoored is Intel's
//!   and AMD's claim, restated here as [`EntropyBasis::VendorAsserted`] and never measured. Mixing a
//!   second, independent source is the mitigation, and it is the reason refusing when jitter is
//!   missing is not paranoia: without it, a compromised RDSEED is the whole seed.
//! * **It does not prove the jitter estimate.** [`EntropyBasis::MeasuredMcvAssumingIid`] says so in
//!   its name. See [`mcv_min_entropy_millibits`] for exactly which assumption is unmet.
//! * **It does not survive a memory read.** The key is zeroized on drop; while live it is in RAM.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

use synthyrion_crypto::keccak::Xof;
use synthyrion_crypto::zeroize::Zeroizing;

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// CONSTANTS
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Width of the generator state, in bytes. **64 = 512 bits**, wider than the 32 bytes ML-DSA-87 draws
/// for either a key seed or a hedging value, per the ruling that the state be "greater than 32b".
pub const STATE_BYTES: usize = 64;

/// Bytes each source must deliver into the mix. Equal to [`STATE_BYTES`] so neither source is the
/// narrow one.
pub const SEED_BYTES: usize = 64;

/// Raw timing samples taken per jitter harvest. Also the population the health tests and the
/// min-entropy estimate are computed over — an estimator run over a handful of samples is a number
/// with no confidence in it, and 1024 is where the 99% MCV bound stops being dominated by its own
/// confidence term.
pub const JITTER_SAMPLES: usize = 1024;

/// Retries per 64-bit word before the hardware source is declared drained. `RDSEED` is *specified*
/// to fail under load, so a bounded retry is its documented use; 8 is what `boot_uefi` already uses.
pub const HW_TRIES_PER_WORD: u32 = 8;

/// Entropy the HARDWARE contribution must claim, in millibits (1/1000 bit). 64 bytes of RDSEED is
/// 512 vendor-asserted bits; requiring 256 leaves headroom for a source that partially drained and
/// still refuses anything that fell below one full ML-DSA-87 seed's worth.
pub const HW_FLOOR_MILLIBITS: u64 = 256_000;

/// Entropy the JITTER contribution must MEASURE, in millibits. Deliberately far below the hardware
/// floor: jitter here is a **hedge against a compromised RDSEED**, not a co-equal primary, and a
/// floor set where a healthy machine only just clears it is a gate that fails on load rather than on
/// a defect. 64 bits is the level at which "the second source contributed something a hardware
/// attacker cannot predict" stops being a rounding error.
pub const JITTER_FLOOR_MILLIBITS: u64 = 64_000;

/// Longest run of one identical JITTER sample tolerated before that source is called wedged.
///
/// NIST SP 800-90B §4.4.1's Repetition Count Test cutoff `C = 1 + ⌈-log2(α) / H⌉` with the standard
/// `α = 2^-20` and a conservative `H = 1` bit/sample: `C = 21`. A stalled TSC or a hypervisor
/// pinning the counter shows up here as a run of length `n`.
pub const JITTER_STUCK_RUN_CEILING: usize = 21;

/// Longest run of identical 64-bit HARDWARE words tolerated. **Two. Not twenty-one.**
///
/// # This constant exists because a single shared ceiling was a check that COULD NOT FIRE
///
/// The first version of this crate used one ceiling — 21 — for both sources, and
/// `proof_p6i_a_constant_rdseed_is_caught_by_the_real_hardware_gather` reported it as `left: None`
/// on the run that introduced that test. The reason is arithmetic: the hardware buffer is
/// [`SEED_BYTES`] = 64 bytes = **8 words**, so the longest run it can physically contain is 8, and a
/// ceiling of 21 is unreachable. An RDSEED wired to a constant would have sailed through and seeded
/// the generator with a public value, and every other check in this crate would have been satisfied.
///
/// The RCT cutoff is not one number; it is a function of the source's per-sample entropy, and the
/// two sources are nowhere near each other. `C = 1 + ⌈-log2(α) / H⌉` with `α = 2^-20` and the
/// hardware's `H = 64` bits per word gives `1 + ⌈20/64⌉ = 2`. Applying the jitter's `H = 1` figure
/// to a 64-bit word was the whole mistake, and the honest statement is the one this formula makes:
/// for a full-entropy 64-bit source, `P(two adjacent words equal) = 2^-64`, so **one** repeat is
/// already evidence rather than noise.
pub const HW_STUCK_RUN_CEILING: usize = 2;

/// **THE TWO CEILINGS ARE NOT INTERCHANGEABLE, AND THIS IS A BUILD ERROR IF THEY EVER LOOK IT.**
///
/// The jitter ceiling is LARGER than the entire hardware population ([`SEED_BYTES`] / 8 words), so
/// applying it to the hardware source is unreachable arithmetic — which is exactly the bug that
/// shipped in the first draft of this file and was caught by
/// `proof_p6i_a_constant_rdseed_is_caught_by_the_real_hardware_gather`. Stated as a `const` so a
/// future edit that widens one and not the other fails to COMPILE rather than failing a test.
const _: () = assert!(
    HW_STUCK_RUN_CEILING <= SEED_BYTES / 8,
    "the hardware ceiling must be reachable inside a SEED_BYTES buffer, or the check cannot fire"
);
const _: () = assert!(
    JITTER_STUCK_RUN_CEILING <= JITTER_SAMPLES,
    "the jitter ceiling must be reachable inside a JITTER_SAMPLES population"
);

/// Domain separator for the seeding absorb. Distinct from [`DOMAIN_GEN`] so a seed input and a
/// generation input can never produce the same sponge state.
const DOMAIN_SEED: &[u8] = b"synt-csprng/seed/v1";
/// Domain separator for a draw.
const DOMAIN_GEN: &[u8] = b"synt-csprng/gen/v1";
/// Domain separator for a reseed (absorbing fresh entropy into a live state).
const DOMAIN_RESEED: &[u8] = b"synt-csprng/reseed/v1";
/// Domain separator for the raw jitter absorb.
const DOMAIN_JITTER: &[u8] = b"synt-csprng/jitter/v1";
/// Tag framing the hardware half of the seed absorb, so `mix(a, b) != mix(b, a)` structurally rather
/// than by luck of differing lengths.
const TAG_HW: &[u8] = b"HW";
/// Tag framing the jitter half.
const TAG_JT: &[u8] = b"JT";

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// REFUSAL
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Why no generator was produced. **Every variant is a hard stop**; none of them has a "…and
/// continue anyway" path in this crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// The CPU implements neither `RDSEED` nor `RDRAND`. There is no entropy instruction on this
    /// machine and nothing here will invent one.
    HardwareAbsent,
    /// The entropy instruction exists but every retry returned CF=0. Carries what was actually
    /// delivered so "drained at byte 40 of 64" is distinguishable from "delivered nothing".
    HardwareDrained { delivered: usize, required: usize },
    /// A source repeated one value for a run this long — the Repetition Count Test tripped.
    SourceStuck { source: &'static str, run: usize, ceiling: usize },
    /// A source measured below its entropy floor.
    BelowEntropyFloor { source: &'static str, measured_millibits: u64, floor_millibits: u64 },
    /// This target has no hardware entropy instruction at all (non-x86-64). Distinct from
    /// [`Refusal::HardwareAbsent`], which is a *runtime* answer from a CPU that was asked.
    UnsupportedArchitecture,
}

impl Refusal {
    /// One line a boot console can print. No allocation.
    pub fn describe(&self) -> &'static str {
        match self {
            Refusal::HardwareAbsent => "REFUSED: CPU implements neither RDSEED nor RDRAND",
            Refusal::HardwareDrained { .. } => "REFUSED: hardware entropy source drained",
            Refusal::SourceStuck { .. } => "REFUSED: entropy source stuck (repetition count test)",
            Refusal::BelowEntropyFloor { .. } => "REFUSED: entropy source below its floor",
            Refusal::UnsupportedArchitecture => {
                "REFUSED: no hardware entropy instruction on this architecture"
            }
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// WHAT A SOURCE CONTRIBUTED, AND ON WHAT AUTHORITY
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Where a contribution's entropy number came from. Kept as a TYPE rather than a comment because the
/// two are not interchangeable and a report that flattened them would be claiming measurement it did
/// not perform.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntropyBasis {
    /// The CPU vendor's documented claim that `RDSEED` output is full-entropy. **We did not measure
    /// it and cannot.** Named so a reader of a boot report knows exactly whose word this rests on.
    VendorAsserted,
    /// NIST SP 800-90B §6.3.1 Most-Common-Value estimate, computed by
    /// [`mcv_min_entropy_millibits`] over THIS RUN's own samples — under an IID assumption this code
    /// does not test. See that function's documentation for what that costs.
    MeasuredMcvAssumingIid,
}

/// One source's delivery: how many bytes, how much entropy is being claimed for them, and on what
/// authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Contribution {
    /// Human name of the source, for reports and for [`Refusal`] messages.
    pub source: &'static str,
    /// Bytes delivered into the mix.
    pub bytes: usize,
    /// Min-entropy claimed for this delivery, in millibits (1/1000 of a bit), **capped at the width
    /// of the delivery** — 64 bytes cannot carry more than 512 bits however good the source is.
    pub min_entropy_millibits: u64,
    /// The estimate BEFORE that cap, and — for a measured source — before the multiplication by the
    /// sample count. Carried because the capped figure hides the margin: two sources both reporting
    /// 512,000 may be one that scraped in and one that cleared its floor a hundred times over, and a
    /// report that cannot tell them apart cannot notice a source degrading.
    ///
    /// For [`EntropyBasis::VendorAsserted`] this is bits-per-byte × 1000. For
    /// [`EntropyBasis::MeasuredMcvAssumingIid`] it is millibits **per sample**.
    pub raw_millibits_per_unit: u64,
    /// Whose claim [`Contribution::min_entropy_millibits`] is.
    pub basis: EntropyBasis,
    /// Longest span of one repeated raw sample observed while gathering. `0` when the source does
    /// not expose raw samples (the hardware path reports its own span over 64-bit words).
    pub longest_repeated_span: usize,
}

/// Everything the two sources reported, BEFORE any decision is taken about it.
///
/// This type exists for one reason: so [`verdict`] is a pure function of data a test can construct.
/// A refusal computed inline inside the gathering routine would be unreachable through its own
/// inputs — the defect class this tree has found a dozen times — and no test could put a drained
/// RDSEED or a wedged TSC in front of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeedFacts {
    /// What the hardware source delivered, or why it did not.
    pub hardware: Result<Contribution, Refusal>,
    /// What the jitter source delivered, or why it did not.
    pub jitter: Result<Contribution, Refusal>,
}

/// **THE RULING, AS ONE PURE FUNCTION.** Both sources must have delivered, and each must clear its
/// own floor. Returns the two contributions in order on success.
///
/// The floors are asymmetric on purpose and the asymmetry is the honest part: the hardware floor is
/// a claim we are RELAYING ([`HW_FLOOR_MILLIBITS`]), the jitter floor is one we MEASURED
/// ([`JITTER_FLOOR_MILLIBITS`]), and setting them equal would imply the two numbers mean the same
/// thing.
pub fn verdict(facts: &SeedFacts) -> Result<(Contribution, Contribution), Refusal> {
    let hw = facts.hardware?;
    let jt = facts.jitter?;
    if hw.min_entropy_millibits < HW_FLOOR_MILLIBITS {
        return Err(Refusal::BelowEntropyFloor {
            source: hw.source,
            measured_millibits: hw.min_entropy_millibits,
            floor_millibits: HW_FLOOR_MILLIBITS,
        });
    }
    if jt.min_entropy_millibits < JITTER_FLOOR_MILLIBITS {
        return Err(Refusal::BelowEntropyFloor {
            source: jt.source,
            measured_millibits: jt.min_entropy_millibits,
            floor_millibits: JITTER_FLOOR_MILLIBITS,
        });
    }
    Ok((hw, jt))
}

/// A source of raw seed material. Implemented by the two real ones below, and by whatever a test
/// needs — which is what makes every arm of [`verdict`] reachable.
pub trait EntropySource {
    /// Fill `out` completely, or refuse. **A refusing implementation must not leave anything in
    /// `out` that a caller could mistake for entropy**; callers here treat a refusal as fatal and
    /// never read the buffer.
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal>;
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE MIX
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Absorb both sources into one SHAKE256 state and squeeze the 512-bit key.
///
/// Pure, total, and public so the independence property can be proven by sweeping single-bit flips
/// through each argument SEPARATELY — see `tests/proofs.rs`. A private mix would make that property
/// unreachable except through a live RDSEED, which cannot be varied on demand.
pub fn mix(hw: &[u8; SEED_BYTES], jitter: &[u8; SEED_BYTES]) -> [u8; STATE_BYTES] {
    let mut x = Xof::shake256();
    x.absorb(DOMAIN_SEED);
    x.absorb(TAG_HW);
    x.absorb(hw);
    x.absorb(TAG_JT);
    x.absorb(jitter);
    let mut key = [0u8; STATE_BYTES];
    x.squeeze(&mut key);
    key
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE GENERATOR
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// A seeded cryptographic generator. Constructible **only** through a path that consulted two live
/// sources — there is no `from_seed`, no `Default`, and the key field is private, so a deterministic
/// generator is not expressible here. That is what keeps `synthyrion_rng` and this crate from being
/// interchangeable by accident.
pub struct Csprng {
    /// The 512-bit state. Zeroized on drop by [`Zeroizing`].
    key: Zeroizing<STATE_BYTES>,
    /// Draws taken since seeding. Absorbed into every draw so two draws from the same key differ
    /// even if the ratchet were somehow a no-op.
    counter: u64,
    /// What seeded this generator. Carried so a boot report can state the provenance of its own
    /// randomness rather than asserting it.
    report: SeedReport,
}

/// The provenance of a live [`Csprng`], for reports and audit records.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeedReport {
    /// The hardware contribution that seeded this generator.
    pub hardware: Contribution,
    /// The jitter contribution that seeded this generator.
    pub jitter: Contribution,
}

impl SeedReport {
    /// Total claimed min-entropy in the seed, in millibits.
    ///
    /// **This is a SUM OF TWO DIFFERENT KINDS OF CLAIM** — one vendor-asserted, one measured under an
    /// untested assumption — and adding them is only valid because the sources are physically
    /// independent (an on-die noise circuit and the memory/scheduling behaviour of this core). It is
    /// still capped at [`STATE_BYTES`] × 8 bits, because a 512-bit state cannot hold more.
    pub fn total_min_entropy_millibits(&self) -> u64 {
        let sum = self
            .hardware
            .min_entropy_millibits
            .saturating_add(self.jitter.min_entropy_millibits);
        core::cmp::min(sum, (STATE_BYTES as u64) * 8 * 1000)
    }
}

impl Csprng {
    /// **The real path.** Consult the CPU entropy instruction and the timing jitter of this core,
    /// mix both, and refuse if either fails.
    ///
    /// On a non-x86-64 target this is [`Refusal::UnsupportedArchitecture`] — the function still
    /// exists and still compiles, so a caller acquires no architecture assumption by calling it.
    pub fn from_hardware() -> Result<Csprng, Refusal> {
        Csprng::from_sources(&mut HardwareEntropy::new(), &mut TimingJitter::new())
    }

    /// Seed from two explicit sources. The seam every refusal test drives.
    ///
    /// Order of operations matters and is deliberate: **both sources are consulted before any
    /// decision is taken**, so a report shows what the second source did even when the first already
    /// failed. Short-circuiting here would make "RDSEED was absent AND the TSC was wedged"
    /// indistinguishable from "RDSEED was absent".
    pub fn from_sources<A: EntropySource, B: EntropySource>(
        hw_src: &mut A,
        jitter_src: &mut B,
    ) -> Result<Csprng, Refusal> {
        let mut hw = [0u8; SEED_BYTES];
        let mut jt = [0u8; SEED_BYTES];
        let facts = SeedFacts {
            hardware: hw_src.gather(&mut hw),
            jitter: jitter_src.gather(&mut jt),
        };
        let (hardware, jitter) = verdict(&facts)?;
        let key = mix(&hw, &jt);
        // The raw source material has served its purpose; it is a seed and must not linger.
        synthyrion_crypto::zeroize::zeroize(&mut hw);
        synthyrion_crypto::zeroize::zeroize(&mut jt);
        Ok(Csprng {
            key: Zeroizing::new(key),
            counter: 0,
            report: SeedReport { hardware, jitter },
        })
    }

    /// Where this generator's seed came from.
    pub fn report(&self) -> SeedReport {
        self.report
    }

    /// Draws taken since seeding.
    pub fn draws(&self) -> u64 {
        self.counter
    }

    /// Fill `out` with generated bytes and ratchet the state forward.
    ///
    /// The new key is squeezed BEFORE the caller's bytes, from the same stream. Recovering the state
    /// from the output therefore requires running SHAKE256 backwards, and so does recovering the
    /// previous state from the current one.
    ///
    /// There is **no output limit and no mandatory reseed interval**, and that is a decision rather
    /// than an omission: the per-draw ratchet already gives forward secrecy, SHAKE256 has no
    /// practical stream-length bound, and a reseed counter with no reachable failing test would be a
    /// gate that cannot fire. [`Csprng::reseed_from`] exists for callers who want backward secrecy
    /// after a suspected compromise, and it is explicit.
    pub fn fill(&mut self, out: &mut [u8]) {
        let mut x = Xof::shake256();
        x.absorb(DOMAIN_GEN);
        x.absorb(self.key.as_slice());
        x.absorb(&self.counter.to_le_bytes());
        x.absorb(&(out.len() as u64).to_le_bytes());
        let mut next = [0u8; STATE_BYTES];
        x.squeeze(&mut next);
        x.squeeze(out);
        self.key.as_mut_slice().copy_from_slice(&next);
        synthyrion_crypto::zeroize::zeroize(&mut next);
        self.counter = self.counter.wrapping_add(1);
    }

    /// 32 fresh bytes — the shape `synthyrion_mldsa::keygen_internal` takes as its seed `ξ` and
    /// `synthyrion_mldsa::sign` takes as its hedging value `rnd`.
    pub fn draw32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.fill(&mut out);
        out
    }

    /// A 32-byte CHALLENGE for a challenge-response channel (the :9999 signed command channel's nonce). It is `draw32` under a name that says what it is for, so a call site cannot be
    /// satisfied by anything else, and so the plant `plant_challenge_tsc` (the pre-2026-10-23 behaviour: a hash of two TSC reads and a counter, NOT entropy) has one place to live.
    /// Unpredictability comes from the seed (hardware instruction AND jitter, refused if either is missing), never from the clock at the moment of the call.
    pub fn challenge(&mut self) -> [u8; 32] {
        #[cfg(feature = "plant_challenge_tsc")]
        {
            let t0 = synthyrion_hal::tsc();
            let t1 = synthyrion_hal::tsc();
            let mut m = [0u8; 24];
            m[0..8].copy_from_slice(&t0.to_le_bytes());
            m[8..16].copy_from_slice(&t1.to_le_bytes());
            m[16..24].copy_from_slice(&self.counter.to_le_bytes());
            self.counter = self.counter.wrapping_add(1);
            let wide = synthyrion_crypto::sha512::sha512(&m);
            let mut out = [0u8; 32];
            out.copy_from_slice(&wide[..32]);
            return out;
        }
        #[allow(unreachable_code)]
        self.draw32()
    }

    /// 64 fresh bytes — a full-width draw for anything keyed at the state width.
    pub fn draw64(&mut self) -> [u8; 64] {
        let mut out = [0u8; 64];
        self.fill(&mut out);
        out
    }

    /// Absorb fresh entropy from both sources into the LIVE state, recovering from a state
    /// compromise. Refuses on exactly the same terms as seeding, and **on refusal the existing state
    /// is left untouched** — a failed reseed must not be able to weaken a generator that was fine.
    pub fn reseed_from<A: EntropySource, B: EntropySource>(
        &mut self,
        hw_src: &mut A,
        jitter_src: &mut B,
    ) -> Result<SeedReport, Refusal> {
        let mut hw = [0u8; SEED_BYTES];
        let mut jt = [0u8; SEED_BYTES];
        let facts = SeedFacts {
            hardware: hw_src.gather(&mut hw),
            jitter: jitter_src.gather(&mut jt),
        };
        let (hardware, jitter) = verdict(&facts)?;
        let mut x = Xof::shake256();
        x.absorb(DOMAIN_RESEED);
        x.absorb(self.key.as_slice());
        x.absorb(TAG_HW);
        x.absorb(&hw);
        x.absorb(TAG_JT);
        x.absorb(&jt);
        let mut next = [0u8; STATE_BYTES];
        x.squeeze(&mut next);
        self.key.as_mut_slice().copy_from_slice(&next);
        synthyrion_crypto::zeroize::zeroize(&mut next);
        synthyrion_crypto::zeroize::zeroize(&mut hw);
        synthyrion_crypto::zeroize::zeroize(&mut jt);
        self.report = SeedReport { hardware, jitter };
        Ok(self.report)
    }

    /// Reseed from the real hardware sources.
    ///
    /// **`synthyrion_suitectl callers` reports this as DEAD, and the reason is the argument at [`fill`]:
    /// there is no mandatory reseed interval by design, so nothing in this tree calls this on a
    /// schedule.** It is also DEAD for a second, sharper reason none of today's callers hit: every
    /// production consumer of this crate (`kernel::CapSecret::from_platform_entropy`,
    /// `synthyrion_pqbridge::draw`, `synthyrion_vaultctl`) constructs a fresh [`Csprng::from_hardware`] for the one
    /// call it needs and drops it, rather than holding one instance across multiple draws — so there is
    /// no LIVE generator anywhere in the tree for this to act on. This function exists for the caller
    /// [`fill`]'s doc names explicitly: one that DOES hold a long-lived instance across many draws and
    /// needs backward secrecy after a suspected compromise, without discarding and re-deriving
    /// everything downstream of it. No such long-lived holder exists in this tree yet. Wire this the day
    /// one does; do not fabricate one to satisfy the ratchet in the meantime.
    ///
    /// [`fill`]: Csprng::fill
    pub fn reseed(&mut self) -> Result<SeedReport, Refusal> {
        self.reseed_from(&mut HardwareEntropy::new(), &mut TimingJitter::new())
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// SOURCE 1 — THE CPU ENTROPY INSTRUCTION
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// `RDSEED`, falling back to `RDRAND` — reached through `synthyrion_hal`'s SAFE wrappers, which is why
/// this crate can `forbid(unsafe_code)` and still execute a privileged-adjacent instruction.
///
/// The RDSEED→RDRAND preference is `synthyrion_hal::hw_entropy`'s and is not re-implemented here.
pub struct HardwareEntropy {
    /// The instruction, as a function this crate can be handed a different version of.
    ///
    /// `None` means this target has no such instruction at all. A test supplies its own so the
    /// health check below can be **proven to fire on the real gather path** rather than only on the
    /// helper it calls — without this seam, `SourceStuck` from `HardwareEntropy` would be reachable
    /// only by a fake `Contribution`, i.e. by a test that never ran the code it was judging.
    words: Option<RawWords>,
}

/// Fill `out` with hardware words, or say why not. The production one wraps `synthyrion_hal`.
pub type RawWords = fn(&mut [u8], u32) -> Result<(), Refusal>;

/// Name reported for the hardware source.
pub const HW_SOURCE_NAME: &str = "cpu-rdseed-rdrand";

/// `synthyrion_hal::hw_entropy`, with its two failure modes separated.
#[cfg(target_arch = "x86_64")]
fn hal_words(out: &mut [u8], tries: u32) -> Result<(), Refusal> {
    if !synthyrion_hal::entropy_support().any() {
        return Err(Refusal::HardwareAbsent);
    }
    if !synthyrion_hal::hw_entropy(out, tries) {
        // `hw_entropy` is all-or-nothing: a false return means it could not complete, and it does
        // not tell us where it stopped. Reporting 0 delivered is the honest reading — the buffer is
        // not trusted and is not read.
        return Err(Refusal::HardwareDrained { delivered: 0, required: out.len() });
    }
    Ok(())
}

impl HardwareEntropy {
    /// The real instruction on a target that has one; a source that refuses everywhere else.
    pub fn new() -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            HardwareEntropy { words: Some(hal_words) }
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            HardwareEntropy { words: None }
        }
    }

    /// Substitute the instruction. **For proving the health checks fire**, and greppable: a
    /// production caller using this is visible at the call site.
    pub fn with_words(words: RawWords) -> Self {
        HardwareEntropy { words: Some(words) }
    }
}

impl Default for HardwareEntropy {
    fn default() -> Self {
        Self::new()
    }
}

impl EntropySource for HardwareEntropy {
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        let Some(words) = self.words else {
            return Err(Refusal::UnsupportedArchitecture);
        };
        words(out.as_mut_slice(), HW_TRIES_PER_WORD)?;
        // HEALTH TEST on what the instruction actually returned. A CPU (or a hypervisor) wired to
        // hand back a constant passes `hw_entropy` — it returns CF=1 every time — and would seed
        // this generator with a public value. The run is counted over 64-bit WORDS, the unit the
        // instruction produces; a byte-wise run would false-positive on a legitimate 0x0000_0000
        // limb.
        let run = longest_repeated_word_span(out);
        if run >= HW_STUCK_RUN_CEILING {
            return Err(Refusal::SourceStuck {
                source: HW_SOURCE_NAME,
                run,
                ceiling: HW_STUCK_RUN_CEILING,
            });
        }
        Ok(Contribution {
            source: HW_SOURCE_NAME,
            bytes: SEED_BYTES,
            // 8 bits per byte, VENDOR-ASSERTED. Not measured, and the basis field says so.
            min_entropy_millibits: (SEED_BYTES as u64) * 8 * 1000,
            raw_millibits_per_unit: 8000, // 8 bits per byte, asserted by the vendor, not measured
            basis: EntropyBasis::VendorAsserted,
            longest_repeated_span: run,
        })
    }
}

/// Longest span of identical consecutive 64-bit little-endian words in `buf`.
///
/// Public because it is the hardware source's whole health test.
///
/// # Why it is not called `longest_repeat_run_u64`
///
/// It was, and `synthyrion_suitectl mediation` classified it as an `interpreter` execution site — a
/// function whose NAME carries an interpretation verb and whose signature ingests `&[u8]`. The verb
/// it matched was **`run`**, which here means "a consecutive span" and not "execute". The check is
/// lexical and says so, and this tree's standing answer to a lexical false positive is to REWORD,
/// never to add a line to a baseline: putting a security finding in a baseline should always mean
/// accepting a real one. `span` is also the more accurate English.
pub fn longest_repeated_word_span(buf: &[u8]) -> usize {
    let mut best = 0usize;
    let mut run = 0usize;
    let mut prev: Option<[u8; 8]> = None;
    for chunk in buf.chunks_exact(8) {
        let mut w = [0u8; 8];
        w.copy_from_slice(chunk);
        run = if prev == Some(w) { run + 1 } else { 1 };
        prev = Some(w);
        if run > best {
            best = run;
        }
    }
    best
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// SOURCE 2 — TIMING JITTER
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Timing jitter harvested from the CPU's time-stamp counter around a data-dependent workload.
///
/// **Why this is a real second source and not theatre:** the delta measured is the cost of a short
/// arithmetic loop whose trip count depends on state the loop itself is producing, executed on a
/// core that is also servicing interrupts, cache misses, frequency transitions and (on a hosted
/// build) a preemptive scheduler. None of that is under the control of whoever might have
/// compromised the on-die entropy circuit, which is the property the ruling was reaching for.
///
/// **Why it is nonetheless the JUNIOR source:** its entropy is estimated, not asserted; the estimate
/// assumes IID, which timing data is not; and on a machine with a pinned TSC and no interrupts it
/// could legitimately collapse. That is why it has its own floor and its own stuck-test rather than
/// being trusted to make up a shortfall in the other source.
pub struct TimingJitter {
    /// The cycle counter. `None` on a target with none. A test supplies a WEDGED one, which is what
    /// makes the repetition-count test below provably able to fire on the REAL gather path — a
    /// hardware clock cannot be asked to stall on demand, so without this seam the check would be a
    /// matcher nothing could trip.
    clock: Option<fn() -> u64>,
}

/// Name reported for the jitter source.
pub const JITTER_SOURCE_NAME: &str = "tsc-timing-jitter";

impl TimingJitter {
    /// The real time-stamp counter on a target that has one; a source that refuses everywhere else.
    pub fn new() -> Self {
        #[cfg(target_arch = "x86_64")]
        {
            TimingJitter { clock: Some(synthyrion_hal::tsc) }
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            TimingJitter { clock: None }
        }
    }

    /// Substitute the clock. **For proving the health checks fire**, and greppable.
    pub fn with_clock(clock: fn() -> u64) -> Self {
        TimingJitter { clock: Some(clock) }
    }
}

impl Default for TimingJitter {
    fn default() -> Self {
        Self::new()
    }
}

impl EntropySource for TimingJitter {
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        let Some(clock) = self.clock else {
            return Err(Refusal::UnsupportedArchitecture);
        };
        let mut samples = [0u8; JITTER_SAMPLES];
        let mut x = Xof::shake256();
        x.absorb(DOMAIN_JITTER);
        let mut acc: u64 = 0x9E37_79B9_7F4A_7C15;
        for slot in samples.iter_mut() {
            let t0 = clock();
            // A workload the optimiser cannot fold away (`black_box`) whose trip count depends on
            // the accumulator, so consecutive measurements do not settle into one fixed cost.
            let trips = 17 + (acc & 0x3F);
            for _ in 0..trips {
                acc = acc.rotate_left(7) ^ acc.wrapping_mul(0x2545_F491_4F6C_DD1D);
                acc = core::hint::black_box(acc);
            }
            let t1 = clock();
            let delta = t1.wrapping_sub(t0);
            // The LOW byte only. High bits of a cycle delta are the loop's deterministic cost; the
            // low bits are where the scheduling and cache noise lives. Taking the whole delta would
            // inflate the sample alphabet with predictable structure and make the MCV estimate read
            // HIGHER than the truth — an over-claim, which is the one error a statistical test
            // cannot catch.
            *slot = (delta & 0xFF) as u8;
            // The FULL delta is absorbed, even though only the low byte is estimated. Estimating a
            // subset and absorbing the whole is conservative in the right direction: the number
            // under-claims what the sponge received.
            x.absorb(&delta.to_le_bytes());
        }
        let run = longest_repeated_byte_span(&samples);
        if run >= JITTER_STUCK_RUN_CEILING {
            return Err(Refusal::SourceStuck {
                source: JITTER_SOURCE_NAME,
                run,
                ceiling: JITTER_STUCK_RUN_CEILING,
            });
        }
        let per_sample = mcv_min_entropy_millibits(&samples);
        // TOTAL is per-sample × count. That multiplication is where the IID assumption is spent, and
        // it is why `EntropyBasis::MeasuredMcvAssumingIid` is stamped on the result.
        let total = per_sample.saturating_mul(JITTER_SAMPLES as u64);
        x.squeeze(out);
        Ok(Contribution {
            source: JITTER_SOURCE_NAME,
            bytes: SEED_BYTES,
            min_entropy_millibits: core::cmp::min(total, (SEED_BYTES as u64) * 8 * 1000),
            raw_millibits_per_unit: per_sample,
            basis: EntropyBasis::MeasuredMcvAssumingIid,
            longest_repeated_span: run,
        })
    }
}

/// Longest span of identical consecutive bytes. Named `span`, not `run`, for the reason given at
/// [`longest_repeated_word_span`].
pub fn longest_repeated_byte_span(buf: &[u8]) -> usize {
    let mut best = 0usize;
    let mut run = 0usize;
    let mut prev: Option<u8> = None;
    for &b in buf {
        run = if prev == Some(b) { run + 1 } else { 1 };
        prev = Some(b);
        if run > best {
            best = run;
        }
    }
    best
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE ENTROPY ESTIMATE — AND EXACTLY WHAT IT IS WORTH
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// NIST SP 800-90B §6.3.1 **Most Common Value** min-entropy estimate, in millibits per sample.
///
/// ```text
/// p̂    = mcv / n                                  the most common symbol's observed frequency
/// p_u  = p̂ + 2.576 · sqrt( p̂(1-p̂) / (n-1) )       the 99% upper confidence bound
/// H    = -log2( min(1, p_u) )                     min-entropy per sample
/// ```
///
/// Computed entirely in integers (parts-per-million internally, millibits out) per this project's
/// integer-first rule; there is no float and no `libm` anywhere in the path.
///
/// # WHAT THIS NUMBER IS NOT
///
/// **The MCV estimator is only valid for IID data, and this code does not test for IID.** Timing
/// deltas are emphatically not IID — they carry serial correlation from cache state, frequency
/// scaling and scheduler periodicity. SP 800-90B's non-IID track exists for exactly this case: it
/// runs ten estimators and takes the MINIMUM, and the minimum is routinely far below MCV. So:
///
/// * this is an **UPPER BOUND** on per-sample min-entropy, not the min-entropy;
/// * multiplying it by the sample count (as [`TimingJitter`] does) additionally assumes independence
///   BETWEEN samples, which is the same untested assumption a second time;
/// * therefore **the security of a seed from this crate does not rest on this number.** It rests on
///   the hardware source. This estimate's job is to *detect a collapsed jitter source*, which it does
///   well — a stuck or near-stuck TSC drives `mcv/n` toward 1 and `H` toward 0 — and its floor
///   ([`JITTER_FLOOR_MILLIBITS`]) is set as a collapse detector, not as a security budget.
///
/// An honest one-line summary, which is the one that belongs in a report: *the jitter contribution is
/// unquantified; what is quantified is that it has not collapsed.*
pub fn mcv_min_entropy_millibits(samples: &[u8]) -> u64 {
    let n = samples.len() as u64;
    if n < 2 {
        return 0;
    }
    let mut counts = [0u32; 256];
    for &s in samples {
        counts[s as usize] += 1;
    }
    let mcv = counts.iter().copied().max().unwrap_or(0) as u64;
    // p̂ in parts per million.
    let p_ppm = mcv.saturating_mul(1_000_000) / n;
    // 2.576 · sqrt( p̂(1-p̂)/(n-1) ), also in ppm.
    //   p_ppm·(1e6 - p_ppm)            = p̂(1-p̂)·1e12
    //   ÷ (n-1), integer sqrt          = sqrt(p̂(1-p̂)/(n-1))·1e6
    //   ×2576 ÷1000                    = 2.576·sqrt(...)·1e6
    let var = (p_ppm as u128) * (1_000_000u128 - p_ppm as u128) / ((n - 1) as u128);
    let term_ppm = (isqrt_u128(var) * 2576) / 1000;
    let p_upper_ppm = core::cmp::min(1_000_000u128, p_ppm as u128 + term_ppm);
    if p_upper_ppm == 0 {
        return 0;
    }
    if p_upper_ppm >= 1_000_000 {
        return 0; // -log2(1) = 0 bits. A source this concentrated contributes nothing.
    }
    // H = log2(1e6) - log2(p_upper_ppm), in millibits.
    let num = log2_millibits(1_000_000);
    let den = log2_millibits(p_upper_ppm as u64);
    num.saturating_sub(den)
}

/// Integer square root (Newton). `isqrt(x)² ≤ x < (isqrt(x)+1)²`.
pub fn isqrt_u128(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    let mut g: u128 = 1u128 << (128 - x.leading_zeros()).div_ceil(2);
    loop {
        let next = (g + x / g) / 2;
        if next >= g {
            return g;
        }
        g = next;
    }
}

/// `log2(x) × 1000`, for `x ≥ 1`, computed by shift-and-square in Q62 fixed point.
///
/// Exact on powers of two; elsewhere accurate to well under a millibit at this scale, which is
/// verified in `tests/proofs.rs` against hand-computed values rather than against itself.
pub fn log2_millibits(x: u64) -> u64 {
    if x == 0 {
        return 0;
    }
    let n = 63 - x.leading_zeros() as u64; // ⌊log2 x⌋
    let mut result_q16: u64 = n << 16;
    // z = x / 2ⁿ in Q62, so z ∈ [2^62, 2^63) and z·z < 2^126 fits a u128.
    // Q62 so `z*z` cannot overflow a u128. `n > 62` only for x >= 2^63, hence the shift down.
    let mut z: u128 = if n <= 62 { (x as u128) << (62 - n) } else { (x as u128) >> (n - 62) };
    let mut bit: u64 = 1 << 15;
    for _ in 0..16 {
        z = (z * z) >> 62; // z ∈ [2^62, 2^64)
        if z >= (1u128 << 63) {
            result_q16 |= bit;
            z >>= 1;
        }
        bit >>= 1;
    }
    (result_q16 * 1000) >> 16
}

#[cfg(test)]
mod tests {
    //! TIER 1 — ISOLATED. The three things no integration test can reach: the PRIVATE key field
    //! (so the ratchet can be observed rather than inferred), the arithmetic helpers at their
    //! degenerate inputs, and the sponge's response to a source that lies.

    use super::*;

    /// A source that always delivers the same bytes with a claimed entropy figure — the lever every
    /// refusal test pulls.
    struct Fixed {
        byte: u8,
        millibits: u64,
        name: &'static str,
    }
    impl EntropySource for Fixed {
        fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
            out.fill(self.byte);
            Ok(Contribution {
                source: self.name,
                bytes: SEED_BYTES,
                min_entropy_millibits: self.millibits,
                raw_millibits_per_unit: 8000,
                basis: EntropyBasis::VendorAsserted,
                longest_repeated_span: 0,
            })
        }
    }

    /// The key really does change on every draw, read from the PRIVATE field. An external observer
    /// of `fill` cannot distinguish a ratcheting state from a counter-only construction.
    #[test]
    fn the_state_ratchets_on_every_draw() {
        let mut g = Csprng::from_sources(
            &mut Fixed { byte: 0xAA, millibits: 512_000, name: "a" },
            &mut Fixed { byte: 0x55, millibits: 512_000, name: "b" },
        )
        .expect("both fixed sources clear their floors");
        let mut seen: [[u8; STATE_BYTES]; 33] = [[0; STATE_BYTES]; 33];
        seen[0].copy_from_slice(g.key.as_slice());
        for slot in seen.iter_mut().skip(1) {
            let _ = g.draw32();
            slot.copy_from_slice(g.key.as_slice());
        }
        let mut repeats = 0usize;
        for (i, a) in seen.iter().enumerate() {
            for b in seen.iter().skip(i + 1) {
                if a == b {
                    repeats += 1;
                }
            }
        }
        assert_eq!(repeats, 0, "the 33 observed states must be pairwise distinct");
        assert_eq!(g.draws(), 32, "counter must track draws");
    }

    /// `log2_millibits` is exact on powers of two, and correct against values computed by hand.
    #[test]
    fn log2_millibits_is_right_where_the_answer_is_known() {
        for p in 0..40u64 {
            assert_eq!(log2_millibits(1 << p), p * 1000, "log2(2^{p}) must be exactly {p} bits");
        }
        // log2(3) = 1.5849625007…  → 1584 millibits after the Q16 truncation.
        assert_eq!(log2_millibits(3), 1584);
        // log2(10) = 3.3219280949… → 3321
        assert_eq!(log2_millibits(10), 3321);
        // log2(1_000_000) = 19.9315685693… → 19931
        assert_eq!(log2_millibits(1_000_000), 19931);
        assert_eq!(log2_millibits(0), 0, "defined as 0 so the estimator has no panic path");
    }

    /// The integer square root, at the boundaries where an off-by-one would hide.
    #[test]
    fn isqrt_brackets_its_input() {
        for x in [0u128, 1, 2, 3, 4, 8, 15, 16, 17, 999_999, 1_000_000, u64::MAX as u128] {
            let r = isqrt_u128(x);
            assert!(r * r <= x, "isqrt({x})={r} but r² > x");
            assert!((r + 1) * (r + 1) > x, "isqrt({x})={r} but (r+1)² ≤ x");
        }
    }

    /// **THE ESTIMATOR CAN REACH ZERO.** A constant stream must estimate at 0 bits — if it did not,
    /// the jitter floor would be a gate nothing could trip and the whole health check would be
    /// decorative.
    #[test]
    fn a_constant_stream_estimates_at_zero_bits() {
        let flat = [7u8; JITTER_SAMPLES];
        assert_eq!(mcv_min_entropy_millibits(&flat), 0, "a constant sample set has no entropy");
        // …and a uniform one does not.
        let mut spread = [0u8; JITTER_SAMPLES];
        for (i, s) in spread.iter_mut().enumerate() {
            *s = (i % 256) as u8;
        }
        let h = mcv_min_entropy_millibits(&spread);
        assert!(h > 6_000, "a uniform byte stream must estimate well above 6 bits, got {h} mbit");
        assert!(h <= 8_000, "and it cannot exceed 8 bits per byte, got {h} mbit");
    }

    /// Degenerate populations do not panic and do not over-claim.
    #[test]
    fn the_estimator_refuses_to_answer_from_nothing() {
        assert_eq!(mcv_min_entropy_millibits(&[]), 0);
        assert_eq!(mcv_min_entropy_millibits(&[1]), 0);
    }

    /// The repeat-run detectors count what they say they count.
    #[test]
    fn repeat_run_detectors_measure_runs_not_totals() {
        assert_eq!(longest_repeated_byte_span(&[]), 0);
        assert_eq!(longest_repeated_byte_span(&[9]), 1);
        assert_eq!(longest_repeated_byte_span(&[1, 1, 2, 1, 1, 1]), 3, "the longest run is the last three");
        // Words, not bytes: sixteen 0x00 bytes are TWO identical words, not sixteen.
        assert_eq!(longest_repeated_word_span(&[0u8; 16]), 2);
        assert_eq!(longest_repeated_word_span(&[0u8; 7]), 0, "a partial word is not a word");
    }
}
