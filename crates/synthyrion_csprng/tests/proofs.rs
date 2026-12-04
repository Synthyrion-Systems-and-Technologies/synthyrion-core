// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_csprng`.
//!
//! A CSPRNG is the hardest thing in this tree to test honestly, because **a broken one produces
//! output that looks fine**. Every statistical test in existence passes on a stream generated from a
//! constant seed. So none of the properties below is statistical. They are:
//!
//! | # | claim | what would break it |
//! |---|---|---|
//! | P1 | the live hardware path seeds on THIS machine, and says what it rests on | a report that claims measurement it did not perform |
//! | P2 | the mix depends on EACH source separately | a source that is absorbed but ignored |
//! | P3 | the mix is order-sensitive | framing that lets `hw` and `jitter` be swapped |
//! | P4 | no draw ever repeats | a ratchet that does not ratchet |
//! | P5 | the same inputs give the same mix | a mix with hidden state, which would make P2 untrustworthy |
//! | P6 | **every refusal arm actually fires**, one test per arm | a fallback that silently engages |
//! | P7 | a refusal is NON-VACUOUS — the same call with healthy sources succeeds | a constructor that refuses everything |
//! | P8 | two live hardware seedings differ | a seed that is not fresh |
//! | P9 | a failed reseed leaves the live state untouched | a reseed that can weaken a healthy generator |

use synthyrion_csprng::*;
use std::collections::HashSet;

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// TEST SOURCES — the lever that makes every refusal arm reachable without a live CPU
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Delivers a chosen pattern with a chosen entropy claim. `run` lets a test hand back a
/// contribution that already reports a wedged source.
struct Scripted {
    name: &'static str,
    pattern: u8,
    millibits: u64,
    run: usize,
}

impl Scripted {
    fn healthy(name: &'static str, pattern: u8) -> Self {
        Scripted { name, pattern, millibits: 512_000, run: 1 }
    }
}

impl EntropySource for Scripted {
    fn gather(&mut self, out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        for (i, b) in out.iter_mut().enumerate() {
            *b = self.pattern ^ (i as u8);
        }
        Ok(Contribution {
            source: self.name,
            bytes: SEED_BYTES,
            min_entropy_millibits: self.millibits,
            raw_millibits_per_unit: 8000,
            basis: EntropyBasis::VendorAsserted,
            longest_repeated_span: self.run,
        })
    }
}

/// Refuses, with the exact refusal a test wants to see propagate.
struct Refuses(Refusal);

impl EntropySource for Refuses {
    fn gather(&mut self, _out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
        Err(self.0)
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P1 — THE LIVE PATH, AND WHAT IT RESTS ON
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The real constructor works on this machine, and its report names the basis of each number rather
/// than presenting two different kinds of claim as one.
///
/// **This test does not assert that the machine HAS RDSEED** — that would make the whole suite
/// unrunnable on a CPU without it, which is a fact about the CPU and not a defect in this crate. It
/// asserts the two-way split: either a generator with a well-formed report, or a refusal naming why.
#[test]
fn proof_p1_the_live_hardware_path_reports_its_own_basis() {
    match Csprng::from_hardware() {
        Ok(g) => {
            let r = g.report();
            assert_eq!(
                (r.hardware.basis, r.jitter.basis),
                (EntropyBasis::VendorAsserted, EntropyBasis::MeasuredMcvAssumingIid),
                "the two contributions must carry DIFFERENT bases: one relayed, one measured"
            );
            assert_eq!(r.hardware.source, HW_SOURCE_NAME);
            assert_eq!(r.jitter.source, JITTER_SOURCE_NAME);
            assert_eq!(
                r.hardware.bytes + r.jitter.bytes,
                SEED_BYTES * 2,
                "both sources must have delivered a full width"
            );
            assert!(
                r.jitter.min_entropy_millibits >= JITTER_FLOOR_MILLIBITS,
                "a generator exists, so jitter cleared its floor: {} < {}",
                r.jitter.min_entropy_millibits,
                JITTER_FLOOR_MILLIBITS
            );
            println!(
                "MEASURED on this machine: hw={} mbit ({:?}, longest word run {}) | \
                 jitter={} mbit ({:?}, {} mbit/sample raw x {} samples, longest sample run {}) |                  total(capped)={} mbit | jitter floor {} mbit",
                r.hardware.min_entropy_millibits,
                r.hardware.basis,
                r.hardware.longest_repeated_span,
                r.jitter.min_entropy_millibits,
                r.jitter.basis,
                r.jitter.raw_millibits_per_unit,
                JITTER_SAMPLES,
                r.jitter.longest_repeated_span,
                r.total_min_entropy_millibits(),
                JITTER_FLOOR_MILLIBITS
            );
        }
        Err(e) => {
            println!("REFUSED on this machine: {:?} — {}", e, e.describe());
            // A refusal here is a legitimate outcome. What is NOT legitimate is a refusal that
            // still handed something back, and that is unrepresentable: the Err arm has no
            // generator in it.
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P2 — INDEPENDENCE: THE MIX DEPENDS ON EACH SOURCE, TESTED SEPARATELY
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Flip every one of the 512 bits of the HARDWARE input, one at a time, holding jitter fixed. Every
/// flip must move the mix.
///
/// This is the property that catches "the second source is absorbed and then ignored" — the exact
/// shape a XOR-cancellation or a mis-ordered absorb would take, and one no statistical test on the
/// output could see.
#[test]
fn proof_p2a_every_single_bit_of_the_hardware_input_moves_the_mix() {
    let base_hw = [0x00u8; SEED_BYTES];
    let jitter = [0x5Au8; SEED_BYTES];
    let base = mix(&base_hw, &jitter);
    let mut unchanged = 0usize;
    let mut flips = 0usize;
    let mut min_bits_moved = usize::MAX;
    for byte in 0..SEED_BYTES {
        for bit in 0..8 {
            let mut hw = base_hw;
            hw[byte] ^= 1 << bit;
            let got = mix(&hw, &jitter);
            flips += 1;
            if got == base {
                unchanged += 1;
            }
            let moved: usize =
                got.iter().zip(base.iter()).map(|(a, b)| (a ^ b).count_ones() as usize).sum();
            min_bits_moved = min_bits_moved.min(moved);
        }
    }
    assert_eq!(flips, SEED_BYTES * 8, "the sweep must cover every bit of the hardware input");
    assert_eq!(unchanged, 0, "{unchanged} of {flips} hardware bit-flips left the mix identical");
    assert!(min_bits_moved > 128, "weakest avalanche moved only {min_bits_moved} of 512 bits");
}

/// The same sweep on the JITTER input, holding hardware fixed. Stated as its own test because "the
/// mix changes when the input changes" is two claims and a combined sweep would pass while one of
/// them was false.
#[test]
fn proof_p2b_every_single_bit_of_the_jitter_input_moves_the_mix() {
    let hw = [0xA5u8; SEED_BYTES];
    let base_jitter = [0x00u8; SEED_BYTES];
    let base = mix(&hw, &base_jitter);
    let mut unchanged = 0usize;
    let mut flips = 0usize;
    let mut min_bits_moved = usize::MAX;
    for byte in 0..SEED_BYTES {
        for bit in 0..8 {
            let mut jitter = base_jitter;
            jitter[byte] ^= 1 << bit;
            let got = mix(&hw, &jitter);
            flips += 1;
            if got == base {
                unchanged += 1;
            }
            let moved: usize =
                got.iter().zip(base.iter()).map(|(a, b)| (a ^ b).count_ones() as usize).sum();
            min_bits_moved = min_bits_moved.min(moved);
        }
    }
    assert_eq!(flips, SEED_BYTES * 8, "the sweep must cover every bit of the jitter input");
    assert_eq!(unchanged, 0, "{unchanged} of {flips} jitter bit-flips left the mix identical");
    assert!(min_bits_moved > 128, "weakest avalanche moved only {min_bits_moved} of 512 bits");
}

/// **A COMPROMISED SOURCE CANNOT CANCEL A GOOD ONE.** Under `key = hw ⊕ jitter`, a source that knows
/// the other's output can force the key to any chosen value — set `hw = jitter ⊕ target`. Here it
/// cannot: the same relationship produces 512 different keys for 512 different `jitter` values.
#[test]
fn proof_p2c_a_source_that_knows_the_other_cannot_steer_the_output() {
    let target = [0xCCu8; SEED_BYTES];
    let mut produced = HashSet::new();
    let mut hit_the_target = 0usize;
    for k in 0..512u32 {
        let mut jitter = [0u8; SEED_BYTES];
        jitter[..4].copy_from_slice(&k.to_le_bytes());
        // The XOR attack, executed exactly: hw is chosen with full knowledge of jitter.
        let mut hw = [0u8; SEED_BYTES];
        for i in 0..SEED_BYTES {
            hw[i] = jitter[i] ^ target[i];
        }
        let key = mix(&hw, &jitter);
        if key == target {
            hit_the_target += 1;
        }
        produced.insert(key);
    }
    assert_eq!(hit_the_target, 0, "the XOR-cancellation attack must never reach the chosen key");
    assert_eq!(produced.len(), 512, "each of the 512 attempts must land on a DIFFERENT key");
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P3 — THE TWO HALVES ARE NOT INTERCHANGEABLE
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// `mix(a, b) != mix(b, a)`. Both halves are 64 bytes, so length framing alone would NOT separate
/// them — the `"HW"` / `"JT"` tags are what does, and this is the test that would notice if someone
/// tidied them away.
#[test]
fn proof_p3_the_two_halves_are_framed_and_not_merely_concatenated() {
    let mut collisions = 0usize;
    let mut trials = 0usize;
    for k in 0..256u32 {
        let mut a = [0u8; SEED_BYTES];
        let mut b = [0u8; SEED_BYTES];
        a[..4].copy_from_slice(&k.to_le_bytes());
        b[..4].copy_from_slice(&(k ^ 0xFFFF).to_le_bytes());
        b[8] = 1;
        trials += 1;
        if mix(&a, &b) == mix(&b, &a) {
            collisions += 1;
        }
    }
    assert_eq!(trials, 256, "the sweep must not be empty");
    assert_eq!(collisions, 0, "swapping the two halves must always change the key");
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P4 — NO DRAW EVER REPEATS
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// 4096 consecutive 32-byte draws, all distinct — and the state after them is distinct from all
/// 4096 states before them.
///
/// # How this test was proven able to fail
///
/// A passing "no duplicates" assertion is worthless unless a broken generator trips it. `fill` was
/// temporarily edited to skip the ratchet (`self.key` left unchanged, `self.counter` frozen) and this
/// test was re-run; it reported `4095 duplicate(s) among 4096 draws` and went RED. The edit was then
/// removed. The transcript of both runs is in the lane report.
#[test]
fn proof_p4_no_draw_is_ever_repeated() {
    let mut g = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted::healthy("jt", 0x22),
    )
    .expect("scripted healthy sources must seed");
    const DRAWS: usize = 4096;
    let mut seen: HashSet<[u8; 32]> = HashSet::with_capacity(DRAWS);
    for _ in 0..DRAWS {
        seen.insert(g.draw32());
    }
    assert_eq!(
        DRAWS - seen.len(),
        0,
        "{} duplicate(s) among {DRAWS} draws",
        DRAWS - seen.len()
    );
    assert_eq!(g.draws(), DRAWS as u64, "every draw must advance the counter");
}

/// The counter alone is not what makes draws differ. Two generators seeded IDENTICALLY diverge the
/// moment their draw SIZES differ, because the length is absorbed too — so a caller cannot get the
/// same bytes out by asking for them in a different shape.
#[test]
fn proof_p4b_the_draw_length_is_bound_into_the_stream() {
    let mut a = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted::healthy("jt", 0x22),
    )
    .unwrap();
    let mut b = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted::healthy("jt", 0x22),
    )
    .unwrap();
    let wide = b.draw64();
    let narrow = a.draw32();
    assert_ne!(
        narrow[..],
        wide[..32],
        "a 32-byte draw must NOT be the prefix of a 64-byte draw from an identically seeded twin —          if it is, the requested length is not bound into the stream"
    );
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P5 — THE MIX IS A FUNCTION, WITH NO HIDDEN STATE
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Same inputs, same key — every time. This is what makes P2 and P3 mean anything: if `mix` carried
/// hidden state, "the output changed" would prove nothing about the input.
#[test]
fn proof_p5_the_mix_is_deterministic_in_its_two_arguments() {
    let hw = [0x3Cu8; SEED_BYTES];
    let jt = [0xC3u8; SEED_BYTES];
    let first = mix(&hw, &jt);
    for round in 0..64 {
        assert_eq!(mix(&hw, &jt), first, "mix must be a pure function (round {round})");
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P6 — EVERY REFUSAL ARM FIRES. ONE TEST PER ARM.
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The hardware source is absent. **No generator is produced and no fallback engages.**
#[test]
fn proof_p6a_absent_hardware_refuses() {
    let got = Csprng::from_sources(
        &mut Refuses(Refusal::HardwareAbsent),
        &mut Scripted::healthy("jt", 0x22),
    )
    .err();
    assert_eq!(
        got,
        Some(Refusal::HardwareAbsent),
        "a missing hardware source must refuse, not fall back to jitter alone"
    );
}

/// The jitter source is absent. Symmetric, and stated separately: "refuse if EITHER is missing" is
/// two claims, and a constructor that only checked the first would pass a combined test.
#[test]
fn proof_p6b_absent_jitter_refuses() {
    let got = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Refuses(Refusal::SourceStuck {
            source: JITTER_SOURCE_NAME,
            run: 1024,
            ceiling: JITTER_STUCK_RUN_CEILING,
        }),
    )
    .err();
    assert_eq!(
        got,
        Some(Refusal::SourceStuck {
            source: JITTER_SOURCE_NAME,
            run: 1024,
            ceiling: JITTER_STUCK_RUN_CEILING
        }),
        "a wedged jitter source must refuse, not fall back to RDSEED alone"
    );
}

/// The hardware source drained mid-fill.
#[test]
fn proof_p6c_a_drained_hardware_source_refuses() {
    let got = Csprng::from_sources(
        &mut Refuses(Refusal::HardwareDrained { delivered: 0, required: SEED_BYTES }),
        &mut Scripted::healthy("jt", 0x22),
    )
    .err();
    assert_eq!(got, Some(Refusal::HardwareDrained { delivered: 0, required: SEED_BYTES }));
}

/// The hardware source delivered, but below its floor.
#[test]
fn proof_p6d_hardware_below_its_floor_refuses() {
    let thin = HW_FLOOR_MILLIBITS - 1;
    let got = Csprng::from_sources(
        &mut Scripted { name: "hw", pattern: 0x11, millibits: thin, run: 1 },
        &mut Scripted::healthy("jt", 0x22),
    )
    .err();
    assert_eq!(
        got,
        Some(Refusal::BelowEntropyFloor {
            source: "hw",
            measured_millibits: thin,
            floor_millibits: HW_FLOOR_MILLIBITS
        }),
        "one millibit under the floor must refuse — the boundary is where a floor is tested"
    );
}

/// The jitter source delivered, but below ITS (different, lower) floor. Proves the two floors are
/// separately enforced rather than one number applied twice.
#[test]
fn proof_p6e_jitter_below_its_own_lower_floor_refuses() {
    let thin = JITTER_FLOOR_MILLIBITS - 1;
    // This value is comfortably ABOVE nothing and comfortably BELOW the jitter floor; it is also far
    // below the HARDWARE floor, which is what makes the next assertion meaningful.
    assert!(thin < HW_FLOOR_MILLIBITS, "the two floors must actually differ for this test to bite");
    let got = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted { name: "jt", pattern: 0x22, millibits: thin, run: 1 },
    )
    .err();
    assert_eq!(
        got,
        Some(Refusal::BelowEntropyFloor {
            source: "jt",
            measured_millibits: thin,
            floor_millibits: JITTER_FLOOR_MILLIBITS
        })
    );
}

/// A value between the two floors is ACCEPTED for jitter and REFUSED for hardware — the single
/// observation that proves the asymmetry is real and not decorative.
#[test]
fn proof_p6f_the_two_floors_are_different_numbers_and_both_are_load_bearing() {
    let between = (JITTER_FLOOR_MILLIBITS + HW_FLOOR_MILLIBITS) / 2;
    let as_jitter = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted { name: "jt", pattern: 0x22, millibits: between, run: 1 },
    )
    .is_ok();
    let as_hardware = Csprng::from_sources(
        &mut Scripted { name: "hw", pattern: 0x11, millibits: between, run: 1 },
        &mut Scripted::healthy("jt", 0x22),
    )
    .is_ok();
    assert_eq!(
        (as_jitter, as_hardware),
        (true, false),
        "{between} mbit must pass as jitter and fail as hardware"
    );
}

/// BOTH sources fail. The hardware refusal is reported — and, critically, the jitter source was
/// still CONSULTED, because a report that stops at the first failure cannot tell a one-source
/// problem from a two-source one.
#[test]
fn proof_p6g_both_sources_are_consulted_even_when_the_first_has_already_failed() {
    struct Counting<'a>(&'a std::cell::Cell<usize>);
    impl EntropySource for Counting<'_> {
        fn gather(&mut self, _out: &mut [u8; SEED_BYTES]) -> Result<Contribution, Refusal> {
            self.0.set(self.0.get() + 1);
            Err(Refusal::SourceStuck { source: "jt", run: 99, ceiling: JITTER_STUCK_RUN_CEILING })
        }
    }
    let calls = std::cell::Cell::new(0usize);
    let got = Csprng::from_sources(&mut Refuses(Refusal::HardwareAbsent), &mut Counting(&calls)).err();
    assert_eq!(calls.get(), 1, "the second source must be consulted even after the first refused");
    assert_eq!(got, Some(Refusal::HardwareAbsent), "the FIRST refusal is the one reported");
}

/// **THE REPETITION-COUNT TEST FIRES ON THE REAL GATHER PATH, NOT ON A FAKE CONTRIBUTION.**
///
/// P6b above hands `from_sources` a source that has ALREADY decided to refuse. That proves the
/// refusal propagates; it proves nothing about whether `TimingJitter::gather` — the code that
/// actually reads a clock, takes 1024 samples and runs the RCT — can ever reach its own `Err`. A
/// hardware clock cannot be asked to stall on demand, so the only way to know is to hand the real
/// gather a wedged one, which is what `TimingJitter::with_clock` exists for.
///
/// A stalled counter makes every delta 0, so every sample is 0, so the run is the whole population.
#[test]
fn proof_p6h_a_stalled_clock_is_caught_by_the_real_jitter_gather() {
    fn wedged() -> u64 {
        0x1234_5678
    }
    let mut src = TimingJitter::with_clock(wedged);
    let mut buf = [0u8; SEED_BYTES];
    let got = src.gather(&mut buf).err();
    assert_eq!(
        got,
        Some(Refusal::SourceStuck {
            source: JITTER_SOURCE_NAME,
            run: JITTER_SAMPLES,
            ceiling: JITTER_STUCK_RUN_CEILING
        }),
        "a clock that never advances must be caught, and the run must be the whole population"
    );
    assert_eq!(buf, [0u8; SEED_BYTES], "a refusing source must not leave bytes a caller could use");
}

/// THE CONTROL for P6h: an advancing clock gets through the same code. Without it, a `gather` that
/// refused unconditionally would satisfy the test above.
///
/// The synthetic clock advances by a varying amount so the low byte of the delta moves — which is
/// exactly the signal the estimator is measuring, and the reason a monotonic +1 clock would NOT do
/// as a control (it produces one constant delta and would trip the same RCT).
#[test]
fn proof_p6h_control_an_advancing_clock_gets_through_the_same_code() {
    use std::sync::atomic::{AtomicU64, Ordering};
    static T: AtomicU64 = AtomicU64::new(0);
    fn stepping() -> u64 {
        // splitmix64 over the call counter. A LINEAR clock will NOT do as a control and the first
        // draft of this test proved it: `f(n) = a*n + c` makes every delta exactly `a`, so every
        // low byte is identical and the RCT trips — the "healthy" control failed for the same
        // reason the wedged case does. A mixing function makes successive deltas span the byte
        // range, which is what a live TSC under scheduling noise looks like to this estimator.
        let n = T.fetch_add(1, Ordering::Relaxed);
        let mut z = n.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    let mut src = TimingJitter::with_clock(stepping);
    let mut buf = [0u8; SEED_BYTES];
    let got = src.gather(&mut buf).expect("an advancing clock must get through");
    assert_eq!(got.source, JITTER_SOURCE_NAME);
    assert_eq!(got.basis, EntropyBasis::MeasuredMcvAssumingIid);
    assert_ne!(buf, [0u8; SEED_BYTES], "a successful gather must have written the buffer");
}

/// **THE SAME PROOF FOR THE HARDWARE SOURCE.** A CPU (or a hypervisor) wired to return a CONSTANT
/// from `RDSEED` sets CF=1 every time, so `synthyrion_hal::hw_entropy` returns `true` and every other
/// check in this crate is satisfied — the seed would be a public value. The run is counted over
/// 64-bit WORDS, the unit the instruction produces, so 64 bytes of one repeated word is a run of 8.
#[test]
fn proof_p6i_a_constant_rdseed_is_caught_by_the_real_hardware_gather() {
    fn stuck(out: &mut [u8], _tries: u32) -> Result<(), Refusal> {
        out.fill(0xAB); // CF=1 every time, and the same word every time
        Ok(())
    }
    let mut src = HardwareEntropy::with_words(stuck);
    let mut buf = [0u8; SEED_BYTES];
    let got = src.gather(&mut buf).err();
    assert_eq!(
        got,
        Some(Refusal::SourceStuck {
            source: HW_SOURCE_NAME,
            run: SEED_BYTES / 8,
            ceiling: HW_STUCK_RUN_CEILING
        }),
        "a constant-returning entropy instruction must be caught by the run test"
    );
    // AND THE CONTROL, in the same test because the pair is the evidence: a filler with DISTINCT
    // words gets through the identical code path.
    fn healthy(out: &mut [u8], _tries: u32) -> Result<(), Refusal> {
        for (i, b) in out.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(37).wrapping_add(11);
        }
        Ok(())
    }
    let ok = HardwareEntropy::with_words(healthy).gather(&mut buf).expect("distinct words pass");
    assert_eq!(
        (ok.source, ok.longest_repeated_span, ok.basis),
        (HW_SOURCE_NAME, 1, EntropyBasis::VendorAsserted),
        "a healthy hardware source must report a run of 1 and get through"
    );
}

/// **THE HARDWARE CEILING IS A BOUNDARY THIS BUFFER CAN ACTUALLY CROSS**, which is the property the
/// original single ceiling of 21 did not have: 64 bytes is 8 words, so no run in it could ever reach
/// 21 and the check was unreachable arithmetic.
///
/// Both sides are observed against the SAME buffer width the real gather uses.
#[test]
fn proof_p6i_control_the_hardware_ceiling_is_crossable_at_this_buffer_width() {
    // Eight DISTINCT words — the shape a working RDSEED produces.
    let mut distinct = [0u8; SEED_BYTES];
    for (i, b) in distinct.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    // Eight IDENTICAL words — the shape a wired-to-constant one produces.
    let same = [0xABu8; SEED_BYTES];
    assert_eq!(
        (longest_repeated_word_span(&distinct), longest_repeated_word_span(&same)),
        (1, SEED_BYTES / 8),
        "the two shapes must land on opposite sides of a ceiling of {HW_STUCK_RUN_CEILING}"
    );
    assert_eq!(
        (
            longest_repeated_word_span(&distinct) >= HW_STUCK_RUN_CEILING,
            longest_repeated_word_span(&same) >= HW_STUCK_RUN_CEILING
        ),
        (false, true),
        "a ceiling no run in a {SEED_BYTES}-byte buffer can reach is not a check"
    );
    // The arithmetic that made the single shared ceiling unreachable is pinned as a COMPILE-TIME
    // assertion in the crate itself (`the_two_ceilings_are_not_interchangeable`), not here: a build
    // error is strictly stronger than a test failure, and clippy correctly points out that a
    // constant comparison in a runtime assert is an assertion that never evaluates anything.
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P7 — THE REFUSALS ARE NON-VACUOUS
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The control for all of P6: with two healthy sources the SAME call succeeds. Without this, a
/// constructor that returned `Err` unconditionally would pass every test above.
#[test]
fn proof_p7_two_healthy_sources_do_produce_a_generator() {
    let g = Csprng::from_sources(
        &mut Scripted::healthy("hw", 0x11),
        &mut Scripted::healthy("jt", 0x22),
    );
    assert_eq!(
        g.as_ref().err(),
        None,
        "the refusal tests are only evidence if this control passes"
    );
    let r = g.unwrap().report();
    assert_eq!((r.hardware.source, r.jitter.source), ("hw", "jt"));
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// ENGINE PROOFS (tier lane 7, 2026-09-13) — the ruling and the framing, quantified with synthyrion_verify
// ═════════════════════════════════════════════════════════════════════════════════════════════════
//
// P7b below enumerates the SHAPE of `SeedFacts` (Ok/Err on each side, four cases) with one healthy
// contribution and one refusal. It cannot see a floor that is off by one, a floor applied to the
// wrong source, the wrong refusal propagating, or a refusal that names the wrong source or number —
// every case it builds sits far from both floors. E1 sweeps the whole decision at the boundaries
// with the engine; the oracle is the ruling as documented, with both floors transcribed as LITERALS
// (256 bits relayed, 64 bits measured) rather than read back from the crate's constants.

use synthyrion_verify::{for_all, for_all_pairs};

const RULING_HW_FLOOR: u64 = 256_000;
const RULING_JITTER_FLOOR: u64 = 64_000;

fn contribution(source: &'static str, millibits: u64) -> Contribution {
    Contribution {
        source,
        bytes: SEED_BYTES,
        min_entropy_millibits: millibits,
        raw_millibits_per_unit: 8000,
        basis: EntropyBasis::VendorAsserted,
        longest_repeated_span: 1,
    }
}

/// One side of `SeedFacts`: every refusal variant, and contributions on both sides of BOTH floors.
fn side(source: &'static str) -> Vec<Result<Contribution, Refusal>> {
    let mut v: Vec<Result<Contribution, Refusal>> = vec![
        Err(Refusal::HardwareAbsent),
        Err(Refusal::HardwareDrained { delivered: 40, required: SEED_BYTES }),
        Err(Refusal::SourceStuck { source, run: 3, ceiling: HW_STUCK_RUN_CEILING }),
        Err(Refusal::BelowEntropyFloor { source, measured_millibits: 1, floor_millibits: 2 }),
        Err(Refusal::UnsupportedArchitecture),
    ];
    for m in [0, 63_999, 64_000, 64_001, 255_999, 256_000, 256_001, 512_000] {
        v.push(Ok(contribution(source, m)));
    }
    v
}

/// E1 — `verdict` IS the ruling, over every (hardware, jitter) pair in the boundary domain: the
/// first refusal propagates unchanged (hardware before jitter), then each source is held to ITS OWN
/// floor with a refusal naming that source, its measured figure and its floor, and only a pair
/// clearing both is accepted, returned in order.
#[test]
fn proof_engine_verdict_is_the_ruling_at_every_boundary() {
    assert_eq!((HW_FLOOR_MILLIBITS, JITTER_FLOOR_MILLIBITS), (RULING_HW_FLOOR, RULING_JITTER_FLOOR));
    let hw = side("hw");
    let jt = side("jt");
    let oracle = |h: &Result<Contribution, Refusal>, j: &Result<Contribution, Refusal>| -> Result<(Contribution, Contribution), Refusal> {
        let h = (*h)?;
        let j = (*j)?;
        if h.min_entropy_millibits < RULING_HW_FLOOR {
            return Err(Refusal::BelowEntropyFloor { source: "hw", measured_millibits: h.min_entropy_millibits, floor_millibits: RULING_HW_FLOOR });
        }
        if j.min_entropy_millibits < RULING_JITTER_FLOOR {
            return Err(Refusal::BelowEntropyFloor { source: "jt", measured_millibits: j.min_entropy_millibits, floor_millibits: RULING_JITTER_FLOOR });
        }
        Ok((h, j))
    };
    let v = for_all_pairs(&hw, &jt, |h, j| verdict(&SeedFacts { hardware: *h, jitter: *j }) == oracle(h, j));
    assert!(v.is_proven_nonvacuous(), "verdict departs from the ruling at {:?}", v.counterexample());
    assert_eq!(v.cases(), 13 * 13, "every pair in the boundary domain reached the predicate");

    // Non-vacuity of the decision itself: hardware clears at {256_000, 256_001, 512_000} (3 values),
    // jitter at every Ok value >= 64_000 (6 values) — 18 acceptances, counted independently.
    let accepted = hw.iter().flat_map(|h| jt.iter().map(move |j| (h, j)))
        .filter(|(h, j)| verdict(&SeedFacts { hardware: **h, jitter: **j }).is_ok())
        .count();
    assert_eq!(accepted, 3 * 6, "the accepting region is exactly both-floors-cleared");
}

/// 16 seed buffers, each a distinct fill, so pairs of them sweep the framing.
fn buffers() -> Vec<[u8; SEED_BYTES]> {
    (0u8..16)
        .map(|k| {
            let mut b = [0u8; SEED_BYTES];
            for (i, x) in b.iter_mut().enumerate() {
                *x = k.wrapping_mul(17) ^ (i as u8).wrapping_mul(k | 1);
            }
            b
        })
        .collect()
}

/// E2 — the mix is FRAMED, not symmetric: over every ordered pair of distinct buffers,
/// `mix(a, b) != mix(b, a)`; and it separates inputs: all 256 ordered pairs give 256 distinct keys.
/// A mix that combined the halves commutatively (XOR, sum, sorted absorb) passes P3's one pair only
/// if that pair happens to collide; here every pair must hold.
#[test]
fn proof_engine_the_mix_is_order_sensitive_and_separates_every_pair() {
    let bufs = buffers();
    assert_eq!(bufs.iter().collect::<HashSet<_>>().len(), 16, "the 16 fills are distinct");
    let v = for_all_pairs(&bufs, &bufs, |a, b| a == b || mix(a, b) != mix(b, a));
    assert!(v.is_proven_nonvacuous(), "mix is symmetric on a pair: {:?}", v.counterexample().map(|(a, b)| (a[0], b[0])));
    assert_eq!(v.cases(), 256);

    let keys: Vec<[u8; STATE_BYTES]> = bufs.iter().flat_map(|a| bufs.iter().map(move |b| mix(a, b))).collect();
    let distinct = keys.iter().collect::<HashSet<_>>().len();
    let d = for_all(0..keys.len(), |&i| keys.iter().enumerate().all(|(j, k)| j == i || *k != keys[i]));
    assert!(d.is_proven_nonvacuous(), "two ordered pairs share a key at index {:?}", d.counterexample());
    assert_eq!((d.cases(), distinct), (256, 256));
}

/// `verdict` is a pure function of `SeedFacts`, so the whole decision is reachable without any
/// source at all. Enumerated exhaustively over the shape of the input.
#[test]
fn proof_p7b_the_verdict_is_reachable_through_its_own_inputs() {
    let ok = Contribution {
        source: "s",
        bytes: SEED_BYTES,
        min_entropy_millibits: 512_000,
        raw_millibits_per_unit: 8000,
        basis: EntropyBasis::VendorAsserted,
        longest_repeated_span: 1,
    };
    let bad = Refusal::HardwareAbsent;
    /// `(hardware, jitter, must the verdict accept?)` — named so the array below is not a
    /// four-deep anonymous tuple type nobody can read.
    type Case = (Result<Contribution, Refusal>, Result<Contribution, Refusal>, bool);
    let cases: [Case; 4] = [
        (Ok(ok), Ok(ok), true),
        (Ok(ok), Err(bad), false),
        (Err(bad), Ok(ok), false),
        (Err(bad), Err(bad), false),
    ];
    let mut accepted = 0usize;
    for (hardware, jitter, want_ok) in cases {
        let got = verdict(&SeedFacts { hardware, jitter }).is_ok();
        assert_eq!(got, want_ok, "verdict({hardware:?}, {jitter:?})");
        if got {
            accepted += 1;
        }
    }
    assert_eq!(accepted, 1, "exactly one of the four combinations may be accepted");
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P8 — TWO LIVE SEEDINGS DIFFER
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Seed from the real hardware twice and require the streams to differ.
///
/// Skipped-and-said-so if this machine refuses: an assertion that cannot run is not a pass, and the
/// print is what keeps it from reading as one.
#[test]
fn proof_p8_two_live_seedings_do_not_agree() {
    let (a, b) = (Csprng::from_hardware(), Csprng::from_hardware());
    match (a, b) {
        (Ok(mut a), Ok(mut b)) => {
            let (x, y) = (a.draw64(), b.draw64());
            assert_ne!(x, y, "two independently hardware-seeded generators produced the SAME 64 bytes");
        }
        (ea, eb) => {
            println!(
                "DID NOT RUN — this machine refuses to seed: {:?} / {:?}",
                ea.err(),
                eb.err()
            );
        }
    }
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// P9 — A FAILED RESEED CANNOT WEAKEN A HEALTHY GENERATOR
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// Reseed with a refusing source. The call must fail AND the generator must carry on producing the
/// stream it would have produced anyway — a reseed that half-applied would be worse than one that
/// never ran.
#[test]
fn proof_p9_a_refused_reseed_leaves_the_state_exactly_as_it_was() {
    let mk = || {
        Csprng::from_sources(
            &mut Scripted::healthy("hw", 0x11),
            &mut Scripted::healthy("jt", 0x22),
        )
        .unwrap()
    };
    let mut disturbed = mk();
    let mut control = mk();
    let err = disturbed
        .reseed_from(&mut Refuses(Refusal::HardwareAbsent), &mut Scripted::healthy("jt", 0x22))
        .err();
    assert_eq!(err, Some(Refusal::HardwareAbsent), "the reseed must refuse");
    assert_eq!(
        disturbed.draw64(),
        control.draw64(),
        "a refused reseed must not have touched the state"
    );
}

/// …and a SUCCESSFUL reseed must change it, or the reseed is decorative.
#[test]
fn proof_p9b_a_successful_reseed_does_change_the_state() {
    let mk = || {
        Csprng::from_sources(
            &mut Scripted::healthy("hw", 0x11),
            &mut Scripted::healthy("jt", 0x22),
        )
        .unwrap()
    };
    let mut reseeded = mk();
    let mut control = mk();
    let report = reseeded
        .reseed_from(&mut Scripted::healthy("hw", 0x77), &mut Scripted::healthy("jt", 0x88))
        .expect("healthy sources must reseed");
    assert_eq!(report.hardware.source, "hw");
    assert_ne!(
        reseeded.draw64(),
        control.draw64(),
        "a reseed that leaves the stream unchanged has absorbed nothing"
    );
}
