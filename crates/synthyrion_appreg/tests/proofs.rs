// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOF (engine: synthyrion_verify). SEMANTIC ladder properties proven over the whole
//! RuntimeLevel x AppTier space (not the implementation formula restated): Core runs at every level, the
//! top tier runs only at Full, and the ladder is monotone (a higher level admits everything a lower one does).
use synthyrion_verify::{for_all, for_all_pairs};
use synthyrion_appreg::{AppTier, RuntimeLevel};

const LEVELS: [RuntimeLevel; 4] =
    [RuntimeLevel::Minimum, RuntimeLevel::Diagnostic, RuntimeLevel::Networked, RuntimeLevel::Full];
const TIERS: [AppTier; 4] = [AppTier::Core, AppTier::Diagnostic, AppTier::Network, AppTier::Normal];

#[test]
fn proof_core_runs_at_every_level() {
    let v = for_all(LEVELS, |&lvl| lvl.admits(AppTier::Core));
    assert!(v.is_proven_nonvacuous(), "a level rejected Core: {:?}", v.counterexample());
    assert_eq!(v.cases(), 4);
}

#[test]
fn proof_top_tier_runs_only_at_full() {
    let v = for_all(LEVELS, |&lvl| lvl.admits(AppTier::Normal) == (lvl == RuntimeLevel::Full));
    assert!(v.is_proven_nonvacuous(), "counterexample: {:?}", v.counterexample());
}

#[test]
fn proof_ladder_is_monotone_for_every_tier() {
    for &tier in &TIERS {
        // For every (lo, hi): if hi is at least lo on the ladder, hi admits whatever lo admits.
        let v = for_all_pairs(&LEVELS, &LEVELS, |&lo, &hi| {
            if (hi as u8) >= (lo as u8) {
                !lo.admits(tier) || hi.admits(tier)
            } else {
                true
            }
        });
        assert!(v.is_proven_nonvacuous(), "monotonicity broke for {tier:?}: {:?}", v.counterexample());
        assert_eq!(v.cases(), 16);
    }
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// P4/P5 — THE ADMISSION GATE'S ORDERING (PART XVIII). lib.rs argues IN PROSE (at `request`) that
// the admission check runs BEFORE the tier and frame checks, "so an undecided artifact is refused
// for being undecided rather than reported as merely out of memory, which would make the refusal
// look transient and retryable." A probe that inverted that order left all pre-existing tests
// green: every existing fixture violates at most ONE gate at a time, so the PRECEDENCE has never
// been the deciding property. P4 makes it deciding; P5 pins the sentence and the code positions.
// ─────────────────────────────────────────────────────────────────────────────────────────────────

/// P4 — **GATE PRECEDENCE, PROVEN ON SUBJECTS THAT VIOLATE SEVERAL GATES AT ONCE.**
///
/// The error returned when EVERY refusal ground holds simultaneously is the ordering, observed.
/// An app that is unregistered+unadmitted+unpermitted+unaffordable must be refused for the
/// EARLIEST reason, and each relief must advance the refusal to exactly the next gate — the
/// masked-disjunct discipline (WD-6.1): a case tripping more than one gate proves none, unless
/// the asserted value is WHICH gate answered.
#[test]
fn proof_p4_admission_precedes_tier_and_frames_behaviourally() {
    use synthyrion_appreg::{Admitted, AppError, AppRegistry, AppSpec, AppState};
    use synthyrion_pmm::FrameAllocator;

    // Ceiling Full but LIVE level descended to Minimum (set_level clamps to the ceiling, so the
    // ceiling must be Full for the later relief to be possible): a Normal-tier app is NOT
    // permitted. 3 frames total: a 5-frame app does not fit.
    let mut r = AppRegistry::with_ceiling(RuntimeLevel::Full);
    let mut pmm = FrameAllocator::new(3);
    assert!(r.set_level(RuntimeLevel::Minimum, &mut pmm).is_empty(), "descend before anything loads");
    let spec = AppSpec { id: 7, name: "multi-violator", tier: AppTier::Normal, frames: 5 };

    // Gate 0 — unregistered beats everything else it could be refused for.
    assert_eq!(r.request(7, &mut pmm, 0), Err(AppError::Unknown), "unregistered → Unknown first");

    // Gate 1 — registered but UNADMITTED, still unpermitted (tier) AND unaffordable (frames):
    // the refusal must say NotAdmitted, not NotPermitted, and NEVER the transient-looking OutOfFrames.
    r.register(spec);
    assert_eq!(
        r.request(7, &mut pmm, 1),
        Err(AppError::NotAdmitted),
        "an undecided artifact is refused FOR BEING UNDECIDED — the doc's ordering, observed"
    );

    // Gate 2 — admitted; still unpermitted AND unaffordable: tier answers before frames.
    assert!(r.admit(7, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    assert_eq!(r.request(7, &mut pmm, 2), Err(AppError::NotPermitted), "tier check precedes the frame check");

    // Gate 3 — permitted (raise the ladder); only the frame shortage remains.
    let evicted = r.set_level(RuntimeLevel::Full, &mut pmm);
    assert!(evicted.is_empty(), "nothing was resident to evict");
    assert_eq!(r.request(7, &mut pmm, 3), Err(AppError::OutOfFrames), "only now may the refusal look transient");

    // DENOMINATOR / non-vacuity: with every gate relieved the same call SUCCEEDS — the refusals
    // above were each the named gate answering, not a subject that could never load at all.
    let mut roomy = FrameAllocator::new(16);
    assert_eq!(r.request(7, &mut roomy, 4), Ok(()), "all gates relieved → loads");
    assert_eq!(r.state(7), AppState::Resident);
}

/// P5 — **THE PROSE PIN for the gate-ordering argument** (PART XIV mechanism, WD-14.2: the
/// contract is an ORDER, so the pin checks POSITIONS in `request`'s body, not word presence).
/// Anchors confirmed single-line by `grep -c` == 1 before trust (WD-12.3); denominator asserted
/// separately from every identity (P14.5).
#[test]
fn proof_p5_prose_pin_admission_gate_ordering() {
    let src = include_str!("../src/lib.rs");

    // DENOMINATOR FIRST.
    assert!(src.len() > 20_000, "src/lib.rs unexpectedly small ({}) — wrong file?", src.len());
    assert!(src.contains("pub fn request"), "request missing — wrong file?");
    assert!(src.contains("pub fn release"), "release missing — body slice below needs it");

    // The sentence, verbatim (one source line).
    assert!(
        src.contains("THE ADMISSION GATE. Absence of a recorded verdict is a denial, not a gap. Checked BEFORE the"),
        "the admission-gate ordering argument was reworded or removed from request()"
    );

    // The PROPERTY: inside request's body, the gates appear in the argued order —
    // quarantine, existence, ADMISSION, tier, frames. find() positions, not presence.
    let start = src.find("pub fn request").expect("asserted above");
    let end = start + src[start..].find("pub fn release").expect("asserted above");
    let body = &src[start..end];
    let pos = |needle: &str| {
        body.find(needle)
            .unwrap_or_else(|| panic!("request() body no longer contains `{needle}` — a gate vanished"))
    };
    let quarantined = pos("AppError::Quarantined");
    let unknown = pos("AppError::Unknown");
    let not_admitted = pos("AppError::NotAdmitted");
    let not_permitted = pos("AppError::NotPermitted");
    let out_of_frames = pos("AppError::OutOfFrames");
    assert!(quarantined < unknown, "quarantine no longer precedes existence in request()");
    assert!(unknown < not_admitted, "existence no longer precedes admission in request()");
    assert!(
        not_admitted < not_permitted,
        "THE ARGUED ORDER IS INVERTED: the tier check now answers before the admission gate — \
         an undecided artifact would be refused as NotPermitted, exactly what the doc argues against"
    );
    assert!(
        not_permitted < out_of_frames,
        "the frame check now answers before the tier check — a policy refusal would look transient"
    );
}
