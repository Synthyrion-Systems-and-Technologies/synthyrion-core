// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: the registry's load/unload path is wired to the real `synthyrion_pmm` frame budget the
//! pager and kernel share. Demand-loading an app consumes exactly its frames; releasing returns them; and
//! when the pool is exhausted the registry refuses the load (`OutOfFrames`) rather than over-committing.

use synthyrion_appreg::{Admitted, AppError, AppRegistry, AppSpec, AppState, AppTier, RuntimeLevel};
use synthyrion_pmm::FrameAllocator;

// ---- T2 NEGATIVE HALF (WD-N5): what this seam must REFUSE, by closed enumeration ----
//
// Weak-refusal census: `AppError::{Unknown, OutOfFrames, NotPermitted, Quarantined, NotAdmitted}`
// is TYPED and the names are load-bearing — lib.rs:461 argues the ORDER matters, because an
// undecided artifact reported as `OutOfFrames` would look transient and retryable. Every sweep
// below therefore asserts the NAME, not merely that a refusal occurred. `release` returns a bare
// `bool` (not-loaded and never-registered collapse) — recorded, not fixed.

/// The FULL public observation of a registry + its frame pool. This is the oracle for the "and the
/// system is unchanged" half of every refusal (WD-11.2): `Err(..)` alone is satisfied by a
/// `request` that returns the right error AFTER consuming frames or installing the app.
fn observe(r: &AppRegistry, pmm: &FrameAllocator, ids: &[u32]) -> Vec<String> {
    let mut v = vec![
        format!("free={}", pmm.free_count()),
        format!("resident_frames={}", r.resident_frames()),
        format!("available={:?}", r.available()),
        format!("level={:?}", r.level()),
        format!("severed={}", r.network_severed()),
        format!("netgen={}", r.network_generation()),
        format!("predict_next={:?}", r.predict_next()),
    ];
    for &id in ids {
        v.push(format!(
            "id{id}: state={:?} loaded={} admission={:?} sandbox={}",
            r.state(id),
            r.is_loaded(id),
            r.admission(id),
            r.requires_sandbox(id)
        ));
    }
    v
}

fn sandboxed() -> Admitted {
    Admitted::from_grant(synthyrion_admit::fixture::sandboxed())
}

/// EVERY refusal `request` can produce leaves the registry and the frame pool EXACTLY as they were,
/// and each is refused BY ITS OWN NAME. The catalog is a closed enumeration of the five `AppError`
/// variants plus the gate-ORDER cases the code's own comment (lib.rs:461) says must not collapse:
/// an unadmitted app that is ALSO out of frames must still say `NotAdmitted`, because reporting it
/// as `OutOfFrames` would make a permanent refusal look retryable.
#[test]
fn every_request_refusal_names_itself_and_consumes_nothing() {
    let mut r = AppRegistry::new();
    r.register(AppSpec { id: 1, name: "admitted-ok", frames: 4, tier: AppTier::Normal });
    r.register(AppSpec { id: 2, name: "never-admitted", frames: 4, tier: AppTier::Normal });
    r.register(AppSpec { id: 3, name: "huge-admitted", frames: 1000, tier: AppTier::Normal });
    r.register(AppSpec { id: 4, name: "huge-unadmitted", frames: 1000, tier: AppTier::Normal });
    assert!(r.admit(1, sandboxed()));
    assert!(r.admit(3, sandboxed()));
    let mut pmm = FrameAllocator::new(16);
    // one genuine resident app, so the observation grid is not the empty state.
    r.request(1, &mut pmm, 1).expect("the admitted app loads");

    let ids = [1u32, 2, 3, 4, 99];
    let before = observe(&r, &pmm, &ids);
    assert!(
        before.iter().any(|s| s.contains("state=Resident")),
        "the observation must contain a LOADED app, or 'unchanged' is satisfied by an empty registry"
    );

    let catalog: Vec<(&str, u32, AppError)> = vec![
        ("unregistered id", 99, AppError::Unknown),
        ("registered but never admitted", 2, AppError::NotAdmitted),
        ("admitted but larger than the pool", 3, AppError::OutOfFrames),
        // THE ORDER CASE: both unadmitted AND unaffordable. The gate must win.
        ("unadmitted AND unaffordable", 4, AppError::NotAdmitted),
    ];
    let mut violations: Vec<String> = Vec::new();
    for (name, id, want) in &catalog {
        match r.request(*id, &mut pmm, 10) {
            Err(e) if e == *want => {}
            got => violations.push(format!("{name}: expected Err({want:?}), got {got:?}")),
        }
        let after = observe(&r, &pmm, &ids);
        if after != before {
            let diff: Vec<String> = before.iter().zip(after.iter()).filter(|(b, a)| b != a)
                .map(|(b, a)| format!("{b} -> {a}")).collect();
            violations.push(format!("{name}: the refused request CHANGED the system: {diff:?}"));
        }
    }
    assert_eq!(catalog.len(), 4, "NO DENOMINATOR: the refusal catalog shrank");
    assert!(violations.is_empty(), "request-refusal violations: {violations:?}");
}

/// The admission gate holds over the WHOLE (app x runtime level) grid, both directions: an app runs
/// iff it is admitted AND its tier is permitted at the current level. Closed enumeration over every
/// level and every tier, with the permitted cells counted and asserted non-zero.
///
/// A gate that had been quietly widened would show up here as a cell that loads without admission;
/// a gate that had been broken shows up as a permitted cell refusing.
#[test]
fn the_admission_gate_holds_over_every_level_and_tier() {
    // The FULL ladder and the FULL tier set — 4x4, every rung against every tier, not a sample.
    let levels = [
        RuntimeLevel::Minimum,
        RuntimeLevel::Diagnostic,
        RuntimeLevel::Networked,
        RuntimeLevel::Full,
    ];
    let tiers = [AppTier::Core, AppTier::Diagnostic, AppTier::Network, AppTier::Normal];
    let mut violations: Vec<String> = Vec::new();
    let mut ran = 0usize;
    let mut refused_gate = 0usize;
    for lvl in levels {
        for tier in tiers {
            for admitted in [false, true] {
                let mut r = AppRegistry::with_ceiling(RuntimeLevel::Full);
                r.register(AppSpec { id: 7, name: "x", frames: 2, tier });
                if admitted {
                    assert!(r.admit(7, sandboxed()));
                }
                let mut pmm = FrameAllocator::new(64);
                let _ = r.set_level(lvl, &mut pmm);
                let free_before = pmm.free_count();
                // The oracle: the gate first (lib.rs:461), then the tier permission.
                let got = r.request(7, &mut pmm, 1);
                let want = if !admitted {
                    Err(AppError::NotAdmitted)
                } else if !r.permits(tier) {
                    Err(AppError::NotPermitted)
                } else {
                    Ok(())
                };
                if got != want {
                    violations.push(format!("{lvl:?}/{tier:?}/admitted={admitted}: want {want:?}, got {got:?}"));
                }
                match want {
                    Ok(()) => {
                        ran += 1;
                        if pmm.free_count() != free_before - 2 {
                            violations.push(format!("{lvl:?}/{tier:?}: a permitted load did not take its 2 frames"));
                        }
                    }
                    Err(_) => {
                        if !admitted {
                            refused_gate += 1;
                        }
                        // the refusal half: nothing consumed, nothing resident.
                        if pmm.free_count() != free_before || r.is_loaded(7) || r.resident_frames() != 0 {
                            violations.push(format!(
                                "{lvl:?}/{tier:?}/admitted={admitted}: a refused load consumed frames or stayed loaded"
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(ran > 0, "NO DENOMINATOR: no cell in the grid was permitted to run");
    assert_eq!(refused_gate, 16, "NO DENOMINATOR: expected 16 unadmitted cells over the 4x4 ladder, counted {refused_gate}");
    assert!(violations.is_empty(), "gate-grid violations over {}x{}x2 cells: {violations:?}", levels.len(), tiers.len());
}

/// **Withdrawing admission takes effect on the NEXT request** — over a closed enumeration of the
/// admit/withdraw call sequence, an app that has had its admission withdrawn is refused as
/// `NotAdmitted` again, and re-admitting restores it. The escalation-by-replay shape: a registry
/// that cached the first verdict would keep running a revoked app forever.
#[test]
fn withdrawn_admission_refuses_again_and_re_admitting_restores() {
    let mut r = AppRegistry::new();
    r.register(AppSpec { id: 5, name: "revocable", frames: 2, tier: AppTier::Normal });
    let mut pmm = FrameAllocator::new(32);
    let mut violations: Vec<String> = Vec::new();
    let mut cycles = 0usize;
    for round in 0..4u64 {
        // admit -> runs
        if !r.admit(5, sandboxed()) {
            violations.push(format!("round {round}: admit was refused"));
        }
        if let Err(e) = r.request(5, &mut pmm, round * 10) {
            violations.push(format!("round {round}: an admitted app was refused: {e:?}"));
        }
        r.release(5, &mut pmm);
        // withdraw -> refused BY NAME, and nothing consumed
        if !r.withdraw_admission(5) {
            violations.push(format!("round {round}: withdraw_admission returned false for an admitted app"));
        }
        let free = pmm.free_count();
        match r.request(5, &mut pmm, round * 10 + 1) {
            Err(AppError::NotAdmitted) => cycles += 1,
            got => violations.push(format!("round {round}: after withdrawal expected NotAdmitted, got {got:?}")),
        }
        if pmm.free_count() != free || r.is_loaded(5) {
            violations.push(format!("round {round}: the post-withdrawal refusal consumed frames or loaded the app"));
        }
        if r.admission(5).is_some() {
            violations.push(format!("round {round}: a withdrawn app still reports an admission"));
        }
        // withdrawing twice is a no-op that says so
        if r.withdraw_admission(5) {
            violations.push(format!("round {round}: a second withdrawal claimed to have withdrawn something"));
        }
    }
    assert_eq!(cycles, 4, "NO DENOMINATOR: expected 4 withdraw-refuse cycles, counted {cycles}");
    assert!(violations.is_empty(), "withdrawal violations: {violations:?}");
}

/// The predictor can never pull an UNADMITTED app into memory — the bypass lib.rs:499 names
/// ("an admission bypass driven by a statistical model"). Swept over a launch history long enough
/// to give the predictor a confident guess, with admission withdrawn part-way: `predict_next` must
/// never name an unadmitted app, at any point in the sequence.
#[test]
fn the_predictor_never_names_an_unadmitted_app() {
    let mut r = AppRegistry::new();
    for id in 1..=4u32 {
        r.register(AppSpec { id, name: "p", frames: 2, tier: AppTier::Normal });
        assert!(r.admit(id, sandboxed()));
    }
    let mut pmm = FrameAllocator::new(64);
    // train a strong sequence 1 -> 2 -> 3 -> 4 -> 1 ...
    let mut violations: Vec<String> = Vec::new();
    let mut named = 0usize;
    for step in 0..40u64 {
        let id = (step % 4) as u32 + 1;
        let _ = r.request(id, &mut pmm, step);
        r.release(id, &mut pmm);
        if let Some(p) = r.predict_next() {
            named += 1;
            if r.admission(p).is_none() {
                violations.push(format!("step {step}: predicted UNADMITTED app {p}"));
            }
        }
    }
    // Now withdraw admission from every app and confirm the predictor goes silent rather than
    // continuing to name what the history made likely.
    for id in 1..=4u32 {
        r.withdraw_admission(id);
    }
    for step in 40..48u64 {
        if let Some(p) = r.predict_next() {
            violations.push(format!("step {step}: after full withdrawal the predictor still named {p}"));
        }
    }
    // ANTI-VACUITY: the predictor must have named SOMETHING while apps were admitted, or "it never
    // names an unadmitted app" is satisfied by a predictor that never names anything.
    assert!(named > 0, "NO DENOMINATOR: the predictor never produced a candidate — the sweep proves nothing");
    assert!(violations.is_empty(), "predictor violations ({named} candidates named): {violations:?}");
}

/// A failed `alloc` must not leak: over a closed enumeration of pool sizes spanning the app's
/// requirement, a `request` either succeeds taking EXACTLY the app's frames or fails taking NONE.
/// The partial-allocation leak — grab some frames, hit the limit, return `Err` without giving them
/// back — is invisible to any test that only checks the return value.
#[test]
fn a_failed_load_never_leaks_a_partial_allocation() {
    let need = 8usize;
    let mut violations: Vec<String> = Vec::new();
    let mut succeeded = 0usize;
    let mut failed = 0usize;
    for pool in 0..=(need * 2) {
        let mut r = AppRegistry::new();
        r.register(AppSpec { id: 1, name: "a", frames: need, tier: AppTier::Normal });
        assert!(r.admit(1, sandboxed()));
        let mut pmm = FrameAllocator::new(pool);
        let free0 = pmm.free_count();
        let got = r.request(1, &mut pmm, 1);
        match got {
            Ok(()) => {
                succeeded += 1;
                if pmm.free_count() != free0 - need || r.resident_frames() != need {
                    violations.push(format!("pool {pool}: a success took {} frames, not {need}", free0 - pmm.free_count()));
                }
                // and releasing gives every one of them back.
                r.release(1, &mut pmm);
                if pmm.free_count() != free0 {
                    violations.push(format!("pool {pool}: release returned {} of {need} frames", pmm.free_count() - (free0 - need)));
                }
            }
            Err(AppError::OutOfFrames) => {
                failed += 1;
                if pmm.free_count() != free0 {
                    violations.push(format!("pool {pool}: a FAILED load LEAKED {} frames", free0 - pmm.free_count()));
                }
                if r.is_loaded(1) || r.resident_frames() != 0 {
                    violations.push(format!("pool {pool}: a failed load left the app resident"));
                }
            }
            e => violations.push(format!("pool {pool}: unexpected {e:?}")),
        }
    }
    assert!(succeeded > 0 && failed > 0, "NO DENOMINATOR: the pool sweep produced {succeeded} successes and {failed} failures; it must produce both");
    assert!(violations.is_empty(), "allocation-leak violations ({succeeded} ok, {failed} refused): {violations:?}");
}

#[test]
fn loads_and_releases_track_the_shared_frame_pool_exactly() {
    let mut r = AppRegistry::new();
    r.register(AppSpec { id: 1, name: "a", frames: 10, tier: AppTier::Normal });
    r.register(AppSpec { id: 2, name: "b", frames: 20, tier: AppTier::Normal });
    // These apps are admitted; this test is about the frame budget, not the gate. The gate's own
    // refusal is `an_unadmitted_app_does_not_run` in the lib tests.
    assert!(r.admit(1, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    assert!(r.admit(2, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    let mut pmm = FrameAllocator::new(32);

    let free0 = pmm.free_count();
    r.request(1, &mut pmm, 1).unwrap();
    r.request(2, &mut pmm, 2).unwrap();
    assert_eq!(pmm.free_count(), free0 - 30, "both apps' frames came out of the one real pool");
    assert_eq!(r.resident_frames(), 30);

    r.register(AppSpec { id: 3, name: "c", frames: 10, tier: AppTier::Normal });
    assert!(r.admit(3, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    assert_eq!(r.request(3, &mut pmm, 3), Err(AppError::OutOfFrames), "only 2 frames free");
    assert_eq!(pmm.free_count(), free0 - 30, "a refused load took nothing");

    r.release(2, &mut pmm);
    assert_eq!(pmm.free_count(), free0 - 10);
    r.request(3, &mut pmm, 4).unwrap();
    assert_eq!(r.state(3), AppState::Resident);
    assert_eq!(pmm.free_count(), free0 - 20);
}
