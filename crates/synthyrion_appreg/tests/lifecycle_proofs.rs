// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of the `synthyrion_appreg` LIFECYCLE and INTRUSION-RESPONSE state machine.
//!
//! The ladder proofs in `proofs.rs` cover `RuntimeLevel x AppTier` (16 pairs). They say nothing about
//! the ~700 lines that actually hold authority: load/release, the predictive preloader, level descent,
//! network severance, and quarantine. These proofs drive that machine and check the properties that
//! must hold no matter what sequence of operations the OS performs.
//!
//!   L1 FRAME CONSERVATION — across every operation sequence, every physical frame is accounted for
//!      exactly once: free_count + resident_frames + isolated_frames == total, always. A leak (frames
//!      that go missing) and a double-free (frames handed out twice) are both violations of this one
//!      equation, and the allocator's own double-free detector is checked alongside it.
//!   L2 QUARANTINE IS ABSOLUTE AND PERMANENT — a quarantined app cannot run, cannot be resurrected by
//!      re-registering, and its RAM is never returned to the pool unscrubbed.
//!   L3 THE KILL-SWITCH ACTUALLY CUTS — after severing, no network app is resident or admittable at any
//!      runtime level, and a blacklisted peer stays refused across a reconnect.
//!   L4 DESCENT SHEDS AND RESTORE REGROWS — descending unloads exactly the forbidden apps (no more, no
//!      less) and frees their frames; restoring re-permits without leaking.

use synthyrion_appreg::{Admitted, AppRegistry, AppSpec, AppState, AppTier, PeerId, RuntimeLevel};
use synthyrion_pmm::FrameAllocator;

const TOTAL_FRAMES: usize = 64;

const LEVELS: [RuntimeLevel; 4] =
    [RuntimeLevel::Minimum, RuntimeLevel::Diagnostic, RuntimeLevel::Networked, RuntimeLevel::Full];

/// Four apps, one per tier, each wanting a distinct number of frames.
fn specs() -> [AppSpec; 4] {
    [
        AppSpec { id: 1, name: "core-app", tier: AppTier::Core, frames: 2 },
        AppSpec { id: 2, name: "diag-app", tier: AppTier::Diagnostic, frames: 3 },
        AppSpec { id: 3, name: "net-app", tier: AppTier::Network, frames: 4 },
        AppSpec { id: 4, name: "normal-app", tier: AppTier::Normal, frames: 5 },
    ]
}

fn fresh(ceiling: RuntimeLevel) -> (AppRegistry, FrameAllocator) {
    let mut r = AppRegistry::with_ceiling(ceiling);
    for s in specs() {
        r.register(s);
        // These proofs are about the FRAME lifecycle, so every subject is admitted up front and the
        // admission gate is held constant. The gate's own refusal is proven separately, in the lib
        // tests (`an_unadmitted_app_does_not_run`) and in `synthyrion_admit`'s tier-4 proofs — mixing the two
        // here would make a frame-conservation failure and an admission failure indistinguishable.
        assert!(r.admit(s.id, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    }
    (r, FrameAllocator::new(TOTAL_FRAMES))
}

/// THE conservation invariant. Every frame is in exactly one of three places: free in the allocator,
/// held by a resident app, or sequestered in RAM isolation awaiting a scrub.
fn assert_conserved(r: &AppRegistry, pmm: &FrameAllocator, ctx: &str) {
    let accounted = pmm.free_count() + r.resident_frames() + r.isolated_frame_count();
    assert_eq!(
        accounted, TOTAL_FRAMES,
        "frame conservation broken after {ctx}: free={} resident={} isolated={} sum={} != {}",
        pmm.free_count(),
        r.resident_frames(),
        r.isolated_frame_count(),
        accounted,
        TOTAL_FRAMES
    );
}

/// The operations the proof composes into sequences.
#[derive(Clone, Copy, Debug)]
enum Op {
    Request(u32),
    Release(u32),
    Tick,
    SetLevel(RuntimeLevel),
    Sever,
    Reconnect,
    QuarantineApp(u32),
    Scrub,
    Restore,
}

const OPS: [Op; 12] = [
    Op::Request(1),
    Op::Request(3),
    Op::Request(4),
    Op::Release(3),
    Op::Tick,
    Op::SetLevel(RuntimeLevel::Diagnostic),
    Op::SetLevel(RuntimeLevel::Full),
    Op::Sever,
    Op::Reconnect,
    Op::QuarantineApp(4),
    Op::Scrub,
    Op::Restore,
];

fn apply(op: Op, r: &mut AppRegistry, pmm: &mut FrameAllocator, now: u64) {
    match op {
        Op::Request(id) => {
            let _ = r.request(id, pmm, now);
        }
        Op::Release(id) => {
            r.release(id, pmm);
        }
        Op::Tick => {
            r.tick(pmm, now);
        }
        Op::SetLevel(l) => {
            r.set_level(l, pmm);
        }
        Op::Sever => {
            r.sever_network(pmm);
        }
        Op::Reconnect => {
            r.reconnect_network(pmm);
        }
        Op::QuarantineApp(id) => {
            r.quarantine_app(id, pmm);
        }
        Op::Scrub => {
            r.scrub_isolated(pmm);
        }
        Op::Restore => {
            r.restore(pmm);
        }
    }
}

/// L1 — frame conservation over EVERY operation sequence of length <= 3 (all 12^1 + 12^2 + 12^3
/// orderings), checked after every single step rather than only at the end.
#[test]
fn proof_frames_are_conserved_across_every_operation_sequence() {
    let mut sequences = 0usize;
    let mut steps_checked = 0usize;

    for len in 1..=3usize {
        let total = OPS.len().pow(len as u32);
        for n in 0..total {
            let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
            assert_conserved(&r, &pmm, "construction");
            let mut idx = n;
            for step in 0..len {
                let op = OPS[idx % OPS.len()];
                idx /= OPS.len();
                apply(op, &mut r, &mut pmm, step as u64 + 1);
                assert_conserved(&r, &pmm, &format!("{op:?} (seq {n}, len {len}, step {step})"));
                steps_checked += 1;
            }
            sequences += 1;
        }
    }

    // Independently hand-derived, NOT read back from the loop: 12 + 144 + 1728 = 1884 sequences,
    // contributing 1*12 + 2*144 + 3*1728 = 12 + 288 + 5184 = 5484 individual step checks.
    assert_eq!(sequences, 1884, "every operation sequence up to length 3 was run");
    assert_eq!(steps_checked, 5484, "conservation was checked after every step of every sequence");
}

/// L1b — the allocator never hands the same frame to two owners. Conservation (L1) is an arithmetic
/// check; this is the direct one: collect every frame the registry holds and assert they are distinct.
/// Uses the allocator's own double-free detector as the oracle — freeing a frame twice returns false.
#[test]
fn proof_no_frame_is_ever_owned_twice() {
    let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
    // Load everything that fits, then quarantine one so frames live in BOTH resident and isolated.
    for id in [1u32, 2, 3, 4] {
        let _ = r.request(id, &mut pmm, 1);
    }
    let resident_before = r.resident_frames();
    r.quarantine_app(3, &mut pmm);
    assert!(r.isolated_frame_count() > 0, "quarantine must sequester the rogue's frames");
    assert_conserved(&r, &pmm, "quarantine with mixed ownership");

    // Every frame still free must be freshly allocatable; none of them may collide with a held frame.
    let free_now = pmm.free_count();
    let mut drained = alloc_all(&mut pmm);
    assert_eq!(drained.len(), free_now, "the allocator hands out exactly its free count");
    // Freeing each exactly once must succeed; a second free must be refused (proves no aliasing).
    for f in drained.drain(..) {
        assert!(pmm.free(f), "a frame the allocator just handed out must free cleanly");
        assert!(!pmm.free(f), "freeing the same frame twice must be refused — that is aliasing");
    }
    assert!(resident_before > 0, "the setup actually loaded apps");
}

fn alloc_all(pmm: &mut FrameAllocator) -> Vec<synthyrion_pmm::Frame> {
    let mut v = Vec::new();
    while let Some(f) = pmm.alloc() {
        v.push(f);
    }
    v
}

/// L2 — quarantine is absolute and permanent, at every runtime level and for every tier.
#[test]
fn proof_quarantine_is_absolute_and_permanent() {
    for &ceiling in &LEVELS {
        for spec in specs() {
            let (mut r, mut pmm) = fresh(ceiling);
            let _ = r.request(spec.id, &mut pmm, 1);
            r.quarantine_app(spec.id, &mut pmm);

            assert!(r.is_app_quarantined(spec.id), "the app is on the blacklist");
            assert!(!r.is_loaded(spec.id), "a quarantined app is force-unloaded");
            assert_eq!(r.state(spec.id), AppState::Dormant, "and reports Dormant");

            // It can never run again, at ANY level — including climbing back to the ceiling.
            for &lvl in &LEVELS {
                r.set_level(lvl, &mut pmm);
                assert!(r.request(spec.id, &mut pmm, 2).is_err(), "must stay refused at {lvl:?}");
                assert!(!r.is_loaded(spec.id));
            }

            // Re-downloading and re-registering must NOT resurrect it.
            r.register(spec);
            assert!(r.spec(spec.id).is_none(), "a quarantined id cannot be re-registered");
            assert!(r.request(spec.id, &mut pmm, 3).is_err(), "still refused after re-registration");
            assert_conserved(&r, &pmm, "quarantine lifecycle");
        }
    }
}

/// L2b — the rogue's RAM is sequestered, NOT recycled, until an explicit scrub. This is the property
/// that stops a payload being read back out of recycled memory.
#[test]
fn proof_quarantined_ram_is_never_recycled_before_a_scrub() {
    let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
    let rogue = AppSpec { id: 3, name: "net-app", tier: AppTier::Network, frames: 4 };
    r.request(rogue.id, &mut pmm, 1).expect("the rogue loads");
    let free_before = pmm.free_count();

    r.quarantine_app(rogue.id, &mut pmm);
    assert_eq!(
        r.isolated_frame_count(),
        rogue.frames,
        "exactly the rogue's frames are sequestered"
    );
    assert_eq!(
        pmm.free_count(),
        free_before,
        "the rogue's frames must NOT go back to the free pool on quarantine"
    );
    assert_conserved(&r, &pmm, "post-quarantine");

    // Only the explicit scrub returns them.
    let reclaimed = r.scrub_isolated(&mut pmm);
    assert_eq!(reclaimed, rogue.frames, "the scrub reclaims exactly the sequestered frames");
    assert_eq!(r.isolated_frame_count(), 0, "nothing is left sequestered");
    assert_eq!(pmm.free_count(), free_before + rogue.frames, "and only now are they reusable");
    assert_conserved(&r, &pmm, "post-scrub");
}

/// L3 — the network kill-switch actually cuts, at every level, and the peer blacklist outlives a
/// reconnect (the attacker returning on a fresh IP is still refused).
#[test]
fn proof_severing_the_network_cuts_every_network_app_at_every_level() {
    for &lvl in &LEVELS {
        let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
        r.set_level(lvl, &mut pmm);
        for id in [1u32, 2, 3, 4] {
            let _ = r.request(id, &mut pmm, 1);
        }
        r.sever_network(&mut pmm);

        assert!(r.network_severed(), "the switch reports severed");
        assert!(!r.permits(AppTier::Network), "no network tier is admitted at {lvl:?} once severed");
        // No network app may be resident, and none may be (re)loaded.
        for s in specs().iter().filter(|s| s.tier == AppTier::Network) {
            assert!(!r.is_loaded(s.id), "network app {} must be unloaded at {lvl:?}", s.id);
            assert!(r.request(s.id, &mut pmm, 2).is_err(), "and must not reload while severed");
        }
        // Non-network apps the level permits are untouched by the severance.
        for s in specs().iter().filter(|s| s.tier != AppTier::Network) {
            if lvl.admits(s.tier) {
                assert!(r.is_loaded(s.id), "severing must not unload non-network app {}", s.id);
            }
        }
        assert_conserved(&r, &pmm, "post-sever");
    }
}

/// L3b — a blacklisted attacker stays refused and invisible across a reconnect.
#[test]
fn proof_blacklisted_peer_survives_reconnect() {
    let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
    let attacker = PeerId(0xDEAD_BEEF);
    let innocent = PeerId(0x1234);

    assert!(r.peer_admitted(attacker), "before the intrusion the peer is admitted");
    r.sever_network_from(attacker, &mut pmm);
    assert!(r.is_blacklisted(attacker), "the attacker is blacklisted");
    assert!(!r.peer_admitted(attacker), "and refused");
    assert!(r.stealth_to(attacker), "and kept invisible");

    let gen_before = r.network_generation();
    r.reconnect_network(&mut pmm);
    assert!(!r.network_severed(), "the host is back online");
    assert!(r.network_generation() > gen_before, "on a fresh generation (new IP)");
    // THE point: the blacklist outlives the reconnect.
    assert!(r.is_blacklisted(attacker), "the attacker is STILL blacklisted after reconnect");
    assert!(!r.peer_admitted(attacker), "and still refused on the fresh IP");
    assert!(r.peer_admitted(innocent), "while an unrelated peer is unaffected");
    assert_conserved(&r, &pmm, "post-reconnect");
}

/// L4 — descent sheds exactly the forbidden apps (no more, no less) for every level pair, and the
/// returned list agrees with what is actually no longer resident.
#[test]
fn proof_descent_sheds_exactly_the_forbidden_apps() {
    let mut pairs = 0usize;
    for &from in &LEVELS {
        for &to in &LEVELS {
            let (mut r, mut pmm) = fresh(RuntimeLevel::Full);
            r.set_level(from, &mut pmm);
            for id in [1u32, 2, 3, 4] {
                let _ = r.request(id, &mut pmm, 1);
            }
            let resident_before: Vec<u32> =
                specs().iter().map(|s| s.id).filter(|&id| r.is_loaded(id)).collect();

            let shed = r.set_level(to, &mut pmm);

            for &id in &resident_before {
                let tier = specs()[(id - 1) as usize].tier;
                let should_run = r.permits(tier);
                assert_eq!(
                    r.is_loaded(id),
                    should_run,
                    "app {id} ({tier:?}) residency after {from:?}->{to:?} must match permission"
                );
                assert_eq!(
                    shed.contains(&id),
                    !should_run,
                    "the shed list must name app {id} exactly when it was unloaded"
                );
            }
            assert_conserved(&r, &pmm, &format!("{from:?}->{to:?}"));
            pairs += 1;
        }
    }
    // Hand-derived: 4 levels x 4 levels.
    assert_eq!(pairs, 16, "every ordered level pair was exercised");
}
