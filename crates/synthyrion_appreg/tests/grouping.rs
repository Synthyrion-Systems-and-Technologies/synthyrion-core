// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: the whole runtime story end to end. The registry (`synthyrion_appreg`) + the launch
//! predictor (`synthyrion_predict`) + the shared frame pool (`synthyrion_pmm`): apps stay OFF until needed, a learned
//! workflow drives a correct predictive preload that becomes a prefetch hit, the system sheds live down the
//! capability ladder to the minimum build and grows back, and a network severance tears down net apps and
//! reconnects on a fresh identity — all inside one bounded frame budget, never rebooting.

use synthyrion_appreg::{Admitted, AppRegistry, AppSpec, AppState, AppTier, RuntimeLevel};
use synthyrion_pmm::FrameAllocator;

const SHELL: u32 = 1; // Core
const NETD: u32 = 2; // Network
const EDITOR: u32 = 3; // Normal
const COMPILER: u32 = 4; // Normal

fn registry() -> (AppRegistry, FrameAllocator) {
    let mut r = AppRegistry::new();
    r.register(AppSpec { id: SHELL, name: "shell", frames: 2, tier: AppTier::Core });
    r.register(AppSpec { id: NETD, name: "netd", frames: 3, tier: AppTier::Network });
    r.register(AppSpec { id: EDITOR, name: "editor", frames: 4, tier: AppTier::Normal });
    r.register(AppSpec { id: COMPILER, name: "compiler", frames: 6, tier: AppTier::Normal });
    // The admission gate has run: shell and netd are first-party OS components, the two ordinary apps
    // are third-party and confined. Nothing below could load without these calls.
    assert!(r.admit(SHELL, Admitted::from_grant(synthyrion_admit::fixture::first_party())));
    assert!(r.admit(NETD, Admitted::from_grant(synthyrion_admit::fixture::first_party())));
    assert!(r.admit(EDITOR, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    assert!(r.admit(COMPILER, Admitted::from_grant(synthyrion_admit::fixture::sandboxed())));
    (r, FrameAllocator::new(48))
}

#[test]
fn workflow_preload_hit_then_shed_and_regrow_then_network_incident() {
    let (mut r, mut pmm) = registry();
    let all_free = pmm.free_count();

    // Off by default.
    assert_eq!(r.resident_frames(), 0);
    assert_eq!(r.state(EDITOR), AppState::Dormant);

    // Learn editor -> compiler.
    for t in 0..6 {
        r.request(EDITOR, &mut pmm, t * 3).unwrap();
        r.release(EDITOR, &mut pmm);
        r.request(COMPILER, &mut pmm, t * 3 + 1).unwrap();
        r.release(COMPILER, &mut pmm);
    }
    assert_eq!(r.resident_frames(), 0, "the learning phase left nothing resident");

    // Real launch -> predictive preload -> prefetch hit.
    r.request(EDITOR, &mut pmm, 200).unwrap();
    assert_eq!(r.tick(&mut pmm, 200), Some(COMPILER));
    assert_eq!(r.state(COMPILER), AppState::Preloaded);
    r.request(COMPILER, &mut pmm, 201).unwrap();
    assert_eq!(r.prefetch_hits, 1);
    assert_eq!(r.state(COMPILER), AppState::Resident);

    // Bring up networking, then shed live all the way to the minimum build.
    r.request(NETD, &mut pmm, 202).unwrap();
    let shed = r.descend_to_minimum(&mut pmm);
    assert!(shed.contains(&EDITOR) && shed.contains(&COMPILER) && shed.contains(&NETD));
    assert_eq!(r.level(), RuntimeLevel::Minimum);
    assert_eq!(r.resident_frames(), 0, "everything non-core reclaimed, live");
    assert_eq!(pmm.free_count(), all_free, "all memory returned without a restart");

    // Grow back to full, bring networking up, then a hacker is detected: sever + reconnect on a new IP.
    r.restore(&mut pmm);
    assert_eq!(r.level(), RuntimeLevel::Full);
    r.request(NETD, &mut pmm, 300).unwrap();
    let cut = r.sever_network(&mut pmm);
    assert_eq!(cut, alloc::vec![NETD]);
    let gen = r.reconnect_network(&mut pmm);
    assert_eq!(gen, 1, "reconnect advanced the network identity generation");
    assert!(r.request(NETD, &mut pmm, 301).is_ok(), "networking restored on the new identity");
}

extern crate alloc;
