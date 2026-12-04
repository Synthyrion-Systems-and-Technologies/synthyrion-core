// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F29-MAP B1: the capacity the WCET collection row `MAX_COLOUR_DOMAINS` states for `ColourPolicy.owned`.
//! `assign` is the only inserter. It refuses an empty mask and a mask that overlaps ANOTHER domain's colours, so every recorded
//! domain owns at least one colour of its own, and there are at most `1 << COLOUR_BITS_CAP` colours. PLANT
//! (`plant_colour_overlap_allowed`): the overlap check is skipped, so a 65th domain can be recorded and the map outgrows the stated capacity.
use synthyrion_smp::colour::{ColourError, ColourPolicy, COLOUR_BITS_CAP, MAX_COLOUR_DOMAINS};

#[test]
fn the_stated_domain_capacity_is_the_colour_count() {
    assert_eq!(MAX_COLOUR_DOMAINS, 1usize << COLOUR_BITS_CAP);
    // a request for more bits than the cap is clamped to it
    assert_eq!(ColourPolicy::new(COLOUR_BITS_CAP + 3).bits(), COLOUR_BITS_CAP);
}

#[test]
fn a_policy_never_records_more_domains_than_it_has_colours() {
    let mut p = ColourPolicy::new(COLOUR_BITS_CAP);
    for d in 0..MAX_COLOUR_DOMAINS as u64 {
        assert_eq!(p.assign(d, 1u64 << d), Ok(()), "domain {d} owns its own colour");
    }
    // every colour is taken: a further domain, with any non-empty in-range mask, overlaps one
    for extra in [1u64 << 63, u64::MAX, 1, 0b101] {
        assert!(matches!(p.assign(MAX_COLOUR_DOMAINS as u64, extra), Err(ColourError::Overlap { .. })), "mask {extra:#x} must be refused by name");
    }
    let held = (0..=MAX_COLOUR_DOMAINS as u64).filter(|d| p.mask_of(*d) != 0).count();
    assert_eq!(held, MAX_COLOUR_DOMAINS, "the map holds exactly the capacity and no more");
}

#[test]
fn an_empty_mask_is_refused_so_no_domain_is_recorded_without_a_colour() {
    let mut p = ColourPolicy::new(3);
    assert_eq!(p.assign(1, 0), Err(ColourError::Empty));
    assert!(!p.active(), "a refused assignment records nothing");
}
