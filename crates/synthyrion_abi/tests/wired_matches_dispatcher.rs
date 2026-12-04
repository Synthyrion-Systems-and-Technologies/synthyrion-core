// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 / F28a: "Wired" is a CHECKED fact. The kernel-gate rows of the ABI definition marked `Status::Wired` are exactly the selectors `microkernel::WIRED` says the dispatcher serves,
//! and the dispatcher's status words are the definition's. A row flipped to Wired without a handler, or a handler added without flipping its row, is convicted here.
#![forbid(unsafe_code)]
use synthyrion_abi::def::{self, Gate, Status};

#[test]
fn the_wired_rows_of_the_definition_are_exactly_the_selectors_the_dispatcher_serves() {
    let mut defined: Vec<u32> = def::CALLS.iter().filter(|c| c.gate == Gate::Kernel && c.status == Status::Wired).map(|c| c.selector).collect();
    let mut served: Vec<u32> = microkernel::WIRED.to_vec();
    defined.sort_unstable();
    served.sort_unstable();
    assert_eq!(defined, served, "ABI rows marked Wired vs selectors the dispatcher serves");
    for s in &served {
        assert!(def::by_selector(Gate::Kernel, *s).is_some(), "the dispatcher serves selector {s}, which is no row of the definition");
    }
}

#[test]
fn the_dispatchers_status_words_are_the_definitions() {
    use microkernel::gate_st as st;
    assert_eq!(
        (st::OK, st::DENIED, st::INVALID, st::WOULD_BLOCK, st::BOUNCED, st::EXHAUSTED, st::ALREADY_MAPPED, st::NOT_WIRED, st::LOOKUP),
        (def::status::OK, def::status::DENIED, def::status::INVALID, def::status::WOULD_BLOCK, def::status::BOUNCED, def::status::EXHAUSTED, def::status::ALREADY_MAPPED, def::status::NOT_WIRED, def::status::LOOKUP)
    );
}
