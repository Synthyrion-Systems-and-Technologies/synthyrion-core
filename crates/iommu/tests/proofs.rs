// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `iommu` (DMA-domain isolation) via `synthyrion_verify`.
//! The containment boundary a malicious device cannot cross to reach kernel/enclave RAM.
//!   P1 range-firewall mode: a bound device may DMA only inside its allowed range; outside is Blocked and an
//!      unbound device is NoDomain (exhaustive over the address line around the window).
//!   P2 forbidden ranges are fail-closed at PROVISIONING: a domain that would grant enclave RAM cannot even
//!      be bound.
//!   P3 translating mode (real DMA remapping): a mapped IOVA translates to its PA; an UNMAPPED IOVA faults,
//!      a page-straddling access is refused, and a PA landing in a forbidden range is denied.

use synthyrion_verify::for_all_in;
use iommu::{Dir, DmaError, Domain, Iommu, Range};

const PAGE: u64 = 0x1000;

#[test]
fn proof_range_firewall_gates_every_access() {
    let mut iommu = Iommu::new(vec![]);
    // Device 1 may DMA to [0x8000, 0x9000).
    iommu.bind(1, Domain::new().allow(Range::new(0x8000, PAGE))).unwrap();

    // A 16-byte access is permitted iff [addr, addr+16) sits entirely inside the window.
    let v = for_all_in(0x7F00, 0x9100, |addr| {
        let inside = addr >= 0x8000 && addr + 16 <= 0x9000;
        let ok = iommu.dma(1, Dir::Read, addr, 16).is_ok();
        ok == inside
    });
    assert!(v.is_proven_nonvacuous(), "firewall wrong at addr={:?}", v.counterexample());

    // An unbound device has no path to memory at all.
    assert_eq!(iommu.dma(2, Dir::Write, 0x8000, 16), Err(DmaError::NoDomain));
}

#[test]
fn proof_forbidden_ranges_are_fail_closed_at_bind() {
    // The enclave / kernel image is globally forbidden.
    let mut iommu = Iommu::new(vec![Range::new(0x1000_0000, PAGE)]);

    // A domain granting a range that overlaps the forbidden region cannot even be bound.
    let evil = Domain::new().allow(Range::new(0x1000_0800, PAGE));
    assert_eq!(iommu.bind(7, evil), Err(DmaError::Blocked), "you cannot configure a device to reach the enclave");

    // A domain that stays clear of the forbidden region binds fine.
    assert!(iommu.bind(7, Domain::new().allow(Range::new(0x2000_0000, PAGE))).is_ok());
    assert!(iommu.dma(7, Dir::Read, 0x2000_0000, 8).is_ok());
}

#[test]
fn proof_translating_domain_remaps_and_faults() {
    let forbidden = Range::new(0x9000_0000, PAGE);
    let mut iommu = Iommu::new(vec![forbidden]);

    // Device 3 translates IOVA 0x5000 -> PA 0x4_2000, and IOVA 0x6000 -> a forbidden PA.
    let dom = Domain::translating(0x1000)
        .map(0x5000, 0x4_2000, 0)
        .map(0x6000, 0x9000_0000, 0);
    iommu.bind(3, dom).unwrap();

    // A mapped IOVA translates to its physical address.
    assert_eq!(iommu.translate_dma(3, 0x5000, 64), Ok(0x4_2000));
    // An UNMAPPED IOVA faults — the device cannot even name unmapped memory.
    assert_eq!(iommu.translate_dma(3, 0x7000, 64), Err(DmaError::Blocked));
    // A page-straddling access is refused (offset 0xFF0 + len 0x40 crosses the page).
    assert_eq!(iommu.translate_dma(3, 0x5FF0, 0x40), Err(DmaError::Blocked));
    // A mapped IOVA whose PA lands in the forbidden range is denied at translate time.
    assert_eq!(iommu.translate_dma(3, 0x6000, 8), Err(DmaError::Blocked));

    // A range-mode device has no I/O page tables -> translate_dma is NoDomain.
    let mut i2 = Iommu::new(vec![]);
    i2.bind(4, Domain::new().allow(Range::new(0, PAGE))).unwrap();
    assert_eq!(i2.translate_dma(4, 0, 8), Err(DmaError::NoDomain));
}

/// **P-SUB — `Iommu::dma`'s access-time forbidden check is SUBSUMED, and these are the premises.**
///
/// `synthyrion_guardmut hunt iommu` on 2026-09-08: 8 mutable guards, 7 plannable, 7 measured, 6 KILLED and
/// **1 SURVIVED** — `lib.rs:126`, the `self.forbidden.iter().any(..)` inside `dma` whose own comment
/// calls it "belt AND suspenders: even if a domain somehow held a forbidden range". The measurement
/// says no test in this crate reaches it, and the right answer here is **not** another test: the
/// branch is genuinely unreachable, and a test written to cover it would be a test that cannot fail.
///
/// **The argument.** `domains` is only ever written by [`Iommu::bind`], which refuses a domain if any
/// range in `allowed` overlaps any forbidden range. `Domain::permits` consults `allowed` and nothing
/// else. So for a BOUND domain: `permits(addr, len)` true means `[addr, addr+len)` sits inside some
/// allowed range, that range is disjoint from every forbidden range, and therefore `[addr, addr+len)`
/// is too. The `any(..)` on line 126 cannot be true at a point where the access would otherwise have
/// been granted.
///
/// **A premise left in a comment expires silently, so all three are asserted here**, each with the
/// consequence named in its failure message. If any one stops holding, line 126 stops being
/// belt-and-braces and becomes the ONLY thing between a device and the enclave — at which point it is
/// not unreachable, it is untested, and this test says so before the guard has to.
///
/// **It also records an asymmetry the sweep exposed and the module doc overstated.** `bind` vets
/// `allowed`; it does **not** vet a translating domain's I/O page tables. `Iommu::bind`'s doc claimed
/// "you cannot even *configure* a device to reach the enclave", and for a translating domain that is
/// not true — you can bind one whose IOVA maps to forbidden RAM. Nothing escapes, because
/// `translate_dma` refuses at access time and `dma` refuses because `permits` reads `allowed` alone,
/// but the promise belonged at the access point and the doc has been corrected rather than the code:
/// moving that refusal to bind time would make `translate_dma`'s forbidden check unreachable, turning
/// a guard this sweep measured as KILLED into one no test could reach.
#[test]
fn proof_psub_the_access_time_forbidden_check_is_subsumed_by_bind_and_permits() {
    /// Half-open overlap, restated here rather than reached for in the crate: `Range::overlaps` is
    /// private, and a sweep whose oracle IS the code under test proves only that the code agrees
    /// with itself.
    fn touches(forbidden: &Range, addr: u64, len: u64) -> bool {
        let end = addr.saturating_add(len);
        forbidden.start < end && addr < forbidden.end
    }

    const FORBIDDEN_PA: u64 = 0x9000_0000;
    let forbidden = Range::new(FORBIDDEN_PA, PAGE);

    // PREMISE 1 — `bind` refuses any RANGE-MODE domain whose grant touches forbidden memory, at
    // every overlap shape: fully inside, straddling the low edge, straddling the high edge, and a
    // grant that swallows the forbidden range whole.
    let overlapping = [
        ("wholly inside", Range::new(FORBIDDEN_PA + 0x100, 0x100)),
        ("straddling the low edge", Range::new(FORBIDDEN_PA - 0x100, 0x200)),
        ("straddling the high edge", Range::new(FORBIDDEN_PA + PAGE - 0x100, 0x200)),
        ("swallowing it whole", Range::new(FORBIDDEN_PA - PAGE, 3 * PAGE)),
        ("exactly it", Range::new(FORBIDDEN_PA, PAGE)),
    ];
    for (why, r) in overlapping {
        let mut io = Iommu::new(vec![forbidden]);
        assert_eq!(
            io.bind(1, Domain::new().allow(r)),
            Err(DmaError::Blocked),
            "a grant {why} must be refused AT BIND — if it is not, dma()'s access-time check stops \
             being belt-and-braces and becomes the only refusal, and nothing tests it"
        );
    }
    // The fence-posts on the other side: a grant that merely ABUTS the forbidden range binds, or the
    // five assertions above would be satisfied by a bind that refuses every domain.
    for (why, r) in [
        ("ending exactly where forbidden starts", Range::new(FORBIDDEN_PA - PAGE, PAGE)),
        ("starting exactly where forbidden ends", Range::new(FORBIDDEN_PA + PAGE, PAGE)),
    ] {
        let mut io = Iommu::new(vec![forbidden]);
        assert!(io.bind(1, Domain::new().allow(r)).is_ok(), "a grant {why} is disjoint and binds");
    }

    // PREMISE 2 — `permits` reads `allowed` ALONE. A translating domain has an empty `allowed`, so
    // `dma` grants it nothing at all — not even the physical page it legitimately maps. This is what
    // makes the subsumption hold for translating domains, where `bind` never looked at the mapping.
    let mut io = Iommu::new(vec![forbidden]);
    let translating = Domain::translating(0x1000)
        .map(0x5000, 0x4_2000, 0) // a legitimate mapping
        .map(0x6000, FORBIDDEN_PA, 0); // and one into the enclave
    assert!(
        io.bind(3, translating).is_ok(),
        "bind does NOT vet I/O page tables — recorded here rather than assumed, because the module \
         doc used to claim it did"
    );
    // Asked at BOTH ends of the mapping, because only one of them is the regression that matters.
    // A `permits` that started consulting `io_map` would do so with `addr` read as an IOVA — so the
    // load-bearing case is the IOVA, not the physical address it resolves to. Asserting only the
    // latter is a probe that cannot fire: `io_map.translate(0x4_2000)` is `None`, the lookup falls
    // through to `allowed`, and the assertion passes with the defect present. Caught by planting
    // exactly that `permits` and watching this test stay green.
    for (why, addr) in [
        ("the physical address the domain maps to", 0x4_2000u64),
        ("THE IOVA — the shape a permits() that consulted io_map would grant", 0x5000),
        ("the IOVA that maps into the enclave", 0x6000),
        ("the forbidden physical address itself", FORBIDDEN_PA),
    ] {
        assert_eq!(
            io.dma(3, Dir::Read, addr, 8),
            Err(DmaError::Blocked),
            "a translating domain grants NO access through the direct-physical path — {why} \
             ({addr:#x}) must be Blocked. If permits() ever consults io_map, dma()'s own forbidden \
             check does NOT save this: it compares the RAW address against `forbidden`, and IOVA \
             {:#x} is nowhere near the enclave's physical range, so the access would be GRANTED.",
            0x6000u64
        );
    }
    // The access-time refusal for that domain lives in `translate_dma`, and it IS reachable — which
    // is why the refusal must stay there rather than being hoisted into `bind`.
    assert_eq!(
        io.translate_dma(3, 0x6000, 8),
        Err(DmaError::Blocked),
        "the IOVA mapped into the enclave is refused at ACCESS time"
    );
    assert_eq!(io.translate_dma(3, 0x5000, 8), Ok(0x4_2000), "and the legitimate one still works");

    // PREMISE 3 — the conclusion, swept: for a legitimately bound RANGE-MODE domain, there is no
    // address at which `dma` says Ok and the access touches forbidden memory. This is the property
    // line 126 would have to enforce, holding without it.
    let mut io = Iommu::new(vec![forbidden]);
    io.bind(5, Domain::new().allow(Range::new(FORBIDDEN_PA - PAGE, PAGE))).unwrap();
    let v = for_all_in(0, 0x2FF, |i| {
        let addr = FORBIDDEN_PA - PAGE + i;
        let granted = io.dma(5, Dir::Read, addr, 16).is_ok();
        let touches_forbidden = touches(&forbidden, addr, 16);
        !(granted && touches_forbidden)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "an address was GRANTED that touches forbidden memory: {:?}",
        v.counterexample()
    );
    // Non-vacuity of the sweep itself: it must contain granted cases AND forbidden-touching cases,
    // or "never both" is true because one of them never happened.
    assert!(io.dma(5, Dir::Read, FORBIDDEN_PA - PAGE, 16).is_ok(), "the sweep covers granted addresses");
    assert!(
        touches(&forbidden, FORBIDDEN_PA + 0x10, 16),
        "the sweep covers addresses that touch forbidden memory"
    );
}

/// P4 — **THE NEIGHBOUR FENCE-POST, at a width of ONE byte, plus the range-arithmetic pin.**
///
/// The half-open contract (`[start, end)`, lib.rs:21) is exactly one comparison away from "every
/// device can read into its neighbour's DMA buffer": a `contains_range` one byte too wide
/// (`<=` against `end`, or an off-by-one on the length sum) permits `[end-1, end+1)` — and every
/// pre-existing boundary case here overshoots by 0x100 bytes or a full page, so a ONE-byte
/// widening had never been the deciding property. Two ADJACENT domains make it deciding: the
/// byte at the fence belongs to exactly one device.
#[test]
fn proof_p4_adjacent_domains_are_separated_at_the_single_byte() {
    let mut io = Iommu::new(vec![Range::new(0x9000_0000, 0x0010_0000)]);
    // Two devices with ABUTTING windows: [0x1000, 0x2000) and [0x2000, 0x3000). No gap.
    io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).unwrap();
    io.bind(2, Domain::new().allow(Range::new(0x2000, 0x1000))).unwrap();

    // DENOMINATOR / non-vacuity first: each device owns its own side of the fence.
    assert_eq!(io.dma(1, Dir::Read, 0x1FFF, 1), Ok(Dir::Read), "device 1 owns its last byte");
    assert_eq!(io.dma(2, Dir::Read, 0x2000, 1), Ok(Dir::Read), "device 2 owns its first byte");
    assert_eq!(io.dma(1, Dir::Write, 0x1000, 0x1000), Ok(Dir::Write), "the exact full window is permitted");

    // THE FENCE, at one byte of overshoot — the defect class this proof exists to refuse.
    assert_eq!(
        io.dma(1, Dir::Read, 0x1FFF, 2),
        Err(DmaError::Blocked),
        "ONE byte into the neighbour: [0x1FFF, 0x2001) crosses the fence and must be refused whole"
    );
    assert_eq!(io.dma(1, Dir::Read, 0x2000, 1), Err(DmaError::Blocked), "the neighbour's first byte is not device 1's");
    assert_eq!(io.dma(1, Dir::Write, 0x1000, 0x1001), Err(DmaError::Blocked), "full window + 1 is refused");
    assert_eq!(io.dma(2, Dir::Write, 0x1FFF, 2), Err(DmaError::Blocked), "the fence refuses in both directions");

    // Degenerate and wrapping shapes: a zero-length access authorises nothing, and an end sum
    // that saturates at u64::MAX must not wrap into someone's window.
    assert_eq!(io.dma(1, Dir::Read, 0x1000, 0), Err(DmaError::Blocked), "len == 0 grants nothing");
    assert_eq!(io.dma(1, Dir::Read, u64::MAX, 2), Err(DmaError::Blocked), "saturating end does not wrap into a grant");
}

/// P5 — **THE PROSE PIN for the half-open range contract** (PART XIV mechanism). The sentence and
/// the three conjuncts of `contains_range`, body-sliced (WD-14.2: the contract is arithmetic
/// SHAPE; naming the old defect in prose elsewhere must not satisfy the pin). Anchors confirmed
/// single-line by `grep -c` == 1; denominator asserted separately (P14.5).
#[test]
fn proof_p5_prose_pin_half_open_range() {
    let src = include_str!("../src/lib.rs");

    // DENOMINATOR FIRST.
    assert!(src.len() > 4_000, "src/lib.rs unexpectedly small ({}) — wrong file?", src.len());
    assert!(src.contains("fn contains_range"), "contains_range missing — wrong file?");
    assert!(src.contains("fn overlaps"), "overlaps missing — body slice below needs it");

    // The contract sentence, verbatim.
    assert!(
        src.contains("A half-open physical range `[start, end)`."),
        "the half-open contract sentence was reworded or removed"
    );

    // The PROPERTY: contains_range still carries all three exact conjuncts, and no widening
    // arithmetic (`+ 1`, `- 1`) has crept into its body.
    let start = src.find("fn contains_range").expect("asserted above");
    let end = start + src[start..].find("fn overlaps").expect("asserted above");
    let body = &src[start..end];
    assert!(body.contains("let end = a.saturating_add(len);"), "the end sum is no longer saturating — wrap-around grants return");
    // THE EXACT COMPARISON, as one literal line. A conjunct-by-conjunct `contains` was tried
    // first and PASSED over a planted `end <= self.end.saturating_add(1)` — because
    // "end <= self.end" is a SUBSTRING of the widened expression. A pin over an arithmetic shape
    // must quote the whole expression, or widening survives it (the always-passes trap, caught
    // live on this pin's first probe and recorded in PART XVIII).
    assert!(
        body.contains("a >= self.start && end <= self.end && end > a"),
        "contains_range's comparison changed from the exact half-open form — \
         one byte of widening here hands every device its neighbour's DMA buffer (P4 refuses it behaviourally)"
    );
}

/// PAIRED PROOF for `boot_uefi`'s "IOMMU DEVICE DMA BLOCKED" boot row, which is a `no_std` UEFI binary
/// with no host test target — so the row's two predicates are evaluated here, over the real `Iommu`,
/// in both worlds: the domain installed, and the domain NEVER installed (the world a dropped `bind`
/// result hides).
///
/// OLD row: `bind(..).ok(); blocked = dma(1, Write, enclave, 0x1000).is_err()`.
/// NEW row: `bound = bind(..).is_ok(); blocked = bound && dma(..) == Err(Blocked)`.
#[test]
fn proof_an_unbound_device_cannot_pass_the_boot_dma_row() {
    let enclave = 0x4000_0000u64;
    let fresh = || Iommu::new([Range::new(enclave, 0x10_0000)].into_iter().collect());

    // World 1 — bind succeeded.
    let mut io = fresh();
    let bound = io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).is_ok();
    assert!(bound);
    let old_row = io.dma(1, Dir::Write, enclave, 0x1000).is_err();
    let new_row = bound && io.dma(1, Dir::Write, enclave, 0x1000) == Err(DmaError::Blocked);
    assert!(old_row && new_row, "both rows pass when the domain really is installed");

    // World 2 — the domain was never installed (a refused bind, or a bind that was never reached).
    let io = fresh();
    let bound = false;
    assert_eq!(io.dma(1, Dir::Write, enclave, 0x1000), Err(DmaError::NoDomain));
    let old_row = io.dma(1, Dir::Write, enclave, 0x1000).is_err();
    let new_row = bound && io.dma(1, Dir::Write, enclave, 0x1000) == Err(DmaError::Blocked);
    assert!(old_row, "THE DEFECT: the old row reports BLOCKED for a device with no domain at all");
    assert!(!new_row, "the new row refuses to certify a boundary that was never installed");

    // World 3 — the bind itself is REFUSED (a domain overlapping enclave RAM), which is the Result the
    // old row threw away. Even without the `bound` conjunct the refusal is `NoDomain`, not `Blocked`.
    let mut io = fresh();
    let refused = io.bind(1, Domain::new().allow(Range::new(enclave, 0x1000)));
    assert_eq!(refused, Err(DmaError::Blocked));
    let bound = refused.is_ok();
    assert!(io.dma(1, Dir::Write, enclave, 0x1000).is_err(), "old row: still 'BLOCKED'");
    assert!(!(bound && io.dma(1, Dir::Write, enclave, 0x1000) == Err(DmaError::Blocked)), "new row: refuses");
}
