// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `hypervisor` (EPT / second-level translation) wired to `iommu` (DMA domains). The two
//! isolation façades protect the same enclave region from two different attackers: the EPT stops a guest from
//! MAPPING enclave RAM, and the IOMMU stops a device from DMAing into it. Proves they cover the same range
//! coherently.

use hypervisor::{Access, AccessFault, Ept, MapError, Perms, Protected, Range as HRange};
use iommu::{Dir, Domain, Iommu, Range as IRange};

const ENCLAVE_BASE: u64 = 0x10_0000;
const ENCLAVE_LEN: u64 = 0x1000;

#[test]
fn ept_and_iommu_both_guard_the_enclave_region() {
    // EPT: enclave host RAM is protected; a guest mapping onto it fails, a benign mapping succeeds.
    let mut ept = Ept::new(vec![Protected(HRange::new(ENCLAVE_BASE, ENCLAVE_LEN))]);
    assert!(
        ept.map(HRange::new(0, 0x1000), HRange::new(ENCLAVE_BASE, ENCLAVE_LEN), Perms::rw()).is_err(),
        "guest cannot map enclave RAM"
    );
    assert!(
        ept.map(HRange::new(0, 0x1000), HRange::new(0x50_0000, 0x1000), Perms::rw()).is_ok(),
        "a non-enclave mapping is allowed"
    );

    // IOMMU: a device may DMA to its granted range but not into the enclave.
    let mut iommu = Iommu::new(vec![IRange::new(ENCLAVE_BASE, ENCLAVE_LEN)]);
    iommu.bind(1, Domain::new().allow(IRange::new(0x50_0000, 0x1000))).unwrap();
    assert!(iommu.dma(1, Dir::Write, 0x50_0000, 0x100).is_ok(), "DMA to the granted range is fine");
    assert!(iommu.dma(1, Dir::Write, ENCLAVE_BASE, 0x100).is_err(), "DMA into the enclave is blocked");
}

// ═════════════════════════════════════════════════════════════════════════════════════════════════
// THE NEGATIVE HALF — the two façades REFUSE, and a refusal must not hand over the right it denied.
//
// The positive half above reads four return values (`is_err`, `is_ok`, `is_ok`, `is_err`) and
// nothing else. Every other refusal witness in the crate reads an ADDRESS:
//
//   * `src/lib.rs:1220` and `tests/proofs.rs:56` — `any_protected_reachable()`, which compares the
//     HOST range of each installed mapping against the protected list;
//   * `src/lib.rs:1234` — a 4,096-attempt flood, checking only that an ACCEPTED map's host misses
//     the enclave;
//   * `tests/proofs.rs:41`/`:52` — `assert_eq!(map(..), Err(..))`, the return value alone.
//
// Nothing anywhere reads a RIGHT after a refusal. `Perms` is the third field of `Mapping`
// (`src/lib.rs:127`) and `access()` (`:185`) is the only surface that consults it — `translate()`
// deliberately does not (`:170`, "the ADDRESS-only lookup; it does not check permissions").
//
// THE NOUN ASSERTED HERE: **the permissions of the mappings already installed**, read back through
// `access()` for all three access kinds at every page of each mapping. A guest that asks to re-map
// a page it already holds is refused `AlreadyMapped` — and a refusal that "helpfully" applies the
// requested rights to the existing entry returns exactly that same `Err` while turning a read-only
// or executable page writable. W^X is enforced on the map path; it cannot be enforced on a path
// that never maps.
//
// SCOPE CONJUNCTS: channel (guest -> EPT), authority (the guest is UNTRUSTED, per `src/lib.rs:147`),
// right (r/w/x), object (which guest range). Each arm violates exactly ONE. NO crypto negative —
// this crate's crypto-adjacent surface is the EPT entry encoding, owned at T4 by `proofs.rs` P3.
// ═════════════════════════════════════════════════════════════════════════════════════════════════

/// The three permission shapes a guest page can legitimately hold. W^X (`Perms::is_write_execute`)
/// makes r+w+x unreachable through `map`, so it is not an installable state.
fn perm_shapes() -> [(&'static str, Perms); 3] {
    [("ro", Perms::ro()), ("rw", Perms::rw()), ("rx", Perms::rx())]
}

/// Every way a second request can COLLIDE with an already-mapped guest range [0x2000, 0x4000):
/// exactly, at the head, at the tail, as a subset, and as a superset.
fn collisions() -> [(&'static str, HRange); 5] {
    [
        ("exact", HRange::new(0x2000, 0x2000)),
        ("head", HRange::new(0x1000, 0x2000)),
        ("tail", HRange::new(0x3000, 0x2000)),
        ("subset", HRange::new(0x2800, 0x0800)),
        ("superset", HRange::new(0x0000, 0x8000)),
    ]
}

/// What `access` says about a guest address for all three access kinds — the rights, not the address.
fn rights_at(ept: &Ept, addr: u64) -> [Result<u64, AccessFault>; 3] {
    [
        ept.access(addr, Access::Read),
        ept.access(addr, Access::Write),
        ept.access(addr, Access::Execute),
    ]
}

#[test]
fn a_refused_remap_never_grants_the_rights_it_refused_and_the_iommu_stays_bound() {
    let held_guest = HRange::new(0x2000, 0x2000);
    const HELD_HOST: u64 = 0x50_0000;

    // ── PREMISE: a guest page really is installed, and a colliding request really is refused. ────
    let mut base = Ept::new(vec![Protected(HRange::new(ENCLAVE_BASE, ENCLAVE_LEN))]);
    base.map(held_guest, HRange::new(HELD_HOST, 0x2000), Perms::rx()).expect("PREMISE: the page installs");
    assert_eq!(
        base.map(held_guest, HRange::new(0x60_0000, 0x2000), Perms::rw()),
        Err(MapError::AlreadyMapped),
        "PREMISE: a colliding request is refused"
    );

    // ── THE CANDIDATE SET, enumerated and disclosed. ─────────────────────────────────────────────
    //    5 collision shapes x 3 installed permission shapes x 3 requested permission shapes,
    //    plus 9 more that are not collisions at all but hits on the enclave — the OBJECT conjunct
    //    violated at the other façade, refused for a different reason.
    let mut candidates: Vec<(&'static str, HRange, &'static str, Perms, &'static str, Perms)> = Vec::new();
    for (cname, creq) in collisions() {
        for (iname, iperms) in perm_shapes() {
            for (rname, rperms) in perm_shapes() {
                candidates.push((cname, creq, iname, iperms, rname, rperms));
            }
        }
    }
    assert_eq!(candidates.len(), 45, "DISCLOSED DENOMINATOR: 5 collisions x 3 held x 3 requested");
    for (iname, iperms) in perm_shapes() {
        for (rname, rperms) in perm_shapes() {
            candidates.push(("enclave", HRange::new(0x9000, 0x1000), iname, iperms, rname, rperms));
        }
    }
    assert_eq!(candidates.len(), 54, "DISCLOSED DENOMINATOR: 45 collisions + 9 enclave attempts");

    let mut violations: Vec<String> = Vec::new();
    for (cname, creq, iname, iperms, rname, rperms) in &candidates {
        // A fresh EPT and a fresh IOMMU per candidate, so each refusal is tested alone.
        let mut ept = Ept::new(vec![Protected(HRange::new(ENCLAVE_BASE, ENCLAVE_LEN))]);
        if ept.map(held_guest, HRange::new(HELD_HOST, 0x2000), *iperms).is_err() {
            violations.push(format!("{cname}/{iname}: the fixture's own mapping failed to install"));
            continue;
        }
        let mut iom = Iommu::new(vec![IRange::new(ENCLAVE_BASE, ENCLAVE_LEN)]);
        if iom.bind(1, Domain::new().allow(IRange::new(0x50_0000, 0x1000))).is_err() {
            violations.push(format!("{cname}/{iname}: the fixture's own IOMMU bind failed"));
            continue;
        }
        let before = [rights_at(&ept, 0x2000), rights_at(&ept, 0x2FFF), rights_at(&ept, 0x3FFF)];

        // The refused request. `enclave` aims at protected HOST RAM; the rest collide on the guest
        // range the page already owns. Exactly one conjunct is wrong in each.
        let outcome = if *cname == "enclave" {
            ept.map(*creq, HRange::new(ENCLAVE_BASE, 0x1000), *rperms)
        } else {
            ept.map(*creq, HRange::new(0x70_0000, creq.len()), *rperms)
        };
        let want = if *cname == "enclave" { MapError::HitsProtected } else { MapError::AlreadyMapped };
        match outcome {
            Ok(()) => {
                violations.push(format!("{cname}/{iname}->{rname}: the request was ACCEPTED"));
                continue;
            }
            Err(got) if got != want => {
                violations.push(format!("{cname}/{iname}->{rname}: refused as {got:?}, expected {want:?}"));
                continue;
            }
            Err(_) => {}
        }

        // CLAIM 2 — THE RIGHTS. Every page of the held mapping still answers exactly as it did.
        let after = [rights_at(&ept, 0x2000), rights_at(&ept, 0x2FFF), rights_at(&ept, 0x3FFF)];
        if after != before {
            violations.push(format!(
                "{cname}: a refused {rname} request over a {iname} page changed its rights {before:?} -> {after:?}"
            ));
        }
        // CLAIM 3 — the address side is untouched too, and the enclave stays unreachable.
        if ept.translate(0x2100) != Some(HELD_HOST + 0x100) {
            violations.push(format!("{cname}/{iname}->{rname}: the refusal moved the translation"));
        }
        if ept.any_protected_reachable() {
            violations.push(format!("{cname}/{iname}->{rname}: the refusal made enclave RAM reachable"));
        }
        // CLAIM 4 — the OTHER façade is unmoved: the device still reaches its grant and still
        // cannot reach the enclave. A refusal on one side must not renegotiate the other.
        if iom.dma(1, Dir::Write, 0x50_0000, 0x100).is_err() {
            violations.push(format!("{cname}/{iname}->{rname}: the EPT refusal revoked the granted DMA"));
        }
        if iom.dma(1, Dir::Write, ENCLAVE_BASE, 0x100).is_ok() {
            violations.push(format!("{cname}/{iname}->{rname}: the EPT refusal opened the enclave to DMA"));
        }
    }
    assert!(
        violations.is_empty(),
        "a REFUSED second-level mapping handed over the right it denied: {violations:?}"
    );

    // ── CONTROL: an EPT that refuses everything would satisfy the sweep. A DISJOINT guest range
    //    with the very same requested rights installs, and the held page is still what it was. ────
    let mut ept = Ept::new(vec![Protected(HRange::new(ENCLAVE_BASE, ENCLAVE_LEN))]);
    ept.map(held_guest, HRange::new(HELD_HOST, 0x2000), Perms::rx()).unwrap();
    assert_eq!(ept.map(HRange::new(0x8000, 0x1000), HRange::new(0x70_0000, 0x1000), Perms::rw()), Ok(()));
    assert_eq!(ept.access(0x8000, Access::Write), Ok(0x70_0000), "CONTROL: the new page is writable");
    assert_eq!(ept.access(0x2000, Access::Write), Err(AccessFault::Protection), "CONTROL: the held page is not");
    assert_eq!(ept.access(0x2000, Access::Execute), Ok(HELD_HOST), "CONTROL: and is still executable");
}
