// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `iommu` wired to `hypervisor`. A compromised device is contained by DMA-domain
//! isolation the same way a guest is contained by EPT: neither can reach a protected region. Proves the two
//! agree — the IOMMU denies device DMA into a range that the EPT also refuses to map for a guest.

use hypervisor::{Ept, Perms, Protected, Range as HRange};
use iommu::{Dir, Domain, Iommu, Range as IRange};

use iommu::DmaError;

const SECRET: u64 = 0x30_0000;
const LEN: u64 = 0x2000;

// ---- T2 NEGATIVE HALF (WD-N5): what this seam must REFUSE, by closed enumeration ----
//
// Weak-refusal census: `dma`/`translate_dma`/`bind` refuse TYPED (`DmaError::{NoDomain, Blocked}`)
// — distinguishes "unbound" from "out of domain", which is the distinction that matters. But
// `Blocked` does NOT distinguish out-of-domain from forbidden-region from cross-page — a device
// driver cannot tell a provisioning bug from an attack. Recorded, not fixed (API change).

const PAGE: u64 = 0x1000;

/// The FULL public observation of an `Iommu` over an enumerated device x address x length grid.
/// This is the oracle for the "and the system is unchanged" half of every refusal below: a
/// rejection's return value and the machine's intactness are two claims (the WD-11.2 lesson).
fn observe(io: &Iommu, devices: &[u64], addrs: &[u64], lens: &[u64]) -> Vec<String> {
    let mut v = Vec::new();
    for &d in devices {
        for &a in addrs {
            for &l in lens {
                v.push(format!("dma({d},{a:#x},{l:#x})={:?}", io.dma(d, Dir::Read, a, l)));
                v.push(format!("xlat({d},{a:#x},{l:#x})={:?}", io.translate_dma(d, a, l)));
            }
        }
    }
    v
}

/// `dma` permits EXACTLY the cells inside the granted range and outside the forbidden region —
/// swept over a contiguous address grid at every length, both directions of the set difference.
/// The oracle is built from the ranges the TEST fed in, never from the Iommu's own accessors.
///
/// This is the `synthyrion_route` off-by-one class: a `contains_range` one byte too wide is invisible to
/// any test that samples the middle of the window, and is caught only by the addresses straddling
/// the two edges — every one of which is enumerated here.
#[test]
fn dma_permits_exactly_the_granted_window_at_every_boundary() {
    let grant_start = 0x10_0000u64;
    let grant_len = 2 * PAGE;
    let mut io = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    io.bind(42, Domain::new().allow(IRange::new(grant_start, grant_len))).unwrap();

    let mut violations: Vec<String> = Vec::new();
    let mut permitted = 0usize;
    // A window straddling both edges of the grant, plus every length that can cross them.
    for a in (grant_start - 8)..=(grant_start + grant_len + 8) {
        for len in [1u64, 2, 3, 7, 8, 16, PAGE, grant_len, grant_len + 1] {
            // independent oracle: wholly inside [grant_start, grant_start+grant_len), non-empty,
            // and not touching the forbidden region.
            let end = a.saturating_add(len);
            let inside = a >= grant_start && end <= grant_start + grant_len && end > a;
            let forbidden = a < SECRET + LEN && SECRET < end;
            let want = if inside && !forbidden { Ok(Dir::Read) } else { Err(DmaError::Blocked) };
            let got = io.dma(42, Dir::Read, a, len);
            if got != want {
                violations.push(format!("dma({a:#x},{len:#x}): want {want:?}, got {got:?}"));
            }
            if want.is_ok() {
                permitted += 1;
            }
        }
    }
    // ANTI-ZERO-DENOMINATOR: the grid must contain granted cells too, asserted SEPARATELY from the
    // identity. A sweep in which nothing is permitted is satisfied by an IOMMU that blocks all DMA.
    assert!(permitted > 0, "the sweep contained NO permitted cell — it cannot distinguish a working IOMMU from one that blocks everything");
    assert!(violations.is_empty(), "dma window violations ({permitted} permitted cells in the grid): {violations:?}");
}

/// The forbidden region is unreachable at EVERY address it covers and from EVERY granted domain,
/// including the two straddling edges — even when the domain was (impossibly) provisioned around
/// it. Closed enumeration over the region's own boundary neighbourhood.
#[test]
fn the_forbidden_region_is_unreachable_at_every_boundary_address() {
    let mut io = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    // A grant that ABUTS the secret region on both sides but never overlaps it — legal to bind.
    io.bind(1, Domain::new().allow(IRange::new(SECRET - 2 * PAGE, 2 * PAGE)))
        .expect("a grant below the region binds");
    io.bind(2, Domain::new().allow(IRange::new(SECRET + LEN, 2 * PAGE)))
        .expect("a grant above the region binds");

    let mut violations: Vec<String> = Vec::new();
    let mut touching = 0usize;
    for a in (SECRET - 16)..(SECRET + LEN + 16) {
        for len in [1u64, 2, 8, 0x40, PAGE] {
            let end = a.saturating_add(len);
            let touches_secret = a < SECRET + LEN && SECRET < end;
            if !touches_secret {
                continue;
            }
            touching += 1;
            for dev in [1u64, 2] {
                let got = io.dma(dev, Dir::Write, a, len);
                if got != Err(DmaError::Blocked) {
                    violations.push(format!("dev {dev} dma({a:#x},{len:#x}) into the region: {got:?}"));
                }
            }
        }
    }
    assert!(touching > 0, "NO DENOMINATOR: the sweep found no access touching the forbidden region");
    assert!(violations.is_empty(), "forbidden-region violations ({touching} touching accesses): {violations:?}");
}

/// A REFUSED `bind` must refuse AND leave the IOMMU identical — the WD-11.2 split. The refusal
/// catalog is every way a domain can clip the forbidden region (below edge, above edge, wholly
/// containing, exactly equal, wholly inside), and the observation is the full device x address x
/// length grid INCLUDING the devices that were already legitimately bound.
#[test]
fn a_refused_bind_leaves_every_device_exactly_as_it_was() {
    let mut io = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    io.bind(1, Domain::new().allow(IRange::new(0x10_0000, PAGE))).unwrap();
    io.bind(2, Domain::translating(0x20_0000).map(0x8000, 0x10_0000, synthyrion_vmm::PRESENT)).unwrap();

    let devices = [1u64, 2, 3, 99];
    let addrs = [0u64, 0x8000, 0x10_0000, 0x10_0020, 0x10_0FFF, SECRET, SECRET + LEN - 1, SECRET + LEN];
    let lens = [1u64, 0x40, PAGE];
    let before = observe(&io, &devices, &addrs, &lens);

    // every way a range can intersect [SECRET, SECRET+LEN) — a closed enumeration of the shapes.
    let catalog: Vec<(&str, IRange)> = vec![
        ("clips the low edge", IRange::new(SECRET - PAGE, 2 * PAGE)),
        ("clips the high edge", IRange::new(SECRET + LEN - PAGE, 2 * PAGE)),
        ("wholly contains", IRange::new(SECRET - PAGE, LEN + 2 * PAGE)),
        ("exactly equal", IRange::new(SECRET, LEN)),
        ("wholly inside", IRange::new(SECRET + PAGE, PAGE)),
        ("one byte over the low edge", IRange::new(SECRET - 1, 2)),
        ("one byte over the high edge", IRange::new(SECRET + LEN - 1, 2)),
    ];
    let mut violations: Vec<String> = Vec::new();
    for (name, r) in &catalog {
        let got = io.bind(3, Domain::new().allow(*r));
        if got != Err(DmaError::Blocked) {
            violations.push(format!("{name}: bind was ACCEPTED ({got:?})"));
        }
        let after = observe(&io, &devices, &addrs, &lens);
        if after != before {
            let diff: Vec<String> = before
                .iter()
                .zip(after.iter())
                .filter(|(b, a)| b != a)
                .map(|(b, a)| format!("{b} -> {a}"))
                .collect();
            violations.push(format!("{name}: the refused bind CHANGED the IOMMU: {diff:?}"));
        }
    }
    // ANTI-VACUITY: the catalog must be non-empty and the observation must contain a permitted
    // cell, or "unchanged" is satisfied by an IOMMU that denies everything.
    assert!(!catalog.is_empty(), "NO DENOMINATOR: empty refusal catalog");
    assert!(
        before.iter().any(|s| s.contains("Ok(")),
        "the observation grid contains NO permitted cell — it cannot detect a widening"
    );
    assert!(violations.is_empty(), "refused-bind violations: {violations:?}");
}

/// Cross-device containment as a closed grid: with N devices each granted a DISJOINT window, every
/// (device, window) cell is permitted iff it is that device's OWN window. Both directions of the
/// set difference over all N*N cells — a device that could reach a neighbour's buffer is named.
#[test]
fn every_device_reaches_exactly_its_own_window_and_no_others() {
    let mut io = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    let base = 0x10_0000u64;
    let n = 6u64;
    for d in 0..n {
        io.bind(d, Domain::new().allow(IRange::new(base + d * PAGE, PAGE))).unwrap();
    }
    let mut violations: Vec<String> = Vec::new();
    let mut permitted = 0usize;
    for d in 0..n {
        for w in 0..n {
            for off in [0u64, 1, PAGE / 2, PAGE - 1] {
                let addr = base + w * PAGE + off;
                let want = if d == w { Ok(Dir::Read) } else { Err(DmaError::Blocked) };
                let got = io.dma(d, Dir::Read, addr, 1);
                if got != want {
                    violations.push(format!("dev {d} -> window {w} at {addr:#x}: want {want:?}, got {got:?}"));
                }
                if want.is_ok() {
                    permitted += 1;
                }
            }
        }
    }
    assert!(permitted > 0, "NO DENOMINATOR: no permitted cell in the cross-device grid");
    assert!(violations.is_empty(), "cross-device violations ({permitted} own-window cells): {violations:?}");
}

/// A translating device can reach EXACTLY its mapped IOVA pages: the whole IOVA space in a swept
/// window is faulted except the pages the test mapped, cross-page accesses are refused at every
/// straddling offset, and `len == 0` is refused. Both directions, plus the `NoDomain`/`Blocked`
/// distinction asserted BY NAME (a range-mode domain is `NoDomain`, an unmapped IOVA is `Blocked`
/// — collapsing those two would hide a translating domain silently degrading to range mode).
#[test]
fn translation_faults_on_exactly_the_unmapped_iovas() {
    use synthyrion_vmm::PRESENT;
    let mut io = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    let mapped = [0x4000u64, 0x6000, 0x9000];
    let mut dom = Domain::translating(0x10_0000);
    for (i, &iova) in mapped.iter().enumerate() {
        dom = dom.map(iova, 0x100_0000 + (i as u64) * PAGE, PRESENT);
    }
    io.bind(1, dom).unwrap();
    io.bind(2, Domain::new().allow(IRange::new(0x10_0000, PAGE))).unwrap(); // range mode

    let mut violations: Vec<String> = Vec::new();
    let mut ok_cells = 0usize;
    for page in 0..16u64 {
        let iova = page * PAGE;
        let is_mapped = mapped.contains(&iova);
        // in-page access: Ok iff the page is mapped, and the PA carries the offset through.
        for off in [0u64, 1, 0x30, PAGE - 1] {
            let got = io.translate_dma(1, iova + off, 1);
            match (is_mapped, got) {
                (true, Ok(pa)) => {
                    ok_cells += 1;
                    let idx = mapped.iter().position(|&m| m == iova).unwrap() as u64;
                    let want_pa = 0x100_0000 + idx * PAGE + off;
                    if pa != want_pa {
                        violations.push(format!("iova {:#x}: pa {pa:#x}, want {want_pa:#x}", iova + off));
                    }
                }
                (false, Err(DmaError::Blocked)) => {}
                (_, got) => violations.push(format!(
                    "iova {:#x} (mapped={is_mapped}): got {got:?}",
                    iova + off
                )),
            }
        }
        // cross-page: any length that runs past the page end is refused, at every straddling offset.
        for off in (PAGE - 8)..PAGE {
            for len in 9u64..24 {
                if off + len <= PAGE {
                    continue;
                }
                let got = io.translate_dma(1, iova + off, len);
                if got != Err(DmaError::Blocked) {
                    violations.push(format!("cross-page {:#x}+{len:#x}: {got:?}", iova + off));
                }
            }
        }
        // len == 0 is refused everywhere.
        if io.translate_dma(1, iova, 0) != Err(DmaError::Blocked) {
            violations.push(format!("zero-length at {iova:#x} was permitted"));
        }
        // a RANGE-MODE domain is NoDomain, never Blocked — the names must not collapse.
        let got = io.translate_dma(2, iova, 1);
        if got != Err(DmaError::NoDomain) {
            violations.push(format!("range-mode dev 2 at {iova:#x}: want NoDomain, got {got:?}"));
        }
        // an UNBOUND device is NoDomain on both paths.
        if io.translate_dma(77, iova, 1) != Err(DmaError::NoDomain)
            || io.dma(77, Dir::Read, iova, 1) != Err(DmaError::NoDomain)
        {
            violations.push(format!("unbound dev 77 at {iova:#x} was not NoDomain"));
        }
    }
    assert!(ok_cells > 0, "NO DENOMINATOR: no successful translation in the sweep");
    assert!(violations.is_empty(), "translation violations ({ok_cells} successful cells): {violations:?}");
}

#[test]
fn a_device_and_a_guest_are_both_contained_from_the_secret_region() {
    // IOMMU: bind a device to a domain that does NOT include the secret region.
    let mut iommu = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    iommu.bind(42, Domain::new().allow(IRange::new(0x10_0000, 0x1000))).unwrap();
    assert!(iommu.dma(42, Dir::Read, 0x10_0000, 0x100).is_ok(), "DMA within the domain is allowed");
    assert!(iommu.dma(42, Dir::Read, SECRET, 0x100).is_err(), "DMA into the secret region is denied");
    // A device with no binding cannot DMA anywhere.
    assert!(iommu.dma(99, Dir::Write, 0x10_0000, 0x100).is_err(), "unbound device is denied");

    // EPT: a guest likewise cannot map the secret region.
    let mut ept = Ept::new(vec![Protected(HRange::new(SECRET, LEN))]);
    assert!(ept.map(HRange::new(0, LEN), HRange::new(SECRET, LEN), Perms::rw()).is_err(),
        "guest cannot map the secret region either");
}

// TIER 2 — CONNECTION (translation): real DMA remapping composed with the same protected region the EPT
// guards. A translating device whose I/O page tables remap an IOVA straight at the secret region is still
// denied — the IOMMU contains it exactly as the EPT refuses to map that region for a guest.
#[test]
fn a_translating_device_cannot_remap_into_the_protected_region() {
    use synthyrion_vmm::{PRESENT, WRITABLE};
    let mut iommu = Iommu::new(vec![IRange::new(SECRET, LEN)]);
    // Mis-provisioned: an IOVA is mapped at the secret physical region...
    iommu.bind(7, Domain::translating(0x10_0000).map(0x8000, SECRET, PRESENT | WRITABLE)).unwrap();
    assert!(iommu.translate_dma(7, 0x8000, 0x40).is_err(), "translated DMA into the secret region is denied");
    // A benign remapping to allowed RAM translates fine (offset carried through).
    iommu.bind(8, Domain::translating(0x20_0000).map(0x8000, 0x10_0000, PRESENT)).unwrap();
    assert_eq!(iommu.translate_dma(8, 0x8000 + 0x20, 0x40), Ok(0x10_0020));
    // The EPT refuses the very same region for a guest — the two isolation planes agree.
    let mut ept = Ept::new(vec![Protected(HRange::new(SECRET, LEN))]);
    assert!(ept.map(HRange::new(0, LEN), HRange::new(SECRET, LEN), Perms::rw()).is_err());
}
