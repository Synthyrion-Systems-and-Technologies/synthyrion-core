// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `hypervisor` in the full enclave-containment stack — `iommu` (DMA) + `measured_boot`
//! (seal). The enclave RAM is protected from the guest (EPT), from devices (IOMMU), and its secret is sealed
//! to the boot measurement. Three independent walls around the Key Vault, composed.

use hypervisor::{Access, Ept, Protected, Range as HRange};
use iommu::{Dir, Domain, Iommu, Range as IRange};
use measured_boot::{measure_chain, seal, unseal, SealRoot, Stage};

const ENCLAVE: u64 = 0x20_0000;
const LEN: u64 = 0x1000;

#[test]
fn enclave_is_walled_from_guest_dma_and_bound_to_boot() {
    // Wall 1 — EPT: the enclave is protected and unreachable by any guest mapping.
    let ept = Ept::new(vec![Protected(HRange::new(ENCLAVE, LEN))]);
    assert!(!ept.any_protected_reachable(), "no guest mapping reaches the enclave");
    // An access to an unmapped guest address faults rather than silently reading enclave memory.
    assert!(ept.access(ENCLAVE, Access::Read).is_err(), "unmapped enclave access faults");

    // Wall 2 — IOMMU: no device is granted the enclave range.
    let mut iommu = Iommu::new(vec![IRange::new(ENCLAVE, LEN)]);
    iommu.bind(7, Domain::new().allow(IRange::new(0x80_0000, 0x1000))).unwrap();
    assert!(iommu.dma(7, Dir::Read, ENCLAVE, 0x10).is_err(), "device DMA into the enclave is denied");

    // Wall 3 — measured boot: the enclave secret only unseals under the genuine boot.
    let pcr = measure_chain(&[Stage { name: "k", image: b"kernel".to_vec() }]);
    let root = SealRoot([0x55; 64]);
    // `domain` names WHICH secret this is, so two secrets under one (root, PCR) derive different keys.
    // It became a mandatory parameter in 325c6fa6; this call site was missed and the test did not compile.
    const DOMAIN: &[u8] = b"hypervisor/enclave-secret";
    let sealed = seal(&root, b"enclave-secret", &pcr, DOMAIN);
    assert!(unseal(&root, &sealed, &pcr, DOMAIN).is_some(), "genuine boot unseals");
    let wrong = measure_chain(&[Stage { name: "k", image: b"evil".to_vec() }]);
    assert!(unseal(&root, &sealed, &wrong, DOMAIN).is_none(), "tampered boot keeps the secret sealed");
}
