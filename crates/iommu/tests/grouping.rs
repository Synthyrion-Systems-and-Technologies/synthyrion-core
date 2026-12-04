// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `iommu` guarding the Key Vault's RAM — `hypervisor` (EPT) + `keyvault` (the enclave).
//! The vault operates on keys in a protected region; the IOMMU denies any device DMA into it and the EPT
//! denies any guest mapping, so neither a malicious driver nor a compromised guest can exfiltrate key
//! material — while the vault itself keeps working through its capability API.

use synthyrion_caps::Rights;
use hypervisor::{Ept, Protected, Range as HRange};
use iommu::{Dir, Domain, Iommu, Range as IRange};
use keyvault::Vault;

const VAULT_RAM: u64 = 0x40_0000;
const LEN: u64 = 0x1000;

#[test]
fn the_vaults_ram_is_dma_and_ept_protected_while_it_operates() {
    // The vault operates normally through its capability API.
    //
    // `with_secret` rather than the deprecated `new`: `new` mints capabilities under a compiled-in
    // literal, and the deprecation exists because that makes every capability in the system forgeable by
    // anyone who can read the binary. A TEST fixture is not exempt from that — a fixture that keeps
    // calling the deprecated path is what makes a deprecation permanent. The secret here is a fixture
    // constant and labelled as one; what matters is that the test exercises the API real callers use.
    let mut v = Vault::with_secret([0x5A; 64]);
    let h = v.seal(keyvault::selftest_material(0x66), 0, Vec::new());
    let cap = v.cap_for(h, Rights::SIGN);
    let _tag = v.sign(&cap, h, b"in-enclave op", &[]).expect("vault signs through its capability API");

    // No device may DMA into the vault's RAM.
    let mut iommu = Iommu::new(vec![IRange::new(VAULT_RAM, LEN)]);
    iommu.bind(3, Domain::new().allow(IRange::new(0x90_0000, 0x1000))).unwrap();
    assert!(iommu.dma(3, Dir::Read, VAULT_RAM, 0x40).is_err(), "device cannot read the vault's RAM");

    // No guest may map the vault's RAM.
    let ept = Ept::new(vec![Protected(HRange::new(VAULT_RAM, LEN))]);
    assert!(!ept.any_protected_reachable(), "guest has no path to the vault's RAM");
}

// TIER 3 — GROUPING (translation): real DMA-remapping domains guarding the Key Vault's RAM. Two translating
// devices are isolated (same IOVA, different physical pages), and NO device can remap an IOVA into the vault
// region — the enclave stays unreachable even through the translation path.
#[test]
fn translating_devices_are_isolated_and_cannot_remap_into_the_vault() {
    use synthyrion_vmm::PRESENT;
    let mut iommu = Iommu::new(vec![IRange::new(VAULT_RAM, LEN)]);
    iommu.bind(1, Domain::translating(0x10_0000).map(0x9000, 0x0050_0000, PRESENT)).unwrap();
    iommu.bind(2, Domain::translating(0x20_0000).map(0x9000, 0x0060_0000, PRESENT)).unwrap();
    // Same IOVA, different physical memory -> per-device isolation by translation.
    assert_eq!(iommu.translate_dma(1, 0x9000, 0x40), Ok(0x0050_0000));
    assert_eq!(iommu.translate_dma(2, 0x9000, 0x40), Ok(0x0060_0000));
    // A device that remaps an IOVA straight at the vault RAM is denied at access time.
    iommu.bind(3, Domain::translating(0x30_0000).map(0x9000, VAULT_RAM, PRESENT)).unwrap();
    assert!(iommu.translate_dma(3, 0x9000, 0x40).is_err(), "no device can DMA-remap into the vault");
}
