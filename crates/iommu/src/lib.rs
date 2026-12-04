// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — tier-2 IOMMU (DMA-domain isolation): range firewall + real DMA remapping.
//!
//! The build plan's tier 2 is "mediate from below": drivers run in userspace, and the IOMMU (VT-d / SMMU)
//! confines each device's DMA so *"the guest can be fully compromised and still not escape."* Drivers are the
//! unsafe-heavy part of any OS; the IOMMU contains the blast radius. This crate models that as a **type**: a
//! device is bound to a [`Domain`] with a set of allowed physical ranges, and [`Iommu::dma`] permits an
//! access **only** when the address falls inside that device's domain. A malicious driver can *attempt* DMA
//! anywhere; it can only ever touch RAM it was explicitly granted — enclave RAM, the kernel, and other
//! devices' buffers are unreachable by construction.
//!
//! Logic-only (real VT-d/SMMU page tables land with `synthyrion_hal` + the bare-metal port); this is the invariant
//! the hardware must uphold. `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

/// **Does remapping hardware exist on this machine at all?** — the ACPI DMAR walk, as rules rather
/// than as pointer arithmetic. The rest of this crate models what an IOMMU must enforce once it is
/// programmed; this module decodes the firmware's own account of whether there is one to program.
/// It lives here, in the `forbid(unsafe_code)` crate that already owns the subject, so that
/// `boot_uefi`'s firmware walk keeps only the dereference and none of the decisions.
pub mod dmar;

/// VT-d programming: table layout + register sequence (K23).
pub mod vtd;

/// AMD-Vi programming: device table, I/O page tables, command ring, event log (F20, owner ruling Q-F).
pub mod amdvi;

/// The ACPI IVRS walk: where each AMD IOMMU's registers are, and the firmware's memory requirements (F20).
pub mod ivrs;

/// A guest's assigned device in the guest's OWN VT-d domain (B24).
pub mod guestdom;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use synthyrion_vmm::PAGE_SIZE;
use synthyrion_vmm_host::{AddressSpace, HostSpace};

/// A half-open physical range `[start, end)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Range {
    pub start: u64,
    pub end: u64,
}

impl Range {
    pub fn new(start: u64, len: u64) -> Self {
        Self { start, end: start.saturating_add(len) }
    }
    fn contains_range(&self, a: u64, len: u64) -> bool {
        let end = a.saturating_add(len);
        a >= self.start && end <= self.end && end > a
    }
    fn overlaps(&self, o: &Range) -> bool {
        self.start < o.end && o.start < self.end
    }
}

/// What a device may DMA to. Two modes:
///
/// * **Range mode** (`allow`): the device DMAs directly to physical addresses, permitted only inside an
///   allowed range — a DMA firewall.
/// * **Translating mode** (`translating` + `map`): real DMA remapping. The device issues accesses to *I/O
///   virtual* addresses (IOVA), which are walked through the domain's own I/O page tables to a physical
///   address. A device in a translating domain cannot even *name* physical memory that isn't mapped into its
///   domain — the stronger VT-d/AMD-Vi isolation, not just a range check.
#[derive(Clone, Default)]
pub struct Domain {
    allowed: Vec<Range>,
    /// I/O page tables (IOVA -> PA) for a translating domain; `None` = range mode.
    io_map: Option<AddressSpace>,
}

impl Domain {
    pub fn new() -> Self {
        Self { allowed: Vec::new(), io_map: None }
    }
    pub fn allow(mut self, r: Range) -> Self {
        self.allowed.push(r);
        self
    }
    /// A translating domain with empty I/O page tables rooted at `root` (a distinct I/O page-table base per
    /// domain). Populate it with [`Domain::map`].
    pub fn translating(root: u64) -> Self {
        Self { allowed: Vec::new(), io_map: Some(AddressSpace::new(root)) }
    }
    /// Map an IOVA page to a physical page in this translating domain (creates the domain's I/O page tables if
    /// needed). `flags` are `synthyrion_vmm` PTE flags (PRESENT is added). No-op on a range-mode domain.
    pub fn map(mut self, iova: u64, pa: u64, flags: u64) -> Self {
        let m = self.io_map.get_or_insert_with(|| AddressSpace::new(0x1000));
        let _ = m.map(iova, pa, flags);
        self
    }
    fn permits(&self, addr: u64, len: u64) -> bool {
        self.allowed.iter().any(|r| r.contains_range(addr, len))
    }
}

/// Access direction — recorded for the audit trail; both are gated identically.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dir {
    Read,
    Write,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DmaError {
    /// The device is not bound to any domain.
    NoDomain,
    /// The access falls outside the device's domain — the containment boundary.
    Blocked,
}

/// The IOMMU: binds devices (by id) to DMA domains and gates every access. Some physical ranges are marked
/// FORBIDDEN globally (enclave / kernel) — no domain may ever include them, so a mis-provisioned domain can't
/// hand a device the crown jewels.
pub struct Iommu {
    forbidden: Vec<Range>,
    domains: BTreeMap<u64, Domain>,
}

impl Iommu {
    /// `forbidden` = ranges no device may ever reach regardless of domain (enclave RAM, kernel image, …).
    pub fn new(forbidden: Vec<Range>) -> Self {
        Self { forbidden, domains: BTreeMap::new() }
    }

    /// Bind a device to a domain. Rejected if the domain's `allowed` list would grant any forbidden
    /// range (fail-closed provisioning for a RANGE-MODE domain).
    ///
    /// ⚠ **This vets `allowed` and NOT a translating domain's I/O page tables**, and this paragraph
    /// used to say "you cannot even *configure* a device to reach the enclave" without that
    /// qualification. A [`Domain::translating`] domain whose IOVA maps to forbidden RAM binds
    /// successfully; what refuses it is [`Iommu::translate_dma`], at ACCESS time, by checking the
    /// translated physical page against `forbidden`.
    ///
    /// **The refusal belongs there and not here.** Hoisting it into `bind` would make
    /// `translate_dma`'s forbidden check unreachable — a guard `synthyrion_guardmut` measured as `KILLED`
    /// (`tests/proofs.rs::proof_translating_domain_remaps_and_faults` drives it) would become one no
    /// test could reach, which trades a tested boundary for an untested one. Pinned by
    /// `tests/proofs.rs::proof_psub_the_access_time_forbidden_check_is_subsumed_by_bind_and_permits`.
    pub fn bind(&mut self, device: u64, domain: Domain) -> Result<(), DmaError> {
        for r in &domain.allowed {
            if self.forbidden.iter().any(|f| f.overlaps(r)) {
                return Err(DmaError::Blocked);
            }
        }
        self.domains.insert(device, domain);
        Ok(())
    }

    /// Gate a DMA access from `device` to `[addr, addr+len)`. This is the only path to memory a device has.
    pub fn dma(&self, device: u64, dir: Dir, addr: u64, len: u64) -> Result<Dir, DmaError> {
        let dom = self.domains.get(&device).ok_or(DmaError::NoDomain)?;
        // **UNREACHABLE, AND MEASURED SO — belt AND suspenders, where the belt cannot break.**
        //
        // `synthyrion_guardmut` reports this branch `SURVIVED`: neutralise it and every test still passes.
        // That is not a coverage gap, it is a subsumption. `domains` is written only by `bind`, which
        // refuses any domain whose `allowed` overlaps a forbidden range, and `permits` below consults
        // `allowed` and nothing else — so `permits(addr, len)` true implies `[addr, addr+len)` lies
        // inside an allowed range that is disjoint from every forbidden range, and therefore does not
        // overlap one. There is no input at which this `any(..)` is true AND the access would
        // otherwise have been granted, so a test written to cover it would be a test that cannot fail.
        //
        // It stays, because it costs a comparison and it is the thing that holds if either premise
        // ever stops holding. Both premises are asserted — with the consequence named in each failure
        // message — by `tests/proofs.rs::proof_psub_the_access_time_forbidden_check_is_subsumed_by_bind_and_permits`,
        // so a `permits` that starts consulting `io_map`, or a second way into `domains`, turns that
        // test red BEFORE this line becomes the only refusal and nothing tests it.
        if self.forbidden.iter().any(|f| f.overlaps(&Range::new(addr, len))) {
            return Err(DmaError::Blocked);
        }
        if dom.permits(addr, len) {
            Ok(dir)
        } else {
            Err(DmaError::Blocked)
        }
    }

    /// Translate + gate a DMA access at I/O virtual address `iova` (real DMA remapping). The IOVA is walked
    /// through the device's translating domain to a physical address; an **unmapped IOVA faults** (`Blocked`),
    /// the access must stay within one 4 KiB page, and the resulting physical page is denied if it hits a
    /// forbidden range. Returns the translated physical address. This is stronger than [`Iommu::dma`]: a
    /// device can't even name physical memory outside its domain's map. `NoDomain` if the device is unbound or
    /// its domain is range-mode (no I/O page tables).
    pub fn translate_dma(&self, device: u64, iova: u64, len: u64) -> Result<u64, DmaError> {
        let dom = self.domains.get(&device).ok_or(DmaError::NoDomain)?;
        let io = dom.io_map.as_ref().ok_or(DmaError::NoDomain)?;
        // Per-page translation: an access may not straddle a page boundary.
        let offset = iova & (PAGE_SIZE - 1);
        if len == 0 || offset.saturating_add(len) > PAGE_SIZE {
            return Err(DmaError::Blocked);
        }
        let (pa, _flags) = io.translate(iova).ok_or(DmaError::Blocked)?; // unmapped IOVA -> fault
        let page = pa & !(PAGE_SIZE - 1);
        if self.forbidden.iter().any(|f| f.overlaps(&Range::new(page, PAGE_SIZE))) {
            return Err(DmaError::Blocked);
        }
        Ok(pa)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    // enclave RAM (also protected in the hypervisor crate) — no device may ever DMA here.
    fn enclave() -> Range {
        Range::new(0x9000_0000, 0x0010_0000)
    }

    #[test]
    fn device_dmas_within_its_domain() {
        let mut io = Iommu::new(vec![enclave()]);
        let dom = Domain::new().allow(Range::new(0x1000, 0x1000));
        io.bind(1, dom).unwrap();
        assert_eq!(io.dma(1, Dir::Write, 0x1000, 0x100), Ok(Dir::Write));
        assert_eq!(io.dma(1, Dir::Read, 0x1800, 0x100), Ok(Dir::Read));
    }

    #[test]
    fn dma_outside_the_domain_is_blocked() {
        let mut io = Iommu::new(vec![enclave()]);
        io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).unwrap();
        // just past the allowed window
        assert_eq!(io.dma(1, Dir::Write, 0x2000, 0x100), Err(DmaError::Blocked));
        // an access that straddles the edge is blocked (must be WHOLLY inside)
        assert_eq!(io.dma(1, Dir::Write, 0x1F00, 0x200), Err(DmaError::Blocked));
    }

    #[test]
    fn a_compromised_driver_cannot_dma_into_the_enclave() {
        let mut io = Iommu::new(vec![enclave()]);
        io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).unwrap();
        // malicious DMA straight at enclave RAM
        assert_eq!(io.dma(1, Dir::Read, 0x9000_0000, 0x1000), Err(DmaError::Blocked));
        assert_eq!(io.dma(1, Dir::Write, 0x9008_0000, 0x10), Err(DmaError::Blocked));
    }

    #[test]
    fn a_domain_cannot_even_be_provisioned_with_a_forbidden_range() {
        let mut io = Iommu::new(vec![enclave()]);
        let bad = Domain::new().allow(Range::new(0x8FFF_F000, 0x2000)); // clips the enclave
        assert_eq!(io.bind(2, bad), Err(DmaError::Blocked));
    }

    #[test]
    fn one_device_cannot_reach_anothers_memory() {
        let mut io = Iommu::new(vec![enclave()]);
        io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).unwrap();
        io.bind(2, Domain::new().allow(Range::new(0x5000, 0x1000))).unwrap();
        // device 1 tries to DMA into device 2's buffer
        assert_eq!(io.dma(1, Dir::Write, 0x5000, 0x100), Err(DmaError::Blocked));
        // device 2 into device 1's
        assert_eq!(io.dma(2, Dir::Read, 0x1000, 0x100), Err(DmaError::Blocked));
    }

    #[test]
    fn unbound_device_has_no_dma() {
        let io = Iommu::new(vec![enclave()]);
        assert_eq!(io.dma(9, Dir::Read, 0x1000, 0x10), Err(DmaError::NoDomain));
    }

    // ---- translating domains: real DMA remapping (IOVA -> PA), stronger than range-allow ----

    #[test]
    fn translating_domain_remaps_iova_and_faults_on_unmapped() {
        use synthyrion_vmm::PRESENT;
        let mut io = Iommu::new(vec![enclave()]);
        // The device's IOVA 0x4000 is remapped to physical 0x1_2000.
        let dom = Domain::translating(0x10_0000).map(0x4000, 0x1_2000, PRESENT);
        io.bind(1, dom).unwrap();
        // The device thinks it's touching 0x4000; the IOMMU translates that to the real physical page.
        assert_eq!(io.translate_dma(1, 0x4000 + 0x30, 0x10), Ok(0x1_2030), "offset carried through");
        // An IOVA with no mapping faults — the device can't reach unmapped physical memory.
        assert_eq!(io.translate_dma(1, 0x8000, 0x10), Err(DmaError::Blocked));
    }

    #[test]
    fn two_devices_are_isolated_by_translation() {
        use synthyrion_vmm::PRESENT;
        let mut io = Iommu::new(vec![enclave()]);
        // Both devices use the SAME IOVA, but each domain remaps it to a DIFFERENT physical page.
        io.bind(1, Domain::translating(0x10_0000).map(0x4000, 0x0011_1000, PRESENT)).unwrap();
        io.bind(2, Domain::translating(0x20_0000).map(0x4000, 0x0022_2000, PRESENT)).unwrap();
        assert_eq!(io.translate_dma(1, 0x4000, 0x40), Ok(0x0011_1000));
        assert_eq!(io.translate_dma(2, 0x4000, 0x40), Ok(0x0022_2000));
        // Device 1 cannot reach device 2's buffer: it has no IOVA that maps there.
        assert_eq!(io.translate_dma(1, 0x5000, 0x40), Err(DmaError::Blocked), "device 1 sees only its own map");
    }

    #[test]
    fn translation_into_the_enclave_is_blocked() {
        use synthyrion_vmm::{PRESENT, WRITABLE};
        let mut io = Iommu::new(vec![enclave()]);
        // A mis-provisioned translating domain maps an IOVA straight at enclave RAM...
        let dom = Domain::translating(0x10_0000).map(0x4000, 0x9000_0000, PRESENT | WRITABLE);
        io.bind(1, dom).unwrap();
        // ...but the access-time forbidden check denies it anyway — the enclave is unreachable by construction.
        assert_eq!(io.translate_dma(1, 0x4000, 0x40), Err(DmaError::Blocked));
    }

    #[test]
    fn a_cross_page_translation_is_rejected() {
        use synthyrion_vmm::PRESENT;
        let mut io = Iommu::new(vec![enclave()]);
        io.bind(1, Domain::translating(0x10_0000).map(0x4000, 0x1_2000, PRESENT)).unwrap();
        // len that would straddle the 4 KiB page boundary is rejected (per-page translation).
        assert_eq!(io.translate_dma(1, 0x4FF0, 0x40), Err(DmaError::Blocked));
    }

    #[test]
    fn range_mode_domain_has_no_translation() {
        let mut io = Iommu::new(vec![enclave()]);
        io.bind(1, Domain::new().allow(Range::new(0x1000, 0x1000))).unwrap();
        assert_eq!(io.translate_dma(1, 0x1000, 0x10), Err(DmaError::NoDomain), "range mode has no I/O page tables");
    }
}
