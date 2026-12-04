// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// IOMMU-UNMAP-1 tests: a child module of `vtd::tests` (declared there with `#[path]`), so they share its `Mock`, `CAP`, `ECAP`, `BASE`.
use super::*;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::RefCell;

/// A device in its own domain with a 4-page window mapped identity at `0x20_0000`; returns (mem, root, domain root).
fn window_domain() -> (Vec<u8>, u64, u64) {
    let mut mem = vec![0u8; 32 * 4096];
    let mut t = Tables::new(&mut mem, BASE, Width::Bits48).unwrap();
    let d = t.new_domain_root().unwrap();
    for i in 0..4u64 {
        t.map(d, 0x20_0000 + i * 0x1000, 0x20_0000 + i * 0x1000, true).unwrap();
    }
    t.attach(0, 0x10, 5, d).unwrap();
    let root = t.root();
    (mem, root, d)
}

#[test]
fn unmap_removes_exactly_one_page_and_the_device_then_faults_there() {
    let (mut mem, root, d) = window_domain();
    for i in 0..4u64 {
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, 0x20_0000 + i * 0x1000, true), Ok(0x20_0000 + i * 0x1000), "mapped before");
    }
    let used = 7;
    let old = Tables::resume(&mut mem, BASE, Width::Bits48, used, root).unwrap().unmap(d, 0x20_1000).unwrap();
    assert_eq!(old, 0x20_1000, "the physical page it pointed at");
    assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, 0x20_1000, true), Err(Fault::WriteDenied), "the unmapped page faults (write)");
    assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, 0x20_1ff8, false), Err(Fault::ReadDenied), "and (read), anywhere inside it");
    for a in [0x20_0000u64, 0x20_2000, 0x20_3000] {
        assert_eq!(model_translate(&mem, BASE, root, 0, 0x10, a, true), Ok(a), "the neighbours are untouched: {a:#x}");
    }
}

#[test]
fn unmap_refuses_what_it_cannot_do_by_name() {
    let (mut mem, root, d) = window_domain();
    let mut t = Tables::resume(&mut mem, BASE, Width::Bits48, 7, root).unwrap();
    assert_eq!(t.unmap(d, 0x20_1000), Ok(0x20_1000));
    assert_eq!(t.unmap(d, 0x20_1000), Err(BuildError::NotMapped), "a second unmap of the same page");
    assert_eq!(t.unmap(d, 0x90_0000), Err(BuildError::NotMapped), "a page that was never mapped");
    assert_eq!(t.unmap(d, 0x20_0010), Err(BuildError::BadAddress), "an unaligned address");
    assert_eq!(t.unmap(d, 1 << 48), Err(BuildError::BadAddress), "beyond the width");
    let mut mem2 = vec![0u8; 16 * 4096];
    let mut t2 = Tables::new(&mut mem2, BASE, Width::Bits48).unwrap();
    let d2 = t2.new_domain_root().unwrap();
    t2.map_identity(d2, 0, 4 << 20, true, 0b01).unwrap();
    assert_eq!(t2.unmap(d2, 0x1000), Err(BuildError::Conflict), "a page inside a 2 MiB leaf");
    t2.map(d2, 8 << 20, 8 << 20, true).unwrap();
    assert_eq!(t2.unmap(d2, 8 << 20), Ok(8 << 20), "a 4 KiB mapping in the same domain is still unmappable");
    assert!(t2.map(d2, 8 << 20, 8 << 20, true).is_ok(), "and can be mapped again (the intermediate tables were kept)");
}

#[test]
fn commit_unmap_is_a_domain_selective_iotlb_invalidation_and_nothing_else() {
    let m = Mock::new(CAP, ECAP);
    commit_unmap(&m, 0x1_0000, 4096, 5).unwrap();
    let s = m.r.borrow();
    assert_eq!(s.log, vec!["IOTLB"], "no context-cache invalidation: no context entry changed");
    assert_eq!(s.iotlb_hi.len(), 1);
    let hi = s.iotlb_hi[0];
    assert_eq!(hi >> 28 & 3, 2, "IIRG = domain-selective, not global (1) and not page-selective (3)");
    assert_eq!(hi & 0xFFFF, 5, "the domain id in bits 47:32 of the command");
}

/// A unit that CACHES translations (as real units and QEMU's vIOMMU do) and drops them only when told by a domain-selective invalidation of that domain.
struct CachedUnit {
    cache: RefCell<Vec<(u8, u8, u64, u64)>>, // (bus, devfn, iova page, pa page)
}

impl CachedUnit {
    fn dma(&self, mem: &[u8], root: u64, bus: u8, devfn: u8, iova: u64) -> Result<u64, Fault> {
        if let Some(e) = self.cache.borrow().iter().find(|e| e.0 == bus && e.1 == devfn && e.2 == iova & !0xFFF) {
            return Ok(e.3 | (iova & 0xFFF));
        }
        let pa = model_translate(mem, BASE, root, bus, devfn, iova, true)?;
        self.cache.borrow_mut().push((bus, devfn, iova & !0xFFF, pa & !0xFFF));
        Ok(pa)
    }
    fn invalidate_domain(&self, hi: u32, did_of: impl Fn(u8, u8) -> u16) {
        if hi >> 28 & 3 == 2 {
            let did = (hi & 0xFFFF) as u16;
            self.cache.borrow_mut().retain(|e| did_of(e.0, e.1) != did);
        }
    }
}

#[test]
fn after_unmap_a_device_dma_must_fault_and_a_missing_invalidation_makes_that_check_go_red() {
    let did_of = |_b: u8, _d: u8| 5u16;
    // GREEN: unmap, then the real commit_unmap (its IOTLB command reaches the unit) -> the DMA faults.
    let (mut mem, root, d) = window_domain();
    let unit = CachedUnit { cache: RefCell::new(vec![]) };
    assert_eq!(unit.dma(&mem, root, 0, 0x10, 0x20_1008), Ok(0x20_1008), "the first DMA works and fills the IOTLB");
    Tables::resume(&mut mem, BASE, Width::Bits48, 7, root).unwrap().unmap(d, 0x20_1000).unwrap();
    let m = Mock::new(CAP, ECAP);
    commit_unmap(&m, BASE, 7 * 4096, 5).unwrap();
    for hi in m.r.borrow().iotlb_hi.iter() {
        unit.invalidate_domain(*hi, did_of);
    }
    assert_eq!(unit.dma(&mem, root, 0, 0x10, 0x20_1008), Err(Fault::WriteDenied), "after unmap + invalidation the DMA FAULTS");
    // RED (the planted bug): the same unmap with the invalidation LEFT OUT -- the stale IOTLB entry keeps serving the page.
    let (mut mem, root, d) = window_domain();
    let unit = CachedUnit { cache: RefCell::new(vec![]) };
    assert_eq!(unit.dma(&mem, root, 0, 0x10, 0x20_1008), Ok(0x20_1008));
    Tables::resume(&mut mem, BASE, Width::Bits48, 7, root).unwrap().unmap(d, 0x20_1000).unwrap();
    // (no commit_unmap)
    assert_eq!(unit.dma(&mem, root, 0, 0x10, 0x20_1008), Ok(0x20_1008), "PLANTED: without the invalidation the DMA still LANDS, so the faulting assertion above would fail");
    // an invalidation of ANOTHER domain does not save it either
    unit.invalidate_domain(1 << 31 | 2 << 28 | 9, did_of);
    assert_eq!(unit.dma(&mem, root, 0, 0x10, 0x20_1008), Ok(0x20_1008), "an invalidation of ANOTHER domain leaves this one's entry in place");
}
