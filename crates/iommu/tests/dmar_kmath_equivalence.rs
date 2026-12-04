// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-6: `u32_at` / `u64_at` spelled out byte by byte must equal the loops they replaced, for every offset (the
//! wrap-around ones included) over an implementation that refuses an arbitrary set of bytes.
#![forbid(unsafe_code)]
use iommu::dmar::AcpiBytes;

struct Holey {
    bytes: [u8; 40],
    refuse: u64,
}
impl AcpiBytes for Holey {
    fn u8_at(&self, off: usize) -> Option<u8> {
        if off >= 40 || (self.refuse >> off) & 1 == 1 {
            return None;
        }
        Some(self.bytes[off])
    }
}
fn u32_loop<T: AcpiBytes + ?Sized>(t: &T, off: usize) -> Option<u32> {
    let mut v = 0u32;
    for i in 0..4 {
        v |= (t.u8_at(off.checked_add(i)?)? as u32) << (8 * i);
    }
    Some(v)
}
fn u64_loop<T: AcpiBytes + ?Sized>(t: &T, off: usize) -> Option<u64> {
    let mut v = 0u64;
    for i in 0..8 {
        v |= (t.u8_at(off.checked_add(i)?)? as u64) << (8 * i);
    }
    Some(v)
}

#[test]
fn spelled_out_reads_equal_the_loops_they_replaced() {
    let mut x: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = move || {
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        x.wrapping_mul(0x9E37_79B9_7F4A_7C15)
    };
    for round in 0..4000u32 {
        let mut bytes = [0u8; 40];
        for b in bytes.iter_mut() {
            *b = (next() >> 56) as u8;
        }
        // a third of the rounds refuse nothing; the rest refuse a random set
        let refuse = if round % 3 == 0 { 0 } else { next() & next() };
        let t = Holey { bytes, refuse };
        for off in (0..48usize).chain([usize::MAX, usize::MAX - 1, usize::MAX - 3, usize::MAX - 7, usize::MAX - 8]) {
            assert_eq!(t.u32_at(off), u32_loop(&t, off), "u32 at {off} refuse {refuse:#x}");
            assert_eq!(t.u64_at(off), u64_loop(&t, off), "u64 at {off} refuse {refuse:#x}");
        }
    }
}
