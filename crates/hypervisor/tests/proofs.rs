// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `hypervisor` (second-level address translation / EPT) via `synthyrion_verify`.
//! The guest is UNTRUSTED; these second-level checks are the only thing between it and enclave RAM.
//!   P1 map/translate/access: a mapping translates guest->host and authorizes exactly its granted perms
//!      (an Unmapped vs Protection fault is distinguished, as a real EPT violation is).
//!   P2 the isolation invariants: a map hitting protected host RAM is refused, W^X is enforced, an
//!      overlapping guest range is rejected, and any_protected_reachable() is ALWAYS false.
//!   P3 the EPT leaf-entry encoding round-trips perms/memtype/host_phys and rejects W^X / misalignment /
//!      bad memtype / not-present (exhaustive over all R/W/X combinations).

use synthyrion_verify::for_all_in;
use hypervisor::{
    ept_leaf_entry, ept_perm_bits, Access, AccessFault, Ept, EptEncodeError, MapError, Perms, Protected,
    Range, EPT_MEMTYPE_SHIFT, EPT_MT_UC, EPT_MT_WB, EPT_PHYS_MASK,
};

#[test]
fn proof_map_translate_and_authorize() {
    let mut ept = Ept::new(vec![]);
    // Guest [0x1000,0x2000) -> host [0x8_0000,0x8_1000), read-only.
    ept.map(Range::new(0x1000, 0x1000), Range::new(0x8_0000, 0x1000), Perms::ro()).unwrap();

    // Address translation is the offset into the host range.
    assert_eq!(ept.translate(0x1000), Some(0x8_0000));
    assert_eq!(ept.translate(0x1500), Some(0x8_0500));
    assert_eq!(ept.translate(0x9999), None, "unmapped guest address");

    // access() authorizes by perms and distinguishes the two EPT-violation causes.
    assert_eq!(ept.access(0x1500, Access::Read), Ok(0x8_0500));
    assert_eq!(ept.access(0x1500, Access::Write), Err(AccessFault::Protection), "read-only page cannot be written");
    assert_eq!(ept.access(0x1500, Access::Execute), Err(AccessFault::Protection));
    assert_eq!(ept.access(0x9999, Access::Read), Err(AccessFault::Unmapped), "nothing mapped there");
}

#[test]
fn proof_isolation_invariants() {
    // Host [0x10_0000, 0x11_0000) is the protected enclave region.
    let mut ept = Ept::new(vec![Protected(Range::new(0x10_0000, 0x1_0000))]);

    // A guest mapping that hits the protected host range is refused — enclave RAM is unreachable.
    assert_eq!(
        ept.map(Range::new(0x0, 0x1000), Range::new(0x10_0000, 0x1000), Perms::rw()),
        Err(MapError::HitsProtected),
    );
    // W^X: a writable+executable mapping is refused where the guest cannot undo it.
    assert_eq!(
        ept.map(Range::new(0x0, 0x1000), Range::new(0x5_0000, 0x1000), Perms { read: true, write: true, execute: true }),
        Err(MapError::WriteExecute),
    );
    // A legit mapping succeeds; a second mapping overlapping the same guest range is rejected.
    ept.map(Range::new(0x0, 0x1000), Range::new(0x5_0000, 0x1000), Perms::rw()).unwrap();
    assert_eq!(
        ept.map(Range::new(0x800, 0x1000), Range::new(0x6_0000, 0x1000), Perms::rw()),
        Err(MapError::AlreadyMapped),
    );
    // The core invariant: no protected host address is EVER reachable from the guest.
    assert!(!ept.any_protected_reachable(), "the enclave stays unreachable by construction");
}

#[test]
fn proof_ept_leaf_encoding_round_trips() {
    // Exhaustive over all 8 R/W/X combinations at an aligned host address with a valid memory type.
    let host = 0x0004_2000u64;
    let v = for_all_in(0, 7, |bits| {
        let p = Perms { read: bits & 1 != 0, write: bits & 2 != 0, execute: bits & 4 != 0 };
        match ept_leaf_entry(host, p, EPT_MT_WB) {
            Ok(e) => {
                // Valid only when not W^X-violating and at least one access bit is set...
                !(p.write && p.execute)
                    && (p.read || p.write || p.execute)
                    // ...and the entry encodes exactly the perms, memtype, and host address.
                    && (e & 0x7) == ept_perm_bits(p)
                    && ((e >> EPT_MEMTYPE_SHIFT) & 0x7) == EPT_MT_WB as u64
                    && (e & EPT_PHYS_MASK) == host
            }
            Err(EptEncodeError::WriteExecute) => p.write && p.execute,
            Err(EptEncodeError::NotPresent) => !(p.read || p.write || p.execute),
            _ => false,
        }
    });
    assert!(v.is_proven_nonvacuous(), "EPT leaf encoding wrong at bits={:?}", v.counterexample());
    assert_eq!(v.cases(), 8);

    // Alignment, memory-type, and W^X are all validated at encode time too.
    assert_eq!(ept_leaf_entry(0x4_2001, Perms::ro(), EPT_MT_WB), Err(EptEncodeError::Misaligned));
    assert_eq!(ept_leaf_entry(host, Perms::ro(), 3), Err(EptEncodeError::BadMemoryType));
    assert!(ept_leaf_entry(host, Perms::rx(), EPT_MT_UC).is_ok(), "UC read+execute encodes fine");
}
