// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F28d map_frame M3: **`table_owner` is an index lookup, not a scan of every address space.** The kernel asks "which space holds this frame as a page-table page?" on the retype, big-frame and I/O-space
//! paths. It used to ask EVERY space in turn (`holds_table_frame` on each), so its cost grew with the number of spaces, which is capped only by memory. Each test names the cargo feature (a PLANT,
//! never shipped) that turns it RED: `cargo test -p microkernel --test table_owner_index --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, RetypeKind};

const SECRET: [u8; 64] = *b"synt.microkernel.tableown.00001.synt.microkernel.tableown.00001.";

/// **A lookup asks at most ONE space, however many spaces exist.** Forty heap-born trees (each a task placed in its own box root and mapped once), then the owner of a frame none of them holds: the number of
/// `holds_table_frame` questions that lookup asked is read from the probe counter. Unfixed: one per space (measured 40). Planted fault `plant_f28d_owner_scan` (the lookup scans every space again) -> RED.
#[test]
fn the_owner_lookup_asks_at_most_one_space_however_many_spaces_exist() {
    let mut k = Kernel::with_secret_model_boot_reserve(SECRET, microkernel::DEFAULT_MODEL_ARENA_FRAMES, 41); // HEAPROW-INBOX unit 6: 40 parked tasks plus one, more than the 16-task default
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(128).expect("region");
    let f = k.retype(&ut, RetypeKind::Frame, 16).expect("frames");
    for i in 0..40u64 {
        let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
        assert_eq!(k.place_authorized(&sb, t, 0xA000_0000 + (i << 20)), Ok(true));
        assert_eq!(k.map_frame(t, &f[(i % 16) as usize], 0x40_0000, true, false, None), Ok(()));
    }
    assert!(k.legacy_born_spaces().len() >= 40, "forty trees exist: {}", k.legacy_born_spaces().len());
    let base = k.frame_base(&f[15]).expect("a frame has a base");
    let before = synthyrion_vmm::table_probe_count();
    assert_eq!(k.table_owner_of(base), None, "a data frame is no space's table page");
    let asked = synthyrion_vmm::table_probe_count() - before;
    assert!(asked <= 1, "the lookup asked {asked} spaces; it must ask at most one");
}
