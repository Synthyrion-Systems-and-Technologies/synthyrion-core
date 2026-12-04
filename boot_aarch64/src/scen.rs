// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B17: the microkernel's own scenarios, run on AArch64. `build.rs` turns `crates/microkernel/tests/{kernel_ipc,sel4_equiv}.rs` into the `SCENARIOS` table below (one stored
//! copy of every scenario: the bare-metal image runs exactly the assertions the host tests run). A failed assertion panics; the image's panic handler names the scenario that was
//! running and the file:line, and powers off with the failure line -- so a planted fault in the kernel is convicted by test name and by line.
#![allow(clippy::all)]
#![allow(dead_code, unused_variables, deprecated, unused_mut)]
include!(concat!(env!("OUT_DIR"), "/scen_gen.rs"));

/// RV64-SCEN95-1: the heartbeat of a long sweep (called by the bare-metal `sharded` of `sel4_equiv.rs`, whose module is `super::` this one): `A64-SCEN-PROGRESS <scenario> <states done> of <total>`.
/// COUNT-based and time-free: the same run prints the same lines. The scenario is found by the pointer the runner stored for the panic line (no `unsafe`, no allocation).
pub fn progress(done: u64, total: u64) {
    let current = crate::CURRENT_SCENARIO.load(core::sync::atomic::Ordering::Relaxed);
    crate::puts(if cfg!(target_arch = "arm") { "A32-SCEN-PROGRESS " } else { "A64-SCEN-PROGRESS " }); // this file is shared with boot_aarch32 (path attribute)
    let mut named = false;
    for (name, _) in SCENARIOS {
        if name.as_ptr() as *mut u8 == current {
            crate::puts(name);
            named = true;
            break;
        }
    }
    if !named {
        crate::puts("?");
    }
    crate::puts(" ");
    crate::put_dec(done);
    crate::puts(" of ");
    crate::put_dec(total);
    crate::puts("\n");
}

/// ARM-SLOTTREE-SHARD-1: the slice of the slot-tree sweep this image runs (called by `slot_slice` of the bare-metal sweep in `sel4_equiv.rs`): SYNTHYRION_SLOT_SHARD=i/k, by `scen_select::shard_bounds`.
pub fn slot_slice(first_ops: usize) -> (usize, usize) {
    crate::scen_select::shard_bounds(first_ops, option_env!("SYNTHYRION_SLOT_SHARD"))
}
