// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-DEVDMA verdict line (DRV-MOVE-LOCAL, drvlocal_wording, 2026-10-24): what the domain host says about the victim page after the planted device DMA.
//!
//! A verdict line must not claim anything its own facts contradict. The 10-19/20 test server captures printed `victim page unchanged: the planted device DMA was BLOCKED` in W4 (VT-d
//! confinement deliberately left out, `DOM-VTD-FAULTS recorded=0`): the page was unchanged only because the planted access is a READ, and nothing blocked it. So the claim is now a
//! pure function of the two facts that can support it:
//!
//! * `page_changed`: the victim frame differs from what the host wrote into it;
//! * `fault_recorded_for_victim`: the remapping unit RECORDED a fault whose (page-aligned) address is the victim page.
//!
//! "BLOCKED" appears if and only if a fault was recorded for the victim and the page is unchanged. The line is built here (host-testable) and printed by `boot_uefi`.
use alloc::format;
use alloc::string::String;

/// 4 KiB: the granularity of a VT-d fault record's address.
pub const PAGE: u64 = 0x1000;

/// Did a fault recorded at `fault_addr` (page-aligned by the unit) hit the victim page that starts at `victim`?
pub const fn fault_is_for_victim(fault_addr: u64, victim: u64) -> bool {
    fault_addr & !(PAGE - 1) == victim & !(PAGE - 1)
}

/// The DOM-DEVDMA verdict line (with `\r\n`) for `(page_changed, fault_recorded_for_victim)`; `fault_addr` is the recorded fault's address, used only in the text.
pub fn devdma_verdict(page_changed: bool, fault_recorded_for_victim: bool, fault_addr: u64) -> String {
    #[cfg(feature = "plant_devdma_always_blocked")]
    {
        // PLANT (never shipped): the old claim, whatever the facts. The `devdma_verdict` tests must go RED.
        let _ = (page_changed, fault_recorded_for_victim, fault_addr);
        return String::from("DOM-DEVDMA victim page unchanged: the planted device DMA was BLOCKED\r\n");
    }
    #[cfg(not(feature = "plant_devdma_always_blocked"))]
    match (page_changed, fault_recorded_for_victim) {
        (false, false) => String::from("DOM-DEVDMA victim page unchanged\r\n"),
        (false, true) => format!("DOM-DEVDMA victim page unchanged: BLOCKED (IOMMU fault recorded at {fault_addr:#x})\r\n"),
        (true, false) => String::from("DOM-DEVDMA victim page CHANGED: the planted device DMA LANDED outside the window\r\n"),
        (true, true) => format!("DOM-DEVDMA victim page CHANGED: the planted device DMA LANDED outside the window (an IOMMU fault was recorded at {fault_addr:#x}, but the page changed anyway)\r\n"),
    }
}

/// The run's TOTAL of recorded VT-d faults: the sum of EVERY phase that drained the unit's fault records (the live per-beat drains, the faults seen just before and just after the
/// IOMMU-UNMAP-1 revoke, and the final drain). Each drain empties the unit, so a phase left out of the sum is a fault the total silently loses: on the test server W5 run the unmap phase
/// drained and printed one fault (`DOM-UNMAP-FAULT`), then `DOM-VTD-FAULTS recorded=0` was printed for the same run.
pub fn fault_total(live: u64, unmap_before: u64, unmap_after: u64, at_end: u64) -> u64 {
    // PLANT (never shipped, feature `plant_fault_total_drops_unmap`): the unmap phase's faults are drained and printed but never added to the total. The `fault_total` tests must go RED.
    let unmap = if cfg!(feature = "plant_fault_total_drops_unmap") { 0 } else { unmap_before + unmap_after };
    live + unmap + at_end
}

/// The `DOM-VTD-FAULTS` line (with `\r\n`): `recorded=<total>` first (what the proofs match), then the phases it is the sum of, so the line shows its own arithmetic.
pub fn fault_total_line(live: u64, unmap_before: u64, unmap_after: u64, at_end: u64) -> String {
    format!(
        "DOM-VTD-FAULTS recorded={} (live {live} + unmap-before {unmap_before} + unmap-after {unmap_after} + at-end {at_end})\r\n",
        fault_total(live, unmap_before, unmap_after, at_end)
    )
}
