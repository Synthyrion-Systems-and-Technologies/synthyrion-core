// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-DEVDMA verdict (drvlocal_wording): a pure function of (page_changed, fault_recorded_for_victim). Run with `--features plant_devdma_always_blocked` and these go RED.
#![forbid(unsafe_code)]
use synthyrion_driver::devdma::{devdma_verdict, fault_is_for_victim, PAGE};

const ADDR: u64 = 0x95af_f000;

#[test]
fn unchanged_without_a_fault_never_claims_blocked() {
    // W4 (VT-d off): the page is unchanged because the planted access is a read, and nothing was recorded.
    let l = devdma_verdict(false, false, 0);
    assert_eq!(l, "DOM-DEVDMA victim page unchanged\r\n");
    assert!(!l.contains("BLOCKED"));
}

#[test]
fn unchanged_with_a_fault_for_the_victim_says_blocked_with_the_address() {
    // W3 (VT-d on): the unit recorded the read of the victim page.
    let l = devdma_verdict(false, true, ADDR);
    assert_eq!(l, "DOM-DEVDMA victim page unchanged: BLOCKED (IOMMU fault recorded at 0x95aff000)\r\n");
}

#[test]
fn a_changed_page_is_never_called_blocked() {
    for fault in [false, true] {
        let l = devdma_verdict(true, fault, ADDR);
        assert!(l.contains("CHANGED"), "{l}");
        assert!(!l.contains("BLOCKED"), "a changed page must not be called blocked: {l}");
    }
}

#[test]
fn blocked_appears_only_with_a_recorded_fault_over_all_four_combinations() {
    for changed in [false, true] {
        for fault in [false, true] {
            let l = devdma_verdict(changed, fault, ADDR);
            assert_eq!(l.contains("BLOCKED"), !changed && fault, "changed={changed} fault_recorded={fault}: {l}");
            assert!(l.ends_with("\r\n") && l.starts_with("DOM-DEVDMA victim page "));
        }
    }
}

#[test]
fn a_fault_counts_for_the_victim_only_on_the_victims_own_page() {
    let victim = 0x87a1_6000;
    assert!(fault_is_for_victim(0x87a1_6000, victim));
    assert!(fault_is_for_victim(0x87a1_6abc, victim), "any address inside the page");
    assert!(!fault_is_for_victim(0x87a1_5000, victim), "the page below");
    assert!(!fault_is_for_victim(0x87a1_7000, victim), "the page above");
    assert!(!fault_is_for_victim(0, victim), "the IOVA-0 read of 10-19 (00:1a.0) is NOT a fault for the victim");
    assert_eq!(PAGE, 4096);
}
