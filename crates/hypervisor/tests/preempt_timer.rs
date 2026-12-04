// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a R5b evidence (HOST tests): arming the VMX-preemption timer in the VMCS write list -- pin-based bit 6, the timer value field 482EH, a CPU that withholds the control is an error,
//! `ticks == 0` changes nothing, and arming twice does not duplicate the field. Planted `plant_preempt_nobit` (the control bit is not set) -> `the_control_bit_and_the_value_are_written` RED.
use hypervisor::runloop::{enable_preemption_timer, PIN_PREEMPTION_TIMER, VMCS_PREEMPTION_TIMER_VALUE};
use hypervisor::vmcs_field::PIN_BASED_VM_EXEC_CONTROL;

/// A capability MSR value: low 32 bits = must-be-1, high 32 = may-be-1.
fn caps(must: u32, may: u32) -> u64 {
    (u64::from(may) << 32) | u64::from(must)
}

fn list() -> Vec<(u64, u64)> {
    vec![(PIN_BASED_VM_EXEC_CONTROL, 0x16), (0x4002, 0x1234)]
}

#[test]
fn the_control_bit_and_the_value_are_written() {
    let mut w = list();
    enable_preemption_timer(&mut w, caps(0x16, 0xFFFF_FFFF), 5000).unwrap();
    let pin = w.iter().find(|x| x.0 == PIN_BASED_VM_EXEC_CONTROL).unwrap().1 as u32;
    assert_eq!(pin & PIN_PREEMPTION_TIMER, PIN_PREEMPTION_TIMER, "bit 6 set");
    assert_eq!(pin & 0x16, 0x16, "the bits the CPU requires stay");
    assert_eq!(w.iter().find(|x| x.0 == VMCS_PREEMPTION_TIMER_VALUE).map(|x| x.1), Some(5000));
    assert_eq!(w.iter().find(|x| x.0 == 0x4002).unwrap().1, 0x1234, "no other control moved");
}

#[test]
fn a_cpu_that_withholds_the_control_is_an_error_and_nothing_is_written() {
    let mut w = list();
    let before = w.clone();
    assert!(enable_preemption_timer(&mut w, caps(0x16, 0xFFFF_FFBF), 5000).is_err(), "bit 6 not in the may-be-1 mask");
    assert_eq!(w, before, "a refusal changes nothing");
}

#[test]
fn zero_ticks_is_off_and_arming_twice_does_not_duplicate_the_field() {
    let mut w = list();
    enable_preemption_timer(&mut w, caps(0x16, 0xFFFF_FFFF), 0).unwrap();
    assert_eq!(w, list(), "ticks == 0 changes nothing");
    enable_preemption_timer(&mut w, caps(0x16, 0xFFFF_FFFF), 100).unwrap();
    enable_preemption_timer(&mut w, caps(0x16, 0xFFFF_FFFF), 200).unwrap();
    assert_eq!(w.iter().filter(|x| x.0 == VMCS_PREEMPTION_TIMER_VALUE).count(), 1);
    assert_eq!(w.iter().find(|x| x.0 == VMCS_PREEMPTION_TIMER_VALUE).unwrap().1, 200);
}

#[test]
fn a_list_without_the_pin_based_control_is_refused() {
    let mut w = vec![(0x4002u64, 0u64)];
    assert!(enable_preemption_timer(&mut w, caps(0, 0xFFFF_FFFF), 10).is_err());
}
