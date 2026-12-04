// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c -- APPLYING an injection decision to the hardware state (Intel VMCS and AMD VMCB), for both backends.**
//!
//! The kernel DECIDES (`microkernel::Kernel::vcpu_enter` returns an [`Inject`]); the arch layer must APPLY it before every VM entry, and report back what the guest's
//! interruptibility looks like after every exit. This file is that application as pure code over a tiny VMCS accessor ([`VmcsIo`]) and the plain [`Vmcb`] page, so a host test can
//! drive a MOCK and assert the exact fields written, and `synthyrion_hal` supplies the real `vmread`/`vmwrite` behind the same trait. `forbid(unsafe_code)` crate.
//!
//! ## Intel (SDM Vol. 3C; page numbers are the SDM's own)
//! * VM-entry interruption-information 4016H, exception error code 4018H, instruction length 401AH (Appendix B; format Table 26-17, p. 26-25; checks 28.2.1.3, p. 28-6).
//!   The error code is written only when the information word's deliver-error-code bit is set, the instruction length only for the software types
//!   (software interrupt / privileged software exception / software exception) -- the two cases where the fields are consumed.
//! * `Window`: primary processor-based control bit 2, **interrupt-window exiting** (Table 26-6, p. 26-10): "a VM exit occurs at the beginning of any instruction if
//!   RFLAGS.IF = 1 and there is no other blocking of interrupts". The bit is resolved against the capability MSR exactly as the other run-loop controls are
//!   (`resolve_controls` / `controls_satisfy`): a CPU that withholds it is a named refusal, never a silent no-op. It is CLEARED again on every entry that is not a Window.
//! * After every exit: guest interruptibility-state 4824H (Table 26-3, pp. 26-6/26-7): bit 0 blocking by STI, bit 1 blocking by MOV SS, bit 3 blocking by NMI.
//!
//! ## AMD (APM vol. 2 rev. 3.41, pages are the manual's own)
//! * `Vector`: EVENTINJ (VMCB 0A8h, Figure 15-5, pp. 530-531) via `inject::amd_eventinj`, written on EVERY entry (zero when nothing is injected: the manual does not say the
//!   hardware clears it, so the VMM must).
//! * `Window`: a pending virtual interrupt (V_IRQ, V_INTR_PRIO, V_IGN_TPR in VMCB 060h, 15.21.4 p. 533) with the **VINTR intercept** (intercept vector 3 bit 4, p. 730;
//!   exit code 64h) -- the manual's 15.21.6 (p. 534): the VMM "can gain control at the moment interrupts become enabled in the guest (i.e. just before the guest takes a virtual
//!   interrupt)" by enabling the VINTR intercept. The pending virtual vector is a placeholder that is never delivered (the intercept exits first) and is cleared on the next
//!   entry that is not a Window.
//! * After every exit: INTERRUPT_SHADOW (VMCB 068h bit 0, p. 734) -> blocked by STI. AMD has no separate MOV-SS bit in this field and NMI blocking is not visible without
//!   virtual NMI, so those two are reported false and the limit is stated here rather than guessed.
//!
//! Cross-checked by `90_support/parity/inject_crosscheck.py` against the field encodings and bit positions a Linux kernel header and QEMU use.

use crate::inject::{amd_eventinj, intel_entry_info, Event, EventKind, Inject, InjectError, PIN_NMI_EXITING, PIN_VIRTUAL_NMIS, PROC_INTERRUPT_WINDOW_EXITING, PROC_NMI_WINDOW_EXITING};
use crate::svm::{Vmcb, EXC_DB, V3_IRET, V3_VINTR as V3_VINTR_BIT, C_EVENTINJ, C_INTERCEPT_EXC, C_INTERCEPT_V3, C_INTERRUPT_STATE, C_V_INTR, VI_IGN_TPR, VI_INTR_MASKING, VI_INTR_PRIO_SHIFT, VI_VECTOR_SHIFT, VI_V_IRQ};
use crate::{controls_satisfy, resolve_controls, vmcs_field as f};

/// Read/write access to the CURRENT VMCS. `synthyrion_hal` implements it with `vmread` / `vmwrite`; the tests implement it with a map that records every write.
pub trait VmcsIo {
    /// The field's value, or `None` if the read failed.
    fn read(&mut self, field: u64) -> Option<u64>;
    /// `false` if the write was rejected.
    fn write(&mut self, field: u64, value: u64) -> bool;
}

/// Why an injection could not be applied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApplyError {
    /// The event is one VM entry / VMRUN would refuse.
    Refused(InjectError),
    /// A VMCS read or write failed (the field encoding is carried).
    Vmcs(u64),
    /// The CPU does not allow the interrupt-window-exiting control (the capability MSR's allowed-1 mask lacks bit 2).
    WindowExitingUnavailable,
    /// F22c: the CPU does not allow NMI-window exiting (primary control bit 22), or the VMCS's pin-based controls lack NMI exiting (bit 3) / virtual NMIs (bit 5) it depends on
    /// (SDM 26.2.1.1: "if the virtual NMIs control is 0, the NMI-window exiting control must be 0").
    NmiWindowUnavailable,
    /// F22c: `Inject::NmiStep` is the AMD second half of the NMI window; an Intel VCPU never has it (NMI-window exiting is one exit).
    NmiStepIsAmdOnly,
}

impl From<InjectError> for ApplyError {
    fn from(e: InjectError) -> Self {
        ApplyError::Refused(e)
    }
}

fn wr<V: VmcsIo>(v: &mut V, field: u64, val: u64) -> Result<(), ApplyError> {
    if v.write(field, val) {
        Ok(())
    } else {
        Err(ApplyError::Vmcs(field))
    }
}

fn rd<V: VmcsIo>(v: &mut V, field: u64) -> Result<u64, ApplyError> {
    v.read(field).ok_or(ApplyError::Vmcs(field))
}

/// Write one event into the three VM-entry fields. The error code goes in only when the information word asks for it; the instruction length only for the software
/// types. Nothing is written if the event is refused.
pub fn intel_write_event<V: VmcsIo>(v: &mut V, ev: &Event, guest_pe: bool, strict_error_code: bool) -> Result<(), ApplyError> {
    let inj = intel_entry_info(ev, guest_pe, strict_error_code)?;
    if inj.info & (1 << 11) != 0 {
        wr(v, f::VM_ENTRY_EXCEPTION_ERROR_CODE, u64::from(inj.error_code))?;
    }
    if ev.kind == EventKind::SoftwareInterrupt {
        wr(v, f::VM_ENTRY_INSTRUCTION_LEN, u64::from(inj.insn_len))?;
    }
    wr(v, f::VM_ENTRY_INTR_INFO_FIELD, u64::from(inj.info))
}

/// **Apply the kernel's decision before a VM entry** (Intel). `procbased_caps` is the primary processor-based capability MSR value (low half = must-be-1, high half =
/// allowed-1). Always rewrites the interrupt-window bit, so a window requested for one entry cannot linger into the next.
pub fn intel_prepare_entry<V: VmcsIo>(v: &mut V, inject: Inject, procbased_caps: u64, guest_pe: bool, strict_error_code: bool) -> Result<(), ApplyError> {
    let cur = rd(v, f::CPU_BASED_VM_EXEC_CONTROL)? as u32;
    // both window controls are rewritten on EVERY entry: a window requested for one entry cannot linger into the next
    let mut want = cur & !(PROC_INTERRUPT_WINDOW_EXITING | PROC_NMI_WINDOW_EXITING);
    match inject {
        Inject::None => wr(v, f::VM_ENTRY_INTR_INFO_FIELD, 0)?,
        Inject::Vector(vec) => intel_write_event(v, &Event::external(vec), guest_pe, strict_error_code)?,
        Inject::Event(ev) => intel_write_event(v, &ev, guest_pe, strict_error_code)?,
        Inject::Window => {
            want |= PROC_INTERRUPT_WINDOW_EXITING;
            wr(v, f::VM_ENTRY_INTR_INFO_FIELD, 0)?;
        }
        Inject::NmiWindow => {
            // the pin-based half of the rule is checked in the VMCS itself: NMI exiting AND virtual NMIs must both be on
            let pin = rd(v, f::PIN_BASED_VM_EXEC_CONTROL)? as u32;
            if pin & PIN_NMI_EXITING == 0 || pin & PIN_VIRTUAL_NMIS == 0 {
                return Err(ApplyError::NmiWindowUnavailable);
            }
            want |= PROC_NMI_WINDOW_EXITING;
            wr(v, f::VM_ENTRY_INTR_INFO_FIELD, 0)?;
        }
        Inject::NmiStep => return Err(ApplyError::NmiStepIsAmdOnly),
    }
    let resolved = resolve_controls(want, procbased_caps);
    if inject == Inject::Window && !controls_satisfy(PROC_INTERRUPT_WINDOW_EXITING, resolved) {
        return Err(ApplyError::WindowExitingUnavailable);
    }
    // PLANT (`plant_apply_nmi_window_dropped`): the NMI-window bit is never left set -- a held NMI never gets its exit.
    #[cfg(not(feature = "plant_apply_nmi_window_dropped"))]
    if inject == Inject::NmiWindow && !controls_satisfy(PROC_NMI_WINDOW_EXITING, resolved) {
        return Err(ApplyError::NmiWindowUnavailable);
    }
    #[cfg(feature = "plant_apply_nmi_window_dropped")]
    let resolved = resolved & !PROC_NMI_WINDOW_EXITING;
    wr(v, f::CPU_BASED_VM_EXEC_CONTROL, u64::from(resolved))
}

/// Interruptibility facts after an exit: `(blocked by STI, blocked by MOV SS, blocked by NMI)` from guest interruptibility-state (4824H; SDM Table 26-3).
pub fn intel_read_intr_state<V: VmcsIo>(v: &mut V) -> Result<(bool, bool, bool), ApplyError> {
    let s = rd(v, f::GUEST_INTERRUPTIBILITY_STATE)?;
    Ok((s & 1 != 0, s & 2 != 0, s & 8 != 0))
}

/// **Apply the kernel's decision before a VMRUN** (AMD). EVENTINJ is rewritten every time; the virtual-interrupt window is set up for `Window` and torn down otherwise.
pub fn svm_prepare_entry(vmcb: &mut Vmcb, inject: Inject) -> Result<(), ApplyError> {
    // F22c: VINTR (a window) and #DB (the NMI step) are rewritten on EVERY entry. The IRET intercept is a STANDING watch: AMD does not report NMI blocking, so from the entry that
    // injects an NMI until the step that follows its handler's `iret` the intercept stays on through every other kind of entry (a vector, a window), and only `NmiStep` drops it.
    let mut v3 = vmcb.get32(C_INTERCEPT_V3) & !V3_VINTR_BIT;
    let mut exc = vmcb.get32(C_INTERCEPT_EXC) & !EXC_DB;
    let mut vintr = vmcb.get64(C_V_INTR) & !(VI_V_IRQ | VI_IGN_TPR | (0xF << VI_INTR_PRIO_SHIFT) | (0xFF << VI_VECTOR_SHIFT));
    let mut evt = 0u64;
    match inject {
        Inject::None => {}
        Inject::Vector(vec) => evt = amd_eventinj(&Event::external(vec))?,
        Inject::Event(ev) => {
            evt = amd_eventinj(&ev)?;
            if ev.kind == EventKind::Nmi {
                v3 |= V3_IRET;
            }
        }
        Inject::Window => {
            v3 |= V3_VINTR_BIT;
            vintr |= VI_V_IRQ | VI_IGN_TPR | VI_INTR_MASKING | (0xF << VI_INTR_PRIO_SHIFT);
        }
        // F22c: the guest is inside an NMI handler and an NMI is held: stop at its `iret` (exit 74h)
        Inject::NmiWindow => v3 |= V3_IRET,
        // F22c: the `iret` is being stepped (the kernel set TF in the entry registers): the intercept that stopped it is dropped so the `iret` runs, and the single-step trap
        // is a #DB, intercepted (exit 41h)
        Inject::NmiStep => {
            v3 &= !V3_IRET;
            exc |= EXC_DB;
        }
    }
    // PLANT (`plant_apply_iret_intercept_dropped`): the IRET intercept is never set -- a held NMI on AMD is never released by the handler's `iret`.
    #[cfg(feature = "plant_apply_iret_intercept_dropped")]
    {
        v3 &= !V3_IRET;
    }
    // (the plant above only matters for `Event(nmi)` and `NmiWindow`, the two entries that set the watch)
    vmcb.put64(C_EVENTINJ, evt);
    vmcb.put32(C_INTERCEPT_EXC, exc);
    vmcb.put32(C_INTERCEPT_V3, v3);
    vmcb.put64(C_V_INTR, vintr);
    Ok(())
}

/// Interruptibility facts after a #VMEXIT: INTERRUPT_SHADOW is the STI shadow; MOV-SS and NMI blocking are not distinguishable here (see the module header).
pub fn svm_read_intr_state(vmcb: &Vmcb) -> (bool, bool, bool) {
    (vmcb.get64(C_INTERRUPT_STATE) & 1 != 0, false, false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::svm::{build_vmcb_flat64, FlatGuest, GUEST_ASID};
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    /// A mock VMCS: a map plus the ordered list of every write, so a test asserts what was written AND that nothing else was.
    #[derive(Default)]
    struct Mock {
        regs: BTreeMap<u64, u64>,
        writes: Vec<(u64, u64)>,
        fail_write: Option<u64>,
    }
    impl VmcsIo for Mock {
        fn read(&mut self, field: u64) -> Option<u64> {
            Some(self.regs.get(&field).copied().unwrap_or(0))
        }
        fn write(&mut self, field: u64, value: u64) -> bool {
            if self.fail_write == Some(field) {
                return false;
            }
            self.regs.insert(field, value);
            self.writes.push((field, value));
            true
        }
    }

    /// A capability MSR value: nothing must be 1 (low half 0), the allowed-1 half given.
    const fn caps(allowed1: u32) -> u64 {
        (allowed1 as u64) << 32
    }
    const ALL: u64 = caps(0xFFFF_FFFF);

    #[test]
    fn a_vector_is_written_to_4016_and_nothing_else_but_the_window_bit() {
        let mut m = Mock::default();
        intel_prepare_entry(&mut m, Inject::Vector(0x41), ALL, true, true).unwrap();
        assert_eq!(m.regs.get(&f::VM_ENTRY_INTR_INFO_FIELD), Some(&0x8000_0041), "valid | type 0 (external) | vector");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_EXCEPTION_ERROR_CODE), "an external interrupt has no error code: 4018H not written");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_INSTRUCTION_LEN), "and no instruction length: 401AH not written");
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & u64::from(PROC_INTERRUPT_WINDOW_EXITING), 0, "no window requested");
    }

    /// F22c (capability-checked events): an event the VMM asked for is written like a vector, with its own type, error code and length -- and only those fields it uses.
    #[test]
    fn an_injected_event_is_written_with_its_type_error_code_and_length() {
        let mut m = Mock::default();
        intel_prepare_entry(&mut m, Inject::Event(Event::exception(14, Some(0x6))), ALL, true, true).unwrap();
        assert_eq!(m.regs.get(&f::VM_ENTRY_INTR_INFO_FIELD), Some(&(0x8000_0000 | 3 << 8 | 1 << 11 | 14)), "valid | type 3 (hardware exception) | error code | vector 14");
        assert_eq!(m.regs.get(&f::VM_ENTRY_EXCEPTION_ERROR_CODE), Some(&6), "the error code goes to 4018H");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_INSTRUCTION_LEN), "an exception has no instruction length");
        let mut m = Mock::default();
        intel_prepare_entry(&mut m, Inject::Event(Event::nmi()), ALL, true, true).unwrap();
        assert_eq!(m.regs.get(&f::VM_ENTRY_INTR_INFO_FIELD), Some(&(0x8000_0000 | 2 << 8 | 2)), "valid | type 2 (NMI) | vector 2");
        let mut m = Mock::default();
        intel_prepare_entry(&mut m, Inject::Event(Event::software(0x80, 2)), ALL, true, true).unwrap();
        assert_eq!(m.regs.get(&f::VM_ENTRY_INTR_INFO_FIELD), Some(&(0x8000_0000 | 4 << 8 | 0x80)));
        assert_eq!(m.regs.get(&f::VM_ENTRY_INSTRUCTION_LEN), Some(&2), "a software interrupt carries its length");
    }

    /// An event the CPU would refuse at entry is refused here and writes nothing (strict mode: a #GP without its error code).
    #[test]
    fn an_event_the_entry_checks_would_refuse_writes_nothing() {
        let mut m = Mock::default();
        assert!(intel_prepare_entry(&mut m, Inject::Event(Event::exception(13, None)), ALL, true, true).is_err(), "#GP needs its error code under the strict rule");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_INTR_INFO_FIELD), "nothing was written for a refused event");
    }

    #[test]
    fn a_window_sets_bit_2_of_the_primary_controls_and_injects_nothing() {
        let mut m = Mock::default();
        m.regs.insert(f::CPU_BASED_VM_EXEC_CONTROL, 0x0500_0000 | 1 << 7);
        intel_prepare_entry(&mut m, Inject::Window, ALL, true, true).unwrap();
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL], 0x0500_0000 | 1 << 7 | 1 << 2, "bit 2 added, the run-loop bits kept");
        assert_eq!(m.regs[&f::VM_ENTRY_INTR_INFO_FIELD], 0, "valid bit clear: nothing injected");
    }

    #[test]
    fn the_window_bit_does_not_linger_into_the_next_entry() {
        let mut m = Mock::default();
        intel_prepare_entry(&mut m, Inject::Window, ALL, true, true).unwrap();
        assert_ne!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & 4, 0);
        intel_prepare_entry(&mut m, Inject::Vector(0x30), ALL, true, true).unwrap();
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & 4, 0, "cleared once the vector is going in");
        intel_prepare_entry(&mut m, Inject::Window, ALL, true, true).unwrap();
        intel_prepare_entry(&mut m, Inject::None, ALL, true, true).unwrap();
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & 4, 0, "cleared when nothing is pending");
        assert_eq!(m.regs[&f::VM_ENTRY_INTR_INFO_FIELD], 0);
    }

    #[test]
    fn a_cpu_that_withholds_interrupt_window_exiting_is_a_named_refusal() {
        let mut m = Mock::default();
        assert_eq!(intel_prepare_entry(&mut m, Inject::Window, caps(!PROC_INTERRUPT_WINDOW_EXITING), true, true), Err(ApplyError::WindowExitingUnavailable));
        // a vector does not need the control
        assert!(intel_prepare_entry(&mut m, Inject::Vector(0x20), caps(!PROC_INTERRUPT_WINDOW_EXITING), true, true).is_ok());
    }

    #[test]
    fn an_exception_writes_its_error_code_and_a_software_interrupt_its_length() {
        let mut m = Mock::default();
        intel_write_event(&mut m, &Event::exception(14, Some(0x6)), true, true).unwrap();
        assert_eq!(m.regs[&f::VM_ENTRY_INTR_INFO_FIELD], 0x8000_0B0E);
        assert_eq!(m.regs[&f::VM_ENTRY_EXCEPTION_ERROR_CODE], 6, "4018H: the error code, because bit 11 is set");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_INSTRUCTION_LEN));
        let mut m = Mock::default();
        intel_write_event(&mut m, &Event::software(0x80, 2), true, true).unwrap();
        assert_eq!(m.regs[&f::VM_ENTRY_INTR_INFO_FIELD], 0x8000_0480);
        assert_eq!(m.regs[&f::VM_ENTRY_INSTRUCTION_LEN], 2, "401AH: the instruction length, because it is a software interrupt");
        assert!(!m.regs.contains_key(&f::VM_ENTRY_EXCEPTION_ERROR_CODE));
    }

    #[test]
    fn a_refused_event_writes_nothing_and_a_failed_write_is_reported() {
        let mut m = Mock::default();
        assert_eq!(intel_write_event(&mut m, &Event::exception(14, None), true, true), Err(ApplyError::Refused(InjectError::ErrorCodeRequired)));
        assert!(m.writes.is_empty(), "nothing written for a refused event");
        let mut m = Mock { fail_write: Some(f::VM_ENTRY_INTR_INFO_FIELD), ..Default::default() };
        assert_eq!(intel_prepare_entry(&mut m, Inject::Vector(0x41), ALL, true, true), Err(ApplyError::Vmcs(f::VM_ENTRY_INTR_INFO_FIELD)));
    }

    #[test]
    fn interruptibility_state_is_read_back_after_an_exit() {
        let mut m = Mock::default();
        for (raw, want) in [(0u64, (false, false, false)), (1, (true, false, false)), (2, (false, true, false)), (8, (false, false, true)), (0xF, (true, true, true)), (0x4, (false, false, false))] {
            m.regs.insert(f::GUEST_INTERRUPTIBILITY_STATE, raw);
            assert_eq!(intel_read_intr_state(&mut m), Ok(want), "raw {raw:#x} (bit 2 = SMI is not reported)");
        }
    }

    fn vmcb() -> Vmcb {
        build_vmcb_flat64(&FlatGuest { rip: 0x1000, rsp: 0x8000, rax: 0, cr3: 0x2000, n_cr3: Some(0x10_0000), asid: GUEST_ASID, iopm: 0x20_0000, msrpm: 0x20_3000 })
    }

    #[test]
    fn amd_vector_goes_into_eventinj_and_is_cleared_when_not_needed() {
        let mut v = vmcb();
        svm_prepare_entry(&mut v, Inject::Vector(0x41)).unwrap();
        assert_eq!(v.get64(C_EVENTINJ), 0x8000_0041);
        assert_eq!(v.get32(C_INTERCEPT_V3) & V3_VINTR_BIT, 0);
        assert_eq!(v.get64(C_V_INTR) & VI_V_IRQ, 0);
        svm_prepare_entry(&mut v, Inject::None).unwrap();
        assert_eq!(v.get64(C_EVENTINJ), 0, "EVENTINJ is rewritten every entry: the manual does not promise the hardware clears it");
    }

    #[test]
    fn amd_event_goes_into_eventinj_with_its_type_and_error_code() {
        let mut v = vmcb();
        svm_prepare_entry(&mut v, Inject::Event(Event::exception(14, Some(0x6)))).unwrap();
        assert_eq!(v.get64(C_EVENTINJ), 0x8000_0000 | 3 << 8 | 1 << 11 | 14 | 6u64 << 32, "V | TYPE 3 | EV | vector | ERRORCODE in the high half");
        svm_prepare_entry(&mut v, Inject::Event(Event::nmi())).unwrap();
        assert_eq!(v.get64(C_EVENTINJ), 0x8000_0000 | 2 << 8 | 2, "TYPE 2 = NMI");
        assert!(svm_prepare_entry(&mut v, Inject::Event(Event::exception(2, None))).is_err(), "an exception with vector 2 would be VMEXIT_INVALID");
    }

    #[test]
    fn amd_window_is_a_pending_virtual_interrupt_plus_the_vintr_intercept() {
        let mut v = vmcb();
        svm_prepare_entry(&mut v, Inject::Window).unwrap();
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_VINTR_BIT, 0, "VINTR intercept (vector 3 bit 4)");
        let x = v.get64(C_V_INTR);
        assert_ne!(x & VI_V_IRQ, 0, "V_IRQ: a virtual interrupt is pending so the hardware has a moment to report");
        assert_ne!(x & VI_IGN_TPR, 0);
        assert_ne!(x & VI_INTR_MASKING, 0, "the guest's IF gates it");
        assert_eq!(v.get64(C_EVENTINJ), 0, "nothing is injected by a window");
        // the next entry is not a window: all of it is torn down, and V_INTR_MASKING (a standing control) survives
        svm_prepare_entry(&mut v, Inject::Vector(0x30)).unwrap();
        assert_eq!(v.get32(C_INTERCEPT_V3) & V3_VINTR_BIT, 0);
        assert_eq!(v.get64(C_V_INTR) & (VI_V_IRQ | VI_IGN_TPR), 0);
        assert_ne!(v.get64(C_V_INTR) & VI_INTR_MASKING, 0);
        assert_eq!(v.get64(C_EVENTINJ), 0x8000_0030);
        // other intercepts are untouched
        assert_ne!(v.get32(C_INTERCEPT_V3) & crate::svm::V3_HLT, 0);
    }

    #[test]
    fn amd_shadow_is_read_back_from_interrupt_state() {
        let mut v = vmcb();
        assert_eq!(svm_read_intr_state(&v), (false, false, false));
        v.put64(C_INTERRUPT_STATE, 1);
        assert_eq!(svm_read_intr_state(&v), (true, false, false));
        v.put64(C_INTERRUPT_STATE, 2); // GUEST_INTERRUPT_MASK (IF), not a shadow
        assert_eq!(svm_read_intr_state(&v), (false, false, false));
    }

    // ---- F22c NMI window ----------------------------------------------------------------------------------------------------------------------------

    /// Intel: NMI-window exiting is primary control bit 22 and only valid when the VMCS's pin-based controls have NMI exiting (3) and virtual NMIs (5); it is rewritten
    /// every entry, so a window requested for one entry does not linger.
    #[test]
    fn an_intel_nmi_window_sets_bit_22_and_needs_virtual_nmis() {
        use crate::inject::{PIN_NMI_EXITING, PIN_VIRTUAL_NMIS, PROC_NMI_WINDOW_EXITING};
        let mut m = Mock::default();
        m.regs.insert(f::PIN_BASED_VM_EXEC_CONTROL, u64::from(PIN_NMI_EXITING | PIN_VIRTUAL_NMIS));
        intel_prepare_entry(&mut m, Inject::NmiWindow, ALL, true, true).unwrap();
        assert_ne!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & u64::from(PROC_NMI_WINDOW_EXITING), 0, "bit 22 set");
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & u64::from(PROC_INTERRUPT_WINDOW_EXITING), 0, "the interrupt window is a different control");
        assert_eq!(m.regs.get(&f::VM_ENTRY_INTR_INFO_FIELD), Some(&0), "a window injects nothing");
        // the next entry is not a window: the bit is gone
        intel_prepare_entry(&mut m, Inject::None, ALL, true, true).unwrap();
        assert_eq!(m.regs[&f::CPU_BASED_VM_EXEC_CONTROL] & u64::from(PROC_NMI_WINDOW_EXITING), 0, "cleared again");
        // without virtual NMIs the CPU would fail the entry: a named refusal, nothing written to the control
        let mut m = Mock::default();
        m.regs.insert(f::PIN_BASED_VM_EXEC_CONTROL, u64::from(PIN_NMI_EXITING));
        assert_eq!(intel_prepare_entry(&mut m, Inject::NmiWindow, ALL, true, true), Err(ApplyError::NmiWindowUnavailable));
        assert!(!m.regs.contains_key(&f::CPU_BASED_VM_EXEC_CONTROL), "nothing written");
        // a CPU that withholds the control (allowed-1 lacks bit 22) is a named refusal, never a silent no-op
        let mut m = Mock::default();
        m.regs.insert(f::PIN_BASED_VM_EXEC_CONTROL, u64::from(PIN_NMI_EXITING | PIN_VIRTUAL_NMIS));
        assert_eq!(intel_prepare_entry(&mut m, Inject::NmiWindow, caps(!PROC_NMI_WINDOW_EXITING), true, true), Err(ApplyError::NmiWindowUnavailable));
        // the AMD step is not an Intel concept
        let mut m = Mock::default();
        assert_eq!(intel_prepare_entry(&mut m, Inject::NmiStep, ALL, true, true), Err(ApplyError::NmiStepIsAmdOnly));
    }

    /// AMD: the NMI window is the IRET intercept (vector 3 bit 20); the step is the #DB exception intercept (bit 1 of the exception word); each is torn down on any other entry.
    #[test]
    fn an_amd_nmi_window_is_the_iret_intercept_and_the_step_is_the_db_intercept() {
        use crate::svm::{EXC_DB, V3_IRET};
        let mut v = vmcb();
        svm_prepare_entry(&mut v, Inject::NmiWindow).unwrap();
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_IRET, 0, "IRET intercept set");
        assert_eq!(v.get32(C_INTERCEPT_EXC) & EXC_DB, 0, "#DB not intercepted yet");
        assert_eq!(v.get64(C_EVENTINJ), 0, "a window injects nothing");
        svm_prepare_entry(&mut v, Inject::NmiStep).unwrap();
        assert_eq!(v.get32(C_INTERCEPT_V3) & V3_IRET, 0, "the IRET intercept is dropped for the step (the iret must run)");
        assert_ne!(v.get32(C_INTERCEPT_EXC) & EXC_DB, 0, "#DB intercepted");
        svm_prepare_entry(&mut v, Inject::Event(Event::nmi())).unwrap();
        assert_eq!(v.get32(C_INTERCEPT_EXC) & EXC_DB, 0, "the step is torn down when the held NMI is finally injected");
        assert_ne!(v.get32(C_INTERCEPT_V3) & V3_IRET, 0, "and the injected NMI's own handler is watched for ITS iret");
        assert_eq!(v.get64(C_EVENTINJ), 0x8000_0000 | 2 << 8 | 2);
    }

    /// AMD does not report NMI blocking, so the IRET watch is STANDING: it survives the entries that inject a vector or ask for an interrupt window while the NMI handler runs,
    /// and only the step drops it.
    #[test]
    fn the_iret_watch_stands_through_other_entries_until_the_step_drops_it() {
        use crate::svm::V3_IRET;
        let mut v = vmcb();
        svm_prepare_entry(&mut v, Inject::Event(Event::nmi())).unwrap();
        for other in [Inject::None, Inject::Vector(0x41), Inject::Window, Inject::Event(Event::exception(6, None))] {
            svm_prepare_entry(&mut v, other).unwrap();
            assert_ne!(v.get32(C_INTERCEPT_V3) & V3_IRET, 0, "{other:?}: the watch is not forgotten while the NMI handler may still be running");
        }
        svm_prepare_entry(&mut v, Inject::NmiStep).unwrap();
        svm_prepare_entry(&mut v, Inject::None).unwrap();
        assert_eq!(v.get32(C_INTERCEPT_V3) & V3_IRET, 0, "after the step it is gone and stays gone");
    }
}
