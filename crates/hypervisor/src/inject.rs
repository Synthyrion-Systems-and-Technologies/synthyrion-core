// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c -- virtual interrupt / event injection into a guest, for BOTH backends (Intel VT-x and AMD-V).**
//!
//! A guest can only take an interrupt if the VMM-side kernel part writes it into the VM-entry state. This module is the pure decision and
//! encoding layer (`forbid(unsafe_code)` crate; the VMCS / VMCB writes stay in `synthyrion_hal`):
//!
//! * [`Event`] -- the backend-neutral event (external interrupt, NMI, hardware exception, software interrupt);
//! * [`intel_entry_info`] -- the VM-entry interruption-information field, VM-entry exception error code and instruction length, with every
//!   VM-entry check of Intel SDM Vol. 3C 28.2.1.3 that concerns event injection (an illegal combination makes VM ENTRY FAIL, so it is refused here);
//! * [`amd_eventinj`] -- the VMCB EVENTINJ field (AMD APM Vol. 2 rev 3.41, section 15.20, Figure 15-5, Table 15-11, pages 530-531), with its
//!   VMEXIT_INVALID conditions refused here;
//! * [`can_inject`] -- the interruptibility rule: an external interrupt is delivered NOW only when the guest has RFLAGS.IF = 1 and is not in an
//!   STI / MOV-SS shadow (SDM 28.3.1.5), otherwise the VMM must ask for a WINDOW exit (Intel: interrupt-window exiting; AMD: the VINTR intercept)
//!   and inject when it fires;
//! * [`IrqQueue`] -- a 256-bit pending-vector register with highest-vector-first delivery, the VMM's side of "a guest takes an interrupt";
//! * [`intel_apicv_caps`] / [`AMD_AVIC_CPUID_BIT`] -- which APIC-virtualization controls the CPU offers. NOT ENABLED by this module: injection is
//!   event injection (Intel) / V_IRQ + EVENTINJ (AMD); APICv / AVIC are reported so the kernel can choose, and nothing here claims they ran.
//!
//! Sources: Intel SDM (<local>\refs\intel_sdm_combined_325462.pdf) Vol. 3C Table 26-17 (page 26-25), 28.2.1.3 (page 28-6), 28.3.1.5 (pages 28-13/14),
//! Tables 26-5 / 26-7; AMD APM Vol. 2 24593 rev 3.41 (<local>\refs\amd_apm_vol2_24593_rev3.41.pdf, SHA-512 21468b8d...).

/// What the arch layer must do about interrupts on one VM entry (F22c). Decided by the kernel, APPLIED by `hypervisor::apply` (Intel VMCS / AMD VMCB).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Inject {
    /// Nothing pending.
    #[default]
    None,
    /// Inject this external interrupt vector on this entry (the kernel has removed it from the pending set: it is the arch layer's now).
    Vector(u8),
    /// Inject this NON-external event (an NMI, a hardware exception or a software interrupt) the VMM asked for with `vcpu_inject_event`; the kernel has removed it from its slot (it is the arch layer's now).
    Event(Event),
    /// A vector is pending but the guest cannot take it yet (IF clear or an interrupt shadow): ask for a window exit (Intel interrupt-window exiting / AMD VINTR
    /// intercept); the kernel handles that exit itself and injects on the entry after.
    Window,
    /// **F22c NMI-window.** An NMI is held because the guest is blocking NMIs (it is inside an NMI handler, or Intel reports blocking by NMI): ask for the exit that fires when the blocking
    /// ENDS instead of re-deciding at every entry. Intel: primary processor-based control bit 22, **NMI-window exiting** (exit reason 8; needs the pin-based NMI-exiting and virtual-NMIs
    /// controls). AMD has no such exit without virtual NMI: the **IRET intercept** (intercept vector 3 bit 20, exit 74h) fires when the handler's `iret` is about to run, and the kernel then
    /// asks for [`Inject::NmiStep`] so the `iret` is completed first.
    NmiWindow,
    /// **F22c NMI-window, AMD second half.** The IRET intercept fired; the guest is re-entered with RFLAGS.TF set (the kernel sets it in the entry registers) and the #DB intercept on, so
    /// exactly the `iret` runs and the single-step trap that follows it is the moment NMI blocking has ended (the architectural single-step trap: it is taken after the instruction that began with TF = 1). Never emitted for an Intel VCPU.
    NmiStep,
}

/// The kinds of event the kernel part injects. (Intel types 1, 5, 6, 7 -- reserved / INT1 / INT3-INTO / MTF -- are not offered: a VMM that needs
/// them asks for them explicitly later; offering fewer than the hardware has is the safe direction.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    /// External (maskable) interrupt: Intel type 0, AMD TYPE 0.
    ExternalInterrupt,
    /// Non-maskable interrupt: Intel type 2 (vector 2), AMD TYPE 2.
    Nmi,
    /// Hardware exception (fault or trap): Intel type 3 (vector <= 31), AMD TYPE 3.
    HardwareException,
    /// `INT n`: Intel type 4, AMD TYPE 4. Needs the instruction length.
    SoftwareInterrupt,
}

/// One event to inject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    pub kind: EventKind,
    pub vector: u8,
    /// `Some` pushes this error code (hardware exceptions only).
    pub error_code: Option<u32>,
    /// Length of the `INT n` instruction, 1..=15 (software interrupts only).
    pub insn_len: u8,
}

impl Event {
    pub const fn external(vector: u8) -> Self {
        Event { kind: EventKind::ExternalInterrupt, vector, error_code: None, insn_len: 0 }
    }
    pub const fn nmi() -> Self {
        Event { kind: EventKind::Nmi, vector: 2, error_code: None, insn_len: 0 }
    }
    pub const fn exception(vector: u8, error_code: Option<u32>) -> Self {
        Event { kind: EventKind::HardwareException, vector, error_code, insn_len: 0 }
    }
    pub const fn software(vector: u8, insn_len: u8) -> Self {
        Event { kind: EventKind::SoftwareInterrupt, vector, error_code: None, insn_len }
    }
}

/// Why an event cannot be injected. Every one of these would make the VM entry (Intel) or the VMRUN (AMD, VMEXIT_INVALID) FAIL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InjectError {
    /// An NMI with a vector other than 2.
    NmiVector,
    /// A hardware exception with a vector above 31 -- or, on AMD, vector 2 (an NMI, not an exception).
    ExceptionVector,
    /// Only a hardware exception carries an error code.
    ErrorCodeNotAllowed,
    /// The vector is one whose exception pushes an error code (#DF, #TS, #NP, #SS, #GP, #PF, #AC) and none was given (Intel, IA32_VMX_BASIC[56] = 0).
    ErrorCodeRequired,
    /// The vector is one whose exception pushes NO error code and one was given (Intel, IA32_VMX_BASIC[56] = 0).
    ErrorCodeForbidden,
    /// Intel: bits 31:16 of the error code must be 0.
    ErrorCodeTooWide,
    /// A software interrupt whose instruction length is not 1..=15.
    InstructionLength,
    /// An instruction length given for an event that does not use one.
    InstructionLengthNotAllowed,
}

/// The three VM-entry fields Intel takes for an injection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntelInjection {
    /// VM-entry interruption-information (VMCS field 0x4016): vector 7:0, type 10:8, deliver-error-code 11, valid 31 (SDM Table 26-17).
    pub info: u32,
    /// VM-entry exception error code (0x4018).
    pub error_code: u32,
    /// VM-entry instruction length (0x401A).
    pub insn_len: u32,
}

/// VMCS encodings of the three fields (SDM Appendix B, 32-bit control fields).
pub const VMCS_ENTRY_INTR_INFO: u32 = 0x4016;
pub const VMCS_ENTRY_EXCEPTION_ERROR_CODE: u32 = 0x4018;
pub const VMCS_ENTRY_INSTRUCTION_LEN: u32 = 0x401A;
/// Bit 31 of the entry-information field and of EVENTINJ.
pub const INJECT_VALID: u32 = 1 << 31;

/// Exceptions that push an error code (SDM 28.2.1.3): #DF 8, #TS 10, #NP 11, #SS 12, #GP 13, #PF 14, #AC 17.
const fn vector_has_error_code(v: u8) -> bool {
    matches!(v, 8 | 10 | 11 | 12 | 13 | 14 | 17)
}

fn check_common(ev: &Event) -> Result<(), InjectError> {
    match ev.kind {
        EventKind::Nmi if ev.vector != 2 => return Err(InjectError::NmiVector),
        EventKind::HardwareException if ev.vector > 31 => return Err(InjectError::ExceptionVector),
        _ => {}
    }
    if ev.error_code.is_some() && ev.kind != EventKind::HardwareException {
        return Err(InjectError::ErrorCodeNotAllowed);
    }
    match ev.kind {
        EventKind::SoftwareInterrupt if ev.insn_len == 0 || ev.insn_len > 15 => Err(InjectError::InstructionLength),
        EventKind::SoftwareInterrupt => Ok(()),
        _ if ev.insn_len != 0 => Err(InjectError::InstructionLengthNotAllowed),
        _ => Ok(()),
    }
}

/// The Intel VM-entry fields for `ev`. `guest_pe` = the guest's CR0.PE (a real-mode guest takes no error code); `strict_error_code` = IA32_VMX_BASIC[56]
/// reads 0, i.e. the CPU requires the deliver-error-code bit to match the vector (the common case; SDM 28.2.1.3).
pub fn intel_entry_info(ev: &Event, guest_pe: bool, strict_error_code: bool) -> Result<IntelInjection, InjectError> {
    check_common(ev)?;
    let ty: u32 = match ev.kind {
        EventKind::ExternalInterrupt => 0,
        EventKind::Nmi => 2,
        EventKind::HardwareException => 3,
        EventKind::SoftwareInterrupt => 4,
    };
    let mut info = INJECT_VALID | ty << 8 | ev.vector as u32;
    let mut code = 0u32;
    if ev.kind == EventKind::HardwareException {
        if strict_error_code && guest_pe {
            match (vector_has_error_code(ev.vector), ev.error_code.is_some()) {
                (true, false) => return Err(InjectError::ErrorCodeRequired),
                (false, true) => return Err(InjectError::ErrorCodeForbidden),
                _ => {}
            }
        }
        if let Some(c) = ev.error_code {
            if c >> 16 != 0 {
                return Err(InjectError::ErrorCodeTooWide);
            }
            info |= 1 << 11;
            code = c;
        }
    }
    Ok(IntelInjection { info, error_code: code, insn_len: ev.insn_len as u32 })
}

/// The AMD VMCB EVENTINJ field (offset 0A8h): VECTOR 7:0, TYPE 10:8, EV 11, V 31, ERRORCODE 63:32 (APM Figure 15-5, Table 15-11, pages 530-531).
/// A hardware exception with vector 2 is refused: VMRUN would exit VMEXIT_INVALID (page 531).
pub fn amd_eventinj(ev: &Event) -> Result<u64, InjectError> {
    check_common(ev)?;
    if ev.kind == EventKind::HardwareException && ev.vector == 2 {
        return Err(InjectError::ExceptionVector);
    }
    let ty: u64 = match ev.kind {
        EventKind::ExternalInterrupt => 0,
        EventKind::Nmi => 2,
        EventKind::HardwareException => 3,
        EventKind::SoftwareInterrupt => 4,
    };
    let mut v = INJECT_VALID as u64 | ty << 8 | ev.vector as u64;
    if let Some(c) = ev.error_code {
        v |= 1 << 11 | (c as u64) << 32;
    }
    Ok(v)
}

/// What the guest is doing right now, as far as interrupt delivery is concerned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct GuestIntrState {
    /// Guest RFLAGS.IF.
    pub rflags_if: bool,
    /// Interruptibility-state bit 0 (Intel) / INTERRUPT_SHADOW (AMD): blocking by STI.
    pub blocked_by_sti: bool,
    /// Interruptibility-state bit 1: blocking by MOV SS.
    pub blocked_by_mov_ss: bool,
    /// Interruptibility-state bit 3: blocking by NMI.
    pub blocked_by_nmi: bool,
}

/// Whether an event may be injected on the next entry, or the VMM must wait for the guest to open a window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deliver {
    /// Write the injection fields now.
    Now,
    /// Not deliverable yet: set interrupt-window exiting (Intel primary proc-based control bit 2; AMD: the VINTR intercept) and inject when it exits.
    Window,
}

/// The delivery rule (SDM 28.3.1.5: entry with an external interrupt or NMI injected FAILS if blocking by STI or MOV-SS is set; an external
/// interrupt also needs RFLAGS.IF = 1). Exceptions and software interrupts are never held back by IF.
pub fn can_inject(kind: EventKind, s: &GuestIntrState) -> Deliver {
    let shadow = s.blocked_by_sti || s.blocked_by_mov_ss;
    let ok = match kind {
        EventKind::ExternalInterrupt => s.rflags_if && !shadow,
        EventKind::Nmi => !shadow && !s.blocked_by_nmi,
        EventKind::HardwareException | EventKind::SoftwareInterrupt => true,
    };
    if ok {
        Deliver::Now
    } else {
        Deliver::Window
    }
}

/// Primary processor-based control bit 2: interrupt-window exiting (SDM Table 26-6).
pub const PROC_INTERRUPT_WINDOW_EXITING: u32 = 1 << 2;
/// Primary processor-based control bit 22: **NMI-window exiting** (SDM Table 26-6): "a VM exit occurs at the beginning of any instruction if there is no virtual-NMI blocking
/// and no blocking by STI or MOV SS". Valid only when the pin-based "virtual NMIs" control is 1 (SDM 26.2.1.1 / 28.2.1.1).
pub const PROC_NMI_WINDOW_EXITING: u32 = 1 << 22;
/// Pin-based controls (SDM Table 26-5): bit 3 NMI exiting, bit 5 virtual NMIs.
pub const PIN_NMI_EXITING: u32 = 1 << 3;
pub const PIN_VIRTUAL_NMIS: u32 = 1 << 5;
/// RFLAGS.TF, the single-step flag.
pub const RFLAGS_TF: u64 = 1 << 8;

/// **Is this VM exit a PHYSICAL NMI the host must be given?** With pin-based NMI exiting on, an NMI that arrives while a guest runs does NOT go to the host's IDT: it is a VM exit of basic reason 0
/// whose VM-exit interruption information (VMCS 4404H, SDM Vol. 3 chapter 27, the VM-exit interruption-information field) is valid (bit 31) with type 2 (NMI, bits 10:8) and vector 2. The
/// host's watchdog, NMI dump and performance sampling would be silently LOST while a guest runs unless the exit path re-raises it (`synthyrion_hal::host_nmi_reraise`, an `int 2` -- as KVM does) before
/// any further guest entry. This is the decision; the re-raise is the arch layer's. PLANT (`plant_host_nmi_swallowed`): the exit path never recognises it -- the host NMI is swallowed.
pub const fn exit_is_host_nmi(basic_reason: u32, intr_info: u32) -> bool {
    #[cfg(feature = "plant_host_nmi_swallowed")]
    {
        let _ = (basic_reason, intr_info);
        false
    }
    #[cfg(not(feature = "plant_host_nmi_swallowed"))]
    {
        basic_reason == 0 && intr_info & (1 << 31) != 0 && (intr_info >> 8) & 7 == 2 && intr_info & 0xFF == 2
    }
}

/// 256 pending interrupt vectors, delivered highest vector first (the order a local APIC's IRR is serviced in).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct IrqQueue {
    irr: [u64; 4],
}

impl IrqQueue {
    pub const fn new() -> Self {
        IrqQueue { irr: [0; 4] }
    }
    /// The four 64-bit words of the IRR, vector 0 in bit 0 of word 0 (HEAP-1: the kernel keeps a VCPU's pending vectors as these words in the VCPU's own frame).
    pub const fn words(&self) -> [u64; 4] {
        self.irr
    }
    /// The queue whose IRR is `irr` (the inverse of [`IrqQueue::words`]).
    pub const fn from_words(irr: [u64; 4]) -> Self {
        IrqQueue { irr }
    }
    /// Mark `vector` pending (raising a pending vector again is the same single pending interrupt, as in an IRR).
    pub fn raise(&mut self, vector: u8) {
        self.irr[(vector >> 6) as usize] |= 1u64 << (vector & 63);
    }
    pub fn is_pending(&self, vector: u8) -> bool {
        self.irr[(vector >> 6) as usize] >> (vector & 63) & 1 != 0
    }
    /// The highest pending vector, or `None`.
    pub fn highest(&self) -> Option<u8> {
        for w in (0..4usize).rev() {
            if self.irr[w] != 0 {
                return Some((w as u32 * 64 + 63 - self.irr[w].leading_zeros()) as u8);
            }
        }
        None
    }
    /// What to do on the next entry: the highest pending vector, injected now or held for a window. Does NOT remove it.
    pub fn next(&self, s: &GuestIntrState) -> Option<(Event, Deliver)> {
        let v = self.highest()?;
        Some((Event::external(v), can_inject(EventKind::ExternalInterrupt, s)))
    }
    /// The injection happened: remove the vector.
    pub fn accept(&mut self, vector: u8) {
        self.irr[(vector >> 6) as usize] &= !(1u64 << (vector & 63));
    }
    pub fn count(&self) -> u32 {
        self.irr.iter().map(|w| w.count_ones()).sum()
    }
}

/// Secondary processor-based control bits (SDM Table 26-7) that virtualize the APIC, and the pin-based "process posted interrupts" bit (Table 26-5).
pub const SECONDARY_VIRTUALIZE_APIC_ACCESSES: u32 = 1 << 0;
pub const SECONDARY_VIRTUALIZE_X2APIC: u32 = 1 << 4;
pub const SECONDARY_APIC_REGISTER_VIRT: u32 = 1 << 8;
pub const SECONDARY_VIRTUAL_INTERRUPT_DELIVERY: u32 = 1 << 9;
pub const PIN_PROCESS_POSTED_INTERRUPTS: u32 = 1 << 7;
/// AMD: CPUID Fn8000_000A EDX bit 13 = AVIC, bit 18 = x2AVIC (APM 15.29.7, page 578).
pub const AMD_AVIC_CPUID_BIT: u32 = 1 << 13;
pub const AMD_X2AVIC_CPUID_BIT: u32 = 1 << 18;

/// Which APIC-virtualization features the CPU OFFERS (the allowed-1 halves of IA32_VMX_PROCBASED_CTLS2 and IA32_VMX_PINBASED_CTLS).
/// Reporting only: nothing in the kernel enables them yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ApicvCaps {
    pub virtualize_apic_accesses: bool,
    pub virtualize_x2apic: bool,
    pub apic_register_virt: bool,
    pub virtual_interrupt_delivery: bool,
    pub posted_interrupts: bool,
}

/// Decode the capability MSRs' allowed-1 masks.
pub const fn intel_apicv_caps(procbased2_allowed1: u32, pinbased_allowed1: u32) -> ApicvCaps {
    ApicvCaps {
        virtualize_apic_accesses: procbased2_allowed1 & SECONDARY_VIRTUALIZE_APIC_ACCESSES != 0,
        virtualize_x2apic: procbased2_allowed1 & SECONDARY_VIRTUALIZE_X2APIC != 0,
        apic_register_virt: procbased2_allowed1 & SECONDARY_APIC_REGISTER_VIRT != 0,
        virtual_interrupt_delivery: procbased2_allowed1 & SECONDARY_VIRTUAL_INTERRUPT_DELIVERY != 0,
        posted_interrupts: pinbased_allowed1 & PIN_PROCESS_POSTED_INTERRUPTS != 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intel_external_interrupt_is_type0_valid_vector() {
        let r = intel_entry_info(&Event::external(0x41), true, true).unwrap();
        assert_eq!(r.info, 0x8000_0041, "valid | type 0 | vector");
        assert_eq!((r.error_code, r.insn_len), (0, 0));
    }

    #[test]
    fn intel_nmi_and_exception_and_software_encodings() {
        assert_eq!(intel_entry_info(&Event::nmi(), true, true).unwrap().info, 0x8000_0202);
        let pf = intel_entry_info(&Event::exception(14, Some(0x2)), true, true).unwrap();
        assert_eq!(pf.info, 0x8000_0B0E, "valid | deliver-error-code | type 3 | #PF");
        assert_eq!(pf.error_code, 2);
        let ud = intel_entry_info(&Event::exception(6, None), true, true).unwrap();
        assert_eq!(ud.info, 0x8000_0306);
        let int = intel_entry_info(&Event::software(0x80, 2), true, true).unwrap();
        assert_eq!((int.info, int.insn_len), (0x8000_0480, 2));
    }

    #[test]
    fn intel_refuses_every_combination_that_would_fail_vm_entry() {
        assert_eq!(intel_entry_info(&Event { kind: EventKind::Nmi, vector: 3, error_code: None, insn_len: 0 }, true, true), Err(InjectError::NmiVector));
        assert_eq!(intel_entry_info(&Event::exception(32, None), true, true), Err(InjectError::ExceptionVector));
        assert_eq!(intel_entry_info(&Event::exception(14, None), true, true), Err(InjectError::ErrorCodeRequired), "#PF needs its error code");
        assert_eq!(intel_entry_info(&Event::exception(6, Some(0)), true, true), Err(InjectError::ErrorCodeForbidden), "#UD pushes none");
        assert_eq!(intel_entry_info(&Event::exception(13, Some(0x1_0000)), true, true), Err(InjectError::ErrorCodeTooWide));
        assert_eq!(intel_entry_info(&Event { kind: EventKind::ExternalInterrupt, vector: 1, error_code: Some(0), insn_len: 0 }, true, true), Err(InjectError::ErrorCodeNotAllowed));
        assert_eq!(intel_entry_info(&Event::software(3, 0), true, true), Err(InjectError::InstructionLength));
        assert_eq!(intel_entry_info(&Event::software(3, 16), true, true), Err(InjectError::InstructionLength));
        assert_eq!(intel_entry_info(&Event { kind: EventKind::ExternalInterrupt, vector: 1, error_code: None, insn_len: 3 }, true, true), Err(InjectError::InstructionLengthNotAllowed));
        // a real-mode guest (CR0.PE = 0) takes no error code even for #GP, and a CPU with BASIC[56]=1 lifts the vector rule
        assert!(intel_entry_info(&Event::exception(13, None), false, true).is_ok());
        assert!(intel_entry_info(&Event::exception(13, None), true, false).is_ok());
    }

    #[test]
    fn amd_eventinj_matches_figure_15_5() {
        assert_eq!(amd_eventinj(&Event::external(0x30)).unwrap(), 0x8000_0030);
        assert_eq!(amd_eventinj(&Event::nmi()).unwrap(), 0x8000_0202);
        assert_eq!(amd_eventinj(&Event::exception(14, Some(0x7))).unwrap(), 0x0000_0007_8000_0B0E, "ERRORCODE 63:32, EV 11, TYPE 3, V 31");
        assert_eq!(amd_eventinj(&Event::software(0x80, 2)).unwrap(), 0x8000_0480);
        assert_eq!(amd_eventinj(&Event::exception(2, None)), Err(InjectError::ExceptionVector), "vector 2 is an NMI, not an exception (page 531)");
        assert_eq!(amd_eventinj(&Event::exception(40, None)), Err(InjectError::ExceptionVector));
    }

    #[test]
    fn an_external_interrupt_waits_for_if_and_for_the_shadows_to_end() {
        let open = GuestIntrState { rflags_if: true, ..Default::default() };
        assert_eq!(can_inject(EventKind::ExternalInterrupt, &open), Deliver::Now);
        assert_eq!(can_inject(EventKind::ExternalInterrupt, &GuestIntrState { rflags_if: false, ..open }), Deliver::Window, "IF = 0");
        assert_eq!(can_inject(EventKind::ExternalInterrupt, &GuestIntrState { blocked_by_sti: true, ..open }), Deliver::Window, "STI shadow");
        assert_eq!(can_inject(EventKind::ExternalInterrupt, &GuestIntrState { blocked_by_mov_ss: true, ..open }), Deliver::Window, "MOV SS shadow");
        assert_eq!(can_inject(EventKind::Nmi, &GuestIntrState { rflags_if: false, ..open }), Deliver::Now, "an NMI ignores IF");
        assert_eq!(can_inject(EventKind::Nmi, &GuestIntrState { blocked_by_nmi: true, ..open }), Deliver::Window);
        assert_eq!(can_inject(EventKind::HardwareException, &GuestIntrState::default()), Deliver::Now, "exceptions ignore IF");
    }

    #[test]
    fn the_queue_delivers_highest_vector_first_and_holds_a_blocked_one() {
        let mut q = IrqQueue::new();
        assert_eq!(q.highest(), None);
        for v in [0x20u8, 0xEF, 0x41, 0x00, 0xFF, 0x7F] {
            q.raise(v);
        }
        q.raise(0x41);
        assert_eq!(q.count(), 6, "a repeated vector is one pending interrupt");
        let open = GuestIntrState { rflags_if: true, ..Default::default() };
        let shut = GuestIntrState::default();
        assert_eq!(q.next(&shut), Some((Event::external(0xFF), Deliver::Window)), "highest, but the guest has IF = 0");
        assert!(q.is_pending(0xFF), "held, not lost");
        assert_eq!(q.next(&open), Some((Event::external(0xFF), Deliver::Now)));
        let order: Vec<u8> = core::iter::from_fn(|| {
            let v = q.highest()?;
            q.accept(v);
            Some(v)
        })
        .collect();
        assert_eq!(order, vec![0xFF, 0xEF, 0x7F, 0x41, 0x20, 0x00]);
        assert_eq!(q.next(&open), None);
    }

    /// A VM exit of reason 0 whose interruption information is a valid NMI is the HOST's NMI and must be re-raised; no other exit is -- a guest exception (type 3), an external interrupt (type 0),
    /// an NMI with a vector other than 2, an invalid information word, or a different basic reason all are not. Planted fault (`plant_host_nmi_swallowed`): none is recognised -> RED.
    #[test]
    fn a_vm_exit_due_to_a_physical_nmi_is_re_raised_to_the_host_and_nothing_else_is() {
        let nmi = 1u32 << 31 | 2 << 8 | 2;
        assert!(exit_is_host_nmi(0, nmi), "reason 0, valid, type 2, vector 2");
        assert!(exit_is_host_nmi(0, nmi | 1 << 12), "NMI unblocking due to IRET (bit 12) is still the host's NMI");
        assert!(!exit_is_host_nmi(0, 1 << 31 | 3 << 8 | 14), "a guest #PF is the guest's");
        assert!(!exit_is_host_nmi(0, 1 << 31 | 3 << 8 | 2), "a hardware exception numbered 2 is not an NMI");
        assert!(!exit_is_host_nmi(0, 1 << 31 | 2 << 8 | 3), "type 2 with another vector names nothing");
        assert!(!exit_is_host_nmi(0, 2 << 8 | 2), "valid bit clear");
        assert!(!exit_is_host_nmi(1, nmi), "basic reason 1 (external interrupt) is a different exit");
        assert!(!exit_is_host_nmi(8, nmi), "the NMI-WINDOW exit (reason 8) is the kernel's own, not a host NMI");
    }

    #[test]
    fn apicv_capability_decode() {
        let c = intel_apicv_caps(SECONDARY_VIRTUAL_INTERRUPT_DELIVERY | SECONDARY_APIC_REGISTER_VIRT | 1 << 1, 0);
        assert!(c.virtual_interrupt_delivery && c.apic_register_virt);
        assert!(!c.virtualize_apic_accesses && !c.virtualize_x2apic && !c.posted_interrupts, "EPT (bit 1) is not an APIC control");
        assert!(intel_apicv_caps(0, PIN_PROCESS_POSTED_INTERRUPTS).posted_interrupts);
        assert_eq!(intel_apicv_caps(0, 0), ApicvCaps::default());
    }
}
