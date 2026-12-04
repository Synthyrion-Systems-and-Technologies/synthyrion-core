// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b -- the AMD-V (SVM) instructions: enabling SVM and the world switch (VMRUN) -- the hardware edge under `hypervisor::svm`.**
//!
//! `hypervisor::svm` decides every VMCB value and every check VMRUN makes (pure, `forbid(unsafe_code)`); this file executes the instructions that need ring 0:
//! write EFER.SVME and VM_HSAVE_PA, and switch worlds with CLGI / VMSAVE / VMLOAD / VMRUN / STGI. It states, and the tests pin, the pure decisions
//! ([`decide_svm`], [`efer_with_svme`], [`hsave_pa_ok`], the register-slot layout); the instructions themselves can only be exercised by an AMD CPU
//! (or QEMU's SVM emulation) and have NOT been executed yet -- see the follow-ups in `docs/kernel/SYNTHYRION_KERNEL_INTERFACE_VCPU.md`.
//!
//! SOURCES (facts, never source code). AMD64 Architecture Programmer's Manual Volume 2, publication 24593, revision 3.41 (June 2023), saved as
//! `<local>\refs\amd_apm_vol2_24593_rev3.41.pdf`; page numbers are the manual's own:
//!
//! | what this file relies on | section | page |
//! |---|---|---|
//! | EFER.SVME is bit 12; with it clear the SVM instructions are #UD | 3.2.1 EFER, 15.4 | 56, 499 |
//! | enable algorithm: CPUID Fn8000_0001_ECX[SVM], VM_CR.SVMDIS, CPUID Fn8000_000A_EDX[SVML] | 15.4 | 499-500 |
//! | VM_CR (C001_0114h): SVMDIS is bit 4, LOCK bit 3 | 15.30.1, Figure 15-27 | 583-584 |
//! | VM_HSAVE_PA (C001_0117h): 4 KiB aligned, below the physical-address limit, else #GP | 15.30.4 | 585 |
//! | VMRUN takes the VMCB physical address in rAX; CPL 0, protected mode, EFER.SVME | 15.5.1 | 500 |
//! | VMRUN saves host RFLAGS, RAX, SS:RSP, CS:RIP, CRs, EFER, GDTR/IDTR, ES/DS selectors; it does NOT save the other general registers | 15.5.1 | 501 |
//! | VMRUN loads only the guest's RAX, RSP, RIP, RFLAGS (+CRs, segments); every other general register keeps the HOST value on entry | 15.5.1 | 501-502 |
//! | the VMM sets GIF to 0 before VMRUN; VMRUN sets GIF to 1 after loading the guest | 15.5.1 | 502 |
//! | VMLOAD / VMSAVE (rAX = VMCB PA): FS, GS, TR, LDTR with hidden state, KernelGsBase, STAR, LSTAR, CSTAR, SFMASK, SYSENTER_*; VMLOAD before VMRUN, VMSAVE after #VMEXIT | 15.5.2 | 505 |
//! | #VMEXIT: GIF cleared, guest state written back, host state reloaded; after it the other general registers hold GUEST values | 15.6 | 506 |
//!
//! Instruction encodings (VMRUN 0F 01 D8, VMLOAD 0F 01 DA, VMSAVE 0F 01 DB, STGI 0F 01 DC, CLGI 0F 01 DD) live in Volume 3, which is not in the saved reference set;
//! `90_support/parity/svm_hw_crosscheck.py` takes the assembler's output for this file and compares it against those encodings and against two independent
//! implementations of the VMCB layout (see that script). CPUID bit positions: Fn8000_0001_ECX bit 2 = SVM and Fn8000_000A_EDX bit 2 = SVML are likewise Volume 3
//! facts, cross-checked by the script against two independent implementations (an OS kernel's feature table and QEMU's CPUID model), not taken from memory.

/// CPUID Fn8000_0001 ECX bit 2: SVM is implemented.
pub const CPUID_EXT3_SVM: u32 = 1 << 2;
/// CPUID Fn8000_000A EDX bit 2: the SVM-Lock feature (VM_CR.SVMDIS can be unlocked with a key).
pub const CPUID_SVM_EDX_SVML: u32 = 1 << 2;
/// VM_CR.SVMDIS (bit 4): SVM disabled; writes to EFER treat SVME as MBZ.
pub const VM_CR_SVMDIS: u64 = 1 << 4;
/// EFER.SVME (bit 12).
pub const EFER_SVME: u64 = 1 << 12;
/// MSR numbers (pages 56, 583, 585).
pub const MSR_EFER: u32 = 0xC000_0080;
pub const MSR_VM_CR: u32 = 0xC001_0114;
pub const MSR_VM_HSAVE_PA: u32 = 0xC001_0117;

/// The answer of the enable algorithm of manual section 15.4 (page 499-500), one variant per return of the pseudocode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SvmAvail {
    /// CPUID says no SVM.
    NotAvailable,
    /// Usable: EFER.SVME may be set.
    Allowed,
    /// Disabled by firmware, and the CPU has no SVM-Lock key mechanism: only a firmware setting can enable it.
    DisabledAtFwNotUnlockable,
    /// Disabled, but an SVM-Lock key could unlock it (consult platform firmware or the TPM).
    DisabledWithKey,
}

/// The pseudocode of 15.4 as a function of the three facts it reads.
pub const fn decide_svm(cpuid_ext3_ecx: u32, vm_cr: u64, cpuid_svm_edx: u32) -> SvmAvail {
    if cpuid_ext3_ecx & CPUID_EXT3_SVM == 0 {
        return SvmAvail::NotAvailable;
    }
    if vm_cr & VM_CR_SVMDIS == 0 {
        return SvmAvail::Allowed;
    }
    if cpuid_svm_edx & CPUID_SVM_EDX_SVML == 0 {
        SvmAvail::DisabledAtFwNotUnlockable
    } else {
        SvmAvail::DisabledWithKey
    }
}

/// EFER with SVME set, every other bit untouched.
pub const fn efer_with_svme(efer: u64) -> u64 {
    efer | EFER_SVME
}

/// Whether a VM_HSAVE_PA write of `pa` would be accepted (15.30.4, page 585): the low 12 bits zero and below the implemented physical-address limit.
pub const fn hsave_pa_ok(pa: u64, phys_bits: u32) -> bool {
    let limit_bits = if phys_bits > 52 { 52 } else { phys_bits };
    pa & 0xFFF == 0 && pa < (1u64 << limit_bits)
}

/// Why SVM could not be enabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SvmEnableError {
    Unavailable(SvmAvail),
    /// The host-save area address would #GP on the MSR write.
    BadHostSaveArea,
}

/// Byte offset of general register slot `i` in the 15-entry array the world switch loads and stores: `rax, rcx, rdx, rbx, rbp, rsi, rdi, r8..r15` -- the order of
/// `hypervisor::runloop::GuestRegs` and of `microkernel::VcpuRegs::gp`. Slot 0 (rax) is NOT touched by the switch: the guest's RAX lives in the VMCB state-save area
/// (manual page 501: VMRUN loads RAX from the VMCB) and the caller moves it.
pub const fn gpr_slot_offset(i: usize) -> usize {
    i * 8
}

/// Read the facts [`decide_svm`] needs from this CPU.
#[cfg(target_arch = "x86_64")]
pub fn svm_availability() -> SvmAvail {
    let (max_ext, ..) = super::cpuid(0x8000_0000, 0);
    if max_ext < 0x8000_0001 {
        return SvmAvail::NotAvailable;
    }
    let (_, _, ecx, _) = super::cpuid(0x8000_0001, 0);
    let edx = if max_ext >= 0x8000_000A { super::cpuid(0x8000_000A, 0).3 } else { 0 };
    // `rdmsr` of VM_CR is only valid when SVM exists; the ecx test above ran first and `decide_svm` consults VM_CR only past it.
    let vm_cr = if ecx & CPUID_EXT3_SVM != 0 { super::read_msr(MSR_VM_CR) } else { 0 };
    decide_svm(ecx, vm_cr, edx)
}

/// **Turn SVM on:** set EFER.SVME and point VM_HSAVE_PA at a 4 KiB host-save page.
///
/// # Safety
/// Ring 0, on the CPU that will run guests. `hsave_pa` must be the physical address of a 4 KiB page, owned by the caller for as long as SVM is in use, that nothing else
/// reads or writes (VMRUN stores host state there; manual page 501 says software must not rely on its contents). `phys_bits` is the CPU's implemented
/// physical-address width (CPUID Fn8000_0008 EAX[7:0]). The caller must be able to survive the #GP the manual lists for a bad address; the function refuses such an
/// address before the write.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) -- THE PRIVILEGED-WRITE ARGUMENT of `write_msr` in `lib.rs`: this function performs two MSR writes, EFER (read-modify-write, so no
// other EFER bit changes) and VM_HSAVE_PA, after the availability test and the address test the manual's own enable algorithm and #GP rule prescribe. What the compiler cannot
// see is who owns `hsave_pa`; that obligation is the caller's, stated above.
#[allow(unsafe_code)]
pub unsafe fn enable_svm(hsave_pa: u64, phys_bits: u32) -> Result<(), SvmEnableError> {
    match svm_availability() {
        SvmAvail::Allowed => {}
        other => return Err(SvmEnableError::Unavailable(other)),
    }
    if !hsave_pa_ok(hsave_pa, phys_bits) {
        return Err(SvmEnableError::BadHostSaveArea);
    }
    // SAFETY: discharged by this fn's `# Safety` contract; availability and the address were checked just above, EFER is read-modify-write.
    // CLASS 1-adjacent: `write_msr` is itself the audited primitive (see its CLASS 3 argument).
    #[allow(unsafe_code)]
    unsafe {
        super::write_msr(MSR_EFER, efer_with_svme(super::read_msr(MSR_EFER)));
        super::write_msr(MSR_VM_HSAVE_PA, hsave_pa);
    }
    Ok(())
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 -- THE RAW-ASM-SYMBOL ARGUMENT, as `synthyrion_switch_stack` / `synthyrion_reload_segments` in `lib.rs`: a world switch cannot be a compiler-generated function body, because
// between VMRUN's entry and exit EVERY general register but RAX/RSP belongs to the guest (manual pages 501-502, 506), so a compiler prologue/epilogue would be running with
// guest values in the registers it trusts. Checkable by reading the sequence: (1) the six callee-saved registers and the three arguments are pushed, and popped in
// reverse after the exit; (2) CLGI first (GIF = 0, manual 15.5.1 page 502) and STGI last, so no interrupt is taken between the guest's register state and the
// host's being back; (3) host hidden state is saved with VMSAVE to the host page and guest hidden state loaded with VMLOAD BEFORE the guest registers are loaded
// (15.5.2, page 505: "VMLOAD ... prior to executing a VMRUN"); (4) the 14 general registers other than RAX are loaded from the array, RAX takes the guest VMCB address
// last because VMRUN reads it; (5) after #VMEXIT (rsp is the host's again: VMRUN saved SS:RSP, page 501) the guest registers are stored back through the array pointer
// that was pushed, guest hidden state goes back with VMSAVE and host hidden state is VMLOADed, then STGI. The three arguments are the sysv64 registers (rdi = guest VMCB PA,
// rsi = host VMCB-sized save page PA for VMSAVE/VMLOAD of host hidden state, rdx = *mut [u64; 15]) so the same symbol is called identically from the firmware and UEFI targets.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_svm_world_switch {
    core::arch::global_asm!(
        ".global synthyrion_svm_world_switch",
        "synthyrion_svm_world_switch:",
        "    push rbx",
        "    push rbp",
        "    push r12",
        "    push r13",
        "    push r14",
        "    push r15",
        "    push rdi",            // [rsp+16] guest VMCB PA
        "    push rsi",            // [rsp+8]  host save page PA
        "    push rdx",            // [rsp+0]  register array
        "    clgi",                // GIF = 0 (manual page 502)
        "    mov rax, rsi",
        "    vmsave",              // host hidden state -> host page (page 505)
        "    mov rax, rdi",
        "    vmload",              // guest hidden state <- guest VMCB (page 505)
        "    mov rax, rdx",
        "    mov rcx, [rax + 8]",
        "    mov rdx, [rax + 16]",
        "    mov rbx, [rax + 24]",
        "    mov rbp, [rax + 32]",
        "    mov rsi, [rax + 40]",
        "    mov rdi, [rax + 48]",
        "    mov r8,  [rax + 56]",
        "    mov r9,  [rax + 64]",
        "    mov r10, [rax + 72]",
        "    mov r11, [rax + 80]",
        "    mov r12, [rax + 88]",
        "    mov r13, [rax + 96]",
        "    mov r14, [rax + 104]",
        "    mov r15, [rax + 112]",
        "    mov rax, [rsp + 16]", // guest VMCB PA
        "    vmrun",               // rAX = VMCB PA (page 500); returns here after #VMEXIT, GIF = 0, host rsp restored
        "    mov rax, [rsp]",      // the register array (rax itself is the guest's, kept in the VMCB)
        "    mov [rax + 8],   rcx",
        "    mov [rax + 16],  rdx",
        "    mov [rax + 24],  rbx",
        "    mov [rax + 32],  rbp",
        "    mov [rax + 40],  rsi",
        "    mov [rax + 48],  rdi",
        "    mov [rax + 56],  r8",
        "    mov [rax + 64],  r9",
        "    mov [rax + 72],  r10",
        "    mov [rax + 80],  r11",
        "    mov [rax + 88],  r12",
        "    mov [rax + 96],  r13",
        "    mov [rax + 104], r14",
        "    mov [rax + 112], r15",
        "    mov rax, [rsp + 16]",
        "    vmsave",              // guest hidden state -> guest VMCB (page 505)
        "    mov rax, [rsp + 8]",
        "    vmload",              // host hidden state back
        "    stgi",                // GIF = 1
        "    add rsp, 24",
        "    pop r15",
        "    pop r14",
        "    pop r13",
        "    pop r12",
        "    pop rbp",
        "    pop rbx",
        "    ret",
    );
}

/// **One guest run: VMRUN and return after the #VMEXIT.** On return the VMCB holds the exit (EXITCODE, EXITINFO1/2) and the guest's state; `gprs` holds the guest's general
/// registers other than RAX (slot 0 is not touched; RAX is the VMCB's `S_RAX`). Interrupts are off for the whole call (GIF = 0) and are on again (STGI) at the end.
///
/// # Safety
/// SVM enabled by [`enable_svm`] on THIS cpu; `guest_vmcb_pa` the physical address of a 4 KiB VMCB page that passed `hypervisor::svm::vmrun_checks` and that nothing else
/// writes during the call; `host_save_pa` the physical address of a separate 4 KiB page used only for the host's VMSAVE/VMLOAD; host GDT/IDT consistent with the segment
/// registers (manual page 506: the descriptors for CS/SS/DS/ES must come from the GDT); nested page tables (if enabled in the VMCB) built from the kernel's model.
#[cfg(target_arch = "x86_64")]
// CLASS 4 (`unsafe fn` declaration over a raw-asm symbol) -- the argument is the CLASS 5 block above; the obligations that cannot be types are the physical addresses'
// ownership and the VMCB's having passed the checks, both stated in the `# Safety` contract.
#[allow(unsafe_code)]
pub unsafe fn svm_run(guest_vmcb_pa: u64, host_save_pa: u64, gprs: &mut [u64; 15]) {
    // SAFETY: discharged by this fn's `# Safety` contract; the array pointer is a live `&mut` for the whole call.
    #[allow(unsafe_code)]
    unsafe {
        // A direct `call` of the symbol the module above defines, inside inline asm, so no `extern` block (no new foreign import) is declared: the symbol is this
        // file's own. Arguments in the sysv64 registers the routine reads; `clobber_abi("sysv64")` declares every caller-saved register clobbered (the guest leaves
        // anything in them), the routine restores the callee-saved ones itself, and `nostack` is deliberately NOT claimed (the call pushes a return address).
        core::arch::asm!(
            "call synthyrion_svm_world_switch",
            in("rdi") guest_vmcb_pa,
            in("rsi") host_save_pa,
            in("rdx") gprs as *mut [u64; 15],
            clobber_abi("sysv64"),
        );
    }
}


// ═══════════════════════════════════════════════════════════════════════════════════════════════════════════════
// THE SVM RUN LOOP -- the AMD counterpart of `vmx_vcpu_run` (F22b)
// ═══════════════════════════════════════════════════════════════════════════════════════════════════════════════

/// CPUID Fn8000_000A EDX bit 3: the next RIP is saved on intercepts (NRIPS).
pub const CPUID_SVM_EDX_NRIPS: u32 = 1 << 3;
/// EFER.NXE (bit 11).
pub const EFER_NXE: u64 = 1 << 11;

/// A 4 KiB, 4 KiB-aligned page (host-save area, host VMSAVE page).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct SvmPage([u8; 4096]);

/// The I/O permission map (APM 15.10.1, p. 515: 12 KiB, 4 KiB aligned, one bit per port, 1 = intercept).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct Iopm([u8; 12288]);

/// The MSR permission map (APM 15.11, p. 517: two contiguous 4 KiB pages, two bits per MSR, 1 = intercept).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct Msrpm([u8; 8192]);

#[cfg(target_arch = "x86_64")]
const fn gprs_to_array(r: &hypervisor::runloop::GuestRegs) -> [u64; 15] {
    [r.rax, r.rcx, r.rdx, r.rbx, r.rbp, r.rsi, r.rdi, r.r8, r.r9, r.r10, r.r11, r.r12, r.r13, r.r14, r.r15]
}

#[cfg(target_arch = "x86_64")]
const fn gprs_from_array(a: &[u64; 15]) -> hypervisor::runloop::GuestRegs {
    hypervisor::runloop::GuestRegs {
        rax: a[0], rcx: a[1], rdx: a[2], rbx: a[3], rbp: a[4], rsi: a[5], rdi: a[6],
        r8: a[7], r9: a[8], r10: a[9], r11: a[10], r12: a[11], r13: a[12], r14: a[13], r15: a[14],
    }
}

/// Clear EFER.SVME (leave SVM), keeping every other bit.
///
/// # Safety
/// Ring 0, no guest running on this CPU; the caller set SVME itself (via [`enable_svm`]) and wants it off again.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) -- THE PRIVILEGED-WRITE ARGUMENT of `write_msr` in `lib.rs`: one EFER read-modify-write that clears one bit (manual p. 56: with SVME clear the SVM
// instructions are #UD again; "the effect of turning off EFER.SVME while a guest is running is undefined", which the `# Safety` contract excludes).
#[allow(unsafe_code)]
pub unsafe fn disable_svm() {
    // SAFETY: discharged by this fn's `# Safety` contract.
    #[allow(unsafe_code)]
    unsafe {
        super::write_msr(MSR_EFER, super::read_msr(MSR_EFER) & !EFER_SVME);
    }
}

/// **Run one VCPU on an AMD CPU: VMRUN in a loop**, mirroring `vmx_vcpu_run` in shape -- same `VcpuEnter` / `VcpuExit` / `VcpuStep` / `VcpuRunEnd`, so the scene's VMM
/// code is shared. A flat 64-bit guest whose paging is its own (`guest_cr3`, a GUEST-PHYSICAL address the nested tables must map), nested paging rooted at `n_cr3`, every
/// I/O port and MSR intercepted, CPUID and HLT intercepted; then, per entry: apply the kernel's injection decision (`hypervisor::apply::svm_prepare_entry`), check the VMCB
/// as VMRUN will (`vmrun_checks`), flush the guest TLB (TLB_CONTROL = 01h, manual p. 733), world-switch, and read the exit back (EXITCODE / EXITINFO1 / EXITINFO2 at
/// 070h / 078h / 080h, interrupt shadow at 068h, next RIP at 0C8h). Always leaves SVM.
///
/// Refuses (named, printed, `NoSvm`) unless: SVM is available and enable-able (manual 15.4), the CPU saves the next RIP on intercept (CPUID Fn8000_000A EDX bit 3 -- the
/// instruction length of CPUID/HLT comes from it; IOIO's from EXITINFO2) **or `allow_fixed_lengths` is set** (then the bare-encoding lengths of
/// `hypervisor::svm::fixed_instruction_length` are used and a disclosure line is printed; only for CPUs that lack the feature, QEMU TCG among them), and the host has EFER.NXE (nested entries carry NX in bit 63; with it clear that bit is reserved
/// and every nested walk faults with RSV, manual p. 551).
#[cfg(target_arch = "x86_64")]
pub fn svm_vcpu_run(
    serial: &super::Serial,
    allow_fixed_lengths: bool,
    first: super::VcpuEnter,
    guest_cr3: u64,
    n_cr3: u64,
    max_exits: u32,
    step: &mut dyn FnMut(&super::VcpuExit, &hypervisor::runloop::GuestRegs) -> super::VcpuStep,
) -> super::VcpuRunEnd {
    use super::{VcpuExit, VcpuRunEnd, VcpuStep};
    // N-SMT: refuse the guest when a sibling hardware thread of this core may run another domain (see `smt_gate`).
    if !super::smt_gate::vm_smt_gate_here(serial) {
        return VcpuRunEnd::NoSvm;
    }
    // ARC-KERN-031 G-HOOK: the AMD-V loop hosts a guest exactly like the VMX loops, so it refuses (fail closed) when no VM-transition mitigation hook is installed, before SVM is touched.
    if !super::vm_transition_ready() {
        serial.write_str("  VM-transition mitigation hook not installed: refusing to run a guest (ARC-KERN-031)\n");
        return VcpuRunEnd::EntryFailed(0xFFF9_0000);
    }
    use alloc::boxed::Box;
    use hypervisor::apply::{svm_prepare_entry, svm_read_intr_state};
    use hypervisor::svm::{
        build_vmcb_flat64, decode_exit, to_neutral, vmrun_checks, FlatGuest, HostFacts, SvmExit, C_EXITCODE, C_EXITINFO1, C_EXITINFO2, C_NRIP, C_N_CR3, C_TLB_CONTROL, EXIT_IOIO,
        GUEST_ASID, S_RAX, S_RFLAGS, S_RIP, S_RSP,
    };

    match svm_availability() {
        SvmAvail::Allowed => {}
        other => {
            serial.write_str("  SVM unavailable: ");
            serial.write_str(match other {
                SvmAvail::NotAvailable => "CPUID Fn8000_0001 ECX[SVM] clear\n",
                SvmAvail::DisabledAtFwNotUnlockable => "VM_CR.SVMDIS set, no SVM-Lock key\n",
                _ => "VM_CR.SVMDIS set (SVM-Lock key needed)\n",
            });
            return VcpuRunEnd::NoSvm;
        }
    }
    let (max_ext, ..) = super::cpuid(0x8000_0000, 0);
    let svm_edx = if max_ext >= 0x8000_000A { super::cpuid(0x8000_000A, 0).3 } else { 0 };
    let have_nrips = svm_edx & CPUID_SVM_EDX_NRIPS != 0;
    if !have_nrips {
        if !allow_fixed_lengths {
            serial.write_str("  SVM: this CPU does not save the next RIP on intercepts (CPUID Fn8000_000A EDX[NRIPS] clear) and the fixed-length fallback was not allowed\n");
            return VcpuRunEnd::NoSvm;
        }
        serial.write_str("  SVM-NOTE: no next-RIP save on this CPU (CPUID Fn8000_000A EDX[NRIPS] clear): instruction lengths come from the bare encodings (valid for unprefixed CPUID/HLT/MSR/VMMCALL only); IOIO uses EXITINFO2\n");
    }
    if super::read_msr(MSR_EFER) & EFER_NXE == 0 {
        serial.write_str("  SVM: host EFER.NXE is clear; nested entries carry NX (bit 63) and would fault as reserved\n");
        return VcpuRunEnd::NoSvm;
    }
    let phys_bits = if max_ext >= 0x8000_0008 { super::cpuid(0x8000_0008, 0).0 & 0xFF } else { 36 };

    // the pages SVM needs: identity-mapped heap memory (a Box of an over-aligned type is aligned by the allocator)
    let hsave = Box::new(SvmPage([0; 4096]));
    let host_vmsave = Box::new(SvmPage([0; 4096]));
    let mut vmcb = Box::new(hypervisor::svm::Vmcb::new());
    let iopm = Box::new(Iopm([0xFF; 12288]));
    let msrpm = Box::new(Msrpm([0xFF; 8192]));
    let (hsave_pa, host_pa, vmcb_pa) = (hsave.0.as_ptr() as u64, host_vmsave.0.as_ptr() as u64, vmcb.0.as_ptr() as u64);
    let (iopm_pa, msrpm_pa) = (iopm.0.as_ptr() as u64, msrpm.0.as_ptr() as u64);

    // SAFETY: ring 0 (boot path), availability checked above, `hsave` is a page this function owns until it returns and that nothing else touches. CLASS 3 -- `enable_svm`'s contract.
    #[allow(unsafe_code)]
    let enabled = unsafe { enable_svm(hsave_pa, phys_bits) };
    if let Err(e) = enabled {
        serial.write_str(match e {
            SvmEnableError::Unavailable(_) => "  SVM could not be enabled (unavailable)\n",
            SvmEnableError::BadHostSaveArea => "  SVM: the host-save page address would #GP (above the physical-address limit)\n",
        });
        return VcpuRunEnd::NoSvm;
    }
    let leave = || {
        // SAFETY: SVM was enabled by this function and no guest is running. CLASS 3 -- `disable_svm`'s contract.
        #[allow(unsafe_code)]
        unsafe {
            disable_svm();
        }
    };

    *vmcb = build_vmcb_flat64(&FlatGuest { rip: first.rip, rsp: first.rsp, rax: first.regs.rax, cr3: guest_cr3, n_cr3: Some(n_cr3), asid: GUEST_ASID, iopm: iopm_pa, msrpm: msrpm_pa });
    vmcb.set_state64(S_RFLAGS, first.rflags | 0x2);
    let host = HostFacts { phys_bits, host_paging: true };
    let mut regs = first.regs;
    let mut inject = first.inject;
    let mut cur_ncr3 = n_cr3;
    let mut end = VcpuRunEnd::Runaway;
    let mut n = 0u32;
    let mut aux = crate::GuestAux::pristine(); // the state VMRUN does not switch (x87/SSE, CR2, CR8, DR0-3/6): see `GuestAux`
    while n < max_exits {
        n += 1;
        if svm_prepare_entry(&mut vmcb, inject).is_err() {
            serial.write_str("  injection could not be applied to this VMRUN\n");
            end = VcpuRunEnd::EntryFailed(0xFFFC_0000);
            break;
        }
        // the guest's TLB flush: TLB_CONTROL 01h = flush the entire TLB on VMRUN (manual Table B-1, p. 733; 03h needs FlushByAsid, which not every CPU has)
        vmcb.0[C_TLB_CONTROL] = 1;
        if let Err(why) = vmrun_checks(&vmcb, &host) {
            serial.write_str("  the VMCB fails VMRUN's own checks: ");
            serial.write_str(match why {
                hypervisor::svm::VmcbIllegal::EferSvmeClear => "EFER.SVME clear\n",
                hypervisor::svm::VmcbIllegal::VmrunNotIntercepted => "VMRUN not intercepted\n",
                hypervisor::svm::VmcbIllegal::AsidZero => "ASID 0\n",
                _ => "see hypervisor::svm::VmcbIllegal\n",
            });
            end = VcpuRunEnd::EntryFailed(0xFFFB_0000);
            break;
        }
        let mut gprs = gprs_to_array(&regs);
        // ARC-KERN-031 G-HOOK: the same entry/exit mitigation hook as every `vmx_enter_guest` (one hook for both vendors; the plan inside it is decided from CPUID).
        #[allow(unsafe_code)]
        crate::run_isolated(&mut crate::HwAux, &mut aux, !cfg!(feature = "plant_smp_no_fpu_switch"), || {
            super::vm_hook(super::VmTransition::Entry);
            // SAFETY: SVM enabled on this CPU; `vmcb_pa` is the Box above (it passed `vmrun_checks` just now, nothing else writes it); `host_pa` a separate owned page; GDT/IDT are
            // the kernel's own and consistent. CLASS 3 -- `svm_run`'s contract.
            unsafe { svm_run(vmcb_pa, host_pa, &mut gprs) };
            super::vm_hook(super::VmTransition::Exit);
        });
        regs = gprs_from_array(&gprs);
        regs.rax = vmcb.state64(S_RAX);
        let (code, info1, info2) = (vmcb.get64(C_EXITCODE), vmcb.get64(C_EXITINFO1), vmcb.get64(C_EXITINFO2));
        if decode_exit(code) == SvmExit::Invalid {
            serial.write_str("  VMRUN refused the guest state (VMEXIT_INVALID)\n");
            end = VcpuRunEnd::EntryFailed(code);
            break;
        }
        let rip = vmcb.state64(S_RIP);
        // the instruction length: IOIO leaves the NEXT rIP in EXITINFO2 (manual p. 516); every other intercept we resume from has it in NRIP (offset 0C8h)
        let instr_len = if code == EXIT_IOIO {
            info2.wrapping_sub(rip) as u32
        } else if have_nrips {
            vmcb.get64(C_NRIP).wrapping_sub(rip) as u32
        } else {
            hypervisor::svm::fixed_instruction_length(code)
        };
        let instr_len = if instr_len <= 15 { instr_len } else { 0 };
        let (intr_sti, intr_movss, intr_nmi) = svm_read_intr_state(&vmcb);
        let neutral = to_neutral(code, info1, info2);
        let exit = VcpuExit {
            reason: neutral.reason,
            qualification: neutral.qualification,
            gpa: neutral.gpa,
            instr_len,
            rip,
            rsp: vmcb.state64(S_RSP),
            rflags: vmcb.state64(S_RFLAGS),
            intr_sti,
            intr_movss,
            intr_nmi,
            raw_code: code,
            raw_info1: info1,
            raw_info2: info2,
            intr_info: 0,
            intr_error: 0,
            // AMD: EXITINTINFO (VMCB 088h) is the equivalent of IDT-vectoring information; NOT read here yet -- a stated limit of the AMD path (never run on AMD hardware), zero means "nothing reported"
            vectoring_info: 0,
            vectoring_error: 0,
            entry_info: 0,
        };
        match step(&exit, &regs) {
            VcpuStep::Stop => {
                end = VcpuRunEnd::Stopped;
                break;
            }
            VcpuStep::Resume { state, eptp } => {
                regs = state.regs;
                inject = state.inject;
                // PLANT (`SYNTHYRION_PROBE_SVM_NO_RIP`): the guest RIP the VMM chose is not written back -- the guest re-executes the intercepted instruction.
                if option_env!("SYNTHYRION_PROBE_SVM_NO_RIP").is_none() {
                    vmcb.set_state64(S_RIP, state.rip);
                }
                vmcb.set_state64(S_RSP, state.rsp);
                vmcb.set_state64(S_RFLAGS, state.rflags | 0x2);
                // PLANT (`SYNTHYRION_PROBE_SVM_NO_RAX`): the guest RAX the VMM chose is not written to the VMCB (the guest's `cmp eax` after CPUID then fails).
                if option_env!("SYNTHYRION_PROBE_SVM_NO_RAX").is_none() {
                    vmcb.set_state64(S_RAX, state.regs.rax);
                }
                // PLANT (`SYNTHYRION_PROBE_SVM_NO_NCR3`): a rebuilt nested table (new root) is never installed -- the guest keeps faulting on the page the VMM just mapped.
                if eptp != cur_ncr3 && option_env!("SYNTHYRION_PROBE_SVM_NO_NCR3").is_none() {
                    vmcb.put64(C_N_CR3, eptp);
                    cur_ncr3 = eptp;
                }
            }
        }
    }
    leave();
    end
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_enable_algorithm_of_section_15_4() {
        assert_eq!(decide_svm(0, 0, 0), SvmAvail::NotAvailable, "no CPUID SVM bit");
        assert_eq!(decide_svm(0, VM_CR_SVMDIS, CPUID_SVM_EDX_SVML), SvmAvail::NotAvailable, "no CPUID SVM bit wins over everything");
        assert_eq!(decide_svm(CPUID_EXT3_SVM, 0, 0), SvmAvail::Allowed);
        assert_eq!(decide_svm(CPUID_EXT3_SVM, 1 << 3, 0), SvmAvail::Allowed, "LOCK alone (bit 3) is not SVMDIS (bit 4)");
        assert_eq!(decide_svm(CPUID_EXT3_SVM, VM_CR_SVMDIS, 0), SvmAvail::DisabledAtFwNotUnlockable);
        assert_eq!(decide_svm(CPUID_EXT3_SVM, VM_CR_SVMDIS, CPUID_SVM_EDX_SVML), SvmAvail::DisabledWithKey);
        assert_eq!(decide_svm(CPUID_EXT3_SVM | 0xFFFF_FFFB, 0, 0xFFFF_FFFB), SvmAvail::Allowed, "other CPUID bits do not matter");
    }

    #[test]
    fn efer_svme_is_bit_12_and_only_that_bit_changes() {
        assert_eq!(EFER_SVME, 0x1000);
        assert_eq!(efer_with_svme(0), 0x1000);
        assert_eq!(efer_with_svme(0xD01), 0x1D01, "LME|LMA|SCE kept");
        assert_eq!(efer_with_svme(0x1D01), 0x1D01, "idempotent");
    }

    #[test]
    fn the_host_save_area_address_rule_is_the_manuals() {
        assert!(hsave_pa_ok(0x10_0000, 40));
        assert!(!hsave_pa_ok(0x10_0800, 40), "low 12 bits non-zero");
        assert!(!hsave_pa_ok(1 << 40, 40), "at the limit is already too large");
        assert!(hsave_pa_ok((1 << 40) - 0x1000, 40));
        assert!(hsave_pa_ok(1 << 51, 52));
        assert!(!hsave_pa_ok(1 << 52, 64), "the architectural limit is 52 bits whatever the CPU claims");
    }

    #[test]
    fn the_register_slots_are_the_gp_order_and_the_msrs_are_the_manuals() {
        assert_eq!((0..15).map(gpr_slot_offset).collect::<Vec<_>>(), (0..15).map(|i| i * 8).collect::<Vec<_>>());
        assert_eq!(gpr_slot_offset(14), 112, "r15 is the last of the 15 slots, the offset the asm stores it at");
        assert_eq!((MSR_EFER, MSR_VM_CR, MSR_VM_HSAVE_PA), (0xC000_0080, 0xC001_0114, 0xC001_0117));
        assert_eq!(VM_CR_SVMDIS, 0x10);
    }

    #[test]
    fn this_file_and_the_pure_layer_agree_on_the_constants_they_share() {
        assert_eq!(EFER_SVME, hypervisor::svm::EFER_SVME);
        assert_eq!((MSR_EFER, MSR_VM_CR, MSR_VM_HSAVE_PA), (hypervisor::svm::MSR_EFER, hypervisor::svm::MSR_VM_CR, hypervisor::svm::MSR_VM_HSAVE_PA));
    }
}
