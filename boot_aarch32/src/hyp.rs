// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! HYP MODE, the kernel part (F25c). The image used to DROP out of Hyp mode at boot and never see it again. It now OWNS Hyp mode: before it drops to SVC (PL1) it gives the core a Hyp stack, points `HVBAR`
//! at its own Hyp vector table and clears `HCR`, so every `hvc` from PL1 (and a WFI, once `HCR.TWI` is set) arrives at a handler the kernel wrote. Facts: Arm Architecture Reference Manual ARMv7-A with the
//! Virtualization Extensions (Hyp mode entry, HVBAR, the Hyp vector offsets, HSR, HCR.TWI, `eret` from Hyp); the decode and the dispatcher's pure part are `synthyrion_a32` (host-tested).
//!
//! WHAT THIS IS NOT. HYPERVISOR-PLACE-1 (owner 2026-10-19): the hypervisor is not part of the kernel unless it has to be, and the seL4 split holds: the kernel carries the MINIMAL VCPU part and the VMM lives
//! outside it. This unit is the entry half of that minimal part only: Hyp mode owned, a vector table, a trap decoder, an HVC interface with a refusal, a PL1-requested trap (WFI). There is NO guest, NO
//! stage-2 translation, NO VCPU object and NO VMM here; they are later units (F22 for the object, user space for the VMM). The UEFI path stays SVC-only (the prebuilt firmware does not run in Hyp).
//!
//! HVC ABI (PL1 caller): function id in r0, argument in r1, result in r0, every other register preserved; the immediate of the `hvc` instruction is reported but not used to select the function.
use synthyrion_a32::{hsr_ec, hsr_hvc_imm, hvc_pure, HCR_TWI, HSR_EC_WFX, HVC_ERR_UNKNOWN, HVC_FN_HVBAR, HVC_FN_MODE, HVC_FN_SET_TWI, MODE_HYP};
use core::arch::asm;
use core::sync::atomic::{AtomicU32, Ordering};

/// Bytes of Hyp stack per core.
const HSTACK: usize = 4096;
const MAXC: usize = 4;

#[repr(C, align(16))]
struct HypStacks([u8; HSTACK * MAXC]);
#[allow(unsafe_code)] // the entry stubs name this symbol
#[no_mangle]
static mut A32_HYP_STACKS: HypStacks = HypStacks([0; HSTACK * MAXC]);

/// 0 = install HVBAR as usual; 1 under the plant: the boot core never installs it, so its first HVC goes to address 8.
#[allow(unsafe_code)] // the entry stubs name this symbol
#[no_mangle]
pub static A32_HVBAR_SKIP: u32 = if cfg!(feature = "plant_hyp_hvbar_unset") { 1 } else { 0 };

/// Hyp traps taken on each core, by kind.
static HVC_SEEN: [AtomicU32; MAXC] = [const { AtomicU32::new(0) }; MAXC];
static WFX_SEEN: [AtomicU32; MAXC] = [const { AtomicU32::new(0) }; MAXC];
static LAST_IMM: AtomicU32 = AtomicU32::new(0);

/// The register frame the Hyp stubs build (layout fixed by the assembly below): the syndrome, the preferred return address (ELR_hyp), the saved CPSR, then r0..r12.
#[repr(C)]
pub struct HypFrame {
    pub hsr: u32,
    pub elr: u32,
    pub spsr: u32,
    pub r: [u32; 13],
}

#[allow(unsafe_code)] // the Hyp vector table and its stubs can only be written in assembly
mod hyp_asm {
    core::arch::global_asm!(
        r#"
    .arch_extension virt
    .section .text.hyp, "ax"
    .arm
    .balign 32
    .global a32_hyp_vectors
a32_hyp_vectors:
    b       a32_hyp_bad             @ 0x00 reset (unused)
    b       a32_hyp_bad             @ 0x04 undefined instruction taken IN Hyp
    b       a32_hyp_enter           @ 0x08 hypervisor call
    b       a32_hyp_bad             @ 0x0C prefetch abort taken in Hyp
    b       a32_hyp_bad             @ 0x10 data abort taken in Hyp
    b       a32_hyp_enter           @ 0x14 hyp trap (a trapped WFI, ...)
    b       a32_hyp_bad             @ 0x18 irq (not routed to Hyp: HCR.IMO is clear)
    b       a32_hyp_bad             @ 0x1C fiq

    .balign 4
a32_hyp_enter:
    push    {{r0-r12}}
    sub     sp, sp, #12
    mrc     p15, 4, r0, c5, c2, 0   @ HSR
    str     r0, [sp, #0]
    mrs     r0, elr_hyp
    str     r0, [sp, #4]
    mrs     r0, spsr_hyp
    str     r0, [sp, #8]
    mov     r0, sp
    bl      a32_hyp_exception
    ldr     r0, [sp, #4]
    msr     elr_hyp, r0
    ldr     r0, [sp, #8]
    msr     spsr_hyp, r0
    add     sp, sp, #12
    pop     {{r0-r12}}
    eret

a32_hyp_bad:
    mov     r0, #0xFFFFFFFF
    sub     sp, sp, #12
    mrc     p15, 4, r1, c5, c2, 0
    str     r1, [sp, #0]
    mrs     r1, elr_hyp
    str     r1, [sp, #4]
    mov     r0, sp
    bl      a32_hyp_unexpected
9:  wfe
    b       9b
    "#
    );
}

/// The Hyp handler (Rust side): decode why we were entered and answer. An HVC returns past itself (ELR_hyp is already the next instruction); a trapped WFI resumes AFTER the WFI (ELR_hyp is the WFI itself,
/// ARM state, 4 bytes).
#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute (called from the Hyp stub)
#[no_mangle]
extern "C" fn a32_hyp_exception(f: &mut HypFrame) {
    let core = crate::irq::core_id();
    if let Some(imm) = hsr_hvc_imm(f.hsr) {
        HVC_SEEN[core].fetch_add(1, Ordering::SeqCst);
        LAST_IMM.store(u32::from(imm), Ordering::SeqCst);
        f.r[0] = dispatch(f.r[0], f.r[1]);
        return;
    }
    if hsr_ec(f.hsr) == HSR_EC_WFX {
        WFX_SEEN[core].fetch_add(1, Ordering::SeqCst);
        f.elr = f.elr.wrapping_add(4);
        return;
    }
    a32_hyp_unexpected(f as *const HypFrame as u32);
}

/// The answer to one HVC call.
#[allow(unsafe_code)]
fn dispatch(func: u32, arg: u32) -> u32 {
    if let Some(v) = hvc_pure(func, arg) {
        return v;
    }
    match func {
        HVC_FN_MODE => {
            // PLANT (`plant_hyp_mode_wrong`, proofs only): the handler claims the SVC mode.
            if cfg!(feature = "plant_hyp_mode_wrong") {
                return synthyrion_a32::MODE_SVC;
            }
            let cpsr: u32;
            // SAFETY: reading the CPSR has no side effects.
            unsafe {
                asm!("mrs {c}, cpsr", c = out(reg) cpsr, options(nomem, nostack, preserves_flags));
            }
            cpsr & 0x1f
        }
        HVC_FN_HVBAR => {
            let v: u32;
            // SAFETY: HVBAR (p15, 4, c12, c0, 0) is readable in Hyp mode, where this handler runs.
            unsafe {
                asm!("mrc p15, 4, {v}, c12, c0, 0", v = out(reg) v, options(nomem, nostack, preserves_flags));
            }
            v
        }
        HVC_FN_SET_TWI => {
            // PLANT (`plant_hyp_no_twi`, proofs only): the request is accepted but HCR is not written, so a WFI at PL1 is not trapped.
            if !cfg!(feature = "plant_hyp_no_twi") {
                // SAFETY: HCR (p15, 4, c1, c1, 0) is read-modify-written in Hyp mode; only the TWI bit changes.
                unsafe {
                    let mut h: u32;
                    asm!("mrc p15, 4, {h}, c1, c1, 0", h = out(reg) h, options(nomem, nostack));
                    h = if arg != 0 { h | HCR_TWI } else { h & !HCR_TWI };
                    asm!("mcr p15, 4, {h}, c1, c1, 0", "isb", h = in(reg) h, options(nostack));
                }
            }
            0
        }
        // PLANT (`plant_hyp_unknown_accepted`, proofs only): an unknown function is answered with success instead of the refusal.
        _ => {
            if cfg!(feature = "plant_hyp_unknown_accepted") {
                0
            } else {
                HVC_ERR_UNKNOWN
            }
        }
    }
}

/// A Hyp entry the handler does not know how to answer: say what it was and stop the machine.
#[allow(unsafe_code)] // `no_mangle` is an unsafe attribute
#[no_mangle]
extern "C" fn a32_hyp_unexpected(f: u32) -> ! {
    // SAFETY: `f` is the address of a frame the stub built on the Hyp stack (hsr at +0, elr at +4).
    let (hsr, elr) = unsafe { (((f as usize) as *const u32).read_volatile(), (((f as usize) + 4) as *const u32).read_volatile()) };
    crate::puts("\n!! A32-HYP-UNEXPECTED hsr=");
    crate::put_hex(u64::from(hsr));
    crate::puts(" ec=");
    crate::put_hex(u64::from(hsr_ec(hsr)));
    crate::puts(" elr=");
    crate::put_hex(u64::from(elr));
    crate::puts("\n");
    crate::halt()
}

/// One HVC from PL1 (the call a PL1 kernel makes to its Hyp part).
#[allow(unsafe_code)]
pub fn hvc(func: u32, arg: u32) -> u32 {
    let mut r = func;
    // SAFETY: the Hyp handler preserves every register but r0 (it saves and restores r0..r12 and returns with `eret`).
    unsafe {
        asm!(".arch_extension virt", "hvc #0x1c", inout("r0") r, in("r1") arg, options(nostack));
    }
    r
}

/// An HVC that also tells whether the CALLEE-SAVED registers r4..r11 came back intact (the handler must give them back as it found them).
#[allow(unsafe_code)]
fn hvc_with_canaries(func: u32, arg: u32) -> (u32, bool) {
    let mut r = func;
    let ok: u32;
    // SAFETY: as `hvc`; r4..r11 are loaded with canaries, the call is made, each is compared, and the verdict is returned. They are declared clobbered so the compiler keeps nothing in them.
    unsafe {
        asm!(
            ".arch_extension virt",
            "movw r4, #0xA401", "movw r5, #0xA502", "movw r8, #0xA805", "movw r10, #0xAA07", "movw r7, #0xAB08",
            "hvc #0x1c",
            "mov r1, #1",
            "movw r2, #0xA401", "cmp r4, r2", "movne r1, #0",
            "movw r2, #0xA502", "cmp r5, r2", "movne r1, #0",
            
            "movw r2, #0xA805", "cmp r8, r2", "movne r1, #0",
            "movw r2, #0xAA07", "cmp r10, r2", "movne r1, #0",
            "movw r2, #0xAB08", "cmp r7, r2", "movne r1, #0",
            inout("r0") r, inout("r1") arg => ok, out("r2") _, out("r4") _, out("r5") _, out("r8") _, out("r10") _, out("r7") _,
            options(nostack)
        );
    }
    (r, ok != 0)
}

/// The address of the Hyp vector table, taken in assembly (no extern declaration).
#[allow(unsafe_code)]
fn vectors_addr() -> u32 {
    let a: u32;
    // SAFETY: loads the address of a label in this image; no memory is touched.
    unsafe {
        asm!("movw {a}, #:lower16:a32_hyp_vectors", "movt {a}, #:upper16:a32_hyp_vectors", a = out(reg) a, options(nomem, nostack));
    }
    a
}

/// What each core's own HVC answered during the SMP job (core 0 uses its own slot too).
static CORE_VERSION: [AtomicU32; MAXC] = [const { AtomicU32::new(0) }; MAXC];

/// The per-core share of the Hyp checks: this core calls its own Hyp part.
pub fn core_call(core: usize) {
    // PLANT (`plant_hyp_core_skip`, proofs only): core 3 never calls its Hyp part, so the every-core check must go RED.
    if cfg!(feature = "plant_hyp_core_skip") && core == 3 {
        return;
    }
    CORE_VERSION[core.min(MAXC - 1)].store(hvc(synthyrion_a32::HVC_FN_VERSION, 0), Ordering::SeqCst);
}

/// The answers the cores gave (after the SMP job).
pub fn all_cores_answered(n: usize) -> bool {
    (0..n).all(|c| CORE_VERSION[c].load(Ordering::SeqCst) == synthyrion_a32::HVC_VERSION && HVC_SEEN[c].load(Ordering::SeqCst) >= 1)
}

fn report(name: &str, ok: bool, fails: &mut u32) {
    crate::puts(name);
    if ok {
        crate::puts(" PASS\n");
    } else {
        crate::puts(" FAIL\n");
        *fails += 1;
    }
}

/// The boot core's Hyp checks. Skipped by name when the image was not started in Hyp (SVC boot, the UEFI path). Returns the number of failed checks.
pub fn run_checks(freq: u64) -> u32 {
    let mut fails = 0u32;
    if crate::boot_mode() != MODE_HYP {
        crate::puts("A32-SKIP hyp: the image was started in SVC mode (run with virtualization=on)\n");
        return 0;
    }
    report("A32-TEST hyp-owns-the-hyp-vector (HVBAR read back by the handler through an HVC equals the kernel's own table)", hvc(HVC_FN_HVBAR, 0) == vectors_addr(), &mut fails);
    report("A32-TEST hyp-handler-runs-in-hyp-mode (the CPSR mode the handler reads is 0x1a)", hvc(HVC_FN_MODE, 0) == MODE_HYP, &mut fails);
    let (v, kept) = hvc_with_canaries(synthyrion_a32::HVC_FN_VERSION, 0);
    report("A32-TEST hvc-from-svc-reaches-the-hyp-vector-and-returns (version answered, callee-saved r4, r5, r7, r8, r10 intact, immediate seen)", v == synthyrion_a32::HVC_VERSION && kept && LAST_IMM.load(Ordering::SeqCst) == 0x1c, &mut fails);
    report("A32-TEST hvc-echo-returns-the-complement-of-its-argument", hvc(synthyrion_a32::HVC_FN_ECHO, 0x1234_5678) == 0xEDCB_A987, &mut fails);
    report("A32-TEST hvc-with-an-unknown-function-id-is-refused", hvc(0x1234_5678, 0) == HVC_ERR_UNKNOWN, &mut fails);
    // a PL1 request that Hyp traps a WFI: with HCR.TWI set the WFI returns at once (the handler steps past it); a timer is armed so that, if it were NOT trapped, the WFI would still end and the count would show it
    let before = WFX_SEEN[crate::irq::core_id()].load(Ordering::SeqCst);
    let _ = hvc(HVC_FN_SET_TWI, 1);
    crate::irq::timer_start(freq, 5);
    #[allow(unsafe_code)]
    // SAFETY: wfi is a hint; trapped, it returns through the Hyp handler, untrapped it ends at the timer's pending interrupt (the CPSR I bit is set, so no interrupt is taken).
    unsafe {
        asm!("wfi", options(nomem, nostack));
    }
    crate::irq::timer_stop();
    let _ = hvc(HVC_FN_SET_TWI, 0);
    crate::irq::on_irq(1);
    report("A32-TEST hyp-traps-a-wfi-executed-at-pl1-when-hcr-twi-is-set (the Hyp handler saw it and stepped past it)", WFX_SEEN[crate::irq::core_id()].load(Ordering::SeqCst) == before + 1, &mut fails);
    fails
}
