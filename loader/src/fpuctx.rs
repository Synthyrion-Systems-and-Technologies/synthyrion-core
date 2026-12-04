// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **CTX-FPU-1: THE FPU/SSE HALF OF A RING-3 CONTEXT ON THE UEFI PATH** (lane DOMHOST-FPU, 2026-11-18).
//!
//! The defect (VALIDATOR-PARITY 2026-11-18, kernel finding): the domain host's `dom_enter` adopted a domain's stack and `iretq`d to DPL 3 with no FPU restore, and
//! nothing saved the file on the way out, so a domain received the previous domain's `xmm0`-`xmm15`, x87 stack, FCW and MXCSR. The gate scenes' task switch
//! (`synthyrion_hal::gate_resume`, the `sysretq` into ANOTHER task) had the same gap. The `kernel_legacy` (f9b0316c) and `synthyrion_hal` preemptive switch carry the file
//! with `fxsave64`/`fxrstor64`; this module is that mechanism for every ring-3 context switch in `boot_uefi`: one 512-byte FXSAVE image per context.
//!
//! **Why FXSAVE is the whole file here.** The image is the x87/SSE state (Intel SDM Vol. 1 §10.5.1). The AVX/AVX-512 state is reachable from CPL 3 only with
//! CR4.OSXSAVE set; the domain host's `fpu_establish` and `synthyrion_hal::fpu_enable` CLEAR it (the test server and QEMU firmware leave it clear: CR4 0x2668 / 0x628 measured), so a VEX/EVEX instruction is `#UD` at every
//! privilege level and the upper `ymm`/`zmm` halves and the mask registers cannot be written or read by any domain or task. The image therefore IS the whole
//! register file a ring-3 program can reach. The same choice as the VMM's `GuestAux` (OSXSAVE host-owned for every guest).
//!
//! The host itself is built soft-float (`x86_64-unknown-uefi`: no `sse` target feature), so ring-0 Rust between a save and a restore never touches these registers.

use core::cell::UnsafeCell;

/// One context's x87/SSE file as an FXSAVE64 image, with its `PRISTINE` value and the `fxsave64`/`fxrstor64` wrappers. Defined in `synthyrion_hal`, where this tree's
/// instruction wrappers live (as `write_cr0` / `read_cr4` do): an `asm!` block is outside the kernel-math census checker's model, so a wrapper in a file the census
/// measures standalone could only ever be a BLOCKED row (the Forge census gate returned exactly that, 2026-11-18). This module keeps the per-context table.
pub(crate) use synthyrion_hal::FxImage;

/// `N` context images in one static, shared between a scene's Rust and (for the domain host) its own assembly, which reads and writes them by address.
pub(crate) struct FxTable<const N: usize>(UnsafeCell<[FxImage; N]>);

// SAFETY: CLASS 4 (boot cell): one core. A table is touched only by its owner's ring-0 path -- the domain host's slice loop and its `dom_enter`/`dom_leave`, or one
// gate scene's hook -- and each of those runs with interrupts off and never overlaps itself, so no two accesses to one image are ever concurrent.
#[allow(unsafe_code)]
unsafe impl<const N: usize> Sync for FxTable<N> {}

impl<const N: usize> FxTable<N> {
    pub(crate) const fn new() -> Self {
        FxTable(UnsafeCell::new([FxImage::PRISTINE; N]))
    }

    /// The image of context `i`, or `None` for an index outside the table (a caller that gets `None` must not run that context: fail closed, never a guess).
    pub(crate) fn ptr(&self, i: usize) -> Option<*mut FxImage> {
        (i < N).then(|| self.0.get().cast::<FxImage>().wrapping_add(i))
    }

    fn with(&self, i: usize, f: impl FnOnce(&mut FxImage)) -> bool {
        let Some(p) = self.ptr(i) else { return false };
        // SAFETY: CLASS 4 (boot cell): `ptr` checked the index; the single-owner argument at the `Sync` impl means no other reference to this image is live.
        #[allow(unsafe_code)]
        f(unsafe { &mut *p });
        true
    }

    /// Context `i` starts (or restarts) with a clean file.
    pub(crate) fn reset(&self, i: usize) -> bool {
        self.with(i, |x| *x = FxImage::PRISTINE)
    }

    /// Context `i` is leaving the CPU: its live file goes into its image.
    #[cfg_attr(not(any(feature = "gate_scene", feature = "gate_table_scene")), allow(dead_code))] // the domain host saves and loads in its own assembly
    pub(crate) fn save(&self, i: usize) -> bool {
        self.with(i, |x| x.save())
    }

    /// Context `i` is about to run: its image becomes the live file.
    #[cfg_attr(not(any(feature = "gate_scene", feature = "gate_table_scene")), allow(dead_code))] // the domain host saves and loads in its own assembly
    pub(crate) fn load(&self, i: usize) -> bool {
        self.with(i, |x| x.load())
    }
}
