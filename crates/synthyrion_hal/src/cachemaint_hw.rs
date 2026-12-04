// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21 U4 (x86) and F21-G2 (AArch64): executing a cache-maintenance plan** -- the hardware edge under `synthyrion_vmm::cachemaint` (the pure plan: which lines, never outside the frame) and `microkernel`'s `frame_flush` / `frame_unify`
//! (the capability check and the range check). This file runs the instructions; it decides nothing.
//!
//! **WHAT IS AND IS NOT MEANINGFUL ON x86, stated once.** x86 keeps normal write-back memory COHERENT across cores and with the instruction cache, so a flush is never needed for correctness of ordinary
//! loads and stores, and the data cache is coherent with instruction fetch ("self-modifying code" needs only a serialising instruction). A flush is meaningful for exactly three things: (1) a TIMING-CHANNEL
//! defence (evicting a line a flush+reload or prime+probe observer could time), (2) an agent that does not snoop the caches (a non-coherent device, write-combining or uncached mappings) and (3) persistence
//! (a line that must reach persistent memory). `CLFLUSH` / `CLFLUSHOPT` write the line back if it is modified and invalidate it from EVERY level of the coherence domain; there is NO user-level
//! "invalidate without write-back" (`INVD` and `WBINVD` are privileged and global: a whole-cache operation is not a per-frame one, so it is NOT used here). `frame_unify` therefore executes a serialising
//! sequence (`MFENCE`, then `CPUID` leaf 0, the architectural serialising instruction) and flushes nothing: that is all x86 asks of "instruction cache unification". Whether a flush changed timing is
//! NOT measured here (a VM's cache is the host's); the scene proves the instructions execute and are bounded, not that a line left a cache.
//!
//! Safety contract of [`flush_lines`]: every line address in `[first, first + count * LINE)` must be mapped and readable in the CURRENT address space (a `CLFLUSH` of an unmapped address faults). The kernel
//! installs [`exec_plan`] only when it OWNS real memory identity-mapped by the boot image; the model arena (addresses that are not real) never gets an executor.

/// The cache line size the plan counts in (`synthyrion_vmm::cachemaint::LINE`).
pub const LINE: u64 = 64;

/// CPUID.7.0:EBX bit 23: `CLFLUSHOPT` (weakly ordered, faster, needs a fence).
pub const CPUID7_EBX_CLFLUSHOPT: u32 = 1 << 23;

/// Whether `CLFLUSHOPT` is available (otherwise `CLFLUSH`, which every x86-64 CPU has).
#[cfg(target_arch = "x86_64")]
pub fn clflushopt_supported() -> bool {
    crate::cpuid(7, 0).1 & CPUID7_EBX_CLFLUSHOPT != 0
}

/// Off x86 there is no `CLFLUSHOPT` (and no `cpuid`): false. Without this arm `synthyrion_hal` did not compile for aarch64, aarch32 or riscv64, so every unit that touched a non-x86 boot root was returned by the gate's compile check.
#[cfg(not(target_arch = "x86_64"))]
pub fn clflushopt_supported() -> bool {
    false
}

/// Flush `count` lines starting at the line-aligned address `first`; returns how many were flushed (`count`, or 0 off x86). Ends with `MFENCE`, so the flushes are ordered before whatever follows.
/// The caller bounds `count` (the kernel refuses a range above `MAX_FLUSH_LINES`).
#[cfg(target_arch = "x86_64")]
pub fn flush_lines(first: u64, count: u64) -> u64 {
    let opt = clflushopt_supported();
    let mut addr = first & !(LINE - 1);
    let mut done = 0u64;
    while done < count {
        if opt {
            // SAFETY: CLASS 6 (privileged-class instruction, ring 0): `addr` is a line of a frame the kernel owns, identity-mapped (see the module's safety contract); CPUID.7:EBX[23] was checked.
            #[allow(unsafe_code)]
            unsafe {
                core::arch::asm!("clflushopt [{}]", in(reg) addr, options(nostack, preserves_flags))
            }
        } else {
            // SAFETY: CLASS 6 (instruction): `addr` is a line of a frame the kernel owns, identity-mapped (module safety contract); CLFLUSH exists on every x86-64 CPU.
            #[allow(unsafe_code)]
            unsafe {
                core::arch::asm!("clflush [{}]", in(reg) addr, options(nostack, preserves_flags))
            }
        }
        addr = addr.wrapping_add(LINE);
        done = done.saturating_add(1);
    }
    fence();
    done
}

/// AArch64 (F21-G2): clean and invalidate every line of the plan's byte range to the Point of Coherency (`DC CIVAC`), then `DSB ISH`; returns `count` (the plan's lines) when the range was walked, 0 for a range
/// the walk refuses. The pure decision (which instruction, which line size, how many steps) is `synthyrion_vmm::armcache`.
#[cfg(target_arch = "aarch64")]
pub fn flush_lines(first: u64, count: u64) -> u64 {
    if a64_run_sequence(synthyrion_vmm::armcache::flush_sequence(), first, count) == 0 {
        return 0;
    }
    count
}

/// Neither x86 nor AArch64: nothing to run, no line is flushed.
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn flush_lines(_first: u64, _count: u64) -> u64 {
    0
}

/// `CTR_EL0` (readable at every exception level; EL0 too unless `SCTLR_EL1.UCT` traps it).
#[cfg(target_arch = "aarch64")]
pub fn ctr_el0() -> u64 {
    let v: u64;
    // SAFETY: CLASS 6 (system-register read): `CTR_EL0` has no side effects and touches no memory.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mrs {v}, ctr_el0", v = out(reg) v, options(nomem, nostack, preserves_flags))
    }
    v
}

/// Issue ONE cache-maintenance instruction at virtual address `addr` (no barrier). A fault (an unmapped address) is the caller's to expect: the instruction is translated like a store.
#[cfg(target_arch = "aarch64")]
pub fn a64_issue(insn: synthyrion_vmm::armcache::CacheInsn, addr: u64) {
    use synthyrion_vmm::armcache::CacheInsn;
    // SAFETY: CLASS 6 (privileged-class cache maintenance, EL1): the four forms clean and/or invalidate a line that the CALLER proved is inside a frame it owns (the kernel's plan refuses anything else); a clean loses no
    // data, and the one invalidating form (`DC CIVAC`) cleans first, so a dirty line is written back before it is dropped.
    #[allow(unsafe_code)]
    unsafe {
        match insn {
            CacheInsn::DcCvac => core::arch::asm!("dc cvac, {a}", a = in(reg) addr, options(nostack, preserves_flags)),
            CacheInsn::DcCivac => core::arch::asm!("dc civac, {a}", a = in(reg) addr, options(nostack, preserves_flags)),
            CacheInsn::DcCvau => core::arch::asm!("dc cvau, {a}", a = in(reg) addr, options(nostack, preserves_flags)),
            CacheInsn::IcIvau => core::arch::asm!("ic ivau, {a}", a = in(reg) addr, options(nostack, preserves_flags)),
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn a64_dsb() {
    // SAFETY: CLASS 6 (barrier): `DSB ISH` orders and completes the maintenance before it; it touches no register the compiler owns.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("dsb ish", options(nostack, preserves_flags))
    }
}

#[cfg(target_arch = "aarch64")]
fn a64_isb() {
    // SAFETY: CLASS 6 (barrier): `ISB` resynchronises the instruction stream after an instruction-cache invalidate.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("isb", options(nostack, preserves_flags))
    }
}

/// Run a maintenance `seq` over the plan's range `[first, first + count * LINE)` with the hardware line sizes from `CTR_EL0`; returns how many MAINTENANCE INSTRUCTIONS were issued (0 for a refused range). Each
/// walk steps by the line size of its own cache (`synthyrion_vmm::armcache::line_for`). The scene counts this against an independent computation. `plant_a64_cache_walk_short` stops every walk one line early.
#[cfg(target_arch = "aarch64")]
pub fn a64_run_sequence(seq: &[synthyrion_vmm::armcache::Step], first: u64, count: u64) -> u64 {
    use synthyrion_vmm::armcache::{line_for, walk, Step};
    let ctr = ctr_el0();
    let mut issued = 0u64;
    for s in seq {
        match *s {
            Step::Walk(insn) => {
                let line = line_for(insn, ctr);
                let Some((start, steps)) = walk(first, count, line) else { return 0 };
                #[cfg(feature = "plant_a64_cache_walk_short")]
                let steps = steps.saturating_sub(1);
                let mut i = 0u64;
                while i < steps {
                    // `start + i * line` cannot overflow: `walk` checked the end of the range
                    a64_issue(insn, start.wrapping_add(i.wrapping_mul(line)));
                    i = i.wrapping_add(1); // bounded by `steps`, which `walk` derived from a checked range
                }
                issued = issued.wrapping_add(steps);
            }
            Step::Dsb => a64_dsb(),
            Step::Isb => a64_isb(),
        }
    }
    issued
}

/// `MFENCE` then `CPUID` leaf 0 (serialising): all earlier loads, stores and flushes are complete before anything later starts, and the instruction stream is serialised.
#[cfg(target_arch = "x86_64")]
pub fn serialize() {
    fence();
    let _ = crate::cpuid(0, 0);
}

#[cfg(not(target_arch = "x86_64"))]
pub fn serialize() {
    #[cfg(target_arch = "aarch64")]
    {
        a64_dsb();
        a64_isb();
    }
}

#[cfg(target_arch = "x86_64")]
fn fence() {
    // SAFETY: CLASS 6 (instruction): `MFENCE` touches no memory and no register the compiler owns.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mfence", options(nostack, preserves_flags))
    }
}

/// The executor the kernel calls (`microkernel::CacheExec`): flush the plan's lines, or serialise for `unify`. Returns the number of lines flushed.
pub fn exec_plan(first: u64, count: u64, unify: bool) -> u64 {
    if unify {
        // AArch64: the unification sequence over the range (`DC CVAU`, `DSB`, `IC IVAU`, `DSB`, `ISB`); x86: a serialising sequence, no flush (see the module header)
        #[cfg(target_arch = "aarch64")]
        {
            let _ = a64_run_sequence(synthyrion_vmm::armcache::unify_sequence(), first, count);
            return 0;
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            serialize();
            0
        }
    } else {
        flush_lines(first, count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The instructions EXECUTE on this CPU (host test, real memory: a 64-byte-aligned buffer): the line walk flushes exactly the lines asked, the data is intact after a write-back flush, and a unify
    /// flushes nothing. Evidence strength: host CPU (not a VM, not the kernel's own memory).
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn the_line_walk_runs_on_real_memory_and_keeps_the_data() {
        #[repr(align(64))]
        struct Buf([u8; 64 * 8]);
        let mut b = Buf([0; 64 * 8]);
        for (i, x) in b.0.iter_mut().enumerate() {
            *x = (i % 251) as u8;
        }
        let first = b.0.as_ptr() as u64;
        assert_eq!(first % LINE, 0);
        assert_eq!(flush_lines(first, 8), 8, "all 8 lines flushed");
        assert_eq!(flush_lines(first, 0), 0, "an empty plan flushes nothing");
        assert_eq!(exec_plan(first, 8, false), 8);
        assert_eq!(exec_plan(first, 8, true), 0, "a unify serialises and flushes no line");
        for (i, x) in b.0.iter().enumerate() {
            assert_eq!(*x, (i % 251) as u8, "write-back flush loses no data");
        }
    }
}
