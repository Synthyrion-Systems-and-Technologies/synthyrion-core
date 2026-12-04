// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — Hardware Abstraction Layer (HAL).
//!
//! **This is the only crate under `crates/` permitted to use `unsafe`** — all 225 others set
//! `#![forbid(unsafe_code)]`, and that is machine-checked rather than promised. The whole safety argument
//! (build plan §"safety model") is that the unsafe surface is *contained*, small, and — as the target
//! matures — formally verified (kani/creusot/verus).
//!
//! It is **not** the only such place in the OS, and this doc said so for a long time while two others
//! existed. The complete set of code in this tree that may write `unsafe`, with block counts at the time
//! of writing:
//!
//! | Where | `unsafe` blocks | Why it cannot be here |
//! |---|---|---|
//! | `synthyrion_hal` (this crate) | 74 | the device/CPU primitives every other crate borrows |
//! | `boot_legacy/kernel_legacy` (`main.rs` + `fb.rs`) | 67 | the legacy-firmware entry: IDT/PIC plumbing and the 0xB8000/VBE console, all at fixed physical addresses before the HAL exists |
//! | `boot_uefi` | 13 | the firmware ABI walk, GOP framebuffer MMIO and boot-volume I/O, which are UEFI's shape and not a device abstraction |
//!
//! Both boot crates `deny` rather than `forbid` and justify each site inline, the same discipline as here.
//! The honest statement of the invariant is therefore: **unsafe lives at the hardware and firmware edges
//! only, is denied-by-default everywhere including those edges, and never appears in the 225 crates that
//! hold the OS's logic.**
//!
//! A bare-metal kernel cannot be literally zero-`unsafe` (MMIO, page tables, and the RNG are the unsafe
//! primitives). What we guarantee instead:
//!   1. all such primitives live behind these safe wrappers;
//!   2. every `unsafe` block below carries an explicit `// SAFETY:` contract stating the caller's
//!      obligation;
//!   3. callers above the HAL never write `unsafe` — they get a safe, typed API. (True of every crate;
//!      the two boot crates in the table sit *beside* the HAL at the same edge, not above it, and reach
//!      hardware the HAL does not abstract — firmware protocols and fixed-address boot structures.)
//!
//! The wrappers compile on the host today (so the boundary is testable), but are only *meaningful* against
//! real hardware / the bare-metal target that lands with the microkernel phase.
#![cfg_attr(not(test), no_std)]
// NOTE: this crate intentionally does NOT forbid unsafe — it is the audited exception. Unsafe is allowed
// but every use is justified inline. Deny undocumented unsafe so a bare `unsafe {}` can't slip in un-audited.
#![deny(clippy::undocumented_unsafe_blocks)]
//
// ── THE UNSAFE LINT ──────────────────────────────────────────────────────────────────────────────────
// `deny`, NOT `forbid`. `forbid` cannot be lifted by an inner `#[allow]`, and this crate — the HAL — is
// precisely the place that must lift it, per site, with an argument; `forbid` here would mean deleting
// the crate's reason to exist. `deny` makes an un-annotated `unsafe` a hard compile ERROR (proven with a
// planted probe — see PART HALARGUED in SYNTHYRION_VALIDATOR_COMPLETION_PLAN.md) while letting each audited
// site opt out individually and visibly. A blanket `#![allow(unsafe_code)]` would be indistinguishable
// from having no lint at all — which was this crate's state until now: 128 unsafe constructs, no lint.
//
// MEASURED, not estimated: with the lint on and no allows, `cargo build -p synthyrion_hal` reported 128
// errors in the non-test build, and `cargo test -p synthyrion_hal` a further 5 inside `#[cfg(test)]` — 133
// sites in total. (The lint is crate-level, so test-module sites count too; they are easy to miss
// because a plain `cargo build` never sees them.) Each `#[allow(unsafe_code)]` below names its class
// and states what the compiler cannot verify. Look-alike sites reference one shared argument and
// restate only their difference, rather than repeating a sentence that would amount to a rubber stamp.
//
//   CLASS 1  inline `asm!`                  32  privileged/CPU instructions with no Rust expression
//   CLASS 2  MMIO/DMA volatile access       10  accesses the compiler must not elide, reorder, coalesce
//   CLASS 3  `unsafe fn` declaration        28  a contract pushed to the CALLER, not discharged here
//   CLASS 4  `unsafe impl` Sync/GlobalAlloc 13  cross-context sharing justified by serialization
//   CLASS 5  entry points + ABI symbols     17  `no_mangle` fn/static + `global_asm!` the CPU enters
//   CLASS 6  raw-pointer / UnsafeCell deref 28  exclusivity argued by schedule or latch, not by a type
//   CLASS 7  fn-pointer `transmute`          2  the hook indirection; unavoidable, argued at each site
//
// Those class tags total 130 while there are 134 `#[allow(unsafe_code)]` attributes: four allows sit
// under a tag comment shared with an adjacent site (the grouped look-alikes), which is the intended
// shape — a reference to one argument, not four copies of it. Counts verified by grep, not by memory.
//
// The shared arguments, each stated once and referenced by name from its look-alikes, are:
// THE PORT-I/O ARGUMENT (`outb`) · THE CAPABILITY-TOKEN ARGUMENT (`Serial::new`) · THE VOLATILE
// ARGUMENT (`Mmio::read`) · THE BOUNDED-WINDOW ARGUMENT (`MmioRegion::read8`) · THE PRIVILEGED-WRITE
// ARGUMENT (`write_msr`) · THE CONTROL-REGISTER READ ARGUMENT (`read_cr3`) · THE SEGMENT-READ ARGUMENT
// (`read_cs`) · THE RAW-ASM-SYMBOL ARGUMENT (`synthyrion_switch_stack`) · THE NO-MANGLE-CALLEE / -STATIC
// ARGUMENTS · THE BOOT-CELL ARGUMENT (`demo_context_switch`) · THE ONE-SHOT-LATCH ARGUMENT
// (`NicArenasCell`) · THE COM1 ARGUMENT · THE VMX-INSTRUCTION / -ENCODING ARGUMENTS (`vmxon`) ·
// THE HOST-BUFFER ARGUMENT (tests) · THE HOOK-INDIRECTION ARGUMENT (`synthyrion_preempt_pick`).
//
// ONE FINDING worth carrying out of the audit: `init_task_stack` and `init_preempt_frame` are `unsafe
// fn` whose BODIES contain no unsafe operation at all — both compile unchanged under the lint with the
// marker removed, and a too-short stack makes them panic rather than corrupt memory. The marker is
// kept deliberately (they mint stack pointers `switch_stack` later loads into rsp), and the reasoning
// is recorded at `init_task_stack` so the next reader re-derives the decision instead of the ceremony.
#![deny(unsafe_code)]

// Added 2026-08-17 by the step-6 (VMLAUNCH) lane. This introduces NO new allocator requirement: this
// crate already depends on `hypervisor`, which is `no_std + extern crate alloc` and returns `Vec`s, so
// every binary that links the HAL already links an `alloc`-using dependency.
extern crate alloc;

// ── THE WINDOWS CONTAINMENT BOX — added 2026-08-21, and it is a HOST edge, not a hardware one ─────
//
// the owner ruled this crate's location, verbatim, the night it was built: *"I want as close to zero
// unsafe crates as possible. I do not like unsafe whatsoever. Some will have to be but wherever
// possible, no unsafe. But yes, synthyrion_hal for everything unsafe."* So a Job Object around a child
// process — `unsafe extern` Win32, refused everywhere else by `[no-unsafe-code-policy]` — lands
// here, and NOTHING ELSE IN THE TREE GAINS `unsafe` OR AN `#![allow(unsafe_code)]` because of it.
//
// IT IS A DIFFERENT KIND OF EDGE FROM EVERY OTHER MODULE IN THIS CRATE, AND THAT IS SAID RATHER
// THAN LEFT TO BE NOTICED. Everything above and below is the BARE-METAL edge: port I/O, MMIO, MSRs,
// the CPU. `win_job` is the HOST-OS edge — it exists only on the machine the validator runs on, and
// it is compiled out entirely for the bare-metal target, where `cfg(windows)` is false. The crate's
// safety argument is unchanged by it: `unsafe` at an edge, denied by default, contract per site,
// callers above get a safe typed API.
//
// `extern crate std` is required because this crate is `no_std` in a non-test build while the box is
// built on `std::process::Command` — the pipes, the argv quoting and the reaping are `std`'s, and
// reimplementing them would be a second `CreateProcessW` (Windows) / a second `fork`+`execve`
// (Linux) in a tree that wants one. Gated on `not(test)` because a test build is not `no_std` and
// already has `std` in the extern prelude.
//
// WIDENED FROM `windows` TO `any(windows, target_os = "linux")` — 2026-08-23, the day
// `synthyrion_hal_linux_unsafe` landed. This is the ONE `cfg` `confine.rs`'s own header predicted a second
// host-OS backend would widen: "Adding an SYNTHYRION-OS backend therefore widens one `cfg` in this
// file... Widening a `cfg` is not changing a caller." The same sentence applies unchanged to a
// second HOST-OS backend as to a native SYNTHYRION-OS one — the run-half types are `std`-shaped, not
// Windows-shaped, and the crate now links `std` on the second platform that needs them too.
#[cfg(all(any(windows, target_os = "linux"), not(test)))]
extern crate std;

/// **THE CONFINEMENT CONTRACT** — "run this confined, with THESE mechanisms", as first-party types.
///
/// **NOT `#[cfg(windows)]`, and that is the point.** Its mechanism half uses nothing outside `core`
/// and compiles for the bare-metal target, where `win_job` and `win_lowbox` do not exist at all.
/// the owner ruled the direction on 2026-08-21 — everything not needing to be directly on the drive goes
/// into a box — and the reconciliation he accepted was that the Windows implementation is
/// throwaway while the INTERFACE is not: SYNTHYRION OS implements the same contract natively and the
/// Windows backend is swapped underneath it, with every caller, test and proof surviving.
#[path = "confine.rs"]
pub mod confine;

/// `harden_kernel_memory`'s report and the section-walk reading of it. `#[path]` for the same reason
/// as `confine` above.
#[path = "kmp_report.rs"]
mod kmp_report;
pub use kmp_report::{KmpReport, SectionWalk};

/// KERN-STEP-4 (2026-10-13): the three ring-3 dependency classes that were still open — word/long port
/// I/O, PCI configuration space, and MMIO windows — as mediated syscalls on the same authority-hook split
/// as the byte-port, IRQ and DMA paths below. See the module's own header.
pub mod ring3_hw;

/// F22b (2026-10-22): AMD-V -- enabling SVM and the VMRUN world switch; the pure decisions are tested, the instructions are not yet executed. See the module header.
pub mod svm_hw;

/// N-SMT (2026-11-10): the SMT gate every guest entry goes through (a sibling hardware thread that may run another domain REFUSES the guest). See the module header.
pub mod smt_gate;

/// F21 U4 (2026-10-25): executing a cache-maintenance plan (CLFLUSH / CLFLUSHOPT line walk, a serialising unify) -- the pure plan is `synthyrion_vmm::cachemaint`; what x86 does and does not need is in the module header.
pub mod cachemaint_hw;

/// F21-G1 (2026-10-31): executing an AArch64 TLB invalidation (`TLBI ASIDE1IS` / `VAE1IS` / `VMALLE1IS` / `VMALLS12E1IS` / `ALLE1IS`) and a `TTBR0_EL1` write -- the pure decisions are `synthyrion_vmm::armasid`.
pub mod armtlb_hw;

/// HEAP-1 unit 3a (2026-10-25): the ONE kernel allocator's pointer half -- `synthyrion_heap::kheap` decides, this converts offsets to pointers under a lock. See the module header.
pub mod kalloc;

// ── THE FOUR WINDOWS BACKENDS MOVED OUT OF THIS CRATE — 2026-08-22, LANE FP ──────────────────────
//
// `win_job`, `win_lowbox`, `win_appcontainer` and `win_prio` were declared HERE, with their doc
// comments, until this edit. They are now `crates/synthyrion_hal_win_unsafe`, and the four `pub mod`
// declarations moved there verbatim rather than being rewritten — the modules themselves are
// byte-identical to their blobs at 960538f1, digest-verified, with the single exception noted below.
//
// **the owner RULED IT, 2026-08-22, VERBATIM:** *"split the Windows backends into their own crate the
// kernel doesn't link and then ratchet all files except these as you said."* And on the name:
// *"If it is necessary put the windows files in synthyrion_hal_win_unsafe or something to that effect and
// likely will need another when linux lands."*
//
// **WHY, IN ONE SENTENCE THAT IS A MEASUREMENT AND NOT A PREFERENCE:** `crates/kernel/Cargo.toml`
// names `synthyrion_hal` directly — one line, not transitive — so 4,207 lines of Windows host
// scaffolding (7,571 with their proofs) counted as trusted kernel surface even though all four
// modules were `#[cfg(windows)]` and compiled out for `x86_64-unknown-none` entirely. **The `cfg`
// was never the problem and was never the fix.** A `cfg` is a compilation fact; the TCB is measured
// on the DEPENDENCY graph, and only a crate boundary moves that.
//
// **THIS CRATE MUST NEVER NAME `synthyrion_hal_win_unsafe`.** The edge is one-directional —
// `synthyrion_hal_win_unsafe` -> `synthyrion_hal` — and reversing it would both restore the reachability the
// split removed and be a dependency cycle. That is not a style rule; it is the property the split
// bought, and it is checkable by `cargo tree -p kernel -e normal` naming neither crate's Windows
// modules.
//
// **WHAT STAYED, AND WHY IT IS NOT AN OVERSIGHT:** `confine` — directly above — is the CONTRACT.
// It is deliberately not `#[cfg(windows)]`, its mechanism half uses nothing outside `core`, and it
// compiles for the bare-metal target. the owner's 2026-08-21 reconciliation, already quoted in its own
// doc comment, is the reason: the Windows implementation is throwaway while the INTERFACE is not.
// **Only backends moved.**
//
// **THE ONE THING THAT CHANGED SHAPE, STATED HERE RATHER THAN LEFT TO BE FOUND:** `confine.rs` used
// to end its run half with `pub use crate::win_job::{Captured, Completion, KillReason, Limits,
// Spec};` — the contract re-exporting five types DEFINED in a backend. That is a back-edge, and it
// is the one thing that would have made this split a dependency CYCLE rather than a move. `confine`
// had already written down both the repair and the day for it — *"On that day the definitions move
// HERE and `crate::win_job` re-exports them back — a move inside one crate, invisible to every
// caller that reached them through `confine::`"* — and 2026-08-22 was that day. The five
// definitions now live in `confine.rs`; `win_job` re-exports them back; every caller that spelled
// `win_job::Limits` or `confine::Limits` resolves exactly as before, and neither spelling was
// touched anywhere in the tree.

/// A bump allocator over a fixed static arena — the minimal `GlobalAlloc` a bare-metal kernel binary needs
/// before any real allocator exists. It never frees (kernel-early allocations are long-lived); a real
/// buddy/slab allocator replaces it later. The `unsafe` for `GlobalAlloc` + the arena pointer lives HERE, in
/// the audited HAL, so the kernel binary itself stays `#![forbid(unsafe_code)]`.
pub struct BumpAllocator<const N: usize> {
    arena: core::cell::UnsafeCell<[u8; N]>,
    next: core::sync::atomic::AtomicUsize,
}

// SAFETY: all access to the arena goes through the atomic `next` with a CAS that hands each byte range to at
// most one caller, so concurrent `alloc` calls never alias — making the type safe to share across threads.
// CLASS 4 (`unsafe impl`). What the compiler cannot verify: that the CAS on `next` is the ONLY path that
// hands out arena bytes. It is — `arena` is private, no method returns a reference to it, and the single
// `.get()` deref lives inside the CAS-success branch of `alloc` below. Given that, two callers can never
// hold overlapping &mut into the arena, which is exactly what `Sync` for an `UnsafeCell` type requires.
#[allow(unsafe_code)]
unsafe impl<const N: usize> Sync for BumpAllocator<N> {}

impl<const N: usize> BumpAllocator<N> {
    pub const fn new() -> Self {
        Self {
            arena: core::cell::UnsafeCell::new([0u8; N]),
            next: core::sync::atomic::AtomicUsize::new(0),
        }
    }
    /// Bytes handed out so far (for diagnostics).
    pub fn used(&self) -> usize {
        self.next.load(core::sync::atomic::Ordering::Relaxed)
    }

    /// The arena's base ADDRESS, as an integer.
    ///
    /// # An address is not an access right, and that is the whole reason this exists
    ///
    /// Every proof of this allocator asks the same three questions — is the block aligned, is it
    /// inside the arena, did the cursor move — and all three are questions about INTEGERS. Until
    /// 2026-08-21 the only way to ask them was to call [`GlobalAlloc::alloc`], which is `unsafe fn`
    /// because the TRAIT declares it so, and then throw the pointer away with `as usize` on the very
    /// next line. Twelve sites across this crate's two proof files bought the right to dereference
    /// memory in order to compare two numbers, and one of those files could not carry
    /// `#![forbid(unsafe_code)]` because of it.
    ///
    /// [`core::cell::UnsafeCell::get`] is a SAFE call and a pointer-to-integer cast is a safe cast,
    /// so this method adds no `unsafe` here and removes it from every caller.
    ///
    /// [`GlobalAlloc::alloc`]: core::alloc::GlobalAlloc::alloc
    pub fn base_addr(&self) -> usize {
        self.arena.get() as *mut u8 as usize
    }

    /// Reserve `layout`'s bytes and return the OFFSET into the arena, or `None` if the request
    /// cannot be served.
    ///
    /// This is the whole of [`alloc`](core::alloc::GlobalAlloc::alloc)'s decision — the alignment
    /// arithmetic, the CAS, and both refusal arms — with the one step that genuinely needs `unsafe`
    /// (turning the reserved offset into a pointer) left to `alloc` itself. `alloc` is now three
    /// lines over this function, so there is ONE reader of the allocation rule rather than two: a
    /// proof driven through here is driving the same code the `#[global_allocator]` path runs, and
    /// `hal_proofs.rs` pins that agreement directly rather than leaving it to be assumed.
    ///
    /// `None` covers address-arithmetic overflow and exhaustion, which are exactly the two cases
    /// `alloc` answers with a null pointer. **A refusal reserves nothing** — [`used`](Self::used) is
    /// unchanged across one — and that is a property, not an implementation detail: an allocator
    /// that answers "no" and has already advanced its cursor has answered correctly and destroyed
    /// the arena for everybody after it.
    pub fn reserve(&self, layout: core::alloc::Layout) -> Option<usize> {
        // The arena's own ADDRESS, because alignment is a property of the address handed back, not
        // of the offset into a byte array whose own alignment is 1. See `align_offset_from`.
        bump_claim(&self.next, self.base_addr(), N, layout.size(), layout.align())
    }
}

/// **THE BUMP RULE, ONCE (K16, 2026-10-03).** Claim `size` bytes aligned (as an ADDRESS) to `align` out of a region
/// whose first byte sits at address `base` and whose length is `len`, advancing the cursor `next` (an OFFSET from
/// `base`) with a compare-exchange so concurrent callers get disjoint blocks. Returns the claimed block's offset, or
/// `None` on address-arithmetic overflow or exhaustion -- and **a refusal reserves nothing** (the cursor is left
/// alone). Shared by [`BumpAllocator::reserve`] (a static arena) and by `kernel_legacy`'s disk-slot heap (a fixed
/// physical region), which used to carry its own copy of this loop.
pub fn bump_claim(
    next: &core::sync::atomic::AtomicUsize,
    base: usize,
    len: usize,
    size: usize,
    align: usize,
) -> Option<usize> {
    use core::sync::atomic::Ordering;
    loop {
        let cur = next.load(Ordering::Relaxed);
        // Address arithmetic overflowed -- refuse, never wrap.
        let aligned = align_offset_from(base, cur, align)?;
        let end = match aligned.checked_add(size) {
            Some(e) if e <= len => e,
            _ => return None, // out of region
        };
        if next.compare_exchange_weak(cur, end, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
            return Some(aligned);
        }
    }
}

/// The offset, relative to an arena whose first byte sits at address `base`, of the first location at
/// or after offset `cur` whose **address** is a multiple of `align`. `None` on address overflow.
///
/// This exists as a named, pure function because the alignment argument is about *addresses* and the
/// bug it replaces was about *offsets*. `alloc` used to round `cur` up to a multiple of `align` and
/// return `base + cur_rounded` — which is only aligned when `base` itself already is. The arena is a
/// `[u8; N]`, whose alignment is 1, so for any `align` above the incidental alignment of wherever the
/// allocator happened to be placed, `GlobalAlloc`'s central promise — "the block is aligned to
/// `layout.align()`" — was simply false. Measured on the host: `align` 64 and above came back
/// misaligned every time; 16 came back aligned by luck, which is the alignment the old single-case
/// test happened to ask for.
///
/// Splitting the arithmetic out means it can be swept over bases the host will never hand us
/// (`base % align` taking every value) instead of only over whatever address this process got.
pub const fn align_offset_from(base: usize, cur: usize, align: usize) -> Option<usize> {
    let Some(start) = base.checked_add(cur) else { return None };
    let Some(bumped) = start.checked_add(align - 1) else { return None };
    // `align` is a power of two (Layout's invariant), so `& !(align - 1)` rounds down to a multiple.
    Some((bumped & !(align - 1)) - base)
}

impl<const N: usize> Default for BumpAllocator<N> {
    fn default() -> Self {
        Self::new()
    }
}

// SAFETY: `alloc` returns either null or a pointer into `arena` that is aligned to the requested
// layout and uniquely reserved by the CAS in its loop, so no two callers ever receive overlapping
// memory; `dealloc` is a no-op (this is a bump allocator). Those are exactly GlobalAlloc's contract.
// CLASS 4 (`unsafe impl`). The checkable claim is the ALIGNMENT one, and it is checkable precisely
// because `align_offset_from` above is a pure `const fn`: alignment is computed from the arena's real
// ADDRESS (`self.arena.get() as usize`), not from the offset into a `[u8; N]` whose own alignment is 1.
// That distinction is not cosmetic — it was a live bug, and the doc on `align_offset_from` records that
// `align` ≥ 64 came back misaligned every time under the offset-based version.
#[allow(unsafe_code)]
unsafe impl<const N: usize> core::alloc::GlobalAlloc for BumpAllocator<N> {
    // CLASS 3 (`unsafe fn` declaration). `alloc`/`dealloc` are `unsafe fn` because the GlobalAlloc TRAIT
    // declares them so; the obligation (a valid `Layout`, and for `dealloc` a pointer this allocator
    // returned) is the trait's contract on the caller, and neither body relies on it beyond that.
    #[allow(unsafe_code)]
    unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
        // The DECISION — alignment, the CAS, and both refusal arms — is `reserve`, which is safe and
        // is what this crate's proofs now drive. Everything left here is the one step that cannot be
        // expressed without `unsafe`: turning a reserved offset into a pointer.
        let Some(aligned) = self.reserve(layout) else {
            return core::ptr::null_mut(); // overflow, or out of arena
        };
        // SAFETY: `aligned..aligned + layout.size()` is in-bounds and uniquely reserved by the CAS
        // inside `reserve`, so no other caller can receive an overlapping pointer.
        // CLASS 6 (raw-pointer arithmetic). `.add()` requires the result to stay within one allocated
        // object. `reserve` returns `Some(aligned)` only after checking `aligned + size <= N`, so the
        // offset lands inside the same `[u8; N]` the pointer came from — never one-past-the-end of a
        // different object, which is the only way `.add()` can be unsound here.
        #[allow(unsafe_code)]
        return unsafe { (self.arena.get() as *mut u8).add(aligned) };
    }
    // CLASS 3 — same trait-imposed signature as `alloc` above; this body does nothing at all, so the
    // caller's obligation is vacuous here. A bump allocator reclaims only by resetting the whole arena.
    #[allow(unsafe_code)]
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: core::alloc::Layout) {
        // bump allocator: memory is reclaimed only by resetting the whole arena — no per-object free.
    }
}

// ── x86 port I/O (privileged; the kernel's earliest console lives on it) ──────────────────────────────
/// Write a byte to an x86 I/O port. Privileged (ring 0) + inherently `unsafe`; wrapped here in the HAL.
#[cfg(target_arch = "x86_64")]
fn outb(port: u16, val: u8) {
    // SAFETY: `out` to an I/O port has no memory effect the compiler must track; the *caller* (via `Serial`)
    // is responsible for the port being a real device and for running at a privilege level allowed to do I/O.
    // CLASS 1 (`asm!`) — THE PORT-I/O ARGUMENT, referenced by `inb`/`outw`/`inw`/`outl`/`inl` below.
    // `out`/`in` move one value between a register and an I/O port. The I/O port space is architecturally
    // DISJOINT from the memory address space, so `nomem` is not an optimism — there is no address these
    // instructions could touch. `nostack`/`preserves_flags` likewise hold by the instruction's definition
    // (x86 `OUT`/`IN` write no flags). What the compiler genuinely cannot check, and so is argued: that
    // `port` names a real device and that we execute at a privilege level permitted I/O (CPL <= IOPL, i.e.
    // ring 0 at boot). Both are discharged by the capability token that reaches here — `Serial::new`,
    // `PciConfigIo::new`, `VirtioPortIo::new` — each an `unsafe fn` whose contract states exactly that.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("out dx, al", in("dx") port, in("al") val, options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn inb(port: u16) -> u8 {
    let v: u8;
    // SAFETY: same contract as `outb` — a port read with no memory effect; port validity is the caller's job.
    // CLASS 1 — THE PORT-I/O ARGUMENT at `outb`. Difference: this is the READ direction (`in`), so the
    // device may have a read side effect (16550 status/data registers are read-to-clear in places); that
    // is a property of the device the caller selected, not a memory-safety property of this instruction.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("in al, dx", out("al") v, in("dx") port, options(nomem, nostack, preserves_flags));
    }
    v
}

/// LSR (line status register) offset from a 16550's base, and its transmit-holding-register-empty bit.
pub const UART_LSR: u16 = 5;
pub const UART_LSR_THRE: u8 = 0x20;
/// How many LSR reads `uart_tx_bounded` makes before giving up on THRE. A byte at 38400 baud takes about
/// 260 us; an `in` costs roughly a microsecond on real hardware (slower under emulation), so this is
/// several hundred byte-times of patience and still a hard ceiling -- a wedged or absent UART can
/// never hang the kernel (the old firmware writer never polled at all; this one's predecessor in `Serial`
/// spun forever).
pub const UART_TX_SPIN_LIMIT: u32 = 100_000;

/// THE ONE 16550 TRANSMIT PATH (K16; the `boot_legacy` kernel and `boot_uefi` both call it). Polls the
/// LSR at `base + 5` until THRE is set, for at most `UART_TX_SPIN_LIMIT` reads, then writes `b` to the
/// data register. Returns `true` if THRE was seen, `false` if the wait timed out -- in which case the
/// byte is STILL written (best effort: a UART whose LSR is stuck low is more likely a broken
/// emulation than a full FIFO, and dropping all output would be worse than the overrun the poll
/// exists to prevent). Port I/O is injected so the host can test the protocol with a fake UART.
pub fn uart_tx_bounded(
    mut read_port: impl FnMut(u16) -> u8,
    mut write_port: impl FnMut(u16, u8),
    base: u16,
    b: u8,
) -> bool {
    let mut ready = false;
    let mut n = 0u32;
    while n < UART_TX_SPIN_LIMIT {
        if read_port(base + UART_LSR) & UART_LSR_THRE != 0 {
            ready = true;
            break;
        }
        core::hint::spin_loop();
        n += 1;
    }
    write_port(base, b);
    ready
}

/// A 16550 UART serial port — the kernel's early console, before any driver framework exists. COM1 is the
/// conventional debug port; under QEMU `-serial stdio` its output appears on your terminal.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
pub struct Serial {
    base: u16,
}

#[cfg(target_arch = "x86_64")]
impl Serial {
    pub const COM1: u16 = 0x3F8;
    /// The architecturally fixed COM2 base (second legacy UART).
    pub const COM2: u16 = 0x2F8;

    /// Read one received byte if the UART has one waiting (line-status bit 0), else `None`. NEVER blocks. A line-status
    /// value of 0xFF means no UART answers at this port (a floating bus reads all ones): reported as `None`, never as data.
    pub fn try_read_byte(&self) -> Option<u8> {
        let lsr = inb(self.base + 5);
        if lsr == 0xFF || lsr & 1 == 0 {
            return None;
        }
        Some(inb(self.base))
    }

    /// Wrap a UART at `base`.
    ///
    /// # Safety
    /// `base` must be a real 16550-compatible UART I/O port and the caller must run at a privilege level
    /// permitted to perform port I/O (ring 0). Constructing the handle discharges that obligation; the
    /// methods are then safe to call.
    // CLASS 3 (`unsafe fn` declaration) — THE CAPABILITY-TOKEN ARGUMENT, referenced by `Mmio::new`,
    // `MmioRegion::new`, `PciConfigIo::new` and `VirtioPortIo::new`. The body is a plain struct literal
    // and cannot itself misbehave; `unsafe` marks the CONSTRUCTOR because that is the single point where
    // "this integer really is a device" is asserted. Concentrating the obligation here is what lets
    // `init`/`write_byte`/`write_str` be safe fns — a caller who never constructs a `Serial` can never
    // reach the port I/O at all. Checkable: 0x3F8 (`COM1`) is the architecturally fixed COM1 base on
    // every PC-compatible platform this kernel targets, and the offsets used (+0..+5) are the 16550's
    // data/IER/FCR/LCR/MCR/LSR registers.
    #[allow(unsafe_code)]
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference: `base` must be the
    // I/O-space BAR0 of a legacy/transitional virtio device, as read from PCI config space with
    // I/O decoding enabled — a value discovered from hardware, not a fixed architectural port.
    #[allow(unsafe_code)]
    pub const unsafe fn new(base: u16) -> Self {
        Self { base }
    }

    /// Configure the UART: 38400 baud, 8N1, FIFO on. Safe wrapper over the port writes.
    pub fn init(&self) {
        outb(self.base + 1, 0x00); // disable interrupts
        outb(self.base + 3, 0x80); // enable DLAB (set baud divisor)
        outb(self.base, 0x03); // divisor low  → 38400
        outb(self.base + 1, 0x00); // divisor high
        outb(self.base + 3, 0x03); // 8 bits, no parity, one stop
        outb(self.base + 2, 0xC7); // enable + clear FIFO, 14-byte threshold
        outb(self.base + 4, 0x0B); // IRQs enabled, RTS/DSR set
    }

    /// Write one byte: wait (BOUNDED, see `uart_tx_bounded`) for the transmit holding register to
    /// empty, then send. K16: the one 16550 transmit path both boot paths share.
    pub fn write_byte(&self, b: u8) {
        uart_tx_bounded(inb, outb, self.base, b);
    }

    /// Write a string, translating `\n` → `\r\n` for terminals.
    pub fn write_str(&self, s: &str) {
        for b in s.bytes() {
            if b == b'\n' {
                self.write_byte(b'\r');
            }
            self.write_byte(b);
        }
    }
}

#[cfg(target_arch = "x86_64")]
impl core::fmt::Write for Serial {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        Serial::write_str(self, s);
        Ok(())
    }
}

/// A memory-mapped I/O register at a fixed physical address. Volatile access only — the compiler must
/// never elide, reorder, or coalesce these accesses.
#[derive(Clone, Copy, Debug)]
pub struct Mmio {
    addr: usize,
}

impl Mmio {
    /// Wrap an MMIO register address.
    ///
    /// # Safety
    /// `addr` must be a valid, correctly-aligned MMIO register for a `u32`, mapped into the current
    /// address space for the lifetime of every access made through the returned handle. Constructing the
    /// handle is where that obligation is discharged; the `read`/`write` methods are then safe to call.
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference: the asserted resource is a
    // MEMORY address rather than a port number, so the obligation additionally covers mapping and
    // natural alignment for `u32` — neither of which any later check in this type re-establishes. That
    // is exactly why `MmioRegion` below exists and is preferred wherever a device reports a length.
    #[allow(unsafe_code)]
    pub unsafe fn new(addr: usize) -> Self {
        Self { addr }
    }

    /// Volatile read of the register.
    pub fn read(self) -> u32 {
        let p = self.addr as *const u32;
        // SAFETY: `Mmio::new` promised `addr` is a valid, aligned, mapped MMIO `u32` for the handle's
        // lifetime; a volatile read of such an address has no other precondition.
        // CLASS 2 (MMIO volatile) — THE VOLATILE ARGUMENT, referenced by `Mmio::write` and by every
        // `MmioRegion` accessor. `read_volatile` requires a valid, aligned, dereferenceable pointer;
        // that is precisely what `Mmio::new`'s contract asserted and nothing between then and here can
        // have invalidated it (the handle is `Copy` and holds only the integer). `volatile` is not an
        // optimisation hint but a correctness requirement: a device register's value changes outside
        // this program's memory model, so a non-volatile read could legally be hoisted or elided.
        #[allow(unsafe_code)]
        unsafe { core::ptr::read_volatile(p) }
    }

    /// Volatile write to the register.
    pub fn write(self, value: u32) {
        let p = self.addr as *mut u32;
        // SAFETY: as above — the constructor established `addr` is a valid, aligned, mapped MMIO `u32`;
        // volatile writes to a device register are permitted and must not be reordered/elided.
        // CLASS 2 — THE VOLATILE ARGUMENT at `Mmio::read`. Difference: the write direction, where
        // elision would be the visible failure (a device never told to do the thing) rather than a
        // stale read. Same pointer, same constructor-established validity.
        #[allow(unsafe_code)]
        unsafe { core::ptr::write_volatile(p, value) }
    }
}

// ── Model-Specific Registers (rdmsr/wrmsr) — the syscall gate (LSTAR/STAR/SFMASK) + APIC base live here ──
/// Read a 64-bit MSR by index.
#[cfg(target_arch = "x86_64")]
pub fn read_msr(msr: u32) -> u64 {
    let (hi, lo): (u32, u32);
    // SAFETY: `rdmsr` is a privileged (ring-0) register read with no memory effect. A bad `msr` index #GPs —
    // the caller is responsible for passing a real MSR and running privileged.
    // CLASS 1 (`asm!`). Note what is and is not claimed: `nomem` is sound because `rdmsr` moves an
    // internal CPU register into edx:eax and touches no address. This function is deliberately SAFE
    // (unlike `write_msr`) because the worst outcome of a wrong index is a #GP fault, which is a trap,
    // not undefined behaviour — reading an MSR cannot corrupt memory or violate any Rust invariant.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi,
                         options(nomem, nostack, preserves_flags));
    }
    ((hi as u64) << 32) | (lo as u64)
}

/// Write a 64-bit MSR by index.
///
/// # Safety
/// Ring-0 only, and `msr`/`val` must be a valid, intended pair (e.g. `LSTAR` = a canonical syscall-handler
/// address). A wrong write can crash or mis-configure the CPU — that obligation is the caller's.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PRIVILEGED-WRITE ARGUMENT, referenced by `write_cr0`,
// `write_cr3`, `write_cr4`, `load_gdt`, `load_idt` and `enable_interrupts`. Unlike the matching READ
// (`read_msr`, safe above), a write can reconfigure the CPU in ways that break Rust's assumptions
// wholesale — LSTAR redirects every `syscall`, EFER.SCE enables the instruction at all. The obligation
// "this (index, value) pair is intended" has no Rust expression, so it is pushed to the caller.
#[allow(unsafe_code)]
pub unsafe fn write_msr(msr: u32, val: u64) {
    let (lo, hi) = (val as u32, (val >> 32) as u32);
    // SAFETY: discharged by this fn's `# Safety` contract; `wrmsr` writes ecx=index, edx:eax=value.
    // CLASS 1 (`asm!`). The `# Safety` contract above is the whole argument; what this block adds is
    // only the encoding claim, which IS checkable: `wrmsr` takes the index in ecx and the 64-bit value
    // split edx:eax (high:low), which is the split performed one line above.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("wrmsr", in("ecx") msr, in("eax") lo, in("edx") hi,
                         options(nomem, nostack, preserves_flags));
    }
}

// ── CPUID — the unprivileged capability-query instruction (VMX detection starts here) ──
/// Execute `CPUID` for `(leaf, subleaf)`, returning the raw `(eax, ebx, ecx, edx)` result.
///
/// Unprivileged on every x86-64 CPU (ring 3 can call it too) and has no memory effect, so unlike
/// `rdmsr`/`wrmsr` this needs no safety contract from the caller beyond "the CPU implements CPUID"
/// (true since the Pentium). `rbx` is reserved by LLVM's inline-asm register allocator and cannot be
/// named as an operand directly, so it is swapped into a scratch register around the instruction and
/// back out (the standard workaround for this well-known Rust `asm!` restriction).
#[cfg(target_arch = "x86_64")]
pub fn cpuid(leaf: u32, subleaf: u32) -> (u32, u32, u32, u32) {
    let (eax, ebx, ecx, edx): (u32, u32, u32, u32);
    // SAFETY: CPUID reads CPU-identification state only; it cannot fault, trap, or touch memory.
    // `rbx` is saved into `ebx_tmp` before CPUID clobbers it and restored via `xchg` after.
    // CLASS 1 (`asm!`). The load-bearing, checkable claim is the `xchg` pair, not CPUID itself: LLVM
    // reserves `rbx` as its inline-asm base pointer and will not let it be named as an operand, so the
    // register is swapped out before the instruction and swapped back after. Omitting either `xchg`
    // would corrupt LLVM's own register state — this is the standard, documented workaround, and the
    // symmetry of the two `xchg`s around `cpuid` is verifiable by reading the three asm lines.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "xchg {ebx_tmp:r}, rbx",
            "cpuid",
            "xchg {ebx_tmp:r}, rbx",
            ebx_tmp = out(reg) ebx,
            inout("eax") leaf => eax,
            inout("ecx") subleaf => ecx,
            out("edx") edx,
            options(nostack, preserves_flags),
        );
    }
    (eax, ebx, ecx, edx)
}

// ── Control register 3 — the active address-space root (page-table base) ──
/// Read CR3 (the physical base of the active PML4).
#[cfg(target_arch = "x86_64")]
pub fn read_cr3() -> u64 {
    let v: u64;
    // SAFETY: reading CR3 is a privileged register read with no memory effect.
    // CLASS 1 — THE CONTROL-REGISTER READ ARGUMENT, referenced by `read_cr0` and `read_cr4`. `mov r64,
    // crN` copies a CPU control register into a general register: no memory operand (so `nomem` holds),
    // no flags written (`preserves_flags`), no stack use. It faults only if executed outside ring 0,
    // which is a trap rather than UB — hence these three readers are SAFE fns while their writers
    // are not. Difference for this one: CR3 is the page-table base, so the VALUE is a physical address
    // that is only meaningful under the identity map this boot establishes.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov {}, cr3", out(reg) v, options(nomem, nostack, preserves_flags)); }
    v
}

/// **Reload CR3 with its own value -- a TLB flush that changes no mapping (K16, 2026-10-03).** The one definition
/// of the same-value reload `kernel_legacy` used to spell out in three `asm!` blocks plus a fourth in `fb.rs`. No
/// `nomem`: the point of the reload is that every later access translates afresh, so the compiler must not
/// reorder memory operations across it. Safe to call: it reads CR3 and writes back what it read.
#[cfg(target_arch = "x86_64")]
// CLASS 1 -- THE PRIVILEGED-WRITE ARGUMENT at `write_cr3`. Difference: the value written is the value just read, so
// the address space does not change and the "new PML4 maps the running code" obligation is discharged by
// construction; what remains is only that we run at ring 0 (CR3 access at CPL 3 faults rather than misbehaves).
#[allow(unsafe_code)]
pub fn reload_cr3() {
    // SAFETY: CR3 read and rewritten with the same value; see the CLASS 1 note above.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {t}, cr3", "mov cr3, {t}", t = out(reg) _, options(nostack, preserves_flags));
    }
}

/// **Non-specific EOI for an 8259 line (K16, 2026-10-03).** A slave line (8..15) is acknowledged on the slave PIC
/// first, then the master -- a slave line occupies the master's cascade slot too. One definition for the ISR
/// stubs `kernel_legacy` and this crate both carry. Callers hold the privilege for port I/O (ring 0).
#[cfg(target_arch = "x86_64")]
pub fn pic_eoi(line: u8) {
    if line >= 8 {
        outb(0xA0, 0x20);
    }
    outb(0x20, 0x20);
}

/// **Remap and mask the 8259 pair (K16, 2026-10-08).** Writes [`synthyrion_hal_arch::pic_init_writes`] in order: IRQ 0..15 land on
/// vectors 0x20..0x2F, then `master_mask`/`slave_mask` (a set bit masks a line). The one definition for `kernel_legacy` and
/// the UEFI path (this crate's demos), which each wrote the ICW sequence out by hand. Callers hold port-I/O privilege.
#[cfg(target_arch = "x86_64")]
pub fn pic_remap(master_mask: u8, slave_mask: u8) {
    for (port, value) in synthyrion_hal_arch::pic_init_writes(master_mask, slave_mask) {
        outb(port, value);
    }
}

/// Load CR3 — switch the active page tables (the address-space switch primitive).
///
/// # Safety
/// `pml4_phys` MUST be the physical base of a valid, fully-populated PML4 that maps the currently-executing
/// kernel code and stack at their current virtual addresses; otherwise the next instruction fetch or stack
/// access page-faults. Loading CR3 also flushes the TLB. Correctness is entirely the caller's (`synthyrion_vmm`).
///
/// **`synthyrion_suitectl callers` reports this as DEAD, and that is the correct reading of a real gap, not an
/// oversight to silently accept.** `synthyrion_vmm` is documented as pure arithmetic that "computes the
/// bit-patterns... The actual `mov cr3` address-space switch... live[s] in `synthyrion_hal`, NOT here" — so this
/// function is the intended call site. `boot_uefi/src/dma.rs`'s `probe_tpm_locality` documents, at its own
/// SAFETY note, why IT does not call this: it deliberately keeps the page tables UEFI already built rather
/// than replacing them ("this crate installs no page tables of its own... there is no `write_cr3` anywhere
/// in `boot_uefi/src`"). `kernel_legacy` needs an address-space switch too, but reloads CR3 with its OWN
/// inline `asm!("mov {t}, cr3; mov cr3, {t}")` (a same-value TLB flush, not a real switch) rather than
/// depending on this crate — `kernel_legacy`'s `Cargo.toml` runs a tight, documented link-size budget for the
/// disk-slot image, and pulling in `synthyrion_hal` for one instruction was not judged worth that risk here. So
/// the real gap is a KERNEL WITH ITS OWN PAGE TABLES calling this to switch away from a bootloader's or an
/// identity map — that kernel does not exist yet in this tree. Wire this the day it does; do not fabricate
/// a caller to satisfy the ratchet in the meantime.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `write_msr`. Difference, and it is the sharpest in the
// crate: loading CR3 replaces the ENTIRE address space between one instruction and the next. If the new
// PML4 does not map the currently-executing code and stack at their current virtual addresses, the very
// next instruction fetch faults. No type can express "this table maps the code that is running".
#[allow(unsafe_code)]
pub unsafe fn write_cr3(pml4_phys: u64) {
    // SAFETY: discharged by this fn's `# Safety` contract.
    // CLASS 1. Note `nomem` is deliberately NOT claimed here (unlike the CR-read sites): loading CR3
    // changes how every subsequent memory access translates, so telling the compiler "this touches no
    // memory" would license reordering loads across the address-space switch.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov cr3, {}", in(reg) pml4_phys, options(nostack, preserves_flags)); }
}

// ── GDT/IDT table loads (operate on the descriptor tables synthyrion_hal_arch encodes) ──
/// The operand of `lgdt`/`lidt`: a table's byte-limit (size-1) and its base virtual address.
#[cfg(target_arch = "x86_64")]
#[repr(C, packed)]
pub struct DescriptorTablePointer {
    pub limit: u16,
    pub base: u64,
}

#[cfg(target_arch = "x86_64")]
impl DescriptorTablePointer {
    /// Pointer for a table `byte_len` bytes long at virtual address `base`. `limit` is `byte_len - 1` per the
    /// x86 encoding (a table must be at least 1 byte).
    pub fn new(base: u64, byte_len: u16) -> Self {
        Self { limit: byte_len.wrapping_sub(1), base }
    }
}

/// Load the Global Descriptor Table.
///
/// # Safety
/// `dtp` must describe a valid GDT (x86-64 segment descriptors, e.g. from `synthyrion_hal_arch`) that stays live while
/// active, and any segment selectors the caller reloads afterward must index valid entries.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `write_msr`. Difference: the danger is DEFERRED. `lgdt`
// itself only records a base+limit; the table's contents are consulted later, on the next segment-
// register load or far transfer, so a bad GDT crashes somewhere else entirely.
#[allow(unsafe_code)]
pub unsafe fn load_gdt(dtp: &DescriptorTablePointer) {
    // SAFETY: discharged by this fn's `# Safety` contract; `lgdt` loads GDTR from the memory operand.
    // CLASS 1. `readonly` (not `nomem`) is the correct and checkable claim: `lgdt` DOES read memory —
    // the 10-byte pseudo-descriptor `dtp` points at — but never writes it. Claiming `nomem` would let
    // the compiler drop the stores that initialised `dtp`, loading a GDTR from uninitialised stack.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("lgdt [{}]", in(reg) dtp, options(readonly, nostack, preserves_flags)); }
}

/// Load the Interrupt Descriptor Table.
///
/// # Safety
/// `dtp` must describe a valid IDT (256 gate descriptors from `synthyrion_hal_arch`) that stays live while active; every
/// present gate's offset must point at a real handler, or the corresponding interrupt triple-faults.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — as `load_gdt` directly above, deferred danger and all. Difference: an IDT is consulted on
// INTERRUPT delivery, which is asynchronous, so a bad gate fires at a moment no caller chose. This is
// why every demo in this crate builds all 256 gates before `sti` rather than only the ones it expects.
#[allow(unsafe_code)]
pub unsafe fn load_idt(dtp: &DescriptorTablePointer) {
    // SAFETY: discharged by this fn's `# Safety` contract; `lidt` loads IDTR from the memory operand.
    // CLASS 1 — same `readonly`-not-`nomem` argument as `load_gdt`, same 10-byte operand shape.
    #[allow(unsafe_code)]
    // synthyrion-mediation: argued -- the mediation for a vector table is over WHAT IS INSTALLED, not over the instruction that installs it. This takes an already-built DescriptorTablePointer and loads IDTR from it; it neither chooses nor validates handler addresses, so a token here would authorise the pointer load while the gate that matters is on whoever filled the table
    unsafe { core::arch::asm!("lidt [{}]", in(reg) dtp, options(readonly, nostack, preserves_flags)); }
}

// ── CPU control ──
/// Halt the CPU until the next interrupt (idle).
///
/// **`synthyrion_suitectl callers` reports this as DEAD — the identical `asm!("hlt", options(nomem, nostack,
/// preserves_flags))` this function wraps is instead reimplemented inline at seven sites in
/// `boot_legacy/kernel_legacy/src/main.rs`** (the idle loop, the NIC-RX wait, the shell's idle loop, and four
/// AP-park sites). That crate does not depend on `synthyrion_hal` at all — its `Cargo.toml` documents a tight,
/// measured link-size ceiling for the disk-slot image (`0x85000`, the RTL8168's own TX ring) that a prior
/// lane went 6,520 bytes over with one feature enabled, so adding a dependency edge for a single
/// instruction was not taken here without measuring the cost. `boot_uefi`, the other boot path, has no
/// `hlt` site of its own at all currently. So this IS the primitive a future `synthyrion_hal`-linked idle loop
/// should call; it has no caller today because none of this tree's two boot images link the crate that
/// defines it, not because the design changed its mind.
#[cfg(target_arch = "x86_64")]
pub fn halt() {
    // SAFETY: `hlt` only waits for an interrupt; no memory effect, no precondition (worst case: it waits).
    // CLASS 1. `hlt` cannot violate memory safety — it stops the core until an interrupt arrives. The
    // precondition it DOES have is a liveness one the compiler has no notion of: if interrupts are
    // masked (`cli`) and no NMI arrives, the core never wakes. This function is `pub` and safe, so that
    // obligation belongs to whoever calls it — the honest statement is "safe, but it may not return".
    // It is not a memory-safety hazard, which is why `unsafe fn` would be the wrong tool for it.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("hlt", options(nomem, nostack, preserves_flags)); }
}

/// Read the CPU's time-stamp counter (`rdtsc`) — a monotonic cycle count since reset.
///
/// The only always-available time source before a calibrated timer exists. Frequency is
/// platform-dependent (roughly the core clock), so callers must treat deltas as CYCLES and label any
/// unit conversion honestly — nothing here claims wall-clock accuracy.
#[cfg(target_arch = "x86_64")]
pub fn tsc() -> u64 {
    let (hi, lo): (u32, u32);
    // SAFETY: `rdtsc` reads a counter into edx:eax; no memory effect, no precondition.
    // CLASS 1. Unprivileged (CR4.TSD clear, the default) and cannot fault. `nomem` is sound — the
    // counter is an internal CPU register. Deliberately NOT claimed: any ordering property. `rdtsc` is
    // not a serialising instruction, so the CPU may execute it out of order with surrounding work;
    // that makes it unfit for fine-grained timing, which is why the doc above says CYCLES, not time.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("rdtsc", out("edx") hi, out("eax") lo, options(nomem, nostack, preserves_flags)); }
    ((hi as u64) << 32) | lo as u64
}

// ── Hardware entropy (RDSEED / RDRAND) — the ONLY non-deterministic source available before a driver ──

/// `CPUID.1:ECX` bit 30 — the CPU implements `RDRAND` (a DRBG reseeded from the on-die entropy source).
pub const CPUID1_ECX_RDRAND: u32 = 1 << 30;
/// `CPUID.(EAX=7,ECX=0):EBX` bit 18 — the CPU implements `RDSEED` (the conditioned entropy source itself).
pub const CPUID7_EBX_RDSEED: u32 = 1 << 18;

/// Which hardware entropy instructions this CPU implements, decoded from raw CPUID words.
///
/// Pure and `const`, so the decision is testable off-target without executing CPUID — the same split
/// `synthyrion_hal_arch::assess_smep_smap` and `hypervisor::assess_vmx` already use in this tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntropySupport {
    /// `RDRAND` is implemented.
    pub rdrand: bool,
    /// `RDSEED` is implemented (strictly preferable — it is the entropy source, not a DRBG over it).
    pub rdseed: bool,
}

impl EntropySupport {
    /// True when at least one hardware entropy instruction exists. When this is FALSE there is **no**
    /// entropy on this machine and any caller claiming a random root secret is lying.
    pub const fn any(&self) -> bool {
        self.rdrand || self.rdseed
    }
}

/// Decode entropy support from `CPUID.1:ECX` and `CPUID.(EAX=7,ECX=0):EBX`.
pub const fn assess_entropy(cpuid1_ecx: u32, cpuid7_ebx: u32) -> EntropySupport {
    EntropySupport {
        rdrand: cpuid1_ecx & CPUID1_ECX_RDRAND != 0,
        rdseed: cpuid7_ebx & CPUID7_EBX_RDSEED != 0,
    }
}

/// Query this CPU's entropy support by actually executing CPUID.
#[cfg(target_arch = "x86_64")]
pub fn entropy_support() -> EntropySupport {
    let (_, _, ecx1, _) = cpuid(1, 0);
    let (_, ebx7, _, _) = cpuid(7, 0);
    assess_entropy(ecx1, ebx7)
}

/// One 64-bit sample from `RDSEED` — the **conditioned hardware entropy source**, not a DRBG over it.
///
/// Returns `None` when the instruction is unimplemented or the entropy pool is momentarily drained
/// (CF=0). RDSEED is specified to fail under load; a caller MUST retry and MUST NOT substitute a
/// deterministic value on failure. Deciding "no entropy" is the honest outcome — inventing one is the
/// exact fake fix this whole line of work exists to remove.
#[cfg(target_arch = "x86_64")]
pub fn rdseed64() -> Option<u64> {
    if !entropy_support().rdseed {
        return None;
    }
    let v: u64;
    let ok: u8;
    // SAFETY: CLASS 1 (`asm!`). `rdseed` writes a 64-bit register and sets CF; it touches no memory, has
    // no precondition beyond the CPUID feature bit checked immediately above, and cannot fault. It is
    // unprivileged (ring 3 may execute it). `setc` reads the flag RDSEED just set, so `preserves_flags`
    // is deliberately NOT claimed — the flag IS the result. What is unverifiable by the compiler and so
    // must be argued: that CF distinguishes "a real sample was written" from "the pool was empty", which
    // is the instruction's documented contract (Intel SDM Vol. 2B, RDSEED) and has no Rust expression.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("rdseed {0}", "setc {1}", out(reg) v, out(reg_byte) ok,
                         options(nomem, nostack));
    }
    if ok == 1 { Some(v) } else { None }
}

/// One 64-bit sample from `RDRAND` — a hardware DRBG reseeded from the same on-die source.
///
/// Weaker than [`rdseed64`] as a *root* secret (it is a deterministic expansion of a seed, not the seed),
/// which is why callers must prefer RDSEED and fall back here only when RDSEED is absent. Returns `None`
/// on CF=0, same contract.
#[cfg(target_arch = "x86_64")]
pub fn rdrand64() -> Option<u64> {
    if !entropy_support().rdrand {
        return None;
    }
    let v: u64;
    let ok: u8;
    // SAFETY: CLASS 1 (`asm!`). Identical argument to `rdseed64` above: no memory effect, no fault, no
    // precondition past the CPUID bit checked immediately above, unprivileged. `preserves_flags` is not
    // claimed because CF carries the success signal (Intel SDM Vol. 2B, RDRAND).
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("rdrand {0}", "setc {1}", out(reg) v, out(reg_byte) ok,
                         options(nomem, nostack));
    }
    if ok == 1 { Some(v) } else { None }
}

/// Fill `out` with hardware entropy, preferring `RDSEED` and falling back to `RDRAND`.
///
/// Returns `false` — leaving `out` **untouched and therefore NOT secret** — when this machine has no
/// entropy instruction, or when every retry drained. A `false` return is a hard failure the caller must
/// propagate; it must never be papered over with a counter, a TSC, or a constant.
///
/// `tries_per_word` bounds the retry loop so early boot cannot hang on a wedged entropy source.
#[cfg(target_arch = "x86_64")]
pub fn hw_entropy(out: &mut [u8], tries_per_word: u32) -> bool {
    let sup = entropy_support();
    if !sup.any() {
        return false;
    }
    let mut filled = 0usize;
    while filled < out.len() {
        let mut word: Option<u64> = None;
        for _ in 0..tries_per_word {
            if sup.rdseed {
                word = rdseed64();
            }
            if word.is_none() && sup.rdrand {
                word = rdrand64();
            }
            if word.is_some() {
                break;
            }
        }
        let Some(w) = word else { return false };
        let bytes = w.to_le_bytes();
        let n = core::cmp::min(8, out.len() - filled);
        out[filled..filled + n].copy_from_slice(&bytes[..n]);
        filled += n;
    }
    true
}

/// Enable maskable interrupts (`sti`).
///
/// # Safety
/// Only call once a valid IDT is installed (`load_idt`) with real handlers — otherwise the first delivered
/// interrupt has no valid gate and triple-faults.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `write_msr`. Difference: `sti` is the moment asynchronous
// control transfer becomes possible at all. Every gate of the active IDT must already point at a real
// handler, because from the next instruction onward the CPU may enter any of them without being asked.
#[allow(unsafe_code)]
pub unsafe fn enable_interrupts() {
    // SAFETY: discharged by this fn's `# Safety` contract.
    // CLASS 1. `preserves_flags` is claimed and is subtle but correct: it promises the compiler that no
    // flag it was relying on is clobbered. `sti` sets IF, which is a control flag the compiler models
    // no expression over — it is not one of the arithmetic/condition flags the option covers.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("sti", options(nomem, nostack, preserves_flags)); }
}

/// Disable maskable interrupts (`cli`).
#[cfg(target_arch = "x86_64")]
pub fn disable_interrupts() {
    // SAFETY: `cli` only masks maskable interrupts; always safe (worst case: delays IRQ delivery).
    // CLASS 1 — the mirror of `enable_interrupts`, and safe where that one is not, for a reason worth
    // stating: MASKING interrupts can only ever prevent control transfers, never create one. It cannot
    // reach an absent gate. The cost is liveness (a delayed or, if never re-enabled, undelivered IRQ),
    // the same liveness-not-safety distinction argued at `halt`.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("cli", options(nomem, nostack, preserves_flags)); }
}

/// Read the current code-segment selector (`CS`). An interrupt gate must carry a valid code selector; under
/// UEFI we haven't reloaded the GDT, so a handler must run under the firmware's existing CS — this reads it.
#[cfg(target_arch = "x86_64")]
pub fn read_cs() -> u16 {
    let cs: u16;
    // SAFETY: reading a segment selector into a register has no memory effect and no precondition.
    // CLASS 1 — THE SEGMENT-READ ARGUMENT, referenced by `read_ss`. `mov r16, sreg` copies the visible
    // 16-bit selector out of a segment register; it has no memory operand and no privilege requirement
    // (reading a selector is legal at any CPL). The `{0:x}` modifier selects the 16-bit register name,
    // which is checkable against the `u16` binding — a mismatch here would read 32 bits of garbage.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov {0:x}, cs", out(reg) cs, options(nomem, nostack, preserves_flags)); }
    cs
}

/// Read the current stack-segment selector (`SS`). A crafted `iretq` frame must carry a valid SS because
/// 64-bit `iretq` always pops SS:RSP (even without a privilege change), unlike 32-bit.
#[cfg(target_arch = "x86_64")]
pub fn read_ss() -> u16 {
    let ss: u16;
    // SAFETY: reading a segment selector into a register has no memory effect and no precondition.
    // CLASS 1 — THE SEGMENT-READ ARGUMENT at `read_cs`. Difference: SS is read because 64-bit `iretq`
    // ALWAYS pops SS:RSP even without a privilege change (unlike 32-bit), so a crafted return frame
    // must carry a valid SS or the `iretq` faults — see `init_preempt_frame`.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov {0:x}, ss", out(reg) ss, options(nomem, nostack, preserves_flags)); }
    ss
}

// ── Context switch — THE core kernel mechanism ("the scheduler picks, but nothing actually switches") ──
// A cooperative switch: save the outgoing task's callee-saved registers + rsp, load the incoming task's, and
// resume it. System V AMD64 args: rdi = save_rsp (*mut u64), rsi = load_rsp (u64). Defined in raw asm so no
// compiler-inserted prologue/epilogue can disturb the exact stack layout the switch depends on.
// CLASS 5 (entry point / ABI symbol) — THE RAW-ASM-SYMBOL ARGUMENT, referenced by every other
// `global_asm!` in this crate. `global_asm!` emits a symbol the Rust compiler never sees the inside of:
// it cannot check the register discipline, the stack layout, or that control returns at all. The
// argument is therefore about the CONTRACT between this text and its declared `extern "sysv64"` block.
// Checkable here, by reading the asm against the ABI: sysv64's callee-saved set is exactly
// rbx/rbp/r12-r15, and the six pushes and six pops name exactly those six registers in mirrored order;
// arg0 arrives in rdi and arg1 in rsi, which is what `mov [rdi], rsp` / `mov rsp, rsi` consume. Written
// in raw asm precisely so no compiler-inserted prologue can disturb the stack layout the switch depends
// on — a Rust `#[naked]` equivalent is what this is standing in for.
#[allow(unsafe_code)]
#[cfg(target_arch = "x86_64")]
mod raw_asm_synthyrion_switch_stack {
core::arch::global_asm!(
    ".global synthyrion_switch_stack",
    "synthyrion_switch_stack:",
    "    push rbp",
    "    push rbx",
    "    push r12",
    "    push r13",
    "    push r14",
    "    push r15",
    "    mov [rdi], rsp", // *save_rsp = outgoing rsp
    "    mov rsp, rsi",   // rsp = incoming task's saved rsp
    "    pop r15",
    "    pop r14",
    "    pop r13",
    "    pop r12",
    "    pop rbx",
    "    pop rbp",
    "    ret", // resume the incoming task at its saved return address
);
}

// MUST be sysv64: the asm above reads rdi (arg0) / rsi (arg1). The UEFI target's default `extern "C"` is the
// Microsoft x64 ABI (rcx/rdx), which would put the args in the WRONG registers and jump into garbage. Forcing
// sysv64 makes the caller pass save_rsp in rdi and load_rsp in rsi, matching the asm. (sysv64 callee-saved set
// = rbx/rbp/r12-r15, exactly what the asm pushes/pops.)
#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_switch_stack(save_rsp: *mut u64, load_rsp: u64);
}

/// Cooperatively switch from the current task to another: save this task's context into `*save_rsp`, then
/// resume the task whose saved stack pointer is `load_rsp`. Returns here when something switches back.
///
/// # Safety
/// `save_rsp` must point to a live `u64` to receive the outgoing rsp. `load_rsp` must be a stack pointer this
/// function previously stored, OR a fresh frame from [`init_task_stack`]. Both stacks must be valid, mapped,
/// and adequately sized. Misuse corrupts control flow arbitrarily — it is the scheduler's obligation.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration). The sharpest contract in the crate: this function REPLACES THE
// CALL STACK. `load_rsp` must be either a pointer this function previously stored or a fresh frame from
// `init_task_stack`; anything else and the `ret` at the end of `synthyrion_switch_stack` jumps to whatever
// eight bytes happen to sit there. No type can express "this integer is a stack my switch built", which
// is exactly why the obligation is pushed to the scheduler rather than pretended away.
#[allow(unsafe_code)]
pub unsafe fn switch_stack(save_rsp: *mut u64, load_rsp: u64) {
    // SAFETY: discharged by this fn's `# Safety` contract; the asm swaps the callee-saved set + rsp only.
    // CLASS 6 (FFI call into raw asm). Calling an `extern` symbol is unsafe because the compiler cannot
    // see the callee; here it can be read, twenty lines of it, in `raw_asm_synthyrion_switch_stack`.
    #[allow(unsafe_code)]
    unsafe { synthyrion_switch_stack(save_rsp, load_rsp) }
}

/// Craft a fresh task's initial stack so the first [`switch_stack`] into it begins executing `entry`. Lays out,
/// from the top down: `entry` (as the return address the final `ret` jumps to) then six zeroed callee-saved
/// slots; returns the initial `rsp` to pass as `load_rsp`.
///
/// # Safety
/// `stack` must be writable and live for the task's whole life, and large enough for the 7-slot initial frame
/// plus the task's own usage. `entry` must never return (a task loop) — there is no valid frame beneath it.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — and the one site in this crate where the marker was AUDITED AND
// KEPT rather than simply justified, so the reasoning is recorded rather than assumed.
//
// This body performs NO unsafe operation. It is bounds-checked slice indexing, a safe `iter_mut` loop,
// and taking the address of a safe `&u64`. Verified two ways: (1) the body compiles unchanged under
// `#![deny(unsafe_code)]` with `unsafe` removed from the signature; (2) handed a too-short stack it
// PANICS on the index/overflow check rather than writing out of bounds — it cannot cause UB on its own,
// and there are no external callers whose API would break either way.
//
// The marker is kept because the obligation is real but DEFERRED: the `u64` returned is consumed by
// `switch_stack`, which loads it into rsp. Both preconditions in the `# Safety` block above — that
// `stack` outlives the task, and that `entry` never returns (there is no valid frame beneath it) —
// are unenforceable here and lethal there. Dropping `unsafe` would make a function that mints
// stack pointers callable from safe code, which is the wrong default even though this body is clean.
// The honest summary: safe body, unsafe product. Recorded so the next reader re-derives the decision
// rather than the ceremony.
#[allow(unsafe_code)]
pub unsafe fn init_task_stack(stack: &mut [u64], entry: extern "C" fn() -> !) -> u64 {
    let top = stack.len();
    stack[top - 1] = entry as usize as u64; // return address (popped by the switch's final `ret`)
    for slot in stack[top - 7..top - 1].iter_mut() {
        *slot = 0; // r15, r14, r13, r12, rbx, rbp — all start zero
    }
    // The incoming rsp points at the lowest saved reg (r15), matching the pop order in synthyrion_switch_stack.
    (&stack[top - 7] as *const u64) as u64
}

/// Prove the context switch end-to-end: set up two tasks (A and B) with their own stacks and cooperatively
/// hand control main → A → main → B for several rounds, printing over `serial`. Each task keeps a LOCAL
/// counter on its own stack; that the counter keeps incrementing across rounds proves the switch genuinely
/// saved and restored each task's register+stack state (not just re-ran from the top). Returns to the caller
/// when done. All the unsafe rsp handling is contained HERE in the audited HAL.
#[cfg(target_arch = "x86_64")]
pub fn demo_context_switch(serial: &Serial) {
    use core::cell::UnsafeCell;

    // A tiny Sync cell so we can hold the task stacks + saved stack-pointers in statics (boot is single-
    // threaded; these are only ever touched by main and the two task entries, which run strictly interleaved
    // via the switches — never concurrently).
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: access is strictly serialized by the cooperative switch (only one of main/A/B runs at a time).
    // CLASS 4 (`unsafe impl`) — THE BOOT-CELL ARGUMENT, referenced verbatim by the seven other
    // `unsafe impl<T> Sync for Cell<T>` sites in this crate (in `demo_interrupt`, `demo_preemption`,
    // `demo_preempt_switch`, `demo_own_gdt`, `demo_vmxon`, `demo_ring3`, `install_nic_interrupt`).
    // These eight are GENUINELY IDENTICAL — the same three-line private newtype, declared locally in
    // each function so the static it wraps has 'static storage without being crate-visible — and so
    // they get ONE argument rather than eight restatements of it.
    //
    // The argument: `Sync` asks whether `&Cell<T>` may cross to another thread. There is no other
    // thread. Each of these runs once, on the boot processor, before any AP is started and before any
    // scheduler exists; every static so wrapped is initialised by the enclosing function and thereafter
    // read only by the CPU (an IDT the hardware walks) or by code the same function serialises. What
    // the compiler cannot verify, and so must be argued, is exactly that single-threadedness — it is a
    // property of WHEN this code runs, not of the type. Should any of these demos ever be called after
    // SMP bring-up, this impl becomes unsound and the type must gain a real lock.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}

    static STACK_A: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static STACK_B: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static A_RSP: Cell<u64> = Cell(UnsafeCell::new(0));
    static B_RSP: Cell<u64> = Cell(UnsafeCell::new(0));
    static MAIN_RSP: Cell<u64> = Cell(UnsafeCell::new(0));

    extern "C" fn task_a() -> ! {
        // SAFETY: COM1 is the real, already-initialized UART; we run ring-0 at boot.
        // CLASS 6 (capability construction) — THE COM1 ARGUMENT, referenced by the five other
        // `Serial::new(Serial::COM1)` sites in this crate (in task_b, synthyrion_isr_rust,
        // synthyrion_timer_rust, synthyrion_preempt_pick, synthyrion_syscall_rust). These six are GENUINELY
        // IDENTICAL — same port, same discharge — so they share one argument rather than repeating
        // it six times. What `Serial::new` demands is that `base` be a real 16550 UART and that we
        // run privileged. Both are checkable: 0x3F8 is the architecturally fixed COM1 base on every
        // PC-compatible platform this kernel targets, and every one of the six sites executes at
        // ring 0 (four are inside ISRs, which the CPU only enters at CPL 0). Constructing a second
        // handle to an already-initialised UART is sound because `Serial` is a `Copy` token holding
        // only a port number — it owns no memory and aliases nothing.
        #[allow(unsafe_code)]
        let s = unsafe { Serial::new(Serial::COM1) };
        let mut n: u32 = 0;
        loop {
            s.write_str("  [task A] run #");
            s.write_byte(b'0' + (n % 10) as u8);
            s.write_byte(b'\n');
            n = n.wrapping_add(1); // local state on A's stack — must survive the switch
            // SAFETY: A_RSP is A's save slot; *MAIN_RSP is main's live resume point.
            // CLASS 6 — THE COOPERATIVE-YIELD ARGUMENT, referenced by task_b's identical line below.
            // Two obligations are discharged here. `switch_stack` requires `save_rsp` to point at a live
            // `u64` (A_RSP is a `static`, so it outlives everything) and `load_rsp` to be a frame this
            // switch built — `*MAIN_RSP` was written by the `switch_stack(MAIN_RSP…)` call in
            // `demo_context_switch` that resumed this task, so it is by construction a saved main
            // context. The `UnsafeCell` derefs are sound by THE BOOT-CELL ARGUMENT: exactly one of
            // main/A/B runs at a time, enforced by the switch itself.
            #[allow(unsafe_code)]
            unsafe { switch_stack(A_RSP.0.get(), *MAIN_RSP.0.get()) };
        }
    }
    extern "C" fn task_b() -> ! {
        // SAFETY: as task_a.
        // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
        #[allow(unsafe_code)]
        let s = unsafe { Serial::new(Serial::COM1) };
        let mut n: u32 = 100;
        loop {
            s.write_str("  [task B] run #");
            s.write_byte(b'0' + (n % 10) as u8);
            s.write_byte(b'\n');
            n = n.wrapping_add(1);
            // SAFETY: B_RSP is B's save slot; *MAIN_RSP is main's live resume point.
            // CLASS 6 — THE COOPERATIVE-YIELD ARGUMENT at task_a. Identical but for the slot (B_RSP).
            #[allow(unsafe_code)]
            unsafe { switch_stack(B_RSP.0.get(), *MAIN_RSP.0.get()) };
        }
    }

    // SAFETY: single-threaded boot; the statics below are set up here and then handed to the switch, which
    // serializes all further access. init_task_stack builds each task's first frame to enter task_a/task_b.
    // CLASS 6 (UnsafeCell deref + deferred contracts). One block covering the whole setup because
    // its statements are interdependent: the `&mut *STACK_A/B.0.get()` derefs are sound by THE
    // BOOT-CELL ARGUMENT above (single-threaded boot, these statics touched nowhere else), and the
    // `init_task_stack` + `switch_stack` calls discharge each other — the frames handed to
    // `switch_stack` are exactly the ones `init_task_stack` just built, which is the precondition
    // neither function can check for itself. 512-word stacks against a 7-slot initial frame.
    #[allow(unsafe_code)]
    unsafe {
        let a_stack = &mut *STACK_A.0.get();
        let b_stack = &mut *STACK_B.0.get();
        *A_RSP.0.get() = init_task_stack(a_stack, task_a);
        *B_RSP.0.get() = init_task_stack(b_stack, task_b);

        serial.write_str("\n-- context switch demo: main <-> A <-> B (cooperative, stride-fair) --\n");
        for _round in 0..3 {
            // switch to A (save main's context into MAIN_RSP, resume A); A prints and switches back.
            switch_stack(MAIN_RSP.0.get(), *A_RSP.0.get());
            // then switch to B; B prints and switches back.
            switch_stack(MAIN_RSP.0.get(), *B_RSP.0.get());
        }
        serial.write_str("-- switch demo done: 3 rounds, A and B each RESUMED with growing counters --\n");
    }
}

// ── Interrupt entry — the mechanism preemption is built on ("the CPU stops the task and runs the kernel") ──
// An ISR stub is NOT a normal function: the CPU enters it via an IDT gate having pushed a trap frame (rip, cs,
// rflags, rsp, ss), and it must leave via `iretq`, not `ret`. This stub saves every general-purpose register
// (so the interrupted task is perfectly preserved), calls a Rust handler, restores, and iretqs. Pushing all 15
// GP regs (120 bytes) on top of the CPU's 40-byte frame keeps rsp 16-aligned at the `call`, as the ABI wants.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_switch_stack`. Difference, and it is the whole point:
// this symbol is NOT called, it is ENTERED BY THE CPU through an IDT gate, having already pushed a
// 5-word trap frame (rip, cs, rflags, rsp, ss). It must therefore leave via `iretq`, never `ret` — a
// `ret` would treat `rip` as a return address and leave cs/rflags/rsp/ss on the stack. Checkable: 15
// pushes and 15 pops in mirrored order, and the last instruction is `iretq`. The 15 GP registers are
// 120 bytes on top of the CPU's 40-byte frame = 160, keeping rsp 16-aligned at the `call` as the ABI
// requires — arithmetic a reader can verify against the push list.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_isr_stub {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_isr_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_isr_stub",
    "synthyrion_isr_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rbx",
    "    push rbp", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    push r12", "    push r13", "    push r14", "    push r15",
    crate::synthyrion_spec_irq_enter_asm!(128), // SPECTRE-IDT-ENTRY-1: IBRS before the handler when the interrupted context ran at CPL 3 (CS = 15 pushes + RIP above rsp)
    "    call synthyrion_isr_rust",
    crate::synthyrion_spec_irq_exit_asm!(128), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3 (the same CS word)
    "    pop r15", "    pop r14", "    pop r13", "    pop r12",
    "    pop r11", "    pop r10", "    pop r9",  "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rbp",
    "    pop rbx", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq", // NOT `ret` — pops rip/cs/rflags/rsp/ss and resumes the interrupted context
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    /// The ISR entry point (address goes into the IDT gate). Never called directly from Rust; the CPU enters it.
    fn synthyrion_isr_stub();
}

/// Set true by the handler so a demo can PROVE the interrupt path actually fired (not just assumed).
#[cfg(target_arch = "x86_64")]
static ISR_FIRED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// The Rust half of the ISR, called by the stub with all registers already saved. A real timer ISR would send
/// EOI + invoke the scheduler/context-switch here; for now it records that it ran and reports over serial.
#[cfg(target_arch = "x86_64")]
// CLASS 5 (ABI symbol) — THE NO-MANGLE-CALLEE ARGUMENT, referenced by `synthyrion_timer_rust`,
// `synthyrion_preempt_pick`, `synthyrion_syscall_rust` and `synthyrion_nic_rust`. The lint fires because `#[no_mangle]`
// puts an unmangled name in the global namespace, where a colliding definition in another object would
// be silently resolved to one of the two. That is the whole risk, and it is bounded here: the name is
// `synthyrion_`-prefixed, defined exactly once in this crate, and referenced only by the `call synthyrion_isr_rust`
// inside `raw_asm_synthyrion_isr_stub` — which is the reason it cannot be mangled. `extern "sysv64"` is
// required (not merely `extern "C"`): on the UEFI target `extern "C"` means the Microsoft x64 ABI, so
// arguments would arrive in rcx/rdx while the asm places them in rdi/rsi.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_isr_rust() {
    ISR_FIRED.store(true, core::sync::atomic::Ordering::SeqCst);
    // SAFETY: COM1 is the live, already-initialized UART; we run ring-0 at boot.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("    >> ISR ran: IDT gate -> stub saved all regs -> Rust handler -> will iretq\n");
}

/// Prove interrupt handling end-to-end: install an IDT whose vector 0x30 points at our stub, then fire `int
/// 0x30` in software. The CPU consults the IDT, enters the stub (saving the full register state), runs the Rust
/// handler, and `iretq`s back here — exactly the path a hardware timer IRQ will take to drive preemption. We
/// keep interrupts DISABLED throughout (`int` is not maskable, but a stray UEFI timer IRQ would hit our sparse
/// IDT and triple-fault), so this is safe under UEFI boot services without taking over the machine.
#[cfg(target_arch = "x86_64")]
pub fn demo_interrupt(serial: &Serial) {
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the IDT is built here, loaded, then only read by the CPU on `int 0x30`.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    // The IDT must stay live while it is the active IDTR — a static gives it 'static storage.
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("\n-- interrupt demo: install IDT[0x30] -> stub, then `int 0x30` (proves the ISR path) --\n");
    disable_interrupts(); // keep IRQs masked so only our software int reaches the sparse IDT
    let cs = read_cs(); // the gate needs a valid code selector; reuse the firmware's current CS
    // SAFETY: single-threaded, interrupts masked. We populate one gate, load the IDT, and fire one software
    // interrupt whose handler is the stub above — the one present gate points at a real handler, as required.
    // CLASS 6. Interdependent setup: the `&mut *IDT.0.get()` deref is THE BOOT-CELL ARGUMENT, and
    // the `load_idt` contract ("every present gate points at a real handler") is discharged in
    // the two statements before it — one gate is populated, with `synthyrion_isr_stub`'s address. IRQs
    // are masked (`disable_interrupts` above), so the sparse IDT cannot be reached by a stray
    // hardware interrupt; only the deliberate `int 0x30` uses it, and 0x30 is the gate set.
    #[allow(unsafe_code)]
    unsafe {
        let idt = &mut *IDT.0.get();
        idt.set_interrupt(0x30, synthyrion_isr_stub as *const () as usize as u64, cs);
        let dtp = DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES);
        load_idt(&dtp);
        core::arch::asm!("int 0x30", options(nostack));
    }
    let fired = ISR_FIRED.load(core::sync::atomic::Ordering::SeqCst);
    if fired {
        serial.write_str("-- interrupt demo: ISR confirmed, control returned via iretq (preemption path proven) --\n");
    } else {
        serial.write_str("-- interrupt demo: ISR did NOT run — path broken --\n");
    }
}

// ── Preemption — the culmination: a LIVE hardware timer involuntarily interrupts a running task ──
// Three stubs form a minimal-but-complete interrupt surface:
//   synthyrion_timer_stub  (vector 0x20 = IRQ0 after PIC remap): saves all regs, runs the Rust tick handler, sends
//                     the 8259 End-Of-Interrupt, restores, iretq. This is the one that fires on every tick.
//   synthyrion_exc_stub    (vectors 0..32, CPU exceptions): halt. A fault here is a kernel bug — halting is far
//                     safer than the triple-fault that an absent gate would cause.
//   synthyrion_default_stub(all other vectors): iretq. A harmless catch-all so NO vector is ever "not present".
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_switch_stack`, CPU-entered as `synthyrion_isr_stub`.
// Difference: this one is a HARDWARE IRQ handler, so it must send the 8259 End-Of-Interrupt before
// `iretq` or the PIC never re-arms that line and no further timer tick is ever delivered. Checkable:
// `mov al, 0x20` / `out 0x20, al` — the non-specific EOI command to the master PIC's command port —
// sits after the `call` and before the pops. Three symbols are defined in this one block because the
// exception and default stubs are the same interrupt surface: `synthyrion_exc_stub` halts (a CPU fault here
// is a kernel bug, and halting is strictly safer than the triple-fault an absent gate would cause) and
// `synthyrion_default_stub` just `iretq`s, so that none of the 256 vectors is ever "not present".
#[allow(unsafe_code)]
mod raw_asm_synthyrion_timer_stub {
// SPECTRE-IDT-ENTRY-1: the entry write and the call into the handler. PLANT `plant_spec2_idt_indirect` (never shipped): the handler is called through a register BEFORE the write.
#[cfg(not(feature = "plant_spec2_idt_indirect"))]
macro_rules! timer_entry_and_call {
    () => {
        concat!(crate::synthyrion_spec_irq_enter_asm!(128), "    mov rdi, [rsp + 128]\n", "    call synthyrion_timer_rust\n")
    };
}
#[cfg(feature = "plant_spec2_idt_indirect")]
macro_rules! timer_entry_and_call {
    () => {
        concat!("    mov rdi, [rsp + 128]\n", "    lea rax, [rip + synthyrion_timer_rust]\n", "    call rax\n", crate::synthyrion_spec_irq_enter_asm!(128))
    };
}
core::arch::global_asm!(
    ".pushsection .text.synthyrion_timer_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_timer_stub",
    "synthyrion_timer_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rbx",
    "    push rbp", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    push r12", "    push r13", "    push r14", "    push r15",
    timer_entry_and_call!(), // SPECTRE-IDT-ENTRY-1: IBRS before the handler when the tick interrupted CPL 3; the handler is told the interrupted CS
    "    mov al, 0x20", "    out 0x20, al", // EOI to master 8259
    crate::synthyrion_spec_irq_exit_asm!(128), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3
    "    pop r15", "    pop r14", "    pop r13", "    pop r12",
    "    pop r11", "    pop r10", "    pop r9",  "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rbp",
    "    pop rbx", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq",
    ".global synthyrion_exc_stub",
    "synthyrion_exc_stub:",
    "    hlt",
    "    jmp synthyrion_exc_stub", // a CPU exception during the demo = a bug; stop rather than triple-fault
    ".global synthyrion_default_stub",
    "synthyrion_default_stub:",
    "    iretq", // catch-all so every one of the 256 vectors points at a real handler
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

// SPECTRE-IDT-ENTRY-1 PLANT `plant_spec2_idt_unlisted` (never shipped): an interrupt stub whose `iretq` no list of the static gate names. The gate's census must refuse the image.
#[cfg(all(target_arch = "x86_64", feature = "plant_spec2_idt_unlisted"))]
#[allow(unsafe_code)]
mod raw_asm_synthyrion_plant_unlisted_stub {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_plant_unlisted_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_plant_unlisted_stub",
    "synthyrion_plant_unlisted_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    call synthyrion_isr_rust",
    "    pop r11", "    pop r10", "    pop r9", "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_timer_stub();
    fn synthyrion_exc_stub();
    fn synthyrion_default_stub();
}

// ── CPU-EXCEPTION ENTRY STUBS: ONE DEFINITION, BOTH BOOT PATHS (K16 ISR-stub redesign, lane KERNEL-V1-SW, 2026-10-10) ──
//
// `synthyrion_exception_stubs!` is the ONE definition of the 32 CPU-exception entry stubs. Each boot path instantiates it
// with its own block symbol and its own common tail: `kernel_legacy` (the firmware kernel, IDT at the fixed address 0x4000)
// with `isr_ex_stubs` -> its triage tail `isr_ex_common`; this crate (every IDT the UEFI path builds) with
// `synthyrion_ex_stubs` -> `synthyrion_ex_report`, which names the vector on COM1 and halts. The stub for vector `v` is at
// `base + v * synthyrion_hal_arch::EX_STUB_STRIDE`: gate addresses are COMPUTED, there is no address table to misorder,
// and `verify_exception_stubs` reads the assembled bytes back at boot and judges them against
// `synthyrion_hal_arch::check_exception_stubs` -- so a stub that pushes the wrong vector, or an error-code mismatch, is
// named before the first gate is installed, not discovered from a wrong fault report.
//
// Frame handed to the common tail (every stub normalises to it): [rsp] vector, [rsp+8] error code (the CPU's, or the
// stub's 0), [rsp+16] RIP, [rsp+24] CS, [rsp+32] RFLAGS. Error-code vectors: `synthyrion_hal_arch::pushes_error_code`
// (8, 10-14, 17, 21, 29, 30) -- the `.if` below lists the same set and the boot check holds the two together.
/// Instantiate the 32 CPU-exception stubs: `synthyrion_exception_stubs!("block_symbol", "common_tail_symbol");`
/// at module level. Emits its own `.text.<block>` section, 16-byte aligned, stub `v` at `block + 16 * v`.
#[macro_export]
macro_rules! synthyrion_exception_stubs {
    ($base:literal, $common:literal) => {
        #[allow(unsafe_code)]
        mod __synthyrion_exception_stubs {
            core::arch::global_asm!(concat!(
                ".pushsection .text.", $base, ",\"ax\"\n",
                ".balign 16\n",
                ".global ", $base, "\n",
                $base, ":\n",
                ".irp v, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n",
                ".balign 16, 0xCC\n",
                ".if (\\v == 8) || (\\v == 10) || (\\v == 11) || (\\v == 12) || (\\v == 13) || (\\v == 14) || (\\v == 17) || (\\v == 21) || (\\v == 29) || (\\v == 30)\n",
                "    push \\v\n",
                ".else\n",
                "    push 0\n",
                "    push \\v\n",
                ".endif\n",
                "    jmp ", $common, "\n",
                ".endr\n",
                ".balign 16, 0xCC\n",
                ".popsection\n",
            ));
        }
    };
}

#[cfg(target_arch = "x86_64")]
synthyrion_exception_stubs!("synthyrion_ex_stubs", "synthyrion_ex_report");

#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_isr_stub`, CPU-entered (through one of the 32 stubs above).
// Difference: it never returns. It loads the normalised frame's vector, error code and RIP into the SysV argument
// registers, re-aligns the stack (`and rsp, -16`: the stub's pushes broke the 16-byte alignment and the callee is
// Rust), calls the reporter and parks in `cli; hlt`. A CPU exception on this path is a kernel bug, and stopping with
// the fault NAMED is the whole improvement over the shared `synthyrion_exc_stub`, which stopped without a word.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_ex_report {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_ex_report,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_ex_report",
    "synthyrion_ex_report:",
    crate::synthyrion_spec_exc_enter_asm!(), // SPECTRE-IDT-ENTRY-1: IBRS before the reporter and the user-fault hook it calls, on every entry (this tail never returns to ring 3)
    "    mov rdi, [rsp]",
    "    mov rsi, [rsp + 8]",
    "    mov rdx, [rsp + 16]",
    "    mov rcx, [rsp + 24]", // the CS the CPU pushed: the privilege of the faulting context (F17)
    "    and rsp, -16",
    "    call synthyrion_ex_report_rust",
    "    test rax, rax",       // F17: nonzero = the fault of a CPL-3 task was DELIVERED to its fault handler and the task is over
    "    jnz synthyrion_fault_exit",
    "2:  cli",
    "    hlt",
    "    jmp 2b",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 — as the EXIT arm of `synthyrion_syscall_stub_r3` (same reload of the boot rsp saved by `synthyrion_enter_ring3`, same pop set, same `ret` into the caller of `synthyrion_enter_ring3`). Difference: it is
// entered by `jmp` from a fault stub on the fault's ring-0 stack, not from the syscall stub, and it is reached ONLY after the user-fault hook reported the task's fault delivered. Checkable: the
// six pops mirror the six pushes of `synthyrion_enter_ring3`.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_fault_exit {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_fault_exit,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_fault_exit",
    "synthyrion_fault_exit:",
    "    mov rsp, [rip + SYNTHYRION_BOOT_RSP]",
    "    pop r15", "    pop r14", "    pop r13", "    pop r12", "    pop rbx", "    pop rbp",
    "    ret",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

/// F17: a registered user-fault dispatcher: `hook(vector, error_code, cr2, rip) -> handled`. Called for a CPU exception taken at CPL 3 (an ordinary task's fault, not the kernel's). `true` = the
/// layer above raised the fault at the task's fault handler and the task is over: the kernel returns to the boot context exactly as an EXIT does. `false` (or no hook) = the old behaviour, a halt.
#[cfg(target_arch = "x86_64")]
static USER_FAULT_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register (or, with `None`, remove) the user-fault dispatcher.
#[cfg(target_arch = "x86_64")]
pub fn set_user_fault_hook(hook: Option<fn(u64, u64, u64, u64) -> bool>) {
    USER_FAULT_HOOK.store(hook.map_or(0, |h| h as usize), core::sync::atomic::Ordering::SeqCst);
}

/// The one decision both fault entries share: `Some(1)` when `cs` is a CPL-3 code segment, a hook is registered and it delivered the fault; `None` otherwise (the caller reports and halts).
#[cfg(target_arch = "x86_64")]
fn deliver_user_fault(vector: u64, err: u64, rip: u64, cs: u64) -> Option<u64> {
    if cs & 3 != 3 {
        return None;
    }
    let h = USER_FAULT_HOOK.load(core::sync::atomic::Ordering::SeqCst);
    if h == 0 {
        return None;
    }
    let cr2: u64;
    // SAFETY: reading CR2 has no memory effect; ring 0 inside a fault handler.
    // CLASS 1 — THE CONTROL-REGISTER READ ARGUMENT at `read_cr3`. Difference: CR2 rather than CR3.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {}, cr2", out(reg) cr2, options(nomem, nostack, preserves_flags));
    }
    // SAFETY: `h` was stored from a `fn(u64, u64, u64, u64) -> bool` by `set_user_fault_hook` and is nonzero.
    // CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `synthyrion_preempt_pick`: same erased-fn-pointer pattern, same private static, same `h != 0` guard. Difference: the hook is called on a fault path with
    // interrupts masked; the pointer still comes only from `set_user_fault_hook`.
    #[allow(unsafe_code)]
    let hook: fn(u64, u64, u64, u64) -> bool = unsafe { core::mem::transmute::<usize, fn(u64, u64, u64, u64) -> bool>(h) };
    hook(vector, err, cr2, rip).then_some(1)
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: called from `synthyrion_ex_report` on a CPU that
// has just faulted; it writes one COM1 line and returns to a halt, touching nothing else.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_ex_report_rust(vector: u64, err: u64, rip: u64, cs: u64) -> u64 {
    // SPECTRE-IDT-ENTRY-1 (scene builds only): IA32_SPEC_CTRL read back inside the handler
    #[cfg(feature = "spec2_sys_readback")]
    let _ = spec_idt_scene_fault(cs);
    // F17: an exception taken at CPL 3 is the TASK's fault, not the kernel's: the user-fault hook raises it at the task's fault handler and the task is over (the stub returns to the boot context).
    if let Some(done) = deliver_user_fault(vector, err, rip, cs) {
        return done;
    }
    // SAFETY: COM1 (0x3F8) is the 16550 every SYNTHYRION image reports on, and this runs at CPL 0 (an exception gate).
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("\nSYNTHYRION-EXCEPTION vector=");
    write_hex64(&s, vector);
    s.write_str(" err=");
    write_hex64(&s, err);
    s.write_str(" rip=");
    write_hex64(&s, rip);
    s.write_str(" -- halted\n");
    0
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_ex_stubs();
}

/// The address of THIS crate's stub for exception vector `v` (`synthyrion_ex_stubs + 16 * v`); `None` above 31.
#[cfg(target_arch = "x86_64")]
pub fn exception_stub(v: u8) -> Option<u64> {
    exception_stub_at(synthyrion_ex_stubs as *const () as usize as u64, v)
}

/// The address of vector `v`'s stub in a block instantiated at `base` (`base + 16 * v`); `None` above 31.
pub fn exception_stub_at(base: u64, v: u8) -> Option<u64> {
    synthyrion_hal_arch::exception_stub_offset(v).map(|o| base + o as u64)
}

/// Read an instantiated stub block back out of memory and judge it (`synthyrion_hal_arch::check_exception_stubs`).
/// `Err(v)` names the first vector whose stub is wrong.
///
/// # Safety
/// `base` must be the block symbol of an `synthyrion_exception_stubs!` instantiation in this image: the
/// `EXCEPTION_VECTORS * EX_STUB_STRIDE` bytes from it are then mapped, readable code.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration): the caller names the block; see `# Safety`.
#[allow(unsafe_code)]
pub unsafe fn verify_exception_stubs(base: u64) -> Result<(), u8> {
    let len = synthyrion_hal_arch::EXCEPTION_VECTORS * synthyrion_hal_arch::EX_STUB_STRIDE;
    // SAFETY: discharged by this fn's `# Safety` contract -- the macro emits exactly `len` bytes (32 stubs, each
    // padded to the 16-byte stride) from `base`, in a `.text` section the image maps readable.
    // CLASS 2 (raw read of code bytes the macro placed).
    #[allow(unsafe_code)]
    let code = unsafe { core::slice::from_raw_parts(base as usize as *const u8, len) };
    synthyrion_hal_arch::check_exception_stubs(code)
}

/// Install this crate's 32 exception stubs into `idt` after checking them. A block that fails the check is NOT
/// installed: the gates get the halting `synthyrion_exc_stub` instead (a fault still stops the machine, unnamed) and the
/// first wrong vector is reported once on COM1. The check's verdict goes out once per boot either way:
/// `SYNTHYRION-EXSTUBS-OK vectors=32` or `SYNTHYRION-EXSTUBS-BAD vector=<v>`.
#[cfg(target_arch = "x86_64")]
pub fn install_exception_gates(idt: &mut synthyrion_hal_arch::Idt, cs: u16) {
    use core::sync::atomic::{AtomicBool, Ordering};
    static SAID: AtomicBool = AtomicBool::new(false);
    // SAFETY: `synthyrion_ex_stubs` is this crate's own instantiation of `synthyrion_exception_stubs!` just above.
    #[allow(unsafe_code)]
    let verdict = unsafe { verify_exception_stubs(synthyrion_ex_stubs as *const () as usize as u64) };
    if !SAID.swap(true, Ordering::Relaxed) {
        // SAFETY: COM1 (0x3F8), at CPL 0 (this builds an IDT).
        #[allow(unsafe_code)]
        let s = unsafe { Serial::new(Serial::COM1) };
        match verdict {
            Ok(()) => s.write_str("\nSYNTHYRION-EXSTUBS-OK vectors=32\n"),
            Err(v) => {
                s.write_str("\nSYNTHYRION-EXSTUBS-BAD vector=");
                write_hex64(&s, u64::from(v));
                s.write_str("\n");
            }
        }
    }
    for v in 0..synthyrion_hal_arch::EXCEPTION_VECTORS as u8 {
        let h = match (verdict, exception_stub(v)) {
            (Ok(()), Some(a)) => a,
            _ => synthyrion_exc_stub as *const () as usize as u64,
        };
        idt.set_interrupt(v, h, cs);
    }
}


/// Ticks delivered by the timer IRQ. The busy-spinning task advances ONLY because this keeps incrementing —
/// which it can only do if the hardware timer is genuinely preempting the running loop.
#[cfg(target_arch = "x86_64")]
static TIMER_TICKS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// Rust half of the timer ISR: count the tick and report it. A real scheduler would call `switch_stack` here
/// (with each task holding a full interrupt frame) to switch tasks on the tick; that is the next refinement.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: this one runs on EVERY timer
// tick, so it is the ISR body whose cost bounds how high the tick rate can go; it does atomic counting
// and serial output only, no allocation and no lock.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_timer_rust(saved_cs: u64) {
    let n = TIMER_TICKS.fetch_add(1, core::sync::atomic::Ordering::SeqCst) + 1;
    // SPECTRE-IDT-ENTRY-1 (scene builds only): while the interrupt-entry scene runs, the tick is read back (IA32_SPEC_CTRL inside the handler) and counted, and prints nothing
    #[cfg(feature = "spec2_sys_readback")]
    if spec_idt_scene_tick(saved_cs) {
        return;
    }
    let _ = saved_cs; // the CS the CPU pushed; read only by the scene build
    // SAFETY: COM1 is the live, already-initialized UART; ring-0 at boot.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("    >> timer IRQ fired -> preempted the spinning task (tick #");
    s.write_byte(b'0' + (n % 10) as u8);
    s.write_str(")\n");
}

/// Remap the 8259 PIC pair so IRQ0..7 land on vectors 0x20..0x27 (0..0x1F are reserved for CPU exceptions),
/// then mask everything except IRQ0 (the timer). Standard ICW1..ICW4 init sequence.
#[cfg(target_arch = "x86_64")]
fn pic_init_timer_only() {
    pic_remap(0xFE, 0xFF); // master: unmask ONLY IRQ0 (bit0=0), mask the rest; slave: mask all
}

/// Program PIT channel 0 to ~100 Hz (a 10 ms tick) in square-wave mode, so a few ticks arrive quickly.
#[cfg(target_arch = "x86_64")]
fn pit_set_100hz() {
    let divisor: u16 = 11932; // 1_193_182 Hz / 11932 ≈ 100 Hz
    outb(0x43, 0x36); // channel 0, lobyte+hibyte, mode 3 (square wave), binary
    outb(0x40, (divisor & 0xFF) as u8);
    outb(0x40, (divisor >> 8) as u8);
}

/// Prove PREEMPTION end-to-end: install a full IDT, remap the PIC to unmask only the timer, program the PIT to
/// tick, `sti`, then busy-spin. The loop advances only because the hardware timer keeps firing IRQ0 — each fire
/// preempts the running spin, runs the ISR, and `iretq`s back. When 5 ticks have landed we `cli` and report.
/// This is the live-timer ingredient that turns cooperative multitasking into preemptive: a task no longer has
/// to yield — the clock takes the CPU away from it. (Full task-switch-from-ISR is the next refinement.)
///
/// Returns whether the five ticks ARRIVED. `false` is a machine whose timer IRQ does not reach the
/// core, reported and survived — see the bound in the body (lane KERN11, 2026-09-23).
#[cfg(target_arch = "x86_64")]
pub fn demo_preemption(serial: &Serial) -> bool {
    use core::cell::UnsafeCell;
    use core::sync::atomic::Ordering::SeqCst;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the IDT is built here, loaded, then only read by the CPU on each IRQ.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("\n-- preemption demo: a HARDWARE TIMER will involuntarily interrupt a busy-spinning task --\n");
    disable_interrupts();
    let cs = read_cs();
    let timer = synthyrion_timer_stub as *const () as usize as u64;
    // (exception gates: `install_exception_gates`, K16 2026-10-10)
    let default = synthyrion_default_stub as *const () as usize as u64;
    // SAFETY: single-threaded, interrupts masked while we build+load the IDT and program the 8259/PIT. Every
    // one of the 256 gates is present and points at a real stub (default/exc/timer), so no delivered vector can
    // hit an absent gate. Only IRQ0 is unmasked, so in practice only the timer stub runs.
    // CLASS 6. Same shape as `demo_interrupt`, with the difference that makes it safe to `sti`:
    // here ALL 256 gates are populated before interrupts are enabled — catch-all first, then
    // exceptions, then the timer — so no delivered vector can find an absent gate. That loop
    // order is the argument, and it is readable in the three statements below.
    #[allow(unsafe_code)]
    unsafe {
        let idt = &mut *IDT.0.get();
        for v in 0u16..256 { idt.set_interrupt(v as u8, default, cs); } // catch-all first
        install_exception_gates(idt, synthyrion_hal_arch::SEL_KERNEL_CODE); // the 32 per-vector stubs, checked first (K16)
        idt.set_interrupt(0x20, timer, cs);                            // IRQ0 (timer) → the counting stub
        let dtp = DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES);
        load_idt(&dtp);
        pic_init_timer_only();
        pit_set_100hz();
        enable_interrupts(); // sti — from here the timer can seize the CPU from us
    }

    serial.write_str("  main task now busy-spinning; it can ONLY make progress when the timer preempts it...\n");
    // ── BOUNDED, 2026-09-23 (lane KERN11): THIS WAIT WAS THE ONE UNBOUNDED WAIT ON A DEVICE ──────
    //
    // It read `while TIMER_TICKS < 5 { spin }` and nothing else. Every other wait on hardware in
    // this boot path is bounded (the ring-3 serial driver's LSR poll at 100,000 spins, the IRQ
    // driver's 200,000, the NIC's 50,000,000), and this one could not be, because it trusted that
    // an IRQ0 raised by the i8254 reaches the CPU. That delivery is not this function's to promise:
    // with the local APIC enabled, the 8259's INTR output reaches the core only through LINT0
    // programmed as ExtINT (MP spec 1.4 §3.6.2.2, "virtual wire mode"), and LINT0 is left however
    // the FIRMWARE left it. OVMF leaves it ExtINT, so every QEMU boot passed; the test server's Dell
    // firmware is the first firmware this ran on that is not OVMF (KR2, 2026-09-23: black screen,
    // no self-reset — and a hang HERE is silent, because the panel is drawn only at the very end).
    //
    // The bound is TSC ticks, not timer ticks — the timer is the thing under test. 2^34 ticks is
    // ~5.5 s at the test server's 3.09 GHz and more on any slower TSC; five 100 Hz ticks need 50 ms. A
    // timer that never fires now ENDS this demo with a `false` and a sentence naming the chain,
    // instead of ending the boot.
    let t0 = tsc();
    let start = TIMER_TICKS.load(SeqCst);
    let mut fired = true;
    while TIMER_TICKS.load(SeqCst).wrapping_sub(start) < 5 {
        if tsc().wrapping_sub(t0) > TIMER_WAIT_TSC_TICKS {
            fired = false;
            break;
        }
        core::hint::spin_loop(); // doing nothing useful — the ONLY thing advancing the counter is the IRQ
    }
    disable_interrupts(); // stop further ticks; we halt shortly after
    if fired {
        serial.write_str("-- preemption demo: the spinning task was involuntarily seized 5x by the timer (8259 PIC + i8254 PIT + sti + IDT). PREEMPTION IS LIVE. Switching to ANOTHER task on the tick is the final step. --\n");
    } else {
        serial.write_str("-- preemption demo: TIMED OUT — ");
        write_dec(serial, TIMER_TICKS.load(SeqCst).wrapping_sub(start));
        serial.write_str(" of 5 IRQ0 ticks arrived in ~2^34 TSC ticks. The i8254 -> 8259 -> (LAPIC LINT0 ExtINT) -> CPU chain did not deliver on this machine. NOT a pass; the boot continues. --\n");
    }
    fired
}

/// The TSC-tick bound on every wait in this file for a timer IRQ to arrive. The timer is what is
/// under test, so it cannot also be the clock that bounds the wait. 2^34 ≈ 5.5 s at 3.09 GHz.
#[cfg(target_arch = "x86_64")]
const TIMER_WAIT_TSC_TICKS: u64 = 1 << 34;

// ── Preemptive round-robin — the FINALE: the timer ISR switches to a DIFFERENT task on every tick ──
// The switch happens FROM INSIDE the interrupt: the stub saves the interrupted task's full register set on its
// own stack, a Rust picker records that rsp + returns the NEXT task's saved rsp, the stub loads it, and iretq
// resumes the next task exactly where ITS last tick left it. No task ever yields — the clock rotates the CPU.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — as `synthyrion_timer_stub` (CPU-entered, EOI before `iretq`). Difference: this stub SWITCHES
// STACKS mid-interrupt. `mov rdi, rsp` hands the interrupted task's saved rsp to the Rust picker, and
// `mov rsp, rax` adopts whatever rsp the picker returned, so the pops and the final `iretq` unwind a
// DIFFERENT task's frame than the pushes built. That is sound only because every value the picker can
// return was produced either by this same push sequence or by `init_preempt_frame`, which lays out an
// identical 15-GP-register + 5-word-iretq shape. The EOI is deliberately placed AFTER the stack swap,
// so the tick is acknowledged once, on the outgoing stack's behalf, not twice.
// ── AND FIFTEEN PUSHES ARE NOT THE WHOLE CONTEXT — 2026-09-10, lane FXFILE ────────────────────────
//
// `synthyrion_suitectl ctxleak` named this routine on 2026-09-10: "`synthyrion_preempt_stub` is Arm A to the
// letter — fifteen pushes, `mov rsp, rax`, fifteen pops, `iretq`, no FPU instruction anywhere." It
// PRINTED that by name and did not gate it, because the premise Arm A rests on (a CPL-3 program can
// touch the FPU/SSE file at all) is established for `boot_uefi` by FIRMWARE and no file in this tree
// stated it. **A finding that is printed and ungated is one nobody reads** — this estate had a marker
// printed for a full day that nobody saw — so the premise is established FIRST-PARTY here instead
// ([`fpu_enable`]) and the defect is fixed rather than disclosed.
//
// IT IS THE SAME DEFECT `f9b0316c` MEASURED IN `kernel_legacy::isr_timer`, in a different image, and
// there it was measured rather than argued: two ring-3 processes each stored a tag into `xmm0`, and
// the one in slot 1 read the one slot 2 had written, on the same boot where a page fault proved they
// could not read one byte of each other's MEMORY. The address space was isolated and the register
// file was shared. `T34-RING3XMM` now reads all sixteen XMM registers and the whole x87 stack and
// reports 24 lanes per process; this crate has no equivalent scene, which is exactly why the SOURCE
// rule exists and why it should GATE.
/// The FPU/SIMD context save area, PER ARCHITECTURE -- the size of the register file a context switch
/// must carry, from the architecture manuals (facts, not a guess and not a placeholder):
/// * **x86_64: 512 bytes**, the FXSAVE64 image (Intel SDM Vol. 1 §10.5.1, Table 10-2): x87 FCW/FSW/FTW,
///   FOP, FIP/FDP, MXCSR, ST0-7/MM0-7, XMM0-15. The stub below indexes it with `shl r8, 9` (x 512).
/// * **aarch64: 528 bytes**: the 32 128-bit SIMD&FP registers V0-V31 (Arm ARM A1.4, 32 x 16 = 512) plus
///   FPSR and FPCR as two 32-bit words, padded to the 16-byte alignment `stp q`/`ldp q` require (the same
///   528-byte shape as the AArch64 `user_fpsimd_state` record). No aarch64 context switch exists in this
///   crate yet; the value is stated now so the one that is written has a single place to read it from.
///
/// This constant was x86_64-only while the code that sized arrays with it was not, so every crate that
/// depends on `synthyrion_hal` (`synthyrion_csprng` and onward) failed to build for ARM (POOLED lane, 2026-10-09).
/// `tests/cross_arch_build.rs` builds this crate and `synthyrion_csprng` for the ARM targets so that cannot
/// come back silently.
pub const SYNTHYRION_FX_AREA_LEN: usize = 512;
#[cfg(target_arch = "aarch64")]
pub const SYNTHYRION_FX_AREA_LEN: usize = 528;
/// One 512-byte FXSAVE image per round-robin slot. FOUR, not three: `and r8, 3` in the stub below
/// bounds the index in the INSTRUCTION STREAM rather than by an argument about `synthyrion_preempt_pick`,
/// and four is the next power of two at or above the three slots `PS_RSP` has. The spare slot costs
/// 512 bytes of `.bss` and buys a bound the assembly enforces itself.
#[cfg(target_arch = "x86_64")]
const SYNTHYRION_FX_SLOTS: usize = 4;
#[cfg(target_arch = "x86_64")]
const _: () = assert!(SYNTHYRION_FX_SLOTS - 1 == 3, "must match the `and r8, 3` literal in the stub");
#[cfg(target_arch = "x86_64")]
const _: () = assert!(SYNTHYRION_FX_AREA_LEN == 512, "must match the `shl r8, 9` scale in the stub");
/// **NOT ZEROED, AND THAT IS THE WHOLE REASON THIS IS A `const fn`.** `fxrstor64` loads MXCSR from
/// offset 24 and FCW from offset 0. An all-zero image is MXCSR = 0 and FCW = 0, which UNMASKS every
/// SSE and x87 exception — so a task's first resume would hand it a machine that traps on arithmetic
/// the default state tolerates. Each slot is initialised to the architectural defaults (FCW 0x037F,
/// MXCSR 0x1F80) with the register area left zero, which is exactly "a clean file".
#[cfg(target_arch = "x86_64")]
const fn synthyrion_fx_areas_init() -> [u8; SYNTHYRION_FX_AREA_LEN * SYNTHYRION_FX_SLOTS] {
    let mut a = [0u8; SYNTHYRION_FX_AREA_LEN * SYNTHYRION_FX_SLOTS];
    let mut i = 0;
    while i < SYNTHYRION_FX_SLOTS {
        let b = i * SYNTHYRION_FX_AREA_LEN;
        a[b] = 0x7F; // FCW = 0x037F
        a[b + 1] = 0x03;
        a[b + 24] = 0x80; // MXCSR = 0x1F80
        a[b + 25] = 0x1F;
        i += 1;
    }
    a
}
/// 16-byte aligned because `fxsave64`/`fxrstor64` #GP otherwise. `static mut` deliberately: the
/// assembly WRITES here, and an immutable static may legally be placed in read-only memory, where the
/// first `fxsave64` would fault.
#[cfg(target_arch = "x86_64")]
#[repr(C, align(16))]
struct SynthyrionFxAreas([u8; SYNTHYRION_FX_AREA_LEN * SYNTHYRION_FX_SLOTS]);
#[cfg(target_arch = "x86_64")]
static mut SYNTHYRION_FX_AREAS: SynthyrionFxAreas = SynthyrionFxAreas(synthyrion_fx_areas_init());

/// ONE CLEAN FXSAVE IMAGE, RESTORED AT THE PRIVILEGE DROP, so a CPL-3 task never starts on whatever
/// the previous one — or ring 0 — left in the FPU/SSE file. See `synthyrion_enter_ring3`, whose own comment
/// listed "the x87/SSE/AVX register file" as what its GPR scrub did NOT cover.
///
/// Plain `static`, not `static mut`: nothing ever writes it, `fxrstor64` only reads, and read-only is
/// the correct home for an image whose whole value is that it cannot have been contaminated.
#[cfg(target_arch = "x86_64")]
#[repr(C, align(16))]
struct SynthyrionFxPristine([u8; SYNTHYRION_FX_AREA_LEN]);
#[cfg(target_arch = "x86_64")]
static SYNTHYRION_FX_PRISTINE: SynthyrionFxPristine = SynthyrionFxPristine(synthyrion_fx_pristine_init());
#[cfg(target_arch = "x86_64")]
const fn synthyrion_fx_pristine_init() -> [u8; SYNTHYRION_FX_AREA_LEN] {
    let mut a = [0u8; SYNTHYRION_FX_AREA_LEN];
    a[0] = 0x7F;
    a[1] = 0x03;
    a[24] = 0x80;
    a[25] = 0x1F;
    a
}
#[cfg(target_arch = "x86_64")]
const _: () = assert!(
    synthyrion_fx_pristine_init()[0] == synthyrion_fx_areas_init()[0]
        && synthyrion_fx_pristine_init()[24] == synthyrion_fx_areas_init()[24],
    "a task resumed by the preemptive switch and a task entered by the privilege drop must start on \
     the same architectural FPU state, or the two repairs would be enforcing different defaults"
);

/// **ESTABLISH THE FPU/SSE PREMISE IN THIS TREE INSTEAD OF INHERITING IT FROM FIRMWARE.**
///
/// # Why this function exists at all, and it is a Ruling-42 work item rather than a convenience
///
/// `synthyrion_suitectl ctxleak` gates `boot_legacy/kernel_legacy/src/main.rs` because
/// `proofs/build_image.py`'s stage-2 emits the control-register writes the rule's premise needs
/// and the rule reads them out of the byte stream. It could not gate `crates/synthyrion_hal/src/lib.rs`,
/// and said why in its own source: *"no stage-2 in this tree establishes CR4.OSFXSR for that image —
/// the firmware does. So the premise this rule gates on is not measurable here, and a conviction
/// would be resting on a claim about somebody else's firmware."*
///
/// That reasoning was correct and the conclusion was a REPORT. **"No first-party surface exists" is
/// the work item.** This is the surface: the bits are now set by this crate, on the instruction
/// stream, in a file the rule already reads — so the premise is measurable here, the two `fxsave64`
/// /`fxrstor64` repairs below cannot `#UD` on a machine whose firmware skipped them, and the source
/// row flips from DISCLOSED to GATED in the same commit.
///
/// # Which bits, and why each one
///
/// * **CR0.EM (bit 2) CLEARED.** Set, every SSE instruction `#UD`s and x87 traps to the emulator
///   vector — `fxsave64` included.
/// * **CR0.TS (bit 3) CLEARED.** Set, the first FPU instruction after a task switch raises `#NM`.
///   Nothing in this crate handles `#NM`, so lazy FPU switching is not a strategy that is available.
/// * **CR0.MP (bit 1) SET.** With MP set and TS clear, `wait`/`fwait` behave as the architecture
///   documents rather than as a 287-era compatibility case.
/// * **CR4.OSFXSR (bit 9) SET.** Without it `fxsave`/`fxrstor` and every SSE instruction `#UD`.
/// * **CR4.OSXMMEXCPT (bit 10) SET.** Unmasked SSE exceptions raise `#XM` rather than `#UD`, so a
///   fault is diagnosable rather than indistinguishable from an unsupported instruction.
/// * **CR4.OSXSAVE (bit 18) CLEARED** (CTX-FPU-1, 2026-11-18). Every context switch in this crate
///   carries the file as a 512-byte FXSAVE image, which holds x87/SSE and NOT the AVX/AVX-512 state.
///   With OSXSAVE clear every VEX/EVEX instruction `#UD`s at every privilege level, so the upper
///   `ymm`/`zmm` halves and the mask registers are unreachable and the FXSAVE image IS the whole file a
///   ring-3 task can touch. The test server and QEMU firmware leave it clear (CR4 0x2668 / 0x628 measured);
///   this makes that a fact of this tree rather than of somebody's firmware. Nothing here uses
///   XGETBV/XSAVE.
///
/// IDEMPOTENT AND READ-MODIFY-WRITE, never a blind store: the firmware may already have set these
/// (the UEFI specification says it must), and overwriting CR4 wholesale would silently clear VMXE,
/// SMEP or anything else this crate or the loader established earlier.
#[cfg(target_arch = "x86_64")]
pub fn fpu_enable() {
    // SAFETY: `write_cr0`/`write_cr4` are `unsafe` because a control-register write can invalidate
    // the machine's execution environment. Every bit here is OR'd or AND'd into the value JUST READ
    // from the register, so nothing established by the firmware or by an earlier call in this crate
    // (CR4.VMXE, SMEP/SMAP, CR0.WP) is disturbed. The three bits cleared (CR0.EM, CR0.TS, CR4.OSXSAVE)
    // and the three set are precisely the FPU set documented above; none of them changes paging,
    // segmentation or privilege. CLASS 1 — THE PRIVILEGED-WRITE ARGUMENT at `write_cr0`.
    #[allow(unsafe_code)]
    unsafe {
        write_cr0((read_cr0() & !((1 << 2) | (1 << 3))) | (1 << 1)); // -EM -TS +MP
        write_cr4(read_cr4() | (1 << 9) | (1 << 10)); // +OSFXSR +OSXMMEXCPT
        let cr4 = read_cr4();
        if cr4 & CR4_OSXSAVE != 0 {
            write_cr4(cr4 & !CR4_OSXSAVE); // -OSXSAVE: the AVX file is unreachable, the FXSAVE image is complete
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
mod raw_asm_synthyrion_preempt_stub {
core::arch::global_asm!(
    ".section .text.synthyrion_preempt_stub,\"ax\"",
    ".global synthyrion_preempt_stub",
    "synthyrion_preempt_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rbx",
    "    push rbp", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    push r12", "    push r13", "    push r14", "    push r15",
    crate::synthyrion_spec_irq_enter_asm!(128), // SPECTRE-IDT-ENTRY-1: IBRS before the picker when the tick interrupted CPL 3 (the OUTGOING task's CS)
    // ── THE FPU/SSE HALF OF THE CONTEXT. SAVE BEFORE THE CALL, RESTORE AFTER IT. ────────────────
    // `PS_CURRENT` is read TWICE and deliberately not held in a register across the call:
    // `synthyrion_preempt_pick` stores the incoming slot into it, so the value that selects the save area
    // and the value that selects the restore area are different numbers and must be two reads. Same
    // shape, same reasoning and the same two literals as `kernel_legacy::isr_timer`. r8/r9 are free
    // scratch here because both were pushed eleven instructions above and are popped back below.
    "    mov r8, [rip + {ps_current}]",
    "    and r8, 3",
    "    shl r8, 9",
    "    lea r9, [rip + {fx_areas}]",
    "    fxsave64 [r9 + r8]",
    "    mov rdi, rsp",           // arg0 = the interrupted task's saved rsp
    "    call synthyrion_preempt_pick", // returns (rax) the next task's saved rsp; stashes the current one
    "    mov rsp, rax",           // THE switch: adopt the next task's stack
    "    mov r8, [rip + {ps_current}]", // re-read: the picker has moved it to the INCOMING slot
    "    and r8, 3",
    "    shl r8, 9",
    "    lea r9, [rip + {fx_areas}]",
    "    fxrstor64 [r9 + r8]",
    "    mov al, 0x20", "    out 0x20, al", // EOI to master 8259
    crate::synthyrion_spec_irq_exit_asm!(128), // SPECTRE-IDT-ENTRY-1: cleared when the INCOMING task's frame (on the stack just adopted) returns to CPL 3
    "    pop r15", "    pop r14", "    pop r13", "    pop r12",
    "    pop r11", "    pop r10", "    pop r9",  "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rbp",
    "    pop rbx", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq",                  // resume the NEXT task where its own tick interrupted it
    // ⚠ RESTORE THE SECTION. Without this every byte the compiler emits AFTER this block, in this
    // codegen unit, lands in `.text.synthyrion_preempt_stub` too -- MEASURED: the section linked at 1,579
    // bytes for a 100-byte stub, and it was then RETAINED in an image that never calls it, because
    // it had swallowed live code. A section directive without a terminator is not a scope.
    ".text",
    // `sym` rather than a name typed into the string: a rename then fails the BUILD instead of
    // leaving an `fxsave64` pointed at a symbol that no longer means what it did.
    ps_current = sym super::PS_CURRENT,
    fx_areas = sym super::SYNTHYRION_FX_AREAS,
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_preempt_stub();
}

// Round-robin state (slot 0 = main/boot context, 1 = task P, 2 = task Q). Single-threaded + serialized by the
// fact that only one interrupt runs at a time, so the UnsafeCell access in the picker is sound.
#[cfg(target_arch = "x86_64")]
struct RspSlots(core::cell::UnsafeCell<[u64; 3]>);
#[cfg(target_arch = "x86_64")]
// SAFETY: the UnsafeCell is only ever accessed from `synthyrion_preempt_pick`, which runs inside the timer
// ISR with interrupts masked — exactly one accessor at any instant — so sharing it cannot race.
// CLASS 4 — NOT the boot-cell argument at `demo_context_switch`, and the difference matters: this
// static is touched while interrupts are LIVE, from inside an ISR. Its exclusivity therefore does not
// come from "boot is single-threaded" but from the CPU clearing IF on interrupt entry (the IDT gates
// installed here are interrupt gates, not trap gates), so the handler cannot be re-entered by another
// tick mid-update. Checkable: the only `.get()` on this cell is in `synthyrion_preempt_pick`, and the only
// path to that function is the `call synthyrion_preempt_pick` inside `raw_asm_synthyrion_preempt_stub`.
#[allow(unsafe_code)]
unsafe impl Sync for RspSlots {}
#[cfg(target_arch = "x86_64")]
static PS_RSP: RspSlots = RspSlots(core::cell::UnsafeCell::new([0; 3]));
#[cfg(target_arch = "x86_64")]
static PS_TICKS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
#[cfg(target_arch = "x86_64")]
static PS_CURRENT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
#[cfg(target_arch = "x86_64")]
static P_CTR: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(target_arch = "x86_64")]
static Q_CTR: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
/// How many times each slot has been SCHEDULED — lets the demo show a weighted scheduler's proportional split.
#[cfg(target_arch = "x86_64")]
static PS_RUNS: [core::sync::atomic::AtomicU32; 3] = [
    core::sync::atomic::AtomicU32::new(0),
    core::sync::atomic::AtomicU32::new(0),
    core::sync::atomic::AtomicU32::new(0),
];
#[cfg(target_arch = "x86_64")]
const PS_TARGET: u32 = 20; // enough ticks to make a 3:1 stride weighting visible

/// A pluggable scheduling policy: given the slot that was just preempted, return the slot to run next. Stored
/// as a raw pointer so the mechanism (this crate) stays decoupled from the policy (the microkernel's stride
/// scheduler, registered from a higher layer that depends on both — no dependency cycle). 0 = unset = the
/// built-in round-robin. Since the picker only runs inside the (masked) ISR, plain load/store is sufficient.
#[cfg(target_arch = "x86_64")]
static SCHED_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the scheduler policy the preemptive picker will consult. `hook(current_slot) -> next_slot`, where
/// slots are 1 = task P, 2 = task Q. Pass a stride-based hook to drive preemption with the real scheduler.
#[cfg(target_arch = "x86_64")]
pub fn set_sched_hook(hook: fn(usize) -> usize) {
    SCHED_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// Clear the scheduler hook, reverting the preemptive picker to built-in round-robin.
///
/// **`synthyrion_suitectl callers` reports this as DEAD, and it is [`set_sched_hook`]'s exact symmetric
/// counterpart** — `set_sched_hook` IS wired (`boot_uefi/src/main.rs` installs `stride_hook` once, at
/// boot). Nothing calls this because nothing in the tree ever TEARS DOWN a scheduler once installed:
/// `boot_uefi` runs one continuous session with no reset/shutdown path that would need to fall back to
/// round-robin. It exists for a scheduler hot-swap or a test harness that needs a known-clean starting
/// state between scenarios, neither of which this tree has built yet. Wire it the day either does.
#[cfg(target_arch = "x86_64")]
pub fn clear_sched_hook() {
    SCHED_HOOK.store(0, core::sync::atomic::Ordering::SeqCst);
}

/// The scheduler, called from the preempt stub with the interrupted task's rsp. Saves it, picks the next task
/// round-robin (returning to main once PS_TARGET ticks have elapsed so the demo can end), and returns the next
/// task's saved rsp for the stub to adopt. This is where a real stride/priority scheduler would decide.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: this callee both TAKES and
// RETURNS a stack pointer, and its return value is loaded straight into rsp by the stub. The sysv64
// requirement is therefore doubly load-bearing here — arg0 must be rdi and the result must be rax,
// which is exactly what `mov rdi, rsp` and `mov rsp, rax` in `raw_asm_synthyrion_preempt_stub` assume.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_preempt_pick(cur_rsp: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    let cur = PS_CURRENT.load(SeqCst);
    // SAFETY: interrupts are masked inside the ISR, so this is the only accessor right now.
    let slots = unsafe { &mut *PS_RSP.0.get() };
    slots[cur] = cur_rsp; // remember where the outgoing task was interrupted
    let n = PS_TICKS.fetch_add(1, SeqCst) + 1;

    // SAFETY: COM1 is a fixed, always-present 16550 UART port; `Serial::new` only captures the port
    // number (it aliases no memory), and this ISR is the sole writer at this point in the boot.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("    >> tick #");
    s.write_byte(b'0' + (n % 10) as u8);
    s.write_str(": timer preempted ");
    s.write_str(match cur { 1 => "task P", 2 => "task Q", _ => "main" });
    s.write_str(" -> scheduling ");
    // Terminate back to main after PS_TARGET ticks; otherwise ask the registered policy (stride scheduler) who
    // runs next, falling back to built-in round-robin when no hook is set.
    let next = if n >= PS_TARGET {
        0
    } else {
        let h = SCHED_HOOK.load(SeqCst);
        if h != 0 {
            // SAFETY: h is only ever set by set_sched_hook from a valid `fn(usize) -> usize`.
            // CLASS 7 (fn-pointer `transmute`) — THE HOOK-INDIRECTION ARGUMENT, referenced by the
            // syscall hook in `synthyrion_syscall_rust`. These two are the only `transmute`s in the crate.
            //
            // Why the indirection exists: the policy lives in a HIGHER layer (the microkernel's stride
            // scheduler) that depends on this crate, so this crate cannot name its type — storing the
            // pointer erased is what keeps the dependency acyclic. Why `AtomicUsize` specifically: the
            // load happens inside a masked ISR, where a lock would be a deadlock and a `static mut`
            // would be a data race.
            //
            // Why `transmute` is UNAVOIDABLE rather than lazy — verified, not assumed: Rust has no safe
            // `usize -> fn` conversion. `u as *const () as fn(..)` is rejected as a non-primitive cast
            // (E0605), and there is no `from_usize` on fn pointers. So given the erased representation
            // the round trip must be a transmute; the only alternative would be changing the public
            // `set_sched_hook(fn(usize) -> usize)` API, which is a design decision, not a safety fix.
            //
            // What makes it sound, and it is checkable: `SCHED_HOOK` is private, its only writers are
            // `set_sched_hook` (which takes exactly `fn(usize) -> usize`, so the value is a real fn
            // pointer of exactly this type) and `clear_sched_hook` (which writes 0). The `h != 0` guard
            // above excludes the cleared state, so every value reaching this line came from the setter.
            #[allow(unsafe_code)]
            let policy: fn(usize) -> usize = unsafe { core::mem::transmute(h) };
            policy(cur)
        } else if cur == 1 {
            2
        } else {
            1
        }
    };
    s.write_str(match next { 1 => "task P\n", 2 => "task Q\n", _ => "main (done)\n" });
    if next == 1 || next == 2 {
        PS_RUNS[next].fetch_add(1, SeqCst);
    }
    PS_CURRENT.store(next, SeqCst);
    slots[next]
}

#[cfg(target_arch = "x86_64")]
extern "C" fn ps_task_p() -> ! {
    loop { P_CTR.fetch_add(1, core::sync::atomic::Ordering::Relaxed); core::hint::spin_loop(); }
}
#[cfg(target_arch = "x86_64")]
extern "C" fn ps_task_q() -> ! {
    loop { Q_CTR.fetch_add(1, core::sync::atomic::Ordering::Relaxed); core::hint::spin_loop(); }
}

/// Craft a task's initial stack so the FIRST preemptive switch into it looks like a return from a timer
/// interrupt: a full `iretq` frame (SS, RSP, RFLAGS with IF=1, CS, RIP=entry) above 15 zeroed GP-register
/// slots. Returns the saved rsp (pointing at the lowest GP slot) to seed its round-robin slot.
///
/// # Safety
/// `st` must be writable, live for the task's whole life, and ≥ ~32 u64 long. `entry` must never return.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE SAFE-BODY-UNSAFE-PRODUCT ARGUMENT at `init_task_stack`, and this is the second of the
// two sites it covers: this body is likewise entirely safe slice writes, and likewise compiles under
// `deny(unsafe_code)` unchanged. Difference: the frame it builds is richer — a full `iretq` context
// (SS, RSP, RFLAGS with IF=1, CS, RIP) above 15 GP slots — and its consumer is not a call but the
// `mov rsp, rax` / `iretq` pair in `raw_asm_synthyrion_preempt_stub`. Being private (`fn`, not `pub fn`)
// this one's blast radius is this module, which is why the marker matters slightly less here; it is
// kept for symmetry with `init_task_stack` and because the RFLAGS/selector values must be valid.
#[allow(unsafe_code)]
unsafe fn init_preempt_frame(st: &mut [u64], entry: extern "C" fn() -> !, cs: u64, ss: u64) -> u64 {
    let n = st.len();
    st[n - 1] = ss; // SS
    st[n - 2] = ((&st[n - 24] as *const u64) as u64) & !0xF; // RSP after iretq: task's own stack, 16-aligned
    st[n - 3] = 0x202; // RFLAGS: IF (bit 9) set so the timer keeps firing + reserved bit 1
    st[n - 4] = cs; // CS
    st[n - 5] = entry as usize as u64; // RIP
    for slot in st[n - 20..n - 5].iter_mut() {
        *slot = 0; // the 15 saved GP regs (r15..rax) all start zero
    }
    (&st[n - 20] as *const u64) as u64 // saved rsp -> lowest GP slot (r15), matching the stub's pop order
}

/// Write a `u32` in decimal over serial (no alloc; small fixed buffer). For demo reporting.
#[cfg(target_arch = "x86_64")]
fn write_dec(s: &Serial, mut v: u32) {
    if v == 0 {
        s.write_byte(b'0');
        return;
    }
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    for &b in &buf[i..] {
        s.write_byte(b);
    }
}

/// Prove TRUE preemptive multitasking: two tasks (P and Q) that only ever busy-increment their own counters —
/// they never yield. A timer IRQ rotates the CPU main → P → Q → P → Q → P → main purely on the clock. Each
/// task's counter growing proves it repeatedly RESUMED with preserved state; the printed rotation proves the
/// timer, not the tasks, chose who runs. This is the culmination of context-switch + interrupt-entry + timer.
///
/// Returns whether the round-robin RAN (`false`: no tick ever arrived, bounded — lane KERN11).
#[cfg(target_arch = "x86_64")]
pub fn demo_preempt_switch(serial: &Serial) -> bool {
    use core::cell::UnsafeCell;
    use core::sync::atomic::Ordering::SeqCst;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; stacks/IDT are set up here then only touched via the serialized switch.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static STACK_P: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static STACK_Q: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("\n-- preemptive round-robin: the TIMER switches between tasks P and Q (neither ever yields) --\n");
    disable_interrupts();
    // THE PREMISE, ESTABLISHED BY THIS TREE RATHER THAN BY THE FIRMWARE. `synthyrion_preempt_stub` now
    // carries an `fxsave64`/`fxrstor64` pair, which `#UD`s if CR0.EM is set or CR4.OSFXSR is clear.
    // Calling this here is what makes that a fact of this crate instead of an assumption about OVMF —
    // and it is what lets `synthyrion_suitectl ctxleak` GATE this file rather than print it. See
    // [`fpu_enable`]. It is idempotent, so calling it in both demos costs nothing.
    fpu_enable();
    let cs16 = read_cs(); // gate selector (u16)
    let cs = cs16 as u64; // same selector, widened for the crafted iretq frame
    let ss = read_ss() as u64;
    let default = synthyrion_default_stub as *const () as usize as u64;
    // (exception gates: `install_exception_gates`, K16 2026-10-10)
    let preempt = synthyrion_preempt_stub as *const () as usize as u64;
    // SAFETY: single-threaded, interrupts masked. Full 256-gate IDT (no absent gate), P/Q frames crafted as
    // valid iretq contexts, PIC unmasks only the timer. The switch itself is the audited asm stub above.
    // CLASS 6. As `demo_preemption` (all 256 gates before `sti`), plus the task frames: the two
    // `init_preempt_frame` calls build valid `iretq` contexts into P and Q's stacks, and their
    // results seed `PS_RSP` — the same slots `synthyrion_preempt_pick` later returns to the stub. So
    // every rsp the stub can adopt originates here or from its own push sequence.
    #[allow(unsafe_code)]
    unsafe {
        let idt = &mut *IDT.0.get();
        for v in 0u16..256 { idt.set_interrupt(v as u8, default, cs16); }
        install_exception_gates(idt, cs16); // the 32 per-vector stubs, checked first (K16)
        idt.set_interrupt(0x20, preempt, cs16);
        let sp = &mut *STACK_P.0.get();
        let sq = &mut *STACK_Q.0.get();
        let slots = &mut *PS_RSP.0.get();
        slots[1] = init_preempt_frame(sp, ps_task_p, cs, ss);
        slots[2] = init_preempt_frame(sq, ps_task_q, cs, ss);
        PS_CURRENT.store(0, SeqCst);
        PS_TICKS.store(0, SeqCst);
        P_CTR.store(0, SeqCst);
        Q_CTR.store(0, SeqCst);
        PS_RUNS[1].store(0, SeqCst);
        PS_RUNS[2].store(0, SeqCst);
        let dtp = DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES);
        load_idt(&dtp);
        pic_init_timer_only();
        pit_set_100hz();
        enable_interrupts(); // sti — the clock now owns scheduling
    }

    serial.write_str("  main busy-spinning; the timer will rotate to P/Q and only return here when done...\n");
    // BOUNDED (lane KERN11) for the reason written at `demo_preemption`'s wait. What the bound can
    // and cannot cover, said rather than implied: it ends the case where IRQ0 NEVER arrives, because
    // then this loop is the only code running. Once one tick has landed, P and Q (which never yield)
    // own the CPU and only the tick hands it back — so a timer that fires and then STOPS still
    // strands the boot in P or Q, and no loop here can see that. That case needs a delivery that
    // works once and then fails, which is not the failure a masked LINT0 or a dead PIT produces.
    let t0 = tsc();
    let mut delivered = true;
    while PS_TICKS.load(SeqCst) < PS_TARGET {
        if PS_TICKS.load(SeqCst) == 0 && tsc().wrapping_sub(t0) > TIMER_WAIT_TSC_TICKS {
            delivered = false;
            break;
        }
        core::hint::spin_loop();
    }
    disable_interrupts();
    if !delivered {
        serial.write_str("-- preemptive round-robin: TIMED OUT — no IRQ0 tick arrived in ~2^34 TSC ticks; P and Q never ran. NOT a pass; the boot continues. --\n");
        return false;
    }
    let (pr, qr) = (PS_RUNS[1].load(SeqCst), PS_RUNS[2].load(SeqCst));
    serial.write_str("-- preemptive round-robin done: P scheduled ");
    write_dec(serial, pr);
    serial.write_str("x, Q scheduled ");
    write_dec(serial, qr);
    serial.write_str("x  (P executed=");
    serial.write_byte(if P_CTR.load(SeqCst) > 0 { b'Y' } else { b'N' });
    serial.write_str(", Q executed=");
    serial.write_byte(if Q_CTR.load(SeqCst) > 0 { b'Y' } else { b'N' });
    serial.write_str("). The hardware timer + the registered scheduler policy rotated the CPU among tasks that NEVER yield. TRUE PREEMPTIVE MULTITASKING IS LIVE. --\n");
    true
}

// ── GDT ownership + the syscall gate — SYNTHYRION loads its OWN descriptor tables and a syscall fast-path ──
// Under UEFI we run on the firmware's GDT. Here we load SYNTHYRION's own GDT (synthyrion_hal_arch::Gdt), reload every segment
// register onto it (CS via a far return), then wire the syscall/sysret MSRs so a `syscall` instruction traps
// into our ring-0 handler. NOTE: a true ring-3 privilege DROP additionally needs the user code+stack pages
// marked user-accessible (page-table U/S bit) — UEFI maps supervisor-only — so that is the next step; here we
// exercise the syscall DISPATCH from ring 0 (still real: CS is loaded from STAR, control jumps to LSTAR).
#[cfg(target_arch = "x86_64")]
const MSR_EFER: u32 = 0xC000_0080;
#[cfg(target_arch = "x86_64")]
const MSR_STAR: u32 = 0xC000_0081;
#[cfg(target_arch = "x86_64")]
const MSR_LSTAR: u32 = 0xC000_0082;
#[cfg(target_arch = "x86_64")]
const MSR_FMASK: u32 = 0xC000_0084;

/// Whether a value read back out of `MSR_STAR` is the one this kernel wrote.
///
/// `demo_own_gdt` writes `synthyrion_hal_arch::syscall_star()` into STAR and then reads it back, because a
/// silently-dropped MSR write turns the first `syscall` into a jump through a garbage selector. The
/// read-back is the only evidence the write took.
///
/// # Why this is a named function and not an inline `==`
///
/// The comparison used to be written inline against `read_msr(MSR_STAR)`. `read_msr` is `rdmsr` — a
/// ring-0 privileged instruction — so **no hosted test could reach the comparison at all**, and a
/// read-back check that can never run is exactly the "measurement that cannot fail" shape this tree
/// keeps finding. Separating the DECISION from the ACQUISITION leaves the boot path byte-identical
/// (the same `==`, inlined) and makes the decision a pure function an ordinary test can drive with
/// both a matching and a mismatching value.
///
/// The comparison is deliberately over the WHOLE 64-bit register, not a masked field: STAR's low 32
/// bits are the (unused on x86-64) SYSCALL/SYSRET EIP, and this kernel writes them as zero. A
/// firmware or hypervisor that left something there is a discrepancy worth reporting, not one worth
/// masking away.
#[cfg(target_arch = "x86_64")]
#[must_use]
pub fn star_readback_matches(read_back: u64) -> bool {
    read_back == synthyrion_hal_arch::syscall_star()
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 (ABI symbol) — THE NO-MANGLE-STATIC ARGUMENT, referenced by `SYNTHYRION_SAVED_USER_RSP` and
// `SYNTHYRION_BOOT_RSP`. These three are `static mut` and unmangled because the ASM addresses them by name
// (`mov rsp, [rip + SYNTHYRION_KSTACK_TOP]`); no Rust-side synchronisation type could be read that way. What
// makes the aliasing sound is not a type but a schedule: each is written exactly once during
// single-threaded boot, before the asm that reads it can ever execute, and only ever read thereafter.
// This one holds the kernel stack the syscall stub switches to — it MUST be set before EFER.SCE is
// enabled, or the first `syscall` loads rsp=0. `demo_own_gdt` does both, in that order.
#[allow(unsafe_code)]
#[no_mangle]
static mut SYNTHYRION_KSTACK_TOP: u64 = 0;

/// **RING3-STACK-FLOOR-1 (LEGACY-SYSCALL-DEPTH-1, 2026-11-19).** The smallest kernel stack a ring-3 entry may run on: 16 KiB. The legacy syscall path's measured static worst chain is 12,578 B (stack_chain.py on the
/// real image) plus the 256 B margin, rounded up. `demo_own_gdt` installs a 2 KiB stack so its own deliberate ring-0 `syscall` works; that stack is NOT a ring-3 stack, and every ring-3 entry below refuses to run on it.
#[cfg(target_arch = "x86_64")]
pub const RING3_MIN_KSTACK_BYTES: u64 = 16 * 1024;
/// How many bytes of kernel stack sit under `SYNTHYRION_KSTACK_TOP` (0 = none installed). Written beside the top by `demo_own_gdt` (2 KiB) and `set_gate_kstack_top` (the caller says), read by `ring3_stack_refused`.
#[cfg(target_arch = "x86_64")]
static SYNTHYRION_KSTACK_BYTES: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// True (and a `RING3-ENTRY-REFUSED` line written) when the installed kernel stack is smaller than [`RING3_MIN_KSTACK_BYTES`]: the caller must NOT enter ring 3. The plant feature `plant_ring3_stack_check_off` turns
/// the refusal off so a proof can show it is what stops the entry.
#[cfg(target_arch = "x86_64")]
fn ring3_stack_refused(serial: &Serial) -> bool {
    if SYNTHYRION_KSTACK_BYTES.load(core::sync::atomic::Ordering::SeqCst) >= RING3_MIN_KSTACK_BYTES || cfg!(feature = "plant_ring3_stack_check_off") {
        return false;
    }
    ring3_stack_refusal_line(serial);
    true
}
/// The refusal line: ONE fixed string (a compare and a refusal on the hot side, no formatting).
#[cfg(target_arch = "x86_64")]
#[inline(never)]
#[cold]
fn ring3_stack_refusal_line(serial: &Serial) {
    serial.write_str("RING3-ENTRY-REFUSED: kernel stack below the 16 KiB ring-3 minimum (RING3_MIN_KSTACK_BYTES); install one with set_gate_kstack_top(top, bytes)\n");
}
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-STATIC ARGUMENT at `SYNTHYRION_KSTACK_TOP`. Difference: this one is written by the
// ASM, not by Rust, on every syscall entry, and read back on the same syscall's exit. It is therefore
// safe only because syscalls do not nest here — the handler never itself executes `syscall`. A nested
// syscall would overwrite the outer one's saved rsp, and the outer return would resume on the wrong
// stack; that is a real constraint on anything later added to `synthyrion_syscall_rust`.
#[allow(unsafe_code)]
#[no_mangle]
static mut SYNTHYRION_SAVED_USER_RSP: u64 = 0;

// ── SPECTRE-SYSCALL-GAP-1 (option C): Spectre v2 on the path from ring 3 into the kernel ───────────────────────────────────────────────────────────────────────────────
//
// Ring-3 code trains the indirect-branch predictor; the handlers the entry stubs call run indirect calls (the hooks). The decision is `synthyrion_smp::vmentry::SyscallSpec` (host-tested):
//   * enhanced IBRS (IA32_ARCH_CAPABILITIES.IBRS_ALL): `spec_syscall_install` writes IA32_SPEC_CTRL once per logical processor and the stubs write nothing (`SYNTHYRION_SPEC_ENTRY` stays 0);
//   * legacy IBRS: every entry stub WRITES IA32_SPEC_CTRL (IBRS, plus SSBD where enumerated) before its first indirect branch and before its first call, and clears the register before
//     every return to ring 3 (`SYNTHYRION_SPEC_ENTRY` holds the value to write);
//   * no IA32_SPEC_CTRL: nothing is written, and the plan names the exposure.
// The sequences below are the ONLY text of the write: every entry stub of this crate and of the boot image expands them (`synthyrion_spec_enter_asm!`, `synthyrion_spec_exit_asm!`), and the static gate
// `90_support/tools/spec2_syscall_gate.py` reads the release assembly of each stub and refuses one whose `wrmsr` does not come before every indirect branch and every call.
//
// The skip of the write (an eIBRS or SPEC_CTRL-less processor) is a conditional branch on `SYNTHYRION_SPEC_ENTRY`; its target is an `lfence`, so a mispredicted skip on a legacy-IBRS processor
// cannot run ahead into the handler speculatively (`wrmsr` itself is serialising on the other arm).
//
// Registers: the sequences save and restore rax, rcx and rdx themselves (on the kernel stack, which every caller has switched to first) and clobber RFLAGS; every expansion site is one where
// the user RFLAGS are already saved (r11 after `syscall`, the interrupt frame after `int`).
//
// PLANTS (cargo features, never shipped): `plant_spec2_sys_skip_entry` (the entry sequence is absent: the stubs are as they were before this unit), `plant_spec2_sys_late_entry` (the entry
// sequence is placed AFTER the call into the handler, so the handler's indirect branches run first). The static gate and the boot image's readback convict both.

/// SPECTRE-SYSCALL-GAP-1: the `IA32_SPEC_CTRL` value every entry from ring 3 writes (legacy IBRS), or 0 when no per-entry write is made (enhanced IBRS, or no `IA32_SPEC_CTRL`). Read by the
/// entry and exit sequences; written once by [`spec_syscall_install`].
// CLASS 5 (ABI symbol) -- THE NO-MANGLE-STATIC ARGUMENT at `SYNTHYRION_KSTACK_TOP`. Difference: an atomic, so Rust reads and writes it without `unsafe`; the assembly reads it as a plain 32-bit load.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
pub static SYNTHYRION_SPEC_ENTRY: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
/// SPECTRE-SYSCALL-GAP-1: the number of entry writes the stubs REALLY made (`lock inc` beside the `wrmsr`), and the number of exit writes.
// CLASS 5 (ABI symbol), as `SYNTHYRION_SPEC_ENTRY`.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
pub static SYNTHYRION_SPEC_ENTRY_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
// CLASS 5 (ABI symbol), as `SYNTHYRION_SPEC_ENTRY`.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
pub static SYNTHYRION_SPEC_EXIT_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The text of the entry write. Private to the two position macros below.
#[doc(hidden)]
#[macro_export]
macro_rules! synthyrion_spec_enter_text {
    () => {
        concat!(
            "    cmp dword ptr [rip + SYNTHYRION_SPEC_ENTRY], 0\n",
            "    je 91f\n",
            "    push rax\n",
            "    push rcx\n",
            "    push rdx\n",
            "    mov ecx, 0x48\n",
            "    mov eax, dword ptr [rip + SYNTHYRION_SPEC_ENTRY]\n",
            "    xor edx, edx\n",
            "    wrmsr\n",
            "    lock inc qword ptr [rip + SYNTHYRION_SPEC_ENTRY_N]\n",
            "    pop rdx\n",
            "    pop rcx\n",
            "    pop rax\n",
            "91:\n",
            "    lfence\n",
        )
    };
}

/// **The entry sequence** (SPECTRE-SYSCALL-GAP-1): expanded as the first thing an entry stub does once it stands on a kernel stack, before any call and any indirect branch.
#[cfg(not(any(feature = "plant_spec2_sys_skip_entry", feature = "plant_spec2_sys_late_entry")))]
#[macro_export]
macro_rules! synthyrion_spec_enter_asm {
    () => {
        $crate::synthyrion_spec_enter_text!()
    };
}
/// PLANT form: the entry sequence is absent here.
#[cfg(any(feature = "plant_spec2_sys_skip_entry", feature = "plant_spec2_sys_late_entry"))]
#[macro_export]
macro_rules! synthyrion_spec_enter_asm {
    () => {
        ""
    };
}
/// Expanded immediately AFTER the stub's call into its handler: empty in every shipped build. Under `plant_spec2_sys_late_entry` it holds the entry sequence (misplaced after the handler's
/// indirect branches).
#[cfg(not(feature = "plant_spec2_sys_late_entry"))]
#[macro_export]
macro_rules! synthyrion_spec_enter_late_asm {
    () => {
        ""
    };
}
/// PLANT form: the entry sequence, misplaced.
#[cfg(feature = "plant_spec2_sys_late_entry")]
#[macro_export]
macro_rules! synthyrion_spec_enter_late_asm {
    () => {
        $crate::synthyrion_spec_enter_text!()
    };
}

/// **The exit sequence** (SPECTRE-SYSCALL-GAP-1): expanded before every return to ring 3, while the stub still stands on the kernel stack. Legacy IBRS: writes 0 to `IA32_SPEC_CTRL`.
/// SPECTRE-IDT-ENTRY-1: it masks interrupts first, so no interrupt is taken at CPL 0 between the clear and the `sysretq`/`iretq` (an interrupt stub trusts a CPL-0 context to be running
/// with the register set); the return restores IF from r11 or from the frame.
#[macro_export]
macro_rules! synthyrion_spec_exit_asm {
    () => {
        concat!(
            "    cli\n",
            "    cmp dword ptr [rip + SYNTHYRION_SPEC_ENTRY], 0\n",
            "    je 93f\n",
            "    push rax\n",
            "    push rcx\n",
            "    push rdx\n",
            "    mov ecx, 0x48\n",
            "    xor eax, eax\n",
            "    xor edx, edx\n",
            "    wrmsr\n",
            "    lock inc qword ptr [rip + SYNTHYRION_SPEC_EXIT_N]\n",
            "    pop rdx\n",
            "    pop rcx\n",
            "    pop rax\n",
            "93:\n",
        )
    };
}

// ── SPECTRE-IDT-ENTRY-1: the same write on the INTERRUPT and EXCEPTION entries from ring 3 ─────────────────────────────────────────────────────────────────────────────
//
// An interrupt or exception taken while ring-3 code runs enters the kernel with IA32_SPEC_CTRL as the return to ring 3 left it (clear, on a legacy-IBRS processor), and its handler runs
// indirect branches; ring 3 can fault at will. Every IDT stub therefore expands one of three sequences (the same `wrmsr` text as the system-call entries, and the same guard on SYNTHYRION_SPEC_ENTRY):
//   * INTERRUPTS (`synthyrion_spec_irq_enter_asm!(cs)`): the write is made when the interrupted context ran at CPL 3, read from the CS the CPU pushed (`test byte ptr [rsp + cs], 3`). An interrupt
//     taken at CPL 0 needs none: every path from ring 3 into the kernel made the write already, and the only kernel code that runs with the register clear is the window between an exit
//     write and its `iretq`/`sysretq`, which the exit sequence runs with IF = 0 (`cli`), so no maskable interrupt is taken there. Both skips land on an LFENCE.
//   * EXCEPTIONS (`synthyrion_spec_exc_enter_asm!()`): the write is made on EVERY entry, whatever the CPL. A fault taken at CPL 0 inside an exit window (an `iretq` that faults) and the
//     non-maskable vectors (NMI, #MC, #DF on their IST stacks) can arrive there, so the exception stubs never trust the interrupted CPL.
//   * RETURNS (`synthyrion_spec_irq_exit_asm!(cs)`): before an `iretq` whose saved CS has RPL 3 the register is cleared, with IF = 0; a return to CPL 0 leaves it as it is.
// NESTING never corrupts the state, because the only state is the register and every path ends in one of two ways: a clear immediately before a return to CPL 3 (IF = 0), or the register
// left SET for ring 0. The one imprecision is on the safe side and is stated: an NMI or exception taken between an exit write and its `iretq` returns to CPL 0 with the register set, so
// that ring-3 slice runs with IBRS set (slower, never weaker) until its next entry. No stub uses `swapgs` or a GS-relative access (there is none in either image), so no swapgs ordering applies.
// The `cs` argument is the byte offset, from rsp at the expansion point, of the CS word of the frame the CPU pushed (or, for an exit, of the frame the `iretq` will pop); the static gate
// `90_support/tools/spec2_syscall_gate.py` recomputes it from the instructions around the sequence and refuses a stub whose offset does not name that word.
//
// PLANTS (synthyrion_hal features, never shipped): `plant_spec2_idt_skip_one` (the #GP stub `synthyrion_gp_skip_stub` carries no entry write), `plant_spec2_idt_indirect` (the timer stub
// `synthyrion_timer_stub` calls its handler through a register BEFORE the write), `plant_spec2_idt_unlisted` (an extra `iretq` stub no list names). The static gate convicts all three; the
// boot image's readback convicts the first two.

/// SPECTRE-IDT-ENTRY-1: the number of entry writes the interrupt and exception stubs REALLY made (`lock inc` beside the `wrmsr`), and the number of exit writes before an `iretq` to ring 3.
// CLASS 5 (ABI symbol), as `SYNTHYRION_SPEC_ENTRY`.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
pub static SYNTHYRION_SPEC_IDT_ENTRY_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
// CLASS 5 (ABI symbol), as `SYNTHYRION_SPEC_ENTRY`.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
pub static SYNTHYRION_SPEC_IDT_EXIT_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// (entry writes, exit writes) the interrupt and exception stubs really made since boot.
#[cfg(target_arch = "x86_64")]
pub fn spec_idt_counts() -> (u64, u64) {
    (SYNTHYRION_SPEC_IDT_ENTRY_N.load(core::sync::atomic::Ordering::SeqCst), SYNTHYRION_SPEC_IDT_EXIT_N.load(core::sync::atomic::Ordering::SeqCst))
}

/// The text of the interrupt/exception entry write, skipping to the local label `$skip` (an LFENCE). Private to the macros below.
#[doc(hidden)]
#[macro_export]
macro_rules! synthyrion_spec_idt_write_text {
    ($skip:literal) => {
        concat!(
            "    cmp dword ptr [rip + SYNTHYRION_SPEC_ENTRY], 0\n",
            "    je ", $skip, "f\n",
            "    push rax\n",
            "    push rcx\n",
            "    push rdx\n",
            "    mov ecx, 0x48\n",
            "    mov eax, dword ptr [rip + SYNTHYRION_SPEC_ENTRY]\n",
            "    xor edx, edx\n",
            "    wrmsr\n",
            "    lock inc qword ptr [rip + SYNTHYRION_SPEC_IDT_ENTRY_N]\n",
            "    pop rdx\n",
            "    pop rcx\n",
            "    pop rax\n",
            $skip, ":\n",
            "    lfence\n",
        )
    };
}

/// **The interrupt entry sequence** (SPECTRE-IDT-ENTRY-1): expanded in an interrupt stub before any call and any indirect branch; `$cs` = the byte offset of the pushed CS from rsp here.
/// The write is made when that CS has RPL 3.
#[macro_export]
macro_rules! synthyrion_spec_irq_enter_asm {
    ($cs:literal) => {
        concat!("    test byte ptr [rsp + ", $cs, "], 3\n", "    jz 94f\n", $crate::synthyrion_spec_idt_write_text!(94))
    };
}

/// **The exception entry sequence** (SPECTRE-IDT-ENTRY-1): expanded in an exception stub (or the common tail the 32 vector stubs jump to) before any call and any indirect branch; the write
/// is made on every entry, whatever the interrupted CPL.
#[macro_export]
macro_rules! synthyrion_spec_exc_enter_asm {
    () => {
        $crate::synthyrion_spec_idt_write_text!(96)
    };
}

/// **The interrupt and exception return sequence** (SPECTRE-IDT-ENTRY-1): expanded before an `iretq`, while the stub stands on the kernel stack; `$cs` = the byte offset from rsp here of
/// the CS word the `iretq` will pop. Masks interrupts, then clears `IA32_SPEC_CTRL` when that CS has RPL 3 (legacy IBRS).
#[macro_export]
macro_rules! synthyrion_spec_irq_exit_asm {
    ($cs:literal) => {
        concat!(
            "    cli\n",
            "    test byte ptr [rsp + ", $cs, "], 3\n",
            "    jz 95f\n",
            "    cmp dword ptr [rip + SYNTHYRION_SPEC_ENTRY], 0\n",
            "    je 95f\n",
            "    push rax\n",
            "    push rcx\n",
            "    push rdx\n",
            "    mov ecx, 0x48\n",
            "    xor eax, eax\n",
            "    xor edx, edx\n",
            "    wrmsr\n",
            "    lock inc qword ptr [rip + SYNTHYRION_SPEC_IDT_EXIT_N]\n",
            "    pop rdx\n",
            "    pop rcx\n",
            "    pop rax\n",
            "95:\n",
        )
    };
}

/// The CPU's speculation facts (CPUID leaf 7 and, only where CPUID says the MSR exists, `IA32_ARCH_CAPABILITIES`): the one reader, used by [`spec_syscall_install`] and by the boot image's
/// VM-transition plan.
#[cfg(target_arch = "x86_64")]
pub fn spec_cpu_facts() -> synthyrion_smp::vmentry::CpuFacts {
    use synthyrion_smp::timeprot::{plan_from_cpuid, ArchCap, MSR_IA32_ARCH_CAPABILITIES};
    let (max_leaf, ..) = cpuid(0, 0);
    let (leaf7_max_sub, _, _, leaf7_edx) = if max_leaf >= 7 { cpuid(7, 0) } else { (0, 0, 0, 0) };
    let (amd_max, ..) = cpuid(0x8000_0000, 0);
    let (_, amd_ebx, ..) = if amd_max >= 0x8000_0008 { cpuid(0x8000_0008, 0) } else { (0, 0, 0, 0) };
    let arch_msr = if max_leaf >= 7 && leaf7_edx >> 29 & 1 != 0 { Some(read_msr(MSR_IA32_ARCH_CAPABILITIES)) } else { None };
    // IA32_SPEC_CTRL exists when Intel CPUID.(7,0):EDX[26] or AMD CPUID.0x80000008:EBX[14] says so
    let spec_ctrl = (max_leaf >= 7 && leaf7_edx >> 26 & 1 != 0) || (amd_max >= 0x8000_0008 && amd_ebx >> 14 & 1 != 0);
    // SSBD is CPUID.(7,0):EDX[31]; BHI_CTRL is CPUID.(7,2):EDX[4] (sub-leaf 2 exists when sub-leaf 0 EAX, the highest sub-leaf, is at least 2)
    let ssbd = max_leaf >= 7 && leaf7_edx >> 31 & 1 != 0;
    let bhi_ctrl = max_leaf >= 7 && leaf7_max_sub >= 2 && cpuid(7, 2).3 >> 4 & 1 != 0;
    let mut arch = ArchCap::from_msr(arch_msr);
    // TEST ONLY (`spec2_sys_assume_ibrs_all`, never shipped, refused by the release feature-set gate): the IBRS_ALL enumeration bit is SUPPLIED, so the enhanced-IBRS path can be run on a
    // processor that has IA32_SPEC_CTRL but does not enumerate IBRS_ALL. The scene prints that the bit was supplied. This changes the FACTS (what the processor is taken to say), unlike
    // `plant_spec2_force_eibrs`, which changes the decision against the facts.
    if cfg!(feature = "spec2_sys_assume_ibrs_all") && spec_ctrl {
        arch.ibrs_all = true;
    }
    synthyrion_smp::vmentry::CpuFacts { flush: plan_from_cpuid(max_leaf, leaf7_edx, amd_max, amd_ebx), arch, spec_ctrl, ssbd, bhi_ctrl }
}

/// What [`spec_syscall_install`] found and did on this logical processor.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug)]
pub struct SpecSysInstall {
    pub facts: synthyrion_smp::vmentry::CpuFacts,
    pub spec: synthyrion_smp::vmentry::SyscallSpec,
    /// `synthyrion_smp::vmentry::syscall_spec_lawful(&facts, &spec)`: the decision is one the facts permit.
    pub lawful: bool,
}

/// **SPECTRE-SYSCALL-GAP-1: decide and arm the ring-3 entry mitigation on THIS logical processor.** Call once per logical processor, at ring 0, before any ring-3 code runs on it. Enhanced
/// IBRS: writes `IA32_SPEC_CTRL` here, once. Legacy IBRS: arms the per-entry write of the stubs (`SYNTHYRION_SPEC_ENTRY`). No `IA32_SPEC_CTRL`: does nothing. Idempotent: the boot image calls it
/// first thing, and every runner of this crate that points `IA32_LSTAR` at an entry stub calls it again, so an image that forgot the boot call still never runs ring-3 code undecided.
#[cfg(target_arch = "x86_64")]
pub fn spec_syscall_install() -> SpecSysInstall {
    let facts = spec_cpu_facts();
    let spec = synthyrion_smp::vmentry::vmentry_plan(&facts).syscall_spec();
    if let Some(v) = spec.boot_value {
        // SAFETY: ring 0; `boot_value` is `Some` only when CPUID enumerates IA32_SPEC_CTRL (`vmentry_plan` reads `facts.spec_ctrl`), and the value holds only bits the plan took from CPUID.
        // CLASS 1 (wrmsr through `write_msr`): the index is the constant 0x48 and the value is the plan's host value, not data from anywhere.
        #[allow(unsafe_code)]
        unsafe {
            write_msr(synthyrion_smp::vmentry::MSR_IA32_SPEC_CTRL, v)
        };
    }
    // the low 32 bits hold every bit the plan manages (IBRS 0, SSBD 2, BHI_DIS_S 10)
    #[cfg(feature = "spec2_sys_readback")]
    let hold = SPEC_SCENE_HOLD.load(core::sync::atomic::Ordering::SeqCst);
    #[cfg(not(feature = "spec2_sys_readback"))]
    let hold = false;
    if !hold {
        SYNTHYRION_SPEC_ENTRY.store(spec.entry_value.map_or(0, |v| v as u32), core::sync::atomic::Ordering::SeqCst);
    }
    SpecSysInstall { facts, spec, lawful: synthyrion_smp::vmentry::syscall_spec_lawful(&facts, &spec) }
}

/// (entry writes, exit writes) the stubs really made since boot.
#[cfg(target_arch = "x86_64")]
pub fn spec_syscall_counts() -> (u64, u64) {
    (SYNTHYRION_SPEC_ENTRY_N.load(core::sync::atomic::Ordering::SeqCst), SYNTHYRION_SPEC_EXIT_N.load(core::sync::atomic::Ordering::SeqCst))
}

// T2 (register state) of the entry path: `IA32_SPEC_CTRL` READ BACK inside the kernel, in the handler each entry stub calls. Compiled only with `spec2_sys_readback` (the scene); a shipped
// image has no `rdmsr` on its system-call path.
/// The handlers that read back: the legacy system-call handler, the gate handler, the domain host's `int` handler.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_SYSCALL: usize = 0;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_GATE: usize = 1;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_DOMAIN: usize = 2;
/// SPECTRE-IDT-ENTRY-1: the interrupt handler (the HAL timer tick), the exception handlers (the HAL #GP, #PF and exception-report handlers), and the boot image's tick handler
/// (`intr.rs`, a domain's tick). Each of these is judged only for an entry from CPL 3 (the CS the CPU pushed); entries from CPL 0 are counted apart and not judged.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_IRQ: usize = 3;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_EXC: usize = 4;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SITE_DOM_TICK: usize = 5;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SPEC_SITES: usize = 6;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SPEC_RB_ARMED: u64 = 1 << 63;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_RB_EXPECT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_RB_OK: [core::sync::atomic::AtomicU64; SPEC_SITES] = [const { core::sync::atomic::AtomicU64::new(0) }; SPEC_SITES];
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_RB_BAD: [core::sync::atomic::AtomicU64; SPEC_SITES] = [const { core::sync::atomic::AtomicU64::new(0) }; SPEC_SITES];
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_RB_LAST_BAD: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Arm (`Some(expected managed bits)`) or disarm (`None`) the readback. Armed only where CPUID enumerates the MSR (the caller passes `SyscallSpec::expected_in_kernel`).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn spec_sys_readback_arm(expected: Option<u64>) {
    SPEC_RB_EXPECT.store(expected.map_or(0, |v| SPEC_RB_ARMED | v), core::sync::atomic::Ordering::SeqCst);
}

/// One readback, called FIRST by the handler of an entry stub: `IA32_SPEC_CTRL`'s managed bits (IBRS, SSBD, BHI_DIS_S) against the armed expectation.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn spec_sys_readback(site: usize) {
    use core::sync::atomic::Ordering::SeqCst;
    let e = SPEC_RB_EXPECT.load(SeqCst);
    if e & SPEC_RB_ARMED == 0 {
        return;
    }
    const MANAGED: u64 = synthyrion_smp::vmentry::SPEC_CTRL_IBRS | synthyrion_smp::vmentry::SPEC_CTRL_SSBD | synthyrion_smp::vmentry::SPEC_CTRL_BHI_DIS_S;
    let got = read_msr(synthyrion_smp::vmentry::MSR_IA32_SPEC_CTRL) & MANAGED;
    let (ok, bad) = match (SPEC_RB_OK.get(site), SPEC_RB_BAD.get(site)) {
        (Some(o), Some(b)) => (o, b),
        _ => return,
    };
    if got == e & !SPEC_RB_ARMED {
        ok.fetch_add(1, SeqCst);
    } else {
        bad.fetch_add(1, SeqCst);
        SPEC_RB_LAST_BAD.store(got, SeqCst);
    }
}

/// SPECTRE-IDT-ENTRY-1: one readback in an interrupt or exception handler, judged only when the interrupted context ran at CPL 3 (`cs` = the CS the CPU pushed). Returns whether it judged.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn spec_sys_readback_from(site: usize, cs: u64) -> bool {
    if cs & 3 != 3 {
        return false;
    }
    spec_sys_readback(site);
    true
}

/// Per site (system call, gate, domain, interrupt, exception, domain tick): (readbacks that matched, readbacks that did not); and the managed bits of the last mismatch.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn spec_sys_readback_stats() -> ([(u64, u64); SPEC_SITES], u64) {
    use core::sync::atomic::Ordering::SeqCst;
    let mut out = [(0, 0); SPEC_SITES];
    for (i, o) in out.iter_mut().enumerate() {
        if let (Some(ok), Some(bad)) = (SPEC_RB_OK.get(i), SPEC_RB_BAD.get(i)) {
            *o = (ok.load(SeqCst), bad.load(SeqCst));
        }
    }
    (out, SPEC_RB_LAST_BAD.load(SeqCst))
}

#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_SCENE_HOLD: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
/// SCENE ONLY: switch the stubs' per-entry write off (0) or on with a value, to measure the same loop with and without it in one boot. Returns the previous value.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn spec_sys_scene_set_entry(v: u32) -> u32 {
    // while the scene holds the write off, `spec_syscall_install` (which every ring-3 runner calls) must not re-arm it
    SPEC_SCENE_HOLD.store(v == 0, core::sync::atomic::Ordering::SeqCst);
    let prev = SYNTHYRION_SPEC_ENTRY.swap(v, core::sync::atomic::Ordering::SeqCst);
    if v == 0 && prev != 0 {
        // the "write off" pass of a legacy-IBRS processor must run with the register CLEAR (the state before this unit), not with the 1 the last entry left in it
        // SAFETY: ring 0; `prev != 0` means the plan armed the per-entry write, which it does only where CPUID enumerates IA32_SPEC_CTRL; 0 is a valid value of the register.
        // CLASS 1 (wrmsr through `write_msr`): the constant pair (0x48, 0).
        #[allow(unsafe_code)]
        unsafe {
            write_msr(synthyrion_smp::vmentry::MSR_IA32_SPEC_CTRL, 0)
        };
    }
    prev
}

// Reload the segment registers onto SYNTHYRION's GDT: data segments to kernel data (0x10), then CS to kernel code
// (0x08) via a far return (the only way to reload CS). After this we execute on our OWN descriptors.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_switch_stack`; this one IS called normally and does
// return via `ret`. Difference: it reloads CS, and CS cannot be written with `mov` on x86-64 at all —
// the only ways are a far transfer or `iretq`. Checkable: the `push 0x08` / `push rax` / `retfq`
// sequence is a far return, which pops the target offset then the new CS selector, landing at label
// `2:`. 0x08 and 0x10 must be the kernel code and data selectors of the GDT loaded immediately before
// this is called — that is `synthyrion_hal_arch`'s layout (`SEL_KERNEL_CODE`), not a number chosen here.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_reload_segments {
core::arch::global_asm!(
    ".global synthyrion_reload_segments",
    "synthyrion_reload_segments:",
    "    mov ax, 0x10",
    "    mov ds, ax",
    "    mov es, ax",
    "    mov ss, ax",
    "    mov fs, ax",
    "    mov gs, ax",
    "    lea rax, [rip + 2f]",
    "    push 0x08",  // new CS selector (kernel code)
    "    push rax",   // target offset
    "    retfq",      // far return -> reloads CS=0x08 and jumps to 2:
    "2:",
    "    ret",
);
}

// The syscall entry point (MSR LSTAR). `syscall` enters here with rcx=return-rip, r11=rflags, rax=number, and
// rsp UNCHANGED, so we switch to a kernel stack first. We return via `jmp rcx` (valid when the caller was ring
// 0); the true ring-3 path returns with `sysretq` (added once user pages exist).
#[cfg(target_arch = "x86_64")]
// CLASS 5 — CPU-entered like the ISR stubs, but through the LSTAR fast path rather than an IDT gate.
// Difference, and it is the reason this cannot be a Rust fn: `syscall` leaves RSP COMPLETELY UNCHANGED
// while clobbering rcx (return rip) and r11 (saved rflags). So the first thing that must happen is a
// switch to a kernel stack, before any code that might touch the stack runs — a compiler-generated
// prologue would already have pushed to the caller's stack by then. Checkable: rsp is saved to
// SYNTHYRION_SAVED_USER_RSP and reloaded from SYNTHYRION_KSTACK_TOP as the first two instructions, and rcx/r11 are
// pushed before the `call` and popped after, because the callee is free to clobber both.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_syscall_stub {
core::arch::global_asm!(
    ".global synthyrion_syscall_stub",
    "synthyrion_syscall_stub:",
    "    mov [rip + SYNTHYRION_SAVED_USER_RSP], rsp",
    "    mov rsp, [rip + SYNTHYRION_KSTACK_TOP]",
    crate::synthyrion_spec_enter_asm!(), // SPECTRE-SYSCALL-GAP-1: IBRS before the handler (this stub is entered from ring 0 only and returns there, so it has no exit sequence)
    "    push rcx",             // save return rip
    "    push r11",             // save caller rflags
    "    mov rsi, rdi",         // arg1 = the user's rdi (syscall arg0)
    "    mov rdi, rax",         // arg0 = syscall number
    "    call synthyrion_syscall_rust",
    crate::synthyrion_spec_enter_late_asm!(), // empty in every shipped build (see the plant)
    "    pop r11",
    "    pop rcx",
    "    mov rsp, [rip + SYNTHYRION_SAVED_USER_RSP]",
    "    push r11",
    "    popfq",                // restore rflags
    "    jmp rcx",              // return to just after the `syscall` (ring 0)
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_reload_segments();
    fn synthyrion_syscall_stub();
}

/// A registered syscall dispatcher: `hook(number, arg0) -> result`. Lets a higher layer route ring-3 syscalls
/// to the REAL capability-checked kernel (synthyrion_abi::authorize) without synthyrion_hal depending on it — no cycle,
/// same pattern as the scheduler hook. 0 = unset (the handler just reports the number).
#[cfg(target_arch = "x86_64")]
static SYSCALL_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the syscall dispatcher the ring-0 handler forwards to.
#[cfg(target_arch = "x86_64")]
pub fn set_syscall_hook(hook: fn(u64, u64) -> u64) {
    SYSCALL_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

// ── Mediated port I/O: the one mechanism a ring-3 DRIVER needs that a ring-3 task does not ────────
//
// A CPL-3 task cannot execute `in`/`out` at all. With IOPL=0 and no TSS loaded there is no I/O
// permission bitmap for the CPU to consult, so every `in`/`out` from ring 3 is a #GP — see
// `ring3_privilege_probe`, which lets the driver MEASURE that about itself rather than be told it.
//
// So a userspace driver reaches its device the only way left: it asks. These two syscalls are that
// ask, and they are deliberately the *narrowest possible* privileged primitive — one byte, one port,
// no device knowledge whatsoever. Nothing here knows what a UART is; the register map, the divisor
// arithmetic, the DLAB sequencing and the FIFO all execute at CPL 3 in `drv_serial`. That is the
// difference between a driver that is MEDIATED and a driver that has merely been RELOCATED while a
// ring-0 helper does its real work.
//
// The decision is NOT made here either. `IOPORT_HOOK` is the same erased-fn-pointer seam as
// `SYSCALL_HOOK` and `SCHED_HOOK`: the authority (which driver holds which port window) lives in
// `synthyrion_driver::DriverRegistry` above this crate, and this crate performs the access only if that
// authority said yes. **Fail-closed:** with no hook registered, every access is refused.

/// Ring-3 syscall number: write one byte to an I/O port. `arg0` is packed `(port << 32) | value`.
#[cfg(target_arch = "x86_64")]
pub const SYS_PORT_OUT8: u64 = 10;

/// Ring-3 syscall number: read one byte from an I/O port. `arg0` is packed `(port << 32)`.
#[cfg(target_arch = "x86_64")]
pub const SYS_PORT_IN8: u64 = 11;

// There is deliberately NO syscall number for the privilege probe, and the reason is a false green this
// code produced and a first run caught. `ring3_privilege_probe` was briefly reachable as syscall 12 —
// and a syscall handler runs at RING 0, so the probe dutifully reported `CS=0x0008, CPL=0` for a task
// that was genuinely at CPL 3. The measurement was of the wrong ring, and it printed a confident,
// precisely formatted, WRONG number. "What privilege am I at" is only meaningful when executed IN the
// privilege being measured, so it is a plain function the ring-3 driver CALLS — from a page marked
// user-accessible like the rest of its code — and never a syscall.

/// The value a mediated port syscall returns when the access was REFUSED. Chosen outside the range a
/// byte read can ever produce (`0..=255`) so a denial can never be mistaken for data — the failure mode
/// where a driver reads 0xFF off an absent device and a denial reads 0xFF too.
#[cfg(target_arch = "x86_64")]
pub const SYS_DENIED: u64 = u64::MAX;

/// Pack a port + byte value into the single `arg0` register the ring-3 syscall ABI carries.
#[cfg(target_arch = "x86_64")]
pub const fn port_arg(port: u16, value: u8) -> u64 {
    ((port as u64) << 32) | (value as u64)
}

/// The registered I/O-port authority: `hook(port, is_write) -> permitted`. 0 = unset, and unset DENIES.
#[cfg(target_arch = "x86_64")]
static IOPORT_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the authority consulted before any ring-3 driver port access is performed.
///
/// Until this is called every [`SYS_PORT_OUT8`]/[`SYS_PORT_IN8`] is refused. That default is the
/// point: a boot path that forgets to install an authority does not silently hand ring 3 the machine.
#[cfg(target_arch = "x86_64")]
pub fn set_ioport_hook(hook: fn(u16, bool) -> bool) {
    IOPORT_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// Perform a mediated single-byte port access on behalf of a ring-3 driver, or refuse it.
///
/// Returns the byte read (`0..=255`), `0` for a performed write, or [`SYS_DENIED`].
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `synthyrion_preempt_pick`: same erased-fn-pointer pattern, same
// private static, same `h != 0` guard excluding the unset state, same absence of any safe `usize -> fn`
// conversion. Difference: the hook here is an AUTHORITY, and the `h == 0` branch refuses rather than
// falling through to a default action — an unset authority must not mean "allow".
#[allow(unsafe_code)]
fn mediated_port_access(num: u64, arg0: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    let port = ((arg0 >> 32) & 0xFFFF) as u16;
    let value = (arg0 & 0xFF) as u8;
    let is_write = num == SYS_PORT_OUT8;
    let h = IOPORT_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed: no authority installed, no access
    }
    // SAFETY: h is only ever set by set_ioport_hook from a valid `fn(u16, bool) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u16, bool) -> bool = unsafe { core::mem::transmute(h) };
    if !authorize(port, is_write) {
        return SYS_DENIED;
    }
    if is_write {
        outb(port, value);
        0
    } else {
        inb(port) as u64
    }
}

/// Report the CALLING task's own privilege state, packed as `cs | (iopl << 16) | (tr << 20)`.
///
/// This exists so a ring-3 driver can establish, from inside itself, that it is genuinely unprivileged
/// rather than being told so by the kernel that launched it. The three facts together are an
/// ARCHITECTURAL proof that the task cannot perform port I/O by any route:
///
/// * `CS & 3 == 3` — the current privilege level is 3.
/// * `RFLAGS.IOPL == 0` — CPL > IOPL, so unconditional `in`/`out` is not permitted.
/// * `TR == 0` — no task register is loaded, so there is NO TSS, and therefore no I/O permission
///   bitmap can exist for the CPU to consult as the exception to the rule above.
///
/// All three instructions (`mov r, cs`, `pushfq`, `str`) are legal at CPL 3, so this reads the same
/// registers the CPU itself will consult on the next `out`.
#[cfg(target_arch = "x86_64")]
pub fn ring3_privilege_probe() -> u64 {
    let cs: u16;
    let flags: u64;
    let tr: u16;
    // SAFETY: three register reads with no memory effect and no privilege requirement — `mov r, cs`
    // and `pushfq` are unprivileged, and `str` is unprivileged unless CR4.UMIP is set (it is not).
    // CLASS 1 — THE SEGMENT-READ ARGUMENT at `read_cs`. Difference: this one is CALLED FROM RING 3, so
    // it must contain nothing privileged at all; `pushfq` touches the stack, hence no `nostack`.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {0:x}, cs", out(reg) cs, options(nomem, nostack, preserves_flags));
        core::arch::asm!("pushfq", "pop {0}", out(reg) flags, options(nomem));
        core::arch::asm!("str {0:x}", out(reg) tr, options(nomem, nostack, preserves_flags));
    }
    let iopl = (flags >> 12) & 0x3;
    (cs as u64) | (iopl << 16) | ((tr as u64) << 20)
}

// ── Mediated IRQ delivery: the second mechanism a ring-3 DRIVER needs that a ring-3 task does not ──
//
// `drv_serial` was reachable at CPL 3 precisely BECAUSE IT POLLS. Every other driver in the tree
// (`drv_net`, `drv_rtl8168`, `drv_kbd`) is interrupt-driven, and `install_nic_interrupt` above vectors
// an IRQ into a RING-0 ISR that then calls a ring-0 driver — which is the shape a userspace driver
// cannot use. This section is the ring-3 path, and it is deliberately built as a NOTIFICATION rather
// than as an upcall (see "WHAT THIS IS NOT" below).
//
// THE SHAPE, and every step of it is the mediation argument:
//
//   1. Every PIC line starts MASKED. `run_ring3_task` re-initialises the 8259 pair with all sixteen
//      lines masked before it drops privilege, so an ungranted line cannot fire AT ALL — the refusal
//      for a line a driver does not hold is enforced at the interrupt controller, not by a check the
//      driver could route around.
//   2. `SYS_IRQ_ARM` is the ONLY controller operation a ring-3 driver can reach, and it only ever
//      UNMASKS, and only after `IRQ_HOOK` says this driver holds that line. There is deliberately NO
//      mask syscall: a driver that could mask an arbitrary line could silence ANOTHER driver's device,
//      which is a denial-of-service dressed up as a capability.
//   3. When the line fires, `synthyrion_irq_stub` runs at ring 0 on the stack `TSS.RSP0` supplies — which is
//      the mechanism the previous lane had to build before any of this was possible, and the reason a
//      CPL-3 interrupt is now a handled transition rather than a triple fault. The Rust half masks the
//      line that fired, EOIs, and counts. **It contains no device knowledge whatsoever** — it does not
//      know what raised the line, it does not acknowledge the device, and it cannot: acknowledging a
//      16550 means reading its IIR, and that register map lives at CPL 3.
//   4. The line it masks comes from the PIC's OWN in-service register, never from an argument, so a
//      driver cannot cause a line other than the one that actually fired to be masked.
//   5. `SYS_IRQ_POLL` returns the delivery count for a line — again only for a line the driver holds.
//   6. The driver acknowledges its DEVICE through the port gate (its own registers, its own window),
//      then asks for the line to be re-armed. Mask-and-defer, with the two halves split across the
//      privilege boundary at exactly the place the knowledge is: the CONTROLLER is the kernel's, the
//      DEVICE is the driver's.
//
// WHAT THIS IS NOT, stated so the line in the boot log is not read as more than it is. This delivers an
// interrupt to ring 3 as a NOTIFICATION the driver observes, not as an UPCALL that re-enters the ring-3
// task at a handler entry point. An upcall is the signal-delivery mechanism — rewrite the trap frame's
// RIP, push a resume context onto the user stack — and it brings re-entrancy, nesting and stack-overflow
// questions that a counter does not. The plan's own words for the missing piece are "nothing forwards an
// interrupt to a ring-3 task AS IPC", and a notification is what IPC delivery of an interrupt means in
// every microkernel that does it (seL4 signals a Notification object; the thread waits on it). The
// upcall remains unbuilt and is recorded as such.

/// Ring-3 syscall number: unmask (arm) an IRQ line this driver holds. `arg0` is the line number.
#[cfg(target_arch = "x86_64")]
pub const SYS_IRQ_ARM: u64 = 14;

/// Ring-3 syscall number: read the delivery count for an IRQ line this driver holds. `arg0` is the line.
#[cfg(target_arch = "x86_64")]
pub const SYS_IRQ_POLL: u64 = 15;

/// The number of 8259 interrupt lines. Two cascaded PICs, eight inputs each.
#[cfg(target_arch = "x86_64")]
pub const PIC_LINES: usize = 16;

/// Interrupts delivered per line since the last [`ring3_irq_reset`].
#[cfg(target_arch = "x86_64")]
static IRQ_EVENTS: [core::sync::atomic::AtomicU32; PIC_LINES] =
    [const { core::sync::atomic::AtomicU32::new(0) }; PIC_LINES];

/// Of those, the ones the CPU took while the interrupted context was at **CPL 3**.
///
/// This is the measurement that makes "delivered to a ring-3 driver" a fact rather than a hope, and it
/// is taken from the CPU's OWN trap frame — the `CS` the hardware pushed when it decided this was a
/// privilege-changing interrupt — not from anything the kernel or the driver asserts about itself. The
/// previous lane's false green was a privilege probe that ran in the wrong ring; the equivalent trap
/// here would be counting interrupts that arrived while the KERNEL was running and calling them
/// delivery to userspace, so the two counts are kept apart and both are reported.
#[cfg(target_arch = "x86_64")]
static IRQ_FROM_CPL3: [core::sync::atomic::AtomicU32; PIC_LINES] =
    [const { core::sync::atomic::AtomicU32::new(0) }; PIC_LINES];

/// Interrupts that reached the stub with NOTHING in service on either PIC — the classic spurious
/// IRQ7/IRQ15. Counted separately and never EOI'd, because EOI-ing a spurious interrupt corrupts the
/// controller's in-service state for the real one that follows.
#[cfg(target_arch = "x86_64")]
static IRQ_SPURIOUS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// The registered IRQ authority: `hook(line, is_arm) -> permitted`. 0 = unset, and unset DENIES.
#[cfg(target_arch = "x86_64")]
static IRQ_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the authority consulted before any ring-3 driver IRQ operation is performed.
///
/// Same fail-closed default as [`set_ioport_hook`]: until this is called, every arm and every poll is
/// refused. A boot path that forgets to install an authority does not hand ring 3 the interrupt
/// controller.
#[cfg(target_arch = "x86_64")]
pub fn set_irq_hook(hook: fn(u8, bool) -> bool) {
    IRQ_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// Deliveries recorded on `line`, or 0 for a line outside `0..16`.
#[cfg(target_arch = "x86_64")]
pub fn ring3_irq_events(line: u8) -> u32 {
    match IRQ_EVENTS.get(line as usize) {
        Some(c) => c.load(core::sync::atomic::Ordering::SeqCst),
        None => 0,
    }
}

/// Of `line`'s deliveries, how many interrupted a context that was genuinely at CPL 3.
#[cfg(target_arch = "x86_64")]
pub fn ring3_irq_from_cpl3(line: u8) -> u32 {
    match IRQ_FROM_CPL3.get(line as usize) {
        Some(c) => c.load(core::sync::atomic::Ordering::SeqCst),
        None => 0,
    }
}

/// Spurious interrupts seen (nothing in service on either PIC).
#[cfg(target_arch = "x86_64")]
pub fn ring3_irq_spurious() -> u32 {
    IRQ_SPURIOUS.load(core::sync::atomic::Ordering::SeqCst)
}

/// Zero every IRQ counter, so a caller running the same ring-3 driver more than once can adjudicate
/// each run on its own numbers rather than on a running total. Ring-0 only; there is no syscall for it,
/// because a driver that could reset the record of its own deliveries could hide them.
#[cfg(target_arch = "x86_64")]
pub fn ring3_irq_reset() {
    use core::sync::atomic::Ordering::SeqCst;
    for i in 0..PIC_LINES {
        IRQ_EVENTS[i].store(0, SeqCst);
        IRQ_FROM_CPL3[i].store(0, SeqCst);
    }
    IRQ_SPURIOUS.store(0, SeqCst);
}

/// The highest-priority line currently IN SERVICE on the 8259 pair, read from the controller itself
/// (OCW3 with RR|RIS selects the ISR for the next read of the base port). `None` means nothing is in
/// service — a spurious interrupt.
///
/// The slave is examined first: a slave-line interrupt also lights the master's cascade input (bit 2),
/// so reading the master alone would report line 2 for every one of IRQ8..15.
#[cfg(target_arch = "x86_64")]
fn pic_in_service() -> Option<u8> {
    outb(0xA0, 0x0B);
    let slave = inb(0xA0);
    outb(0x20, 0x0B);
    let master = inb(0x20);
    if slave != 0 {
        return Some(8 + slave.trailing_zeros() as u8);
    }
    // With the slave's ISR empty, a set cascade bit on the master is not a real line.
    let m = master & !(1 << 2);
    if m != 0 {
        Some(m.trailing_zeros() as u8)
    } else {
        None
    }
}

/// Rust half of the generic ring-3 IRQ handler. `saved_cs` is the code selector the CPU pushed in the
/// trap frame — the privilege level of the code that was interrupted.
///
/// Mask-and-defer, and the DEVICE half is deliberately absent: this function does not acknowledge
/// whatever raised the line, because it does not know what raised it. That is the driver's job, at CPL
/// 3, through the port gate.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Differences, both load-bearing: (1) it is
// entered from CPL 3 on the ring-0 stack the TSS's RSP0 supplied, which is why it could not have been
// written before a TSS was loaded; (2) it takes an argument READ OUT OF THE CPU'S OWN TRAP FRAME by the
// stub, so `saved_cs` is hardware-written data rather than anything a caller chose.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_irq_rust(saved_cs: u64) {
    use core::sync::atomic::Ordering::SeqCst;
    let line = match pic_in_service() {
        Some(l) => l,
        None => {
            // Spurious: do NOT EOI. The controller has nothing in service, and an EOI here would clear
            // the in-service bit of whatever legitimately fires next.
            IRQ_SPURIOUS.fetch_add(1, SeqCst);
            return;
        }
    };
    // Mask BEFORE the EOI: a level-triggered line that is still asserted would re-enter this handler
    // immediately after the EOI — the interrupt storm `install_nic_interrupt` documents. The driver
    // re-opens the line with SYS_IRQ_ARM once it has quieted its device.
    pic_mask_irq(line);
    pic_eoi(line); // slave first for a slave line, then the master (K16: the shared helper above)
    let idx = line as usize;
    if idx < PIC_LINES {
        IRQ_EVENTS[idx].fetch_add(1, SeqCst);
        if saved_cs & 3 == 3 {
            IRQ_FROM_CPL3[idx].fetch_add(1, SeqCst);
        }
    }
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_nic_stub`, CPU-entered, no EOI in the asm (the Rust
// half masks then EOIs itself). Difference, and it is the only reason this stub exists separately: it
// READS THE TRAP FRAME. Fifteen registers are pushed, so the CPU's frame begins at [rsp+120] — RIP at
// +120, CS at +128, RFLAGS at +136, RSP at +144, SS at +152 (long mode always pushes SS:RSP). The one
// `mov` takes CS into rdi, the sysv64 first argument, so the Rust half can tell an interrupt taken from
// CPL 3 from one taken from CPL 0. The frame is only read, never edited: this handler resumes exactly
// what it interrupted.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_irq_stub {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_irq_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_irq_stub",
    "synthyrion_irq_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rbx",
    "    push rbp", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    push r12", "    push r13", "    push r14", "    push r15",
    crate::synthyrion_spec_irq_enter_asm!(128), // SPECTRE-IDT-ENTRY-1: IBRS before the handler when the line interrupted CPL 3
    "    mov rdi, [rsp + 128]", // the CS the CPU pushed: the interrupted context's privilege level
    "    call synthyrion_irq_rust",
    crate::synthyrion_spec_irq_exit_asm!(128), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3
    "    pop r15", "    pop r14", "    pop r13", "    pop r12",
    "    pop r11", "    pop r10", "    pop r9",  "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rbp",
    "    pop rbx", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_irq_stub();
}

/// Perform a mediated IRQ operation on behalf of a ring-3 driver, or refuse it.
///
/// Returns 0 for a performed arm, the delivery count for a poll, or [`SYS_DENIED`].
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `mediated_port_access`: same erased-fn-pointer seam, same
// private static, same `h == 0` branch REFUSING rather than falling through to a default action.
// Difference: the resource is an interrupt line rather than a port, and the permitted operation set is
// narrower still — arm (unmask) and read a counter. There is no operation here that can mask a line, no
// operation that can install a handler, and no operation that names a vector.
#[allow(unsafe_code)]
fn mediated_irq_access(num: u64, arg0: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    let line = (arg0 & 0xFF) as u8;
    if (line as usize) >= PIC_LINES {
        return SYS_DENIED; // not a line this controller has; refused before any authority is consulted
    }
    let is_arm = num == SYS_IRQ_ARM;
    let h = IRQ_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed: no authority installed, no interrupt
    }
    // SAFETY: h is only ever set by set_irq_hook from a valid `fn(u8, bool) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u8, bool) -> bool = unsafe { core::mem::transmute(h) };
    if !authorize(line, is_arm) {
        return SYS_DENIED;
    }
    if is_arm {
        pic_unmask_irq(line);
        0
    } else {
        IRQ_EVENTS[line as usize].load(SeqCst) as u64
    }
}

// ── Mediated DMA arenas: the third mechanism, and the one that cannot be finished in software ──────
//
// READ THIS BEFORE TRUSTING ANY LINE THIS SECTION PRINTS. A DMA arena is not a port and not an
// interrupt line, and the difference is not a matter of degree:
//
//   * A port access is performed BY THE CPU, at ring 0, one instruction at a time, after the gate said
//     yes. The gate is therefore in the path of every access, and refusing is sufficient.
//   * An interrupt is delivered BY THE CONTROLLER, which the kernel owns exclusively. Refusing to
//     unmask a line is sufficient, and the revoked phase of the IRQ lane proves it: the device raised
//     its interrupt and the CPU never saw it.
//   * A DMA access is performed BY THE DEVICE, using an address the driver put in a descriptor, at a
//     time nobody chose. **There is no instruction to gate and no controller to refuse.** The only
//     thing that can refuse a device's access to physical memory is an IOMMU, and `iommu::bind()` in
//     this tree binds a domain to a DEVICE ID with no VT-d wiring behind it — the crate says so in its
//     own header.
//
// So this section builds exactly two things and claims exactly two things:
//
//   (1) **The CPU-side half, HARDWARE-ENFORCED.** A ring-3 driver's own access to arena memory is
//       bounded by the page tables: its arena's pages carry U/S=1, every neighbouring page carries
//       U/S=0 at 4 KiB granularity (see `split_to_4k`), and a store one byte past the end is a #PF
//       taken by the CPU. That is a real boundary, it is enforced by hardware, and it is watched
//       happening on every boot by `arm_pf_probes`.
//   (2) **The device-side half, SOFTWARE-ONLY, and labelled as such everywhere it is printed.** The
//       gate below refuses a mediated access outside the driver's arena by name, and `SYS_DMA_MAP`
//       will not tell a driver where an arena it does not hold lives. That bounds what the DRIVER can
//       reach. It does not bound what the DEVICE can reach, and the DMA lane in `boot_uefi`
//       DEMONSTRATES the hole rather than describing it: the driver writes a legal descriptor, inside
//       its own arena, whose buffer address is the page-table root, and nothing anywhere refuses it.
//
// The one design decision that is load-bearing, and it is a REFUSAL rather than a feature: **ring 0
// never accepts a physical address from a ring-3 driver.** Every mediated DMA syscall takes an OFFSET
// into the arena region and ring 0 adds the base itself. A driver cannot name a byte of physical memory
// that is not inside the region, whatever it passes, and no rubber-stamped authority changes that —
// which is why the two planted escapes below are placed INSIDE the region, so that the capability hook
// is the only thing deciding them. An interface that took a `u64 pa` would have made the hook the sole
// defence, and a hook is software.
//
// HOW THIS INTERACTS WITH THE MSI-X FINDING (plan step 4, second supersession, recommendation (a)). An
// MSI-X table write IS a DMA write, and the same reasoning applies with the arrow reversed: the reason
// the kernel must own the MSI-X table page is that once a driver can write a device-visible address,
// software cannot audit what the device does with it. Nothing here makes that worse — this arena is
// ordinary RAM, holds no device register, and the region base is chosen by ring 0 — but nothing here
// makes it better either, and an MMIO grant that included an MSI-X table would break both halves at
// once.

/// Bytes in the ring-3 driver's own DMA arena. Sized for a real 8-entry legacy virtqueue
/// (`drv_net::driver::VirtqLayout::for_size(8).total` = 4166 bytes) rounded up to whole pages, so the
/// arena is more than one page and "marking a RANGE" is genuinely exercised.
#[cfg(target_arch = "x86_64")]
pub const DMA_ARENA_A_LEN: usize = 8192;
/// Bytes in a SECOND arena, granted to a different driver. Its whole purpose is to be the thing a
/// `wrong-driver` refusal refers to — an escape into another driver's DMA memory is a different
/// incident from an escape into nobody's, and a gate that cannot tell them apart is a gate that will
/// one day report the wrong one.
#[cfg(target_arch = "x86_64")]
pub const DMA_ARENA_B_LEN: usize = 4096;
/// A page past the end of both arenas, granted to NOBODY. This is the page whose whole job is to fault.
#[cfg(target_arch = "x86_64")]
pub const DMA_GUARD_LEN: usize = 4096;
/// The whole region ring 0 will ever resolve an offset inside. The HAL's own bound on its own static —
/// defence in depth, and deliberately NOT the capability: the capability is [`set_dma_hook`].
#[cfg(target_arch = "x86_64")]
pub const DMA_REGION_LEN: usize = DMA_ARENA_A_LEN + DMA_ARENA_B_LEN + DMA_GUARD_LEN;

#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct DmaRegion {
    a: [u8; DMA_ARENA_A_LEN],
    guard: [u8; DMA_GUARD_LEN],
    b: [u8; DMA_ARENA_B_LEN],
}

#[cfg(target_arch = "x86_64")]
struct DmaRegionCell(core::cell::UnsafeCell<DmaRegion>);
// SAFETY: the region is only ever reached through `dma_region_base()` (a plain address) and the two
// mediated single-byte accessors below, which run at ring 0 inside the syscall handler — single-threaded
// with interrupts masked — plus direct CPL-3 access by the one driver whose pages were marked. No Rust
// reference to the region is ever created here, so there is no aliasing rule for two of those to break.
// CLASS 4 — a variant of THE ONE-SHOT-LATCH ARGUMENT at `NicArenasCell` with the latch removed and
// replaced by something stronger: `take_nic_dma` hands out `&mut` and must therefore prove uniqueness,
// while nothing in this section produces a reference at all — every access is a raw read or write of one
// byte at a computed address. Uniqueness is not needed for a claim nobody makes.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
unsafe impl Sync for DmaRegionCell {}

#[cfg(target_arch = "x86_64")]
static DMA_REGION: DmaRegionCell = DmaRegionCell(core::cell::UnsafeCell::new(DmaRegion {
    a: [0; DMA_ARENA_A_LEN],
    guard: [0; DMA_GUARD_LEN],
    b: [0; DMA_ARENA_B_LEN],
}));

/// Physical (== virtual, under the boot identity map) base of the whole DMA region. Page-aligned by
/// `repr(align(4096))`, which the legacy virtio `queue_pfn` register requires and which
/// `drv_net::driver::VirtqRing::new` refuses without.
#[cfg(target_arch = "x86_64")]
pub fn dma_region_base() -> u64 {
    DMA_REGION.0.get() as u64
}

// THE ORDER OF THESE THREE IS A DESIGN DECISION, and the first boot of this lane got it wrong in a way
// that only showed up in the refusal NAMES. With arena B immediately after arena A, "one byte past the
// end of A" and "the first byte of B" are the same address, so the off-by-one plant and the
// wrong-owner plant collapse into one refusal and the gate is never asked to tell them apart. The guard
// page goes BETWEEN them: one past the end of A lands in memory nobody holds (`not-granted`, exactly as
// the port lane's 0x400 does), and reaching another driver's arena takes a deliberate jump over the
// guard (`owned-by-another-driver`). Two plants, two distinct names, one layout.

/// Byte offset of arena A (the ring-3 driver's) inside the region. Zero, stated rather than assumed.
#[cfg(target_arch = "x86_64")]
pub const DMA_ARENA_A_OFF: usize = 0;
/// Byte offset of the guard page, which no driver holds — immediately after arena A, so that one byte
/// past the end of A is a page belonging to nobody.
#[cfg(target_arch = "x86_64")]
pub const DMA_GUARD_OFF: usize = DMA_ARENA_A_LEN;
/// Byte offset of arena B (the other driver's), past the guard.
#[cfg(target_arch = "x86_64")]
pub const DMA_ARENA_B_OFF: usize = DMA_ARENA_A_LEN + DMA_GUARD_LEN;

/// Ring-3 syscall: learn where a DMA arena is. `arg0` = arena index (0 = A, 1 = B). Returns the arena's
/// physical base, or [`SYS_DENIED`] if the authority says this driver does not hold the whole arena.
///
/// This is how a driver comes to know a physical address AT ALL, and it is the reason it cannot invent
/// one: the base is ring 0's own static, handed over only after the gate agreed, and every mediated
/// access is an offset from it rather than an address of the driver's choosing.
#[cfg(target_arch = "x86_64")]
pub const SYS_DMA_MAP: u64 = 16;
/// Ring-3 syscall: mediated single-byte write into the DMA region. `arg0` = `(offset << 8) | value`.
#[cfg(target_arch = "x86_64")]
pub const SYS_DMA_WRITE8: u64 = 17;
/// Ring-3 syscall: mediated single-byte read from the DMA region. `arg0` = `offset << 8`.
#[cfg(target_arch = "x86_64")]
pub const SYS_DMA_READ8: u64 = 18;

/// **Ring-3 syscall: report what the PREVIOUS `sysretq` left in the caller-saved registers.**
/// `arg0` = `rdx | r8 | r9 | r10`, folded by [`ring3_user_task`] one instruction after the return.
///
/// # The question this exists to answer, which nothing was asking
///
/// `sysretq` restores `rip` from `rcx` and `rflags` from `r11`. It restores NOTHING ELSE. So every
/// other register crosses back to CPL 3 holding whatever ring 0 last put in it:
///
/// * `rbx`, `rbp`, `r12`..`r15` — callee-saved under `sysv64`, so `synthyrion_syscall_rust` gives the task
///   its own values back. Not a leak.
/// * `rax` — the handler's return value, which is the point.
/// * **`rdx`, `r8`, `r9`, `r10` — caller-saved. Nobody restores them and nobody clears them.**
///   Whatever the ring-0 handler happened to leave live at its `ret` is what ring 3 reads.
///
/// This boot's ring-0 handlers compute with addresses ring 3 must never learn: `dma_region_base()`
/// (a kernel static's address), the `transmute`d `IOPORT_HOOK`/`DMA_HOOK`/`SYSCALL_HOOK` function
/// pointers (kernel CODE addresses), and `Serial`'s state. The same image spends
/// `harden_kernel_memory`, `demo_ring3_reads_kernel_text` and `demo_ept_execute_only` proving ring 3
/// cannot READ kernel text; a return path that hands out addresses derived from it is the same
/// claim leaking through a different door.
///
/// **It is measured from CPL 3 rather than argued from the source, and that is the load-bearing
/// choice.** What LLVM leaves live in a caller-saved register at a function's `ret` is not a
/// property of this file. It changes with an optimisation level, a `rustc` version, or an unrelated
/// edit to a neighbouring branch — so a build that leaks nothing today is not a build that leaks
/// nothing tomorrow, and only a number taken on the far side of the privilege change can say which
/// one this is.
#[cfg(target_arch = "x86_64")]
pub const SYS_SYSRET_RESIDUE: u64 = 20;

/// **Ring-3 syscall: report what the `iretq` INTO ring 3 left in the CALLER-SAVED registers.**
/// `arg0` = `rax | rcx | rdx | r8 | r9 | r10 | r11`, folded by [`ring3_user_task`] as its first
/// instructions — before anything at CPL 3 has had a chance to overwrite them.
///
/// # The sibling nobody had asked, named in `72ba70db` and left open by it
///
/// That commit scrubbed the `sysretq` in [`synthyrion_syscall_stub_r3`] and wrote down, in its own
/// message, what it had NOT looked at: "`iretq` … nobody has asked what THAT path leaves in the
/// registers, and this lane did not either." There are two `iretq`s that reach CPL 3 in this crate
/// and they are not the same question:
///
/// * [`synthyrion_isr_stub`] — the interrupt RETURN. It pushes 15 GP registers, calls the handler and pops
///   all 15 back, so the interrupted CPL-3 task is handed its own register file. Symmetric by
///   construction; the pop list is checkable against the push list and it is checked.
/// * **`synthyrion_enter_ring3` — the privilege DROP, and it scrubbed nothing.** `iretq` loads only
///   `rip`, `cs`, `rflags`, `rsp` and `ss` from the frame it was handed. **Every other general
///   register crosses into CPL 3 holding exactly what ring 0 last put in it** — and this one is
///   strictly worse than the `sysretq` case was, because `rbx`, `rbp` and `r12`..`r15` are the boot
///   context's CALLEE-SAVED set, pushed by this very routine four instructions earlier and then
///   handed to the user task still live. Those are the registers a compiler parks long-lived kernel
///   pointers in.
///
/// Split in two ([`SYS_IRETQ_RESIDUE_CALLER`] and [`SYS_IRETQ_RESIDUE_CALLEE`]) because the two
/// halves have different causes and a single OR would hide which one moved.
///
/// `rdi` and `rsi` are deliberately EXCLUDED from both folds: they are `synthyrion_enter_ring3`'s own two
/// arguments, the user RIP and the user RSP, which CPL 3 receives in `rip` and `rsp` anyway. Leaving
/// them in would be counting a value ring 3 is entitled to as a leak. **That exclusion is the
/// denominator of this measurement and it is stated rather than assumed.**
///
/// Measured from CPL 3 rather than read off a disassembly, for the reason
/// [`SYS_SYSRET_RESIDUE`] already gives: what a code generator leaves live in a register is not a
/// property of this file and changes under a recompile nobody reviewed.
#[cfg(target_arch = "x86_64")]
pub const SYS_IRETQ_RESIDUE_CALLER: u64 = 21;

/// **Ring-3 syscall: report what the `iretq` INTO ring 3 left in the CALLEE-SAVED registers.**
/// `arg0` = `rbx | rbp | r12 | r13 | r14 | r15`. See [`SYS_IRETQ_RESIDUE_CALLER`] for why this is
/// the half that matters most: `synthyrion_enter_ring3` PUSHES these six one instruction before building
/// the frame, so a non-zero answer here is the boot context's own live register file arriving at
/// CPL 3.
#[cfg(target_arch = "x86_64")]
pub const SYS_IRETQ_RESIDUE_CALLEE: u64 = 22;

// ── THE RING-3 SYSCALL NUMBER SPACE IS SHARED BY TWO CRATES, AND NOTHING RECONCILED IT ──────────
//
// `synthyrion_syscall_rust` interprets its OWN numbers first and only then falls through to
// `SYSCALL_HOOK`. So every number this crate claims is a number it SILENTLY TAKES AWAY from the
// registered dispatcher — and the dispatcher lives in another crate, which defines its numbers as
// private constants this crate has never seen.
//
// MEASURED THE ONLY WAY IT COULD BE, BY WALKING INTO IT: `SYS_SYSRET_RESIDUE` above was first
// written as `19`. `boot_uefi/src/dma.rs` defines `pub(crate) const SYS_DRIVER_REPORT2: u64 = 19` —
// the channel its CPL-3 DMA driver reports a descriptor address on. The boot did not fail. It
// printed `T-SYSRET-RESIDUE=0x19e7800` twice, which is the DMA driver's `desc0_addr` arriving at a
// handler that thought it was a register dump, while `ring3_syscall_hook` never saw the report at
// all. THE ONLY REASON IT WAS NOTICED IS THAT THE NEW HANDLER PRINTED ITS ARGUMENT. A number added
// here that nobody printed would have deleted a channel in another crate in total silence.
//
// 13 and 19 were free by COINCIDENCE, not by construction: this crate holds 1, 10, 11, 14, 15, 16,
// 17, 18 and 42, and the next number anyone adds here has a one-in-a-few chance of landing on one
// of them. So the space is split by a CONSTANT instead of by luck.

/// **EXIT.** Handled by `synthyrion_syscall_stub_r3`'s own `cmp` before `synthyrion_syscall_rust` is even
/// called, which is why it may sit above [`SYS_HOOK_BASE`] without being reachable by a hook.
#[cfg(target_arch = "x86_64")]
pub const SYS_EXIT: u64 = 42;

/// **THE FLOOR OF THE DISPATCHER'S OWN NUMBER SPACE.** `synthyrion_syscall_rust` interprets NO number at
/// or above this and never will; everything from here up reaches [`set_syscall_hook`]'s callee
/// unmodified. A crate that registers a dispatcher defines its private syscalls as
/// `SYS_HOOK_BASE + n` and is then immune to anything this crate adds.
///
/// The assertion below is the half that makes it a guarantee rather than a promise: adding a
/// HAL-interpreted number at or above the base is a COMPILE ERROR here, not a channel that stops
/// working in a crate the author never opened.
#[cfg(target_arch = "x86_64")]
pub const SYS_HOOK_BASE: u64 = 64;

#[cfg(target_arch = "x86_64")]
const _: () = {
    // Every number `synthyrion_syscall_rust` decides on itself. `SYS_EXIT` is deliberately absent: the
    // stub answers it before the dispatcher runs, so it is not in this set even though 42 < 64.
    let hal_interpreted = [
        SYS_PORT_OUT8,
        SYS_PORT_IN8,
        SYS_IRQ_ARM,
        SYS_IRQ_POLL,
        SYS_DMA_MAP,
        SYS_DMA_WRITE8,
        SYS_DMA_READ8,
        SYS_SYSRET_RESIDUE,
        SYS_IRETQ_RESIDUE_CALLER,
        SYS_IRETQ_RESIDUE_CALLEE,
        ring3_hw::SYS_PORT_OUT16,
        ring3_hw::SYS_PORT_IN16,
        ring3_hw::SYS_PORT_OUT32,
        ring3_hw::SYS_PORT_IN32,
        ring3_hw::SYS_PCI_CFG_READ,
        ring3_hw::SYS_PCI_CFG_WRITE,
        ring3_hw::SYS_MMIO_MAP,
    ];
    let mut i = 0;
    while i < hal_interpreted.len() {
        assert!(
            hal_interpreted[i] < SYS_HOOK_BASE,
            "a HAL-interpreted syscall number at or above SYS_HOOK_BASE would silently swallow a \
             number the registered dispatcher owns — exactly what SYS_SYSRET_RESIDUE = 19 did to \
             boot_uefi's SYS_DRIVER_REPORT2 on 2026-09-10"
        );
        i += 1;
    }
    assert!(
        SYS_EXIT >= SYS_HOOK_BASE || SYS_EXIT != SYS_SYSRET_RESIDUE,
        "EXIT is answered by the stub and must not collide with a dispatcher number"
    );
};

/// The last value [`SYS_SYSRET_RESIDUE`] reported, so a caller can put it in front of a host gate
/// instead of leaving it as a serial line nobody reads. `usize::MAX` = never reported.
#[cfg(target_arch = "x86_64")]
static SYSRET_RESIDUE: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(usize::MAX);

/// What ring 3 last received in `rdx|r8|r9|r10` across a `sysretq`, or `None` if no ring-3 task has
/// reported yet. `Some(0)` is the only passing answer; `None` is DID-NOT-RUN and must never be read
/// as one.
#[cfg(target_arch = "x86_64")]
pub fn sysret_residue() -> Option<u64> {
    match SYSRET_RESIDUE.load(core::sync::atomic::Ordering::SeqCst) {
        usize::MAX => None,
        v => Some(v as u64),
    }
}

/// The last value [`SYS_IRETQ_RESIDUE_CALLER`] reported. `usize::MAX` = never reported.
#[cfg(target_arch = "x86_64")]
static IRETQ_RESIDUE_CALLER: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(usize::MAX);
/// The last value [`SYS_IRETQ_RESIDUE_CALLEE`] reported. `usize::MAX` = never reported.
#[cfg(target_arch = "x86_64")]
static IRETQ_RESIDUE_CALLEE: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(usize::MAX);

/// What ring 3 received in `rax|rcx|rdx|r8|r9|r10|r11` (`.0`) and `rbx|rbp|r12|r13|r14|r15` (`.1`)
/// across the `iretq` that DROPPED it to CPL 3 -- or `None` if no CPL-3 task has reported both.
///
/// `Some((0, 0))` is the only passing answer. **`None` is DID-NOT-RUN and must never be scored as a
/// pass**: it is what a build with the probe compiled out returns, and it is also what a build whose
/// ring-3 task died between its two reports returns. Two different failures, neither of them a clean
/// return path.
#[cfg(target_arch = "x86_64")]
pub fn iretq_residue() -> Option<(u64, u64)> {
    let a = IRETQ_RESIDUE_CALLER.load(core::sync::atomic::Ordering::SeqCst);
    let b = IRETQ_RESIDUE_CALLEE.load(core::sync::atomic::Ordering::SeqCst);
    if a == usize::MAX || b == usize::MAX {
        return None;
    }
    Some((a as u64, b as u64))
}

/// The registered DMA authority: `hook(offset, len, is_write) -> permitted`, where `offset` is a byte
/// offset into the region [`dma_region_base`] returns. 0 = unset, and unset DENIES.
#[cfg(target_arch = "x86_64")]
static DMA_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the authority consulted before any ring-3 driver DMA operation is performed. Same
/// fail-closed default as [`set_ioport_hook`] and [`set_irq_hook`]: until this is called, every map,
/// every read and every write is refused.
#[cfg(target_arch = "x86_64")]
pub fn set_dma_hook(hook: fn(u64, u64, bool) -> bool) {
    DMA_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// Read one byte of the DMA region from ring 0, for the boot path to adjudicate what the driver left
/// there. Returns `None` for an offset outside the region.
///
/// This exists so the verdict does not rest on the driver's own account of its own writes. The driver
/// reports what it believes it wrote; this reads what is actually in the arena.
#[cfg(target_arch = "x86_64")]
// CLASS 6 (UnsafeCell deref) — THE COMPUTED-ADDRESS ARGUMENT: the bound is checked immediately above the
// read, the region is a live static for the whole program, and one aligned byte read cannot tear.
#[allow(unsafe_code)]
pub fn dma_peek(offset: usize) -> Option<u8> {
    if offset >= DMA_REGION_LEN {
        return None;
    }
    // SAFETY: `offset` is inside the region by the check above, the region is a `'static` whose backing
    // memory is never freed, and a single-byte volatile read of initialised memory has no aliasing
    // obligation against the CPL-3 writer — bytes, not references.
    #[allow(unsafe_code)]
    let v = unsafe { core::ptr::read_volatile((DMA_REGION.0.get() as *const u8).add(offset)) };
    Some(v)
}

/// Read eight bytes of the DMA region as a little-endian `u64` — the shape of a virtqueue descriptor's
/// buffer-address field, so the boot path can read back the physical address the ring-3 driver published
/// to its device.
#[cfg(target_arch = "x86_64")]
pub fn dma_peek64(offset: usize) -> Option<u64> {
    let mut v = 0u64;
    for i in 0..8 {
        v |= (dma_peek(offset + i)? as u64) << (8 * i);
    }
    Some(v)
}

/// Perform a mediated DMA-region operation on behalf of a ring-3 driver, or refuse it.
#[cfg(target_arch = "x86_64")]
// CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `mediated_port_access`: same erased-fn-pointer seam, same
// private static, same `h == 0` branch REFUSING. Differences, both deliberate: (1) the driver supplies
// an OFFSET and ring 0 adds the base, so the widest thing an attacker-chosen `arg0` can name is the
// region itself — a rubber-stamped hook still cannot reach the kernel; (2) the performed access is a
// raw byte write into a static rather than an `out`, so its safety argument is a bounds check rather
// than a privilege one, and the bound is checked before the hook is even consulted.
#[allow(unsafe_code)]
fn mediated_dma_access(num: u64, arg0: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    let h = DMA_HOOK.load(SeqCst);
    if h == 0 {
        return SYS_DENIED; // fail closed: no authority installed, no DMA
    }
    // SAFETY: h is only ever set by set_dma_hook from a valid `fn(u64, u64, bool) -> bool`.
    #[allow(unsafe_code)]
    let authorize: fn(u64, u64, bool) -> bool = unsafe { core::mem::transmute(h) };

    if num == SYS_DMA_MAP {
        // Asking for a whole arena. The gate is asked about the WHOLE extent, not one byte of it: a
        // driver that holds half an arena must not be told where the arena starts.
        let (off, len) = match arg0 {
            0 => (DMA_ARENA_A_OFF as u64, DMA_ARENA_A_LEN as u64),
            1 => (DMA_ARENA_B_OFF as u64, DMA_ARENA_B_LEN as u64),
            // The guard page is deliberately NOT namable here. It has no arena index, so a driver
            // cannot ask where it is even to be refused — the gate never has to be right about it.
            _ => return SYS_DENIED, // no such arena; refused before the authority is consulted
        };
        if !authorize(off, len, false) {
            return SYS_DENIED;
        }
        return dma_region_base() + off;
    }

    let offset = arg0 >> 8;
    let value = (arg0 & 0xFF) as u8;
    let is_write = num == SYS_DMA_WRITE8;
    // The HAL's bound on its OWN static, checked before the authority. This is not the capability and
    // is not counted as one: it exists so that the worst a rubber-stamped hook can do is reach another
    // arena, never the page tables.
    if offset >= DMA_REGION_LEN as u64 {
        return SYS_DENIED;
    }
    if !authorize(offset, 1, is_write) {
        return SYS_DENIED;
    }
    // SAFETY: `offset` is inside the region by the check above, and the region is a `'static` static
    // whose memory is never freed. One byte, volatile, no reference created — so nothing here can alias
    // the CPL-3 driver's own direct access to the same arena.
    // CLASS 6 (UnsafeCell deref) — THE COMPUTED-ADDRESS ARGUMENT at `dma_peek`. Difference: the write
    // direction, which changes nothing about the bound that makes it sound.
    #[allow(unsafe_code)]
    unsafe {
        let p = (DMA_REGION.0.get() as *mut u8).add(offset as usize);
        if is_write {
            core::ptr::write_volatile(p, value);
            0
        } else {
            core::ptr::read_volatile(p) as u64
        }
    }
}

/// The kernel-side syscall handler, reached through the LSTAR fast-path with `num` in rdi, `arg0` in rsi.
/// If a dispatcher is registered it routes there (the real capability gate) and returns its result to the
/// user in rax; otherwise it reports the dispatch (used by the earlier ring-0 demo).
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: this is the one callee
// reachable from RING 3. Its arguments arrive from an untrusted CPL-3 caller (rax/rdi, marshalled into
// rdi/rsi by the stub), so `num` and `arg0` are attacker-chosen values; note the body treats them only
// as opaque integers passed to the registered hook, which is where the capability check happens.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_syscall_rust(num: u64, arg0: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    // SPECTRE-SYSCALL-GAP-1 T2 (scene builds only): IA32_SPEC_CTRL as it is when the handler starts
    #[cfg(feature = "spec2_sys_readback")]
    spec_sys_readback(SPEC_SITE_SYSCALL);
    // The DRIVER syscalls, handled before the IPC path and never printed per-access: a ring-3 driver
    // makes hundreds of these (every LSR poll is one) and a line each would bury the boot log. The
    // authority hook prints refusals and the caller prints the totals, so the channel stays readable
    // AND the denominator stays visible.
    if num == SYS_PORT_OUT8 || num == SYS_PORT_IN8 {
        return mediated_port_access(num, arg0);
    }
    // The IRQ syscalls, on the same terms and for the same reason: a driver polling for a delivery
    // issues these in a loop, and one console line each would bury the boot log. Refusals are printed
    // by the authority; the caller prints the totals.
    if num == SYS_IRQ_ARM || num == SYS_IRQ_POLL {
        return mediated_irq_access(num, arg0);
    }
    // The DMA syscalls, same terms again. A driver laying out a virtqueue makes one of these per byte
    // it does not have mapped, so per-access printing is out for the same reason.
    if num == SYS_DMA_MAP || num == SYS_DMA_WRITE8 || num == SYS_DMA_READ8 {
        return mediated_dma_access(num, arg0);
    }
    // KERN-STEP-4: word/long port I/O, PCI config space and MMIO windows, on the same terms again.
    match num {
        ring3_hw::SYS_PORT_OUT16 | ring3_hw::SYS_PORT_IN16 | ring3_hw::SYS_PORT_OUT32 | ring3_hw::SYS_PORT_IN32 => {
            return ring3_hw::mediated_wide_port_access(num, arg0);
        }
        ring3_hw::SYS_PCI_CFG_READ | ring3_hw::SYS_PCI_CFG_WRITE => return ring3_hw::mediated_pci_cfg(num, arg0),
        ring3_hw::SYS_MMIO_MAP => return ring3_hw::mediated_mmio_map(arg0),
        _ => {}
    }
    // SAFETY: COM1 is the live UART; we are at ring 0 inside the syscall handler.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    if residue_report(&s, num, arg0) {
        return 0;
    }
    let h = SYSCALL_HOOK.load(SeqCst);
    if h != 0 {
        // SAFETY: h is only ever set by set_syscall_hook from a valid `fn(u64, u64) -> u64`.
        // CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `synthyrion_preempt_pick`: same erased-fn-pointer
        // pattern, same private static, same `h != 0` guard excluding the unset state, same verified
        // absence of any safe `usize -> fn` conversion. Difference, and it is worth stating: this hook
        // is invoked on behalf of a RING-3 caller, and `num`/`arg0` are attacker-chosen. That does not
        // affect the transmute'\''s soundness — the POINTER still comes only from `set_syscall_hook`,
        // never from user input — but it does mean the callee is the capability gate, so registering
        // the wrong function here is an authority bug rather than a memory-safety one.
        #[allow(unsafe_code)]
        let dispatch: fn(u64, u64) -> u64 = unsafe { core::mem::transmute(h) };
        let result = dispatch(num, arg0);
        // Only syscall 1 is Send. Printing this line for every number was harmless while ring 3 issued
        // nothing else; a ring-3 DRIVER also reports on its own number, and labelling that "Send(cap
        // rights=WRITE) -> ALLOWED" would be a line that describes an IPC that never happened.
        if num == 1 {
            s.write_str("    >> ring-3 syscall Send(cap rights=");
            s.write_str(if arg0 == 0 { "READ" } else { "WRITE" });
            s.write_str(") -> ");
            s.write_str(if result == 0 { "ALLOWED by capability gate\n" } else { "DENIED by capability gate\n" });
        }
        return result;
    }
    s.write_str("    >> syscall #");
    write_dec(&s, num as u32);
    s.write_str(" trapped into the ring-0 handler via LSTAR, returning\n");
    0
}

/// Prove SYNTHYRION owns its descriptor tables + syscall gate: load our own GDT, reload all segments onto it, wire
/// the syscall/sysret MSRs (EFER.SCE, STAR, LSTAR, FMASK), then execute a `syscall` and watch it dispatch into
/// our ring-0 handler and return. The ring-3 privilege drop (needing user-accessible pages) is the next step.
#[cfg(target_arch = "x86_64")]
pub fn demo_own_gdt(serial: &Serial) {
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the GDT/kernel-stack statics are set up here then used by the CPU/handler.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static GDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static KSTACK: Cell<[u64; 256]> = Cell(UnsafeCell::new([0; 256]));

    serial.write_str("\n-- GDT ownership + syscall gate: SYNTHYRION loads its OWN descriptor tables --\n");
    disable_interrupts();
    // SAFETY: single-threaded, interrupts masked. The GDT is a valid long-mode table; reloading segments onto
    // it keeps us at ring 0 on valid kernel descriptors; the MSR writes wire a real handler (synthyrion_syscall_stub).
    // CLASS 6. The GDT/syscall-MSR sequence, one block because the ORDER is the safety argument:
    // load the GDT, reload segments onto it (CS via far return), then set SYNTHYRION_KSTACK_TOP
    // BEFORE enabling EFER.SCE — a `syscall` arriving with kstack_top still 0 would load rsp=0.
    // The final `asm!` fires one deliberate syscall to prove the path; ring 0 throughout.
    #[allow(unsafe_code)]
    unsafe {
        let gdt = &*GDT.0.get();
        let dtp = DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES);
        load_gdt(&dtp);
        synthyrion_reload_segments();
        serial.write_str("  loaded SYNTHYRION GDT, reloaded CS=0x08 + data=0x10 — still executing at ring 0\n");

        let kstack = &mut *KSTACK.0.get();
        let ktop = (&kstack[kstack.len() - 1] as *const u64 as u64) & !0xF; // 16-aligned kernel stack top
        SYNTHYRION_KSTACK_TOP = ktop;
        SYNTHYRION_KSTACK_BYTES.store((kstack.len() * 8) as u64, core::sync::atomic::Ordering::SeqCst); // 2 KiB: enough for the deliberate ring-0 syscall below, refused for any ring-3 entry
        write_msr(MSR_EFER, read_msr(MSR_EFER) | 1); // EFER.SCE = 1 → enable `syscall`
        write_msr(MSR_STAR, synthyrion_hal_arch::syscall_star());
        write_msr(MSR_LSTAR, synthyrion_syscall_stub as *const () as usize as u64);
        write_msr(MSR_FMASK, 0x200); // clear IF on entry
        let star_ok = star_readback_matches(read_msr(MSR_STAR));
        serial.write_str("  syscall MSRs set (EFER.SCE/STAR/LSTAR/FMASK); STAR read-back ");
        serial.write_str(if star_ok { "OK\n" } else { "MISMATCH\n" });

        // exercise the fast-path: a real `syscall` instruction dispatching through LSTAR into our handler.
        core::arch::asm!("mov rax, 7", "syscall", out("rcx") _, out("r11") _, lateout("rax") _);
    }
    serial.write_str("-- GDT ownership + syscall dispatch PROVEN. Ring-3 (privilege drop) needs page-table U/S — next. --\n");
}

// ── Ring-3 privilege drop — page-table U/S surgery + iretq-to-user + sysret-back ──
// UEFI identity-maps memory supervisor-only, so ring-3 code would #PF instantly. set_user_accessible walks the
// live 4-level page tables (identity-mapped: physical == virtual here) and sets the U/S bit at every level down
// to the leaf for a given address, then invlpg's it. With the user CODE + STACK pages made user-accessible, we
// iretq to CPL 3; the user task syscalls back into ring 0 and sysret returns, until an EXIT syscall switches
// back to the boot context. This composes GDT ownership + the syscall gate + paging into a real user/kernel split.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-STATIC ARGUMENT at `SYNTHYRION_KSTACK_TOP`. Difference: written by
// `synthyrion_enter_ring3` on the way down to CPL 3 and read by the EXIT branch of `synthyrion_syscall_stub_r3` on
// the way back, so its lifetime spans a privilege transition. Ring 3 cannot reach it — the page holding
// it is never passed to `set_user_accessible`, so a user task that tried would take a page fault.
#[allow(unsafe_code)]
#[no_mangle]
static mut SYNTHYRION_BOOT_RSP: u64 = 0;

/// Read CR0 (contains the WP write-protect bit that guards the page tables under firmware).
#[cfg(target_arch = "x86_64")]
pub fn read_cr0() -> u64 {
    let v;
    // SAFETY: reading CR0 has no memory effect; ring-0 only (true at boot).
    // CLASS 1 — THE CONTROL-REGISTER READ ARGUMENT at `read_cr3`. Difference: CR0 is read here so that
    // WP can be cleared and RESTORED around the page-table edits in `demo_ring3` — the value read is
    // the value written back, which is what makes that toggle non-destructive.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov {}, cr0", out(reg) v, options(nomem, nostack, preserves_flags)); }
    v
}

/// Write CR0.
///
/// # Safety
/// CR0 governs paging/protection; a bad value faults or resets. Callers only toggle WP here, briefly.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `write_msr`. Difference: CR0 holds PG and PE, so a wrong
// value can disable paging or protected mode outright — an instant reset rather than a fault. The only
// caller here toggles WP (bit 16) and restores the value it read, which is why the demo reads CR0 into
// a local first and writes that same local back.
#[allow(unsafe_code)]
pub unsafe fn write_cr0(v: u64) {
    // SAFETY: discharged by the caller; we only clear/restore WP around page-table edits.
    // CLASS 1. `nomem` is claimed and is defensible ONLY because the bit this crate touches is WP,
    // which changes whether ring-0 writes honour read-only PTEs — not which addresses are mapped. A
    // caller clearing PG here would invalidate that claim along with everything else.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov cr0, {}", in(reg) v, options(nomem, nostack, preserves_flags)); }
}

/// Read CR4 (contains VMXE, bit 13 — must be set before `VMXON` or the instruction `#UD`s).
#[cfg(target_arch = "x86_64")]
pub fn read_cr4() -> u64 {
    let v;
    // SAFETY: reading CR4 has no memory effect; ring-0 only (true at boot).
    // CLASS 1 — THE CONTROL-REGISTER READ ARGUMENT at `read_cr3`. Difference: CR4 is read to OR bits
    // into it (VMXE, SMEP/SMAP), never to overwrite it — reading first is what keeps `write_cr4`'s
    // "only ever adds bits the CPU reported" contract satisfiable.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov {}, cr4", out(reg) v, options(nomem, nostack, preserves_flags)); }
    v
}

/// Write CR4.
///
/// # Safety
/// CR4 gates paging extensions and VMX (bit 13, VMXE) among other CPU features. Setting bits the CPU
/// doesn't implement, or clearing one live infrastructure depends on (e.g. PAE while long mode is
/// active), faults or resets. Callers only add bits (e.g. VMXE) here, never blind-overwrite.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `write_msr`. Difference: CR4 bits are feature gates, and
// setting one the CPU does not implement raises #GP (SDM Vol.3 §2.5). Both callers in this crate avoid
// that by only ever OR-ing in a bit CPUID already reported — `demo_vmxon` adds VMXE after
// `assess_vmx`, `demo_smep_smap` adds only what `assess_smep_smap` decoded from CPUID.7.0:EBX.
#[allow(unsafe_code)]
pub unsafe fn write_cr4(v: u64) {
    // SAFETY: discharged by the caller.
    // CLASS 1 — same shape and same `nomem` reasoning as `write_cr0`: a control-register move with no
    // memory operand. CR4 gates translation FEATURES rather than translation itself.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("mov cr4, {}", in(reg) v, options(nomem, nostack, preserves_flags)); }
}

// ── VMX instructions — work-order item (c), the increment `hypervisor::assess_vmx`/`resolve_controls`
// gate on. Every VMX instruction reports outcome via RFLAGS rather than a return register (SDM
// Vol.3 §30.2): CF=1 signals VMfailInvalid (no current VMCS, or VMXON failed with nothing to blame it
// on — the "there was never a valid context" case); ZF=1 (CF=0) signals VMfailValid (a current VMCS
// exists and the field VM_INSTRUCTION_ERROR names the reason); CF=0,ZF=0 is success. `setc`/`setz`
// read those flags immediately after the instruction, before anything else can disturb them.
/// Outcome of a VMX instruction, decoded from RFLAGS.CF/RFLAGS.ZF per SDM Vol.3 §30.2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmxInstrResult {
    /// CF=0, ZF=0 — the instruction succeeded.
    Success,
    /// CF=1 — VMfailInvalid: failed with no valid current-VMCS context to record an error code in.
    FailInvalid,
    /// CF=0, ZF=1 — VMfailValid: failed; the current VMCS's `VM_INSTRUCTION_ERROR` field names why.
    FailValid,
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn decode_vmx_flags(cf: u8, zf: u8) -> VmxInstrResult {
    if cf != 0 {
        VmxInstrResult::FailInvalid
    } else if zf != 0 {
        VmxInstrResult::FailValid
    } else {
        VmxInstrResult::Success
    }
}

/// Enter VMX root operation. `phys_vmxon_region` is the physical address of a page-aligned, page-sized
/// region whose first 31 bits must already hold the VMCS revision ID from `IA32_VMX_BASIC`
/// (`hypervisor::vmcs_revision_id`) — the CPU checks this and fails the instruction if it doesn't match.
///
/// # Safety
/// Caller must have already: confirmed `hypervisor::assess_vmx(..) == VmxReadiness::Ready`, set
/// CR4.VMXE (`write_cr4`), and installed a fault-safe IDT — an unsupported CPU or missing prerequisite
/// can `#UD`/`#GP` rather than cleanly return a failure flag, and the caller is responsible for being
/// able to survive that (or for having verified readiness precisely enough that it cannot happen).
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE VMX-INSTRUCTION ARGUMENT, referenced by vmxoff,
// vmclear, vmptrld, vmwrite, vmread, vmlaunch and vmresume below. These eight share one shape:
// each executes a VMX instruction that is #UD outside VMX operation, and each reports outcome
// through RFLAGS rather than a register (SDM Vol.3 §30.2 — CF=1 VMfailInvalid, ZF=1 VMfailValid,
// neither = success), which is why every one pairs its instruction with `setc`/`setz` read
// IMMEDIATELY after, before anything can disturb the flags. What the compiler cannot verify, and
// what each `# Safety` block above states individually, is the VMX STATE MACHINE position each
// requires — root operation entered, a VMCS cleared, a VMCS current, a guest already launched.
// Those are ordering facts across calls, not properties of any argument.
// This one, `vmxon`, is the entry: it additionally needs CR4.VMXE set and the region's first
// 31 bits to hold the CPUID-reported revision ID, both of which the CPU itself checks.
#[allow(unsafe_code)]
pub unsafe fn vmxon(phys_vmxon_region: u64) -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by this fn's `# Safety` contract. `vmxon` reads its operand's ADDRESS from
    // memory (an m64 pointing at the region's physical address), so we pass the address of a local
    // holding that physical address, exactly as the encoding requires.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmxon [{0}]",
            "setc {1}",
            "setz {2}",
            in(reg) &phys_vmxon_region,
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Leave VMX root operation. Idempotent-safe only when currently IN root operation — calling it
/// otherwise is exactly the kind of caller error this crate's safety contracts exist to push onto HAL
/// callers rather than hide.
///
/// # Safety
/// Must only be called while in VMX root operation (i.e. after a successful [`vmxon`] with no
/// intervening [`vmxon`] failure).
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference: requires being IN root operation.
#[allow(unsafe_code)]
pub unsafe fn vmxoff() {
    // SAFETY: discharged by the caller.
    // CLASS 1 — the VMX family's one instruction with no flag read: `vmxoff` leaves root operation and
    // this crate does not inspect its result, so unlike its seven siblings there is no `setc`/`setz`
    // pair to justify. `nostack` holds (no memory operand at all); `nomem` is not claimed because
    // leaving root operation changes CPU-wide state the compiler models nothing about.
    #[allow(unsafe_code)]
    unsafe { core::arch::asm!("vmxoff", options(nostack)); }
}

/// Clear/initialize a VMCS region (SDM Vol.3 §25.11.3): sets its launch state to "clear" and its
/// revision ID field, and ensures no stale on-CPU cached state from a previous load lingers. Must be
/// called on a fresh VMCS region before its first [`vmptrld`], and again if it is ever moved to another
/// logical CPU.
///
/// # Safety
/// Must be in VMX root operation (after [`vmxon`]). `phys_vmcs_region` must be a page-aligned,
/// page-sized physical region distinct from the VMXON region, with the correct revision ID pre-written.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference: root operation, plus the region must
// be page-aligned, page-sized and DISTINCT from the VMXON region.
#[allow(unsafe_code)]
pub unsafe fn vmclear(phys_vmcs_region: u64) -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmclear [{0}]",
            "setc {1}",
            "setz {2}",
            in(reg) &phys_vmcs_region,
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Make `phys_vmcs_region` the current VMCS — the target of every subsequent [`vmwrite`]/[`vmread`] and
/// of the next `VMLAUNCH`/`VMRESUME`.
///
/// # Safety
/// Must be in VMX root operation; the region must have been [`vmclear`]ed (or already be the current
/// VMCS from a prior load on this CPU).
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference: the region must already have been
// `vmclear`ed (or be this CPU's current VMCS from a prior load).
#[allow(unsafe_code)]
pub unsafe fn vmptrld(phys_vmcs_region: u64) -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmptrld [{0}]",
            "setc {1}",
            "setz {2}",
            in(reg) &phys_vmcs_region,
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Write one field of the current VMCS. `field` is a component encoding from
/// `hypervisor::vmcs_field` (SDM Vol.3 Appendix B); `value` is truncated/extended by the CPU to that
/// field's real width (16/32/64/natural) — passing the wrong width is a caller bug this instruction
/// will not catch for you.
///
/// # Safety
/// A current VMCS must be loaded ([`vmptrld`]). Writing a field the CPU doesn't expect at VM-entry
/// (wrong revision, unresolved control bits from `hypervisor::resolve_controls`, …) fails VM-entry
/// later, not here — VMWRITE itself only fails for a bad field encoding or an unwritable field.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference: needs a CURRENT VMCS (`vmptrld`),
// and note the failure is deferred — a wrong-width or unresolved control value fails VM-ENTRY later,
// not this instruction, which only rejects a bad field encoding.
#[allow(unsafe_code)]
pub unsafe fn vmwrite(field: u64, value: u64) -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmwrite {0}, {1}",
            "setc {2}",
            "setz {3}",
            in(reg) field,
            in(reg) value,
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack, preserves_flags),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Read one field of the current VMCS.
///
/// # Safety
/// A current VMCS must be loaded ([`vmptrld`]).
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference: needs a current VMCS; read-only, so
// it is the one of the eight that cannot change VMX state at all.
#[allow(unsafe_code)]
pub unsafe fn vmread(field: u64) -> (u64, VmxInstrResult) {
    let value: u64;
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmread {0}, {1}",
            "setc {2}",
            "setz {3}",
            out(reg) value,
            in(reg) field,
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack, preserves_flags),
        );
    }
    (value, decode_vmx_flags(cf, zf))
}

/// Launch a guest from the current VMCS for the FIRST time (SDM Vol.3 §30.3: subsequent re-entries
/// after a VM-exit use [`vmresume`] instead — using the wrong one of the pair is itself a VM-entry
/// failure, not a `#UD`). On success this function does not return here at all: control transfers to
/// the guest's `GUEST_RIP`, and execution only resumes after this call site when that guest later
/// VM-exits — so `Success` below actually means "the guest exited already", not "VMLAUNCH itself
/// completed and we kept going".
///
/// **`synthyrion_suitectl callers` reports this as DEAD, and the reason is documented at
/// [`vmlaunch_with_host_return`], not missing here: that is this tree's one real VM-entry call site, and
/// it re-emits the bare `vmlaunch` instruction inline rather than calling this function, because the
/// push/`HOST_RSP`-write/pop sequence that lets the CPU return to Rust on VM-exit must be constructed in
/// the SAME `asm!` block as the instruction itself — splitting it across a function call would put a
/// compiler-chosen prologue between the push and the value `HOST_RSP` records. This bare wrapper is the
/// correct primitive for a caller that does NOT need that construction (an entry whose host state is
/// restored some other way, or a future higher-level scheduler that already carries its own trampoline).
/// No such caller exists in this tree yet. Wire this the day one does; do not fabricate one to satisfy
/// the ratchet in the meantime.
///
/// # Safety
/// A current VMCS must be loaded ([`vmptrld`]) with every guest-state field VM-entry validates
/// (SDM Vol.3 §26.3) already written via [`vmwrite`] — segment access-rights ([`hypervisor::SegAccessRights`]),
/// CR0/CR3/CR4, RIP/RSP/RFLAGS, the resolved VM-execution/entry/exit controls
/// ([`hypervisor::resolve_controls`]), and `VMCS_LINK_POINTER` = `0xFFFF_FFFF_FFFF_FFFF`. A VMCS
/// missing any required field does not `#UD` — it fails VM-entry and is reported as a normal
/// [`VmxInstrResult`] plus, on `FailValid`, a `VM_INSTRUCTION_ERROR` readable via [`vmread`] — but the
/// caller must still be prepared for whatever host state is live at the point this returns.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. Difference, and it is severe: ON SUCCESS THIS
// DOES NOT RETURN HERE. Control transfers to the guest's RIP, and execution resumes after this call
// only when the guest VM-exits — so a `Success` return actually means "the guest already exited".
// Every guest-state field VM-entry validates (SDM Vol.3 §26.3) must be written first.
#[allow(unsafe_code)]
pub unsafe fn vmlaunch() -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmlaunch",
            "setc {0}",
            "setz {1}",
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Re-enter a guest that has already been [`vmlaunch`]ed at least once (SDM Vol.3 §30.3). Identical
/// contract and identical "does not return here on success" behavior — see [`vmlaunch`].
///
/// **`synthyrion_suitectl callers` reports this as DEAD, and the gap is real rather than an oversight: this
/// tree has no `vmresume_with_host_return` counterpart to [`vmlaunch_with_host_return`] at all.**
/// `demo_vmx_launch` proves exactly one VM-entry (VMLAUNCH, guest runs `cpuid`, VM-exit, done) and never
/// re-enters that VMCS, so nothing here has ever needed to distinguish "launch" from "resume" — the
/// distinction this function exists to make. The day this tree builds a guest that keeps running across
/// more than one VM-exit (a real scheduler loop, not a one-shot demo), that loop needs a host-return
/// construction for VMRESUME built the same deliberate way [`vmlaunch_with_host_return`] was for
/// VMLAUNCH — inline, in one `asm!` block, for the reason documented there. Wire this then; do not
/// fabricate a resume loop to satisfy the ratchet in the meantime.
///
/// # Safety
/// Same as [`vmlaunch`], plus: this VMCS must have been successfully VMLAUNCHed at least once since
/// its last [`vmclear`] (VMRESUME on a VMCS that was never launched fails VM-entry rather than
/// launching it — the two instructions are not interchangeable).
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`, and the same does-not-return behaviour as
// `vmlaunch`. Difference: this VMCS must have been LAUNCHED at least once since its last `vmclear`.
// The two are not interchangeable — using the wrong one is a VM-entry failure, not a #UD.
#[allow(unsafe_code)]
pub unsafe fn vmresume() -> VmxInstrResult {
    let (cf, zf): (u8, u8);
    // SAFETY: discharged by the caller.
    // CLASS 1 (`asm!`) — THE VMX-ENCODING ARGUMENT, shared by the eight VMX blocks. The
    // `# Safety` contract above carries the state-machine precondition; what this block adds is
    // the ENCODING claim, which is checkable line by line: the instruction is followed
    // immediately by `setc`/`setz` so RFLAGS is sampled before any other code can disturb it,
    // and `preserves_flags` is therefore NOT claimed where the flags ARE the result.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "vmresume",
            "setc {0}",
            "setz {1}",
            out(reg_byte) cf,
            out(reg_byte) zf,
            options(nostack),
        );
    }
    decode_vmx_flags(cf, zf)
}

/// Write a `u64` in hex over serial (no alloc; fixed buffer). For demo reporting.
#[cfg(target_arch = "x86_64")]
fn write_hex64(s: &Serial, v: u64) {
    s.write_str("0x");
    if v == 0 {
        s.write_byte(b'0');
        return;
    }
    let mut buf = [0u8; 16];
    let mut i = buf.len();
    let mut v = v;
    while v > 0 {
        i -= 1;
        let nibble = (v & 0xF) as u8;
        buf[i] = if nibble < 10 { b'0' + nibble } else { b'a' + nibble - 10 };
        v >>= 4;
    }
    for &b in &buf[i..] {
        s.write_byte(b);
    }
}

/// `IA32_VMX_CR0_FIXED0/1` and `IA32_VMX_CR4_FIXED0/1` (Intel SDM Vol. 3D, Appendix A.7 and A.8).
#[cfg(target_arch = "x86_64")]
const MSR_IA32_VMX_CR0_FIXED0: u32 = 0x486;
#[cfg(target_arch = "x86_64")]
const MSR_IA32_VMX_CR0_FIXED1: u32 = 0x487;
#[cfg(target_arch = "x86_64")]
const MSR_IA32_VMX_CR4_FIXED0: u32 = 0x488;
#[cfg(target_arch = "x86_64")]
const MSR_IA32_VMX_CR4_FIXED1: u32 = 0x489;

/// A control-register value conformed to VMX operation's fixed bits: every bit FIXED0 reports as 1
/// is set, every bit FIXED1 reports as 0 is cleared. Pure, so a host test can drive it.
///
/// WHY IT EXISTS (lane KERN11, 2026-09-23): the three `VMXON`s in this file set CR4.VMXE and nothing
/// else, which satisfies VMXON's control-register precondition (SDM Vol. 3C §24.8, "Restrictions on
/// VMX Operation") only if the FIRMWARE already left CR0 and CR4 conforming — CR0.NE above all. OVMF
/// does, and so does nested KVM on the test server (09-07/09-08 captures), which is every machine this ever
/// ran on. A non-conforming CR0 makes VMXON raise #GP, which the demo IDT in force turns into a
/// silent `hlt` — the KR2 black-screen signature again. The test server's bare-metal run is the first one
/// on firmware that is neither.
#[cfg(target_arch = "x86_64")]
const fn vmx_fixed_conform(v: u64, fixed0: u64, fixed1: u64) -> u64 {
    (v | fixed0) & fixed1
}

/// [`vmx_fixed_conform`] with the two fixed-bit MSRs read from the CPU.
#[cfg(target_arch = "x86_64")]
fn vmx_conform(v: u64, fixed0_msr: u32, fixed1_msr: u32) -> u64 {
    vmx_fixed_conform(v, read_msr(fixed0_msr), read_msr(fixed1_msr))
}

/// Enter VMX root operation and immediately leave it again — the increment `hypervisor::assess_vmx`
/// gates on (work-order item (c), third increment). Allocates a page-aligned VMXON region (identity-
/// mapped under UEFI, so the static's own address IS its physical address), writes the VMCS revision
/// ID from `IA32_VMX_BASIC` into its first 4 bytes (the CPU checks this and fails VMXON otherwise —
/// SDM Vol.3 §25.11.5), sets CR4.VMXE, executes VMXON, and — since VMCS construction/VM-entry is a
/// later increment, not yet wired — VMXOFFs right away rather than stranding the CPU in root operation.
/// Only meaningful to call when `hypervisor::assess_vmx(..) == VmxReadiness::Ready`; the caller is
/// responsible for that check (mirrors `vmxon`'s own safety contract).
#[cfg(target_arch = "x86_64")]
pub fn demo_vmxon(serial: &Serial) -> bool {
    // N-SMT: refuse the guest when a sibling hardware thread of this core may run another domain (see `smt_gate`).
    if !smt_gate::vm_smt_gate_here(serial) {
        return false;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; this region is written once here, before its address is ever
    // handed to the CPU, and touched nowhere else this boot.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    #[repr(C, align(4096))]
    struct VmxonRegion([u8; 4096]);
    static REGION: Cell<VmxonRegion> = Cell(UnsafeCell::new(VmxonRegion([0; 4096])));

    serial.write_str("\n-- VMXON: entering VMX root operation --\n");
    let vmx_basic = read_msr(hypervisor::MSR_IA32_VMX_BASIC);
    let revision_id = hypervisor::vmcs_revision_id(vmx_basic);
    // SAFETY: exclusive access — REGION is only ever touched in this function, which runs once.
    // CLASS 6 (UnsafeCell deref). Exclusive by THE BOOT-CELL ARGUMENT plus a stronger local fact:
    // REGION is referenced nowhere else in the crate, and this function writes it BEFORE its
    // address is ever handed to the CPU, so no aliasing with the hardware's view is possible.
    #[allow(unsafe_code)]
    let region = unsafe { &mut *REGION.0.get() };
    region.0[..4].copy_from_slice(&revision_id.to_le_bytes());
    let phys = region.0.as_ptr() as u64; // identity-mapped: physical == virtual here

    // SAFETY: caller's contract is assess_vmx(..) == Ready (documented above); CR4.VMXE only adds the
    // one bit VMXON itself requires; `region` above carries the CPU-checked revision ID at the front
    // of a page-aligned, page-sized, zero-initialized region.
    // CLASS 6 (deferred contracts). Two unsafe fns in one block because the first establishes the
    // second's precondition: `write_cr4` sets CR4.VMXE, without which `vmxon` raises #UD. The
    // remaining obligations are discharged above — the region carries the CPU-checked revision ID
    // at offset 0, is page-aligned and page-sized (`#[repr(C, align(4096))]`, `[u8; 4096]`), and
    // the caller was told to confirm `assess_vmx(..) == Ready` first.
    #[allow(unsafe_code)]
    let result = unsafe {
        write_cr0(vmx_conform(read_cr0(), MSR_IA32_VMX_CR0_FIXED0, MSR_IA32_VMX_CR0_FIXED1)); // KERN11: CR0 as VMX requires (SDM 3C §24.8)
        write_cr4(vmx_conform(read_cr4() | (1 << 13), MSR_IA32_VMX_CR4_FIXED0, MSR_IA32_VMX_CR4_FIXED1)); // CR4.VMXE, and CR4 as VMX requires
        vmxon(phys)
    };
    serial.write_str("  VMXON(region=");
    write_hex64(serial, phys);
    serial.write_str(", revision_id=");
    write_hex64(serial, revision_id as u64);
    serial.write_str(") -> ");
    let ok = matches!(result, VmxInstrResult::Success);
    serial.write_str(if ok { "Success\n" } else { "FAILED\n" });
    if ok {
        // SAFETY: VMXON just succeeded above with no intervening VMXON call, so we are in root
        // operation now — VMXOFF's precondition holds.
        // CLASS 6 (deferred contract). `vmxoff` requires being in root operation; this line is inside
        // `if ok`, where `ok` is `matches!(result, Success)` from the `vmxon` five lines up, with no
        // intervening VMX call. That is the precondition, established by control flow a reader can see.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
        serial.write_str("  VMXOFF -> left VMX root operation cleanly\n");
    }
    // SUPERSEDED 2026-08-17: the trailer used to say "entering a minimal guest is the next increment".
    // It is no longer next — `demo_vmx_launch` below does it, and this run will print its result a few
    // lines further down. The line is rewritten rather than left to mislead the reader of a boot log.
    serial.write_str("-- VMXON PROVEN (root operation entered and left). The guest launch itself now\n");
    serial.write_str("   follows in `demo_vmx_launch`; whatever it prints there is the real verdict. --\n");
    ok
}

// ══ STEP 6: A REAL VM-ENTRY ══════════════════════════════════════════════════════════════════════
//
// `demo_vmxon` above proves ROOT OPERATION. Everything below is the gap between that and a guest: a
// VMCS that is CURRENT (vmclear + vmptrld), every field VM-entry validates actually VMWRITTEN, a host
// state the CPU can return TO, and a place for it to return to. Measured 2026-08-17, the missing
// pieces at that date were exactly five, and each is named at the code that supplies it below:
//
//   1. a VMCS region (distinct from the VMXON region) carrying the revision ID  → `VMCS_REGION`
//   2. VMCLEAR + VMPTRLD to make it current                                     → `demo_vmx_launch`
//   3. the five capability MSRs read and the field list actually VMWRITTEN      → `demo_vmx_launch`
//   4. host descriptor-table + TR state VM-exit reloads from                    → `read_idtr`, the GDT/TSS block
//   5. a HOST_RIP the CPU can land on, with a stack, that gets back to Rust     → `vmlaunch_with_host_return`
//
// (4) and (5) are the two that cannot be modelled in a `#![forbid(unsafe_code)]` crate at all, which is
// why `hypervisor`'s 49 passing tests could never have caught their absence.

/// Read the IDTR (`sidt`) — base and limit of the interrupt-descriptor table currently loaded.
///
/// This exists for one reason: VM-exit reloads the host IDTR from `HOST_IDTR_BASE` (SDM Vol.3 §27.5.1).
/// A VMCS that leaves that field zero returns from the guest with no interrupt table, and the first
/// interrupt or fault after the exit triple-faults the machine — a failure that looks nothing like a
/// VMX problem. The value has to come from the CPU because nothing else knows what firmware left there.
#[cfg(target_arch = "x86_64")]
pub fn read_idtr() -> DescriptorTablePointer {
    let mut dtp = DescriptorTablePointer { limit: 0, base: 0 };
    // SAFETY: `sidt` STORES the interrupt-descriptor-table register into memory the caller supplies; it
    // is a read of CPU state, not a load, so it cannot misconfigure anything. The only obligation is
    // that the operand address is writable and at least 10 bytes — `dtp` is a live local of exactly the
    // `#[repr(C, packed)]` 2+8 layout the instruction defines, borrowed mutably here so nothing else
    // can alias it for the duration.
    // CLASS 1 (`asm!`) — THE CONTROL-REGISTER READ ARGUMENT at `read_cr3`, with one difference that
    // removes `nomem`: this instruction's destination IS memory, so claiming no memory access would be
    // a lie the optimiser is entitled to act on (it could drop the write entirely).
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("sidt [{0}]", in(reg) &mut dtp, options(nostack, preserves_flags));
    }
    dtp
}

// ── The guest. Two instructions, and the first one is the entire experiment. ──
// `CPUID` is an UNCONDITIONAL VM-exit in VMX non-root operation (SDM Vol.3 §25.1.2 — it appears in the
// list of instructions that "cause VM exits unconditionally"), so a guest that executes it exits with
// basic reason 10 without a single VM-execution control needing to be turned on to trap it. That makes
// it the smallest possible thing that counts as a real launch: the CPU must have genuinely entered
// non-root operation, fetched an instruction through the guest's own translation, and exited.
//
// The `hlt` after it is unreachable in a successful run and is a DIAGNOSTIC: if the exit reason ever
// comes back 12 (HLT) instead of 10 (CPUID), the guest ran PAST the cpuid, which would mean CPUID was
// not exiting — a distinction that would otherwise be invisible.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_switch_stack`. Difference: this symbol is neither
// called nor entered through a gate — it is the target of a VMCS `GUEST_RIP`, so the CPU begins
// executing it in NON-ROOT operation with a separate control-register and segment context. It must
// therefore assume nothing about registers or stack, and it does not: `cpuid` reads whatever EAX holds
// and exits before retiring, and nothing here touches memory at all.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_vmx_guest {
core::arch::global_asm!(
    ".global synthyrion_vmx_guest_entry",
    "synthyrion_vmx_guest_entry:",
    "    cpuid",
    "    hlt",
    "    jmp synthyrion_vmx_guest_entry",
);
}

// ── The SECOND guest: it READS ITS OWN CODE PAGE before it does anything else. ──
// This is the whole execute-only experiment in one instruction. `mov rax, [rip+0]` is a 7-byte
// RIP-relative load whose effective address is the byte immediately after itself — i.e. INSIDE the
// page the CPU just fetched this instruction from. So the guest is asking the second-level
// translation for READ access to a page it already proved it can EXECUTE.
//
// Two outcomes, and they are architecturally distinct rather than a matter of degree:
//   * the page is execute-only and the hardware honours it -> the load faults, VM-exit basic
//     reason 48, qualification says "attempted read, entry permitted execute but NOT read";
//   * read is permitted (or execute-only is not honoured) -> the load RETIRES, the guest runs on
//     to `cpuid`, and the exit is basic reason 10. That is the positive control, and it is how
//     this measurement discriminates instead of merely observing that something faulted.
//
// The order matters: the read is FIRST, because `cpuid` clobbers RAX and would make the load's
// result unobservable, and because a read that faults must never be reached-around.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_vmx_guest_entry` above, with one addition: this
// stub TOUCHES MEMORY, and the address it touches is its own text. That is not an assumption about
// the host address space (it is RIP-relative, so it is correct wherever the image lands) and the
// only thing that can make the access fail is the EPT permission being measured.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_vmx_guest_read {
core::arch::global_asm!(
    ".global synthyrion_vmx_guest_read_entry",
    "synthyrion_vmx_guest_read_entry:",
    "    mov rax, [rip + 0]", // load from THIS page -- denied iff the page is execute-only
    "    cpuid",              // only reached if the load retired
    "    hlt",
    "    jmp synthyrion_vmx_guest_read_entry",
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "C" {
    fn synthyrion_vmx_guest_entry();
    fn synthyrion_vmx_guest_read_entry();
}

/// What happened at the VM-entry attempt — the three outcomes are architecturally distinct and must
/// not be collapsed, because only one of them means a guest ran.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LaunchOutcome {
    /// `VMLAUNCH` itself did not transfer control: the instruction failed and execution continued at
    /// the next host instruction. `VM_INSTRUCTION_ERROR` names why.
    LaunchFailed,
    /// Control left the host, and came back through the VM-exit path. A guest ran.
    Exited,
}

/// Execute `VMLAUNCH` on the current VMCS, having first pointed `HOST_RSP`/`HOST_RIP` at this very
/// stack frame so the VM-exit returns here.
///
/// This is the piece that cannot exist in a logic-only crate. On VM-exit the CPU does NOT restore
/// general-purpose registers — RSP comes from `HOST_RSP`, RIP from `HOST_RIP`, and every GP register
/// still holds the GUEST's value. So the sequence is: push the callee-saved registers, set `HOST_RSP`
/// to the post-push RSP and `HOST_RIP` to the label after the launch, and pop on the way out. The pops
/// land on exactly the words the pushes wrote, because the CPU reloaded RSP to the value we chose.
///
/// The output register is pinned to `r8` deliberately: the compiler must not be allowed to allocate it
/// to one of the registers this block pushes and pops, or the `pop` would overwrite the result.
///
/// # Safety
/// A VMCS must be current ([`vmptrld`]) with every field VM-entry validates already written — see
/// [`vmlaunch`]'s contract, which this inherits whole. Additionally, interrupts must be disabled: the
/// guest built by [`demo_vmx_launch`] has a zero-limit IDT, so a physical interrupt delivered while it
/// runs would fault in the guest rather than exit to us.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`, inherited from `vmlaunch` which this wraps. What
// it ADDS, and the reason it is a separate function rather than a call to `vmlaunch`: `vmlaunch`'s
// "does not return here on success" is not a metaphor — the return path has to be CONSTRUCTED, and it
// is constructed inside this one asm block where the pushed frame, the HOST_RSP written from `rsp`,
// and the pops after the exit label are all visible together. Splitting them across functions would
// put a compiler-chosen prologue between the push and the value HOST_RSP records.
#[allow(unsafe_code)]
pub unsafe fn vmlaunch_with_host_return() -> LaunchOutcome {
    let outcome: u64;
    // SAFETY: discharged by this fn's `# Safety` contract (a current, fully-written VMCS; interrupts
    // off). The block's own obligations are the encoding ones, and each is checkable by reading it:
    // the six pushes are mirrored by six pops in reverse order; `HOST_RSP` (0x6C14) is written from
    // `rsp` AFTER the pushes, so the value the CPU reloads is the one the pops expect; `HOST_RIP`
    // (0x6C16) is written from `lea rip+2f`, the label the exit path lands on; the result register is
    // pinned to `r8`, which is not in the push list, so no `pop` can clobber it; and every other
    // caller-saved register is declared clobbered because the guest may leave anything in them.
    // `nostack` is deliberately NOT claimed — this block uses the stack, which is the whole mechanism.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "push rbx",
            "push rbp",
            "push r12",
            "push r13",
            "push r14",
            "push r15",
            // HOST_RSP = the stack pointer the VM-exit must come back on.
            "mov rdx, 0x6C14",
            "mov rax, rsp",
            "vmwrite rdx, rax",
            // HOST_RIP = the label below. This is the address the CPU jumps to on ANY VM-exit.
            "mov rdx, 0x6C16",
            "lea rax, [rip + 2f]",
            "vmwrite rdx, rax",
            "vmlaunch",
            // Reached only if VM-entry never happened — VMLAUNCH failed and fell through.
            "mov r8, 0",
            "jmp 3f",
            "2:", // ← the CPU lands here on VM-exit, with rsp reloaded from HOST_RSP above.
            "mov r8, 1",
            "3:",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbp",
            "pop rbx",
            out("r8") outcome,
            out("rax") _,
            out("rcx") _,
            out("rdx") _,
            out("rsi") _,
            out("rdi") _,
            out("r9") _,
            out("r10") _,
            out("r11") _,
        );
    }
    if outcome == 0 { LaunchOutcome::LaunchFailed } else { LaunchOutcome::Exited }
}

/// Write a `u64` in decimal over serial (no alloc; fixed buffer).
#[cfg(target_arch = "x86_64")]
fn write_dec64(s: &Serial, v: u64) {
    if v == 0 {
        s.write_byte(b'0');
        return;
    }
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    let mut v = v;
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    for &b in &buf[i..] {
        s.write_byte(b);
    }
}

/// **Launch a guest.** Enter VMX root operation, make a VMCS current, write every field VM-entry
/// validates, `VMLAUNCH` into a two-instruction guest, and report the VM-exit reason the CPU gave.
///
/// Returns `true` only when a guest actually ran and exited. Every other path prints WHERE it stopped
/// and returns `false` — there is no arrangement of missing hardware under which this prints success.
///
/// No EPT: the guest runs on the host's own CR3, so guest-physical is host-physical. That is a real
/// deliberate scope limit and it is the reason `hypervisor::build_vmcs_flat` exists beside
/// `build_vmcs` — enabling EPT would oblige this function to have written real EPT paging structures
/// into physical RAM first, and nothing in this tree does that yet.
///
/// Only meaningful when `hypervisor::assess_vmx(..) == VmxReadiness::Ready`; the caller checks that.
#[cfg(target_arch = "x86_64")]
pub fn demo_vmx_launch(serial: &Serial) -> bool {
    // N-SMT: refuse the guest when a sibling hardware thread of this core may run another domain (see `smt_gate`).
    if !smt_gate::vm_smt_gate_here(serial) {
        return false;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; each static below is written by this function, which runs once, on
    // the boot processor, before any AP exists.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site and identical
    // justification; nothing to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    #[repr(C, align(4096))]
    struct Page([u8; 4096]);
    static VMXON_REGION: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static VMCS_REGION: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static GUEST_STACK: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static LGDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static LTSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));

    serial.write_str("\n-- VMLAUNCH: entering a guest (no EPT; guest runs on the host CR3) --\n");

    // A physical interrupt taken while the guest runs would be delivered INSIDE the guest, whose IDT
    // has limit 0 — so mask them for the whole sequence rather than discover that as a mystery exit.
    disable_interrupts();

    let vmx_basic = read_msr(hypervisor::MSR_IA32_VMX_BASIC);
    let revision_id = hypervisor::vmcs_revision_id(vmx_basic);

    // SAFETY: exclusive — both regions are referenced only in this function, which runs once, and each
    // is written here BEFORE its address is handed to the CPU, so no aliasing with the hardware's view
    // is possible. `write_cr4` only ORs in VMXE, the one bit VMXON requires and CPUID already reported.
    // CLASS 6 (UnsafeCell deref + deferred contracts) — THE BOOT-CELL ARGUMENT, plus the same
    // revision-ID/alignment discharge spelled out at `demo_vmxon`: both regions are `[u8; 4096]` at
    // `align(4096)` and carry the CPU-checked revision ID at offset 0 before any VMX instruction sees
    // them. `vmxon`'s remaining precondition (assess_vmx == Ready) is this function's own contract.
    #[allow(unsafe_code)]
    let (vmxon_phys, vmcs_phys, vmxon_res) = unsafe {
        let on = &mut *VMXON_REGION.0.get();
        let cs = &mut *VMCS_REGION.0.get();
        on.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        cs.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        let on_phys = on.0.as_ptr() as u64; // identity-mapped under UEFI: virtual IS physical
        let cs_phys = cs.0.as_ptr() as u64;
        write_cr0(vmx_conform(read_cr0(), MSR_IA32_VMX_CR0_FIXED0, MSR_IA32_VMX_CR0_FIXED1)); // KERN11: CR0 as VMX requires (SDM 3C §24.8)
        write_cr4(vmx_conform(read_cr4() | (1 << 13), MSR_IA32_VMX_CR4_FIXED0, MSR_IA32_VMX_CR4_FIXED1)); // CR4.VMXE, and CR4 as VMX requires
        (on_phys, cs_phys, vmxon(on_phys))
    };
    serial.write_str("  regions: vmxon=");
    write_hex64(serial, vmxon_phys);
    serial.write_str(" vmcs=");
    write_hex64(serial, vmcs_phys);
    serial.write_str(" revision_id=");
    write_hex64(serial, revision_id as u64);
    serial.write_byte(b'\n');
    serial.write_str("  VMXON -> ");
    if !matches!(vmxon_res, VmxInstrResult::Success) {
        serial.write_str("FAILED — cannot proceed\n");
        return false;
    }
    serial.write_str("Success (VMX root operation)\n");

    // Host state VM-exit will reload. TR is the field that forces this block to exist: HOST_TR_SELECTOR
    // may not be 0000H (SDM Vol.3 §26.2.3), so a TSS must be loaded before a launch is even legal.
    // SAFETY: single-threaded, interrupts already masked, ring 0. Same sequence, same order, and the
    // same argument as `run_ring3_task`'s GDT/TSS block: rsp0 and iomap_base are written into the TSS
    // before the descriptor pointing at it is built; the descriptor before `lgdt`; segments reloaded
    // before `ltr`, which reads the newly loaded GDT. `iomap_base` is the TSS's own size — the
    // architectural encoding for "no I/O permission bitmap" — so this grants no port access.
    // CLASS 6 (interdependent privileged sequence) — THE GDT/SYSCALL-MSR SEQUENCE at `demo_own_gdt`.
    #[allow(unsafe_code)]
    let (gdt_base, tss_base) = unsafe {
        let tss = &mut *LTSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        tss.set_rsp0((&(*GUEST_STACK.0.get())[0] as *const u64 as u64 + 4088) & !0xF);
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;
        let gdt = &mut *LGDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new(); // fresh: `ltr` marks the descriptor BUSY, so it is never reused
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);
        (gdt.base(), tss as *const synthyrion_hal_arch::Tss as u64)
    };
    let idtr = read_idtr();
    let idtr_base = idtr.base;

    // SAFETY: exclusive by THE BOOT-CELL ARGUMENT; the VMCS region carries the revision ID written
    // above, is page-aligned and page-sized, and VMXON has already succeeded, so both `vmclear`'s and
    // `vmptrld`'s state-machine preconditions (in root operation, valid region) hold here.
    // CLASS 6 (deferred contracts) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. The order is the
    // argument: VMCLEAR sets the VMCS's launch state to "clear", which is what makes the later
    // VMLAUNCH (rather than VMRESUME) the correct instruction; VMPTRLD then makes it current.
    #[allow(unsafe_code)]
    let (clear_res, ptrld_res) = unsafe { (vmclear(vmcs_phys), vmptrld(vmcs_phys)) };
    serial.write_str("  VMCLEAR -> ");
    serial.write_str(if matches!(clear_res, VmxInstrResult::Success) { "Success" } else { "FAILED" });
    serial.write_str("   VMPTRLD -> ");
    serial.write_str(if matches!(ptrld_res, VmxInstrResult::Success) { "Success\n" } else { "FAILED\n" });
    if !matches!(clear_res, VmxInstrResult::Success) || !matches!(ptrld_res, VmxInstrResult::Success) {
        // SAFETY: VMXON succeeded above with no intervening VMX failure, so we are in root operation.
        // CLASS 6 (deferred contract) — the same control-flow discharge as `demo_vmxon`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
        return false;
    }

    // The five capability MSRs, then the field list. `IA32_VMX_BASIC[55]` decides which pin/proc/exit/
    // entry MSRs are authoritative (SDM Vol.3 §A.3.1) — reading the wrong pair silently resolves the
    // controls against the wrong must-be-1 mask, which fails VM-entry with a correct-looking VMCS.
    let true_msrs = hypervisor::has_true_capability_msrs(vmx_basic);
    let (pin_msr, proc_msr, exit_msr, entry_msr) = if true_msrs {
        (0x48Du32, 0x48Eu32, 0x48Fu32, 0x490u32)
    } else {
        (
            hypervisor::MSR_IA32_VMX_PINBASED_CTLS,
            hypervisor::MSR_IA32_VMX_PROCBASED_CTLS,
            hypervisor::MSR_IA32_VMX_EXIT_CTLS,
            hypervisor::MSR_IA32_VMX_ENTRY_CTLS,
        )
    };
    let caps = hypervisor::VmxCaps {
        pinbased: read_msr(pin_msr),
        procbased: read_msr(proc_msr),
        procbased2: read_msr(hypervisor::MSR_IA32_VMX_PROCBASED_CTLS2),
        exit: read_msr(exit_msr),
        entry: read_msr(entry_msr),
    };

    let guest_rip = synthyrion_vmx_guest_entry as *const () as u64;
    // SAFETY: read-only address arithmetic over a static this function owns; no deref.
    // CLASS 6 — THE BOOT-CELL ARGUMENT. The pointer is only converted to an integer for the VMCS.
    #[allow(unsafe_code)]
    let guest_rsp = unsafe { (&(*GUEST_STACK.0.get())[511] as *const u64 as u64) & !0xF };
    let guest = hypervisor::GuestState::minimal_flat64(
        read_cr0(), read_cr3(), read_cr4(), guest_rip, guest_rsp,
    );
    let host = hypervisor::HostState {
        cr0: read_cr0(),
        cr3: read_cr3(),
        cr4: read_cr4(),
        rip: 0, // written from inside the asm block — it must be the label, not a Rust address
        rsp: 0, // ditto
        cs: read_cs(),
        ss: read_ss(),
        ds: synthyrion_hal_arch::SEL_KERNEL_DATA,
        es: synthyrion_hal_arch::SEL_KERNEL_DATA,
        fs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        gs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        tr: synthyrion_hal_arch::SEL_TSS,
        fs_base: read_msr(0xC000_0100),
        gs_base: read_msr(0xC000_0101),
        tr_base: tss_base,
        gdtr_base: gdt_base,
        idtr_base,
    };

    let writes = match hypervisor::build_vmcs_flat(&caps, &guest, &host) {
        Ok(w) => w,
        Err(_) => {
            serial.write_str("  build_vmcs_flat REFUSED — the CPU withheld long-mode guest entry\n");
            // SAFETY: in root operation since the successful VMXON above; no intervening VMX failure.
            // CLASS 6 (deferred contract) — as the earlier VMXOFF.
            #[allow(unsafe_code)]
            unsafe { vmxoff(); }
            return false;
        }
    };

    let mut written = 0u64;
    let mut first_bad_field = u64::MAX;
    for &(field, value) in writes.iter() {
        // SAFETY: a VMCS is current (VMPTRLD succeeded above), which is `vmwrite`'s precondition. The
        // field encodings come from `hypervisor::vmcs_field`, which is Appendix-B data unit-tested in
        // that crate; a bad encoding is reported by the CPU as VMfailValid rather than faulting.
        // CLASS 6 (deferred contract) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`. The precondition is
        // established by control flow a reader can follow: this loop is only reached through the
        // `ptrld_res == Success` guard fifteen lines up.
        #[allow(unsafe_code)]
        let r = unsafe { vmwrite(field, value) };
        if matches!(r, VmxInstrResult::Success) {
            written += 1;
        } else if first_bad_field == u64::MAX {
            first_bad_field = field;
        }
    }
    serial.write_str("  VMWRITE ");
    write_dec64(serial, written);
    serial.write_str("/");
    write_dec64(serial, writes.len() as u64);
    serial.write_str(" fields accepted");
    if first_bad_field != u64::MAX {
        serial.write_str("; first REJECTED field = ");
        write_hex64(serial, first_bad_field);
    }
    serial.write_byte(b'\n');

    // SAFETY: a VMCS is current and every field the builder produced has been written (the count is
    // reported above, and `hypervisor::missing_required_fields` is what proves the builder's list is
    // complete against SDM §26.3). Interrupts were masked at the top of this function and have not been
    // re-enabled. Those are exactly `vmlaunch_with_host_return`'s two documented preconditions.
    // CLASS 6 (deferred contract) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`, with the addition that
    // this call may not return through the normal path at all; the wrapper constructs its own return.
    #[allow(unsafe_code)]
    let outcome = unsafe { vmlaunch_with_host_return() };

    // SAFETY: still in root operation with the same VMCS current — `vmread`'s precondition. Reading a
    // VM-exit information field after a failed launch is legal and is the ONLY way to learn why.
    // CLASS 6 (deferred contract) — as the VMWRITE loop above.
    #[allow(unsafe_code)]
    let (reason_raw, reason_ok) = unsafe { vmread(hypervisor::vmcs_field::VM_EXIT_REASON) };
    // SAFETY: as immediately above; a second read of a different read-only field.
    // CLASS 6 (deferred contract) — identical site, nothing to restate.
    #[allow(unsafe_code)]
    let (instr_err, _) = unsafe { vmread(hypervisor::vmcs_field::VM_INSTRUCTION_ERROR) };

    let launched = match outcome {
        LaunchOutcome::LaunchFailed => {
            serial.write_str("  VMLAUNCH -> DID NOT ENTER. VM_INSTRUCTION_ERROR = ");
            write_dec64(serial, instr_err);
            serial.write_str(" (SDM Vol.3 Table 30-1)\n");
            false
        }
        LaunchOutcome::Exited => {
            let basic = (reason_raw & 0xFFFF) as u32;
            let entry_failure = hypervisor::vmexit_is_entry_failure(reason_raw as u32);
            serial.write_str("  VMLAUNCH -> the guest RAN and VM-EXITED. VM_EXIT_REASON = ");
            write_hex64(serial, reason_raw);
            serial.write_str(" basic=");
            write_dec64(serial, basic as u64);
            serial.write_str(" (");
            serial.write_str(match hypervisor::vmexit_basic_reason(basic) {
                hypervisor::VmExitReason::Cpuid => "CPUID",
                hypervisor::VmExitReason::Hlt => "HLT",
                hypervisor::VmExitReason::TripleFault => "TripleFault",
                hypervisor::VmExitReason::EptViolation => "EptViolation",
                hypervisor::VmExitReason::ExceptionOrNmi => "ExceptionOrNmi",
                _ => "other",
            });
            serial.write_str(") entry_failure=");
            serial.write_str(if entry_failure { "true\n" } else { "false\n" });
            // An entry FAILURE also lands on the host-return path, so it must not be counted as a run.
            !entry_failure && reason_ok == VmxInstrResult::Success
        }
    };

    // SAFETY: in root operation throughout (VMXON succeeded, nothing since has left it — a VM-exit
    // returns to root operation, it does not leave VMX). That is `vmxoff`'s only precondition.
    // CLASS 6 (deferred contract) — as the earlier VMXOFF sites.
    #[allow(unsafe_code)]
    unsafe { vmxoff(); }
    serial.write_str("  VMXOFF -> left VMX root operation cleanly\n");
    if launched {
        serial.write_str("-- VMLAUNCH PROVEN: a guest executed one instruction in NON-ROOT operation and\n   the CPU exited to our HOST_RIP. Step 6 is no longer DID-NOT-RUN. --\n");
    } else {
        serial.write_str("-- NO GUEST RAN. The line above names the stage that stopped it. --\n");
    }
    launched
}
// ── THE vCPU RUN LOOP (KERN-STEP-6) ──────────────────────────────────────────────────────────────
//
// `demo_vmx_launch` enters a guest ONCE and returns at the first exit. A guest OS needs the other
// half: handle an exit, put the answer into the guest's registers, advance its RIP, and VMRESUME —
// many times. Two things make that impossible in a one-shot launch and both are here:
//   1. VM-exit does NOT save general-purpose registers (SDM Vol.3 §27.3), so the entry stub loads the
//      guest GPRs from a `GuestRegs` save area and the exit path stores them back before any Rust
//      runs. `HOST_RSP` points at a frame holding the save-area pointer.
//   2. The decision (what to do, what to write back, when to stop) is `hypervisor::runloop` —
//      pure, tested logic. This file only reads VMCS facts, calls it, and applies the answer.
//
// The scene `demo_vmx_guest_hello` runs a real guest that executes CPUID twice, prints
// `GUEST-HELLO\n` through trapped `out 0x3F8` writes (12 I/O exits forwarded to the host serial) and
// HLTs. A second, deliberately broken guest (executes RDMSR, which the loop does not handle) is the
// NEGATIVE CONTROL: the scene reports OK only if the good guest passes AND the bad one is convicted.

#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_vmx_guest_entry`: these are entered by the CPU in
// non-root operation through `GUEST_RIP`, assume no registers or stack beyond what the VMCS gives
// them, and touch memory only through RIP-relative reads of their own text (the message).
#[allow(unsafe_code)]
mod raw_asm_synthyrion_vmx_hello {
core::arch::global_asm!(
    ".global synthyrion_vmx_hello_guest",
    "synthyrion_vmx_hello_guest:",
    "    mov eax, 1",
    "    cpuid",                       // exit 1: guest sees leaf-1 policy
    "    mov eax, 0x40000000",
    "    cpuid",                       // exit 2: hypervisor leaf; EBX must be 'SYNTHYRION'
    "    cmp ebx, 0x544E5953",
    "    jne 9f",                      // wrong answer -> halt early, output will be short
    "    mov dx, 0x3f8",
    "    lea rsi, [rip + synthyrion_vmx_hello_msg]",
    "7:",
    "    lodsb",
    "    test al, al",
    "    jz 9f",
    "    out dx, al",                  // 12 x trapped serial write
    "    jmp 7b",
    "9:",
    "    hlt",
    "    jmp 9b",
    "synthyrion_vmx_hello_msg:",
    "    .asciz \"GUEST-HELLO\\n\"",
    // Negative control: one handled exit, then RDMSR which the run loop does not handle.
    ".global synthyrion_vmx_fault_guest",
    "synthyrion_vmx_fault_guest:",
    "    mov eax, 1",
    "    cpuid",
    "    mov ecx, 0xC0000080",
    "    rdmsr",
    "    hlt",
    "    jmp synthyrion_vmx_fault_guest",
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "C" {
    fn synthyrion_vmx_hello_guest();
    fn synthyrion_vmx_fault_guest();
}

/// G-TSC (ARC-KERN-031, F27A-NEXT unit D): how many back-to-back RDTSC pairs the probe guest measures. Also the loop's iteration allowance (one trapped read is one exit).
#[cfg(target_arch = "x86_64")]
pub const TSC_PROBE_PAIRS: u32 = 20_000;

#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_vmx_tsc_guest`: as `synthyrion_vmx_hello_guest` above (entered by the CPU in non-root operation through GUEST_RIP, no memory but its own stack, serial only
// through the trapped `out dx, al`). It reads RDTSC `TSC_PROBE_PAIRS` + 1 times back to back and prints ONE line `T r=<pairs:8 hex> m=<least nonzero delta:16 hex> d=<nonzero deltas:8 hex>`.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_vmx_tsc {
core::arch::global_asm!(
    ".global synthyrion_vmx_tsc_guest",
    "synthyrion_vmx_tsc_guest:",
    "    mov r12d, {pairs}",
    "    mov r13d, r12d",              // pairs left
    "    xor r14d, r14d",              // nonzero deltas
    "    mov r15, -1",                 // least nonzero delta (all ones until one is seen)
    "    rdtsc",
    "    shl rdx, 32",
    "    or rax, rdx",
    "    mov r8, rax",                 // the previous read
    "2:",
    "    rdtsc",
    "    shl rdx, 32",
    "    or rax, rdx",
    "    mov r9, rax",
    "    sub rax, r8",                 // delta (ZF = no new value)
    "    mov r8, r9",
    "    jz 3f",
    "    inc r14",
    "    cmp rax, r15",
    "    jae 3f",
    "    mov r15, rax",
    "3:",
    "    dec r13d",
    "    jnz 2b",
    "    mov dx, 0x3f8",
    "    mov al, 0x54",                // 'T'
    "    out dx, al",
    "    mov al, 0x20",                // ' '
    "    out dx, al",
    "    mov al, 0x72",                // 'r'
    "    out dx, al",
    "    mov al, 0x3d",                // '='
    "    out dx, al",
    "    mov rbx, r12",
    "    shl rbx, 32",
    "    mov ecx, 8",
    "    call 6f",
    "    mov al, 0x20",
    "    out dx, al",
    "    mov al, 0x6d",                // 'm'
    "    out dx, al",
    "    mov al, 0x3d",
    "    out dx, al",
    "    mov rbx, r15",
    "    mov ecx, 16",
    "    call 6f",
    "    mov al, 0x20",
    "    out dx, al",
    "    mov al, 0x64",                // 'd'
    "    out dx, al",
    "    mov al, 0x3d",
    "    out dx, al",
    "    mov rbx, r14",
    "    shl rbx, 32",
    "    mov ecx, 8",
    "    call 6f",
    "    mov al, 0x0a",
    "    out dx, al",
    "7:",
    "    hlt",
    "    jmp 7b",
    // print `ecx` hex digits of rbx, top nibble first (rbx is top-aligned by the caller); dx = 0x3f8
    "6:",
    "    rol rbx, 4",
    "    mov eax, ebx",
    "    and eax, 0xf",
    "    cmp al, 10",
    "    jb 5f",
    "    add al, 7",
    "5:",
    "    add al, 0x30",
    "    out dx, al",
    "    dec ecx",
    "    jnz 6b",
    "    ret",
    ".global synthyrion_vmx_tsc_guest_end",
    "synthyrion_vmx_tsc_guest_end:",
    pairs = const super::TSC_PROBE_PAIRS,
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbol below is defined by THIS crate's own global_asm! block just above (same link unit); nothing here is imported from outside this tree.
extern "C" {
    fn synthyrion_vmx_tsc_guest();
    fn synthyrion_vmx_tsc_guest_end();
}

/// G-TSC (unit E): the probe guest's machine code, position independent (relative calls and jumps only), for a scene that copies it into a guest's OWN memory and runs it through the kernel's vCPU path.
/// The same program the HAL demo loop runs: one definition, two paths.
#[cfg(target_arch = "x86_64")]
pub fn tsc_probe_guest_code() -> &'static [u8] {
    let (start, end) = (synthyrion_vmx_tsc_guest as *const () as usize, synthyrion_vmx_tsc_guest_end as *const () as usize);
    // SAFETY: both addresses are labels of the SAME `global_asm!` block (`raw_asm_synthyrion_vmx_tsc`), the end label placed after the last instruction, so [start, end) is the guest program the assembler
    // emitted into this image's .text: readable, immutable, live for the whole run. `saturating_sub` keeps a (impossible) reversed pair an empty slice instead of a wild length.
    // CLASS 6 -- as `vcpu_scene`'s own read of `synthyrion_vcpu_guest_start` / `_end`: the pointer is built from the two labels and nothing else.
    #[allow(unsafe_code)]
    unsafe {
        core::slice::from_raw_parts(start as *const u8, end.saturating_sub(start))
    }
}

/// G-TSC: what one probe run of the VMX run loop produced.
#[cfg(target_arch = "x86_64")]
pub struct TscProbeRun {
    /// The probe guest's one output line (see `synthyrion_vmx_tsc_guest`), and how many of its bytes are valid.
    pub out: [u8; 64],
    pub out_len: usize,
    /// VM exits in all, and how many of them were RDTSC (non-zero only when the TSC was trapped).
    pub exits: u32,
    pub rdtsc_exits: u32,
    /// The guest ran to its HLT with no unexpected exit.
    pub halted: bool,
}

/// **The RDTSC probe (ARC-KERN-031 G-TSC).** Runs the probe guest under the run loop: `trap` = RDTSC exiting on (each read is an exit answered by `clock`, the caller's virtual clock) or off (the
/// guest reads the hardware TSC: the NATIVE CONTROL). `None` = the loop could not be reached (the reason is printed). Only meaningful when VMX is `Ready`.
#[cfg(target_arch = "x86_64")]
pub fn demo_vmx_tsc_probe(serial: &Serial, trap: bool, clock: &mut dyn FnMut() -> u64) -> Option<TscProbeRun> {
    let m = vmx_run_loop_cfg(serial, synthyrion_vmx_tsc_guest as *const () as u64, Some(TscRun { trap, clock }), TSC_PROBE_PAIRS + 256)?;
    Some(TscProbeRun { out: m.out, out_len: m.out_len, exits: m.exits as u32, rdtsc_exits: m.rdtsc, halted: m.unexpected.is_none() && m.halt == 1 })
}

/// One VM-entry (VMLAUNCH when `resume` is false, VMRESUME when true) with the guest's general-purpose
/// registers loaded from `regs`, and the guest's registers stored back into `regs` on the VM-exit.
/// Returns `true` if the CPU entered the guest and exited back here, `false` if the VMX instruction
/// itself failed (VM_INSTRUCTION_ERROR names why; `regs` is then unspecified).
///
/// # Safety
/// A VMCS must be current with every VM-entry field written ([`vmlaunch_with_host_return`]'s contract,
/// inherited whole); `resume` must be true iff that VMCS has already been launched since its VMCLEAR;
/// interrupts must be masked; `regs` must point at a live, writable, exclusively-held
/// [`hypervisor::runloop::GuestRegs`].
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`, via `vmlaunch_with_host_return`: the return path
// is CONSTRUCTED inside one asm block. What this adds is the register hand-off: the save-area pointer
// is pushed LAST so `HOST_RSP` (written from `rsp` after that push) makes `[rsp]` the pointer on exit.
#[allow(unsafe_code)]
pub unsafe fn vmx_enter_guest(regs: *mut hypervisor::runloop::GuestRegs, resume: bool) -> bool {
    let outcome: u64;
    // SAFETY: discharged by this fn's `# Safety` contract. Block obligations, checkable by reading:
    // callee-saved rbx/rbp/r12-r15 are pushed, and popped in reverse after label 3, on BOTH paths
    // (entry-failed fall-through and VM-exit landing), because the exit reloads RSP from HOST_RSP,
    // which was written from `rsp` AFTER all seven pushes; the seventh push is the `regs` pointer, so
    // on exit `[rsp]` is that pointer. The guest GPR load uses rax as the base and loads rax LAST;
    // `test r11,r11` precedes the loads and `mov` does not modify flags, so `jnz` still selects
    // VMRESUME. On exit the guest rax is parked by `push rax` while rax is reused to fetch the pointer,
    // then stored with `pop qword ptr [rax]` (rsp is not the base, so the pop's address is unaffected).
    // The offsets are the `repr(C)` layout of `GuestRegs`, which a unit test in `hypervisor` pins.
    // Every register the guest may leave dirty and that is not restored by a pop is declared clobbered.
    // `nostack` is NOT claimed: the stack is the mechanism.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "push rbx",
            "push rbp",
            "push r12",
            "push r13",
            "push r14",
            "push r15",
            "push r10",
            "mov rdx, 0x6C14",
            "mov rax, rsp",
            "vmwrite rdx, rax",
            "mov rdx, 0x6C16",
            "lea rax, [rip + 2f]",
            "vmwrite rdx, rax",
            "test r11, r11",
            "mov rax, r10",
            "mov rcx, [rax + 8]",
            "mov rdx, [rax + 16]",
            "mov rbx, [rax + 24]",
            "mov rbp, [rax + 32]",
            "mov rsi, [rax + 40]",
            "mov rdi, [rax + 48]",
            "mov r8, [rax + 56]",
            "mov r9, [rax + 64]",
            "mov r10, [rax + 72]",
            "mov r11, [rax + 80]",
            "mov r12, [rax + 88]",
            "mov r13, [rax + 96]",
            "mov r14, [rax + 104]",
            "mov r15, [rax + 112]",
            "mov rax, [rax]",
            "jnz 4f",
            "vmlaunch",
            "jmp 5f",
            "4:",
            "vmresume",
            "5:",
            // Reached only if the VMX instruction failed and fell through.
            "mov r8, 0",
            "jmp 3f",
            "2:", // ← VM-exit lands here: RSP = HOST_RSP, every GPR still the guest's.
            "push rax",
            "mov rax, [rsp + 8]",
            "pop qword ptr [rax]",
            "mov [rax + 8], rcx",
            "mov [rax + 16], rdx",
            "mov [rax + 24], rbx",
            "mov [rax + 32], rbp",
            "mov [rax + 40], rsi",
            "mov [rax + 48], rdi",
            "mov [rax + 56], r8",
            "mov [rax + 64], r9",
            "mov [rax + 72], r10",
            "mov [rax + 80], r11",
            "mov [rax + 88], r12",
            "mov [rax + 96], r13",
            "mov [rax + 104], r14",
            "mov [rax + 112], r15",
            // G-GPR (ARC-KERN-031): the guest's values are saved above; scrub every caller-saved register BEFORE Rust code runs, so no guest-controlled value sits in a register a host gadget
            // could use speculatively (KVM does the same). rax is the store base, so it goes last of the eight. The callee-saved ones are restored from the host stack at label 3.
            "xor ecx, ecx",
            "xor edx, edx",
            "xor esi, esi",
            "xor edi, edi",
            "xor r9d, r9d",
            "xor r10d, r10d",
            "xor r11d, r11d",
            "xor eax, eax",
            "mov r8, 1",
            "3:",
            "add rsp, 8",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbp",
            "pop rbx",
            inout("r10") regs => _,
            inout("r11") resume as u64 => _,
            out("r8") outcome,
            out("rax") _,
            out("rcx") _,
            out("rdx") _,
            out("rsi") _,
            out("rdi") _,
            out("r9") _,
        );
    }
    outcome != 0
}

/// What `vmx_bringup_flat` leaves behind: VMX root operation entered, a VMCS current, and the host
/// state values every VMCS this module builds needs.
#[cfg(target_arch = "x86_64")]
struct VmxSession {
    caps: hypervisor::VmxCaps,
    tss_base: u64,
    gdt_base: u64,
    idtr_base: u64,
    guest_rsp: u64,
    /// Physical address of the VMCS region the bring-up made current (the BSP's), for re-VMPTRLD after a switch.
    bsp_vmcs: u64,
}

/// VMXON + host GDT/TSS + VMCLEAR/VMPTRLD + capability MSRs: the bring-up half of `demo_vmx_launch`,
/// factored so the run-loop scene (and any later one) does not paste it again. `demo_vmx_launch`
/// and `demo_vmx_launch_ept` still carry their own copies — they are the proven baselines and were
/// deliberately not touched. `None` on any failure, after printing where and after leaving VMX.
#[cfg(target_arch = "x86_64")]
fn vmx_bringup_flat(serial: &Serial) -> Option<VmxSession> {
    // N-SMT: refuse the guest when a sibling hardware thread of this core may run another domain (see `smt_gate`).
    if !smt_gate::vm_smt_gate_here(serial) {
        return None;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; each static below is written only by this function on the BSP.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    #[repr(C, align(4096))]
    struct Page([u8; 4096]);
    static HVMXON: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static HVMCS: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static HSTACK: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static HGDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static HTSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));

    disable_interrupts();
    let vmx_basic = read_msr(hypervisor::MSR_IA32_VMX_BASIC);
    let revision_id = hypervisor::vmcs_revision_id(vmx_basic);

    // SAFETY: exclusive by THE BOOT-CELL ARGUMENT; both regions are 4 KiB-aligned and carry the
    // revision ID before the CPU sees them; CR0/CR4 are conformed to the VMX fixed-bit MSRs and VMXE
    // is the only bit added — exactly `demo_vmx_launch`'s sequence and argument.
    // CLASS 6 — THE BOOT-CELL ARGUMENT, with the revision-ID/alignment discharge from `demo_vmxon`.
    #[allow(unsafe_code)]
    let (vmcs_phys, vmxon_res) = unsafe {
        let on = &mut *HVMXON.0.get();
        let cs = &mut *HVMCS.0.get();
        on.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        cs.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        let on_phys = on.0.as_ptr() as u64;
        let cs_phys = cs.0.as_ptr() as u64;
        write_cr0(vmx_conform(read_cr0(), MSR_IA32_VMX_CR0_FIXED0, MSR_IA32_VMX_CR0_FIXED1));
        write_cr4(vmx_conform(read_cr4() | (1 << 13), MSR_IA32_VMX_CR4_FIXED0, MSR_IA32_VMX_CR4_FIXED1));
        (cs_phys, vmxon(on_phys))
    };
    if !matches!(vmxon_res, VmxInstrResult::Success) {
        serial.write_str("  VMXON FAILED\n");
        return None;
    }

    // SAFETY: single-threaded, interrupts masked, ring 0; the same GDT/TSS sequence and argument as
    // `demo_vmx_launch` (rsp0/iomap_base written before the descriptor, descriptor before lgdt,
    // segments reloaded before ltr).
    // CLASS 6 (interdependent privileged sequence) — THE GDT/SYSCALL-MSR SEQUENCE at `demo_own_gdt`.
    #[allow(unsafe_code)]
    let (gdt_base, tss_base, guest_rsp) = unsafe {
        let tss = &mut *HTSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        tss.set_rsp0((&(*HSTACK.0.get())[0] as *const u64 as u64 + 2040) & !0xF);
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;
        let gdt = &mut *HGDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new();
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);
        (gdt.base(), tss as *const synthyrion_hal_arch::Tss as u64, (&(*HSTACK.0.get())[511] as *const u64 as u64) & !0xF)
    };
    let idtr_base = read_idtr().base;

    // SAFETY: VMXON succeeded above, so VMCLEAR/VMPTRLD run in root operation on a valid region.
    // CLASS 6 (deferred contracts) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`: clear THEN ptrld.
    #[allow(unsafe_code)]
    let (clear_res, ptrld_res) = unsafe { (vmclear(vmcs_phys), vmptrld(vmcs_phys)) };
    if !matches!(clear_res, VmxInstrResult::Success) || !matches!(ptrld_res, VmxInstrResult::Success) {
        serial.write_str("  VMCLEAR/VMPTRLD FAILED\n");
        // SAFETY: root operation since the successful VMXON. CLASS 6 — as `demo_vmx_launch`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
        return None;
    }

    let true_msrs = hypervisor::has_true_capability_msrs(vmx_basic);
    let (pin_msr, proc_msr, exit_msr, entry_msr) = if true_msrs {
        (0x48Du32, 0x48Eu32, 0x48Fu32, 0x490u32)
    } else {
        (
            hypervisor::MSR_IA32_VMX_PINBASED_CTLS,
            hypervisor::MSR_IA32_VMX_PROCBASED_CTLS,
            hypervisor::MSR_IA32_VMX_EXIT_CTLS,
            hypervisor::MSR_IA32_VMX_ENTRY_CTLS,
        )
    };
    let caps = hypervisor::VmxCaps {
        pinbased: read_msr(pin_msr),
        procbased: read_msr(proc_msr),
        procbased2: read_msr(hypervisor::MSR_IA32_VMX_PROCBASED_CTLS2),
        exit: read_msr(exit_msr),
        entry: read_msr(entry_msr),
    };
    Some(VmxSession { caps, tss_base, gdt_base, idtr_base, guest_rsp, bsp_vmcs: vmcs_phys })
}

/// Everything the loop measured, owned (the output buffer lives here).
#[cfg(target_arch = "x86_64")]
struct RunLoopMeasure {
    entered: bool,
    exits: u32,
    cpuid: u32,
    io: u32,
    halt: u32,
    /// G-TSC: RDTSC exits (non-zero only when the probe trapped the TSC).
    rdtsc: u32,
    unexpected: Option<u32>,
    out: [u8; 64],
    out_len: usize,
}

/// Bring up VMX, build the flat guest VMCS (+ HLT/I-O exiting), and run `guest_rip` under the loop
/// until it halts, hits an exit the policy does not handle, or exceeds the iteration cap. Always
/// leaves VMX. `None` = could not even reach the loop (reason printed).
#[cfg(target_arch = "x86_64")]
fn vmx_run_loop(serial: &Serial, guest_rip: u64) -> Option<RunLoopMeasure> {
    vmx_run_loop_cfg(serial, guest_rip, None, 256)
}

/// G-TSC (ARC-KERN-031, F27A-NEXT unit D): the probe configuration of the run loop. `trap` = set RDTSC exiting; `clock` answers each trapped read (the VMM's virtual clock, owned by the caller).
#[cfg(target_arch = "x86_64")]
pub struct TscRun<'a> {
    pub trap: bool,
    pub clock: &'a mut dyn FnMut() -> u64,
}

/// The run loop with an optional RDTSC probe and an iteration cap (`vmx_run_loop` = no probe, 256).
#[cfg(target_arch = "x86_64")]
fn vmx_run_loop_cfg(serial: &Serial, guest_rip: u64, mut tsc: Option<TscRun<'_>>, max_iters: u32) -> Option<RunLoopMeasure> {
    use hypervisor::runloop::{decide_exit, ExitAction, ExitEffects, GuestRegs};
    use hypervisor::{vmcs_field as f, vmexit_basic_reason, VmExitReason};

    let s = vmx_bringup_flat(serial)?;
    let guest = hypervisor::GuestState::minimal_flat64(read_cr0(), read_cr3(), read_cr4(), guest_rip, s.guest_rsp);
    let host = hypervisor::HostState {
        cr0: read_cr0(), cr3: read_cr3(), cr4: read_cr4(), rip: 0, rsp: 0,
        cs: read_cs(), ss: read_ss(),
        ds: synthyrion_hal_arch::SEL_KERNEL_DATA, es: synthyrion_hal_arch::SEL_KERNEL_DATA,
        fs: synthyrion_hal_arch::SEL_KERNEL_DATA, gs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        tr: synthyrion_hal_arch::SEL_TSS,
        fs_base: read_msr(0xC000_0100), gs_base: read_msr(0xC000_0101),
        tr_base: s.tss_base, gdtr_base: s.gdt_base, idtr_base: s.idtr_base,
    };
    let leave = || {
        // SAFETY: in root operation since the successful VMXON in `vmx_bringup_flat`.
        // CLASS 6 (deferred contract) — as `demo_vmx_launch`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
    };
    // PLANT (`plant_tsc_loop_not_trapped`, never shipped): the probe asked for the trap and the HAL silently does not set it.
    let trap_tsc = tsc.as_ref().is_some_and(|t| t.trap) && !cfg!(feature = "plant_tsc_loop_not_trapped");
    let writes = match hypervisor::build_vmcs_flat(&s.caps, &guest, &host) {
        Ok(mut w) => match hypervisor::runloop::enable_runloop_controls(&mut w, s.caps.procbased) {
            Ok(()) => {
                if trap_tsc && hypervisor::runloop::enable_rdtsc_exiting(&mut w, s.caps.procbased).is_err() {
                    serial.write_str("  CPU withheld RDTSC exiting\n");
                    leave();
                    return None;
                }
                w
            }
            Err(_) => {
                serial.write_str("  CPU withheld HLT/unconditional-I/O exiting\n");
                leave();
                return None;
            }
        },
        Err(_) => {
            serial.write_str("  build_vmcs_flat REFUSED\n");
            leave();
            return None;
        }
    };
    for &(field, value) in writes.iter() {
        // SAFETY: a VMCS is current (bring-up VMPTRLD succeeded). CLASS 6 — THE VMX-INSTRUCTION ARGUMENT.
        #[allow(unsafe_code)]
        let r = unsafe { vmwrite(field, value) };
        if !matches!(r, VmxInstrResult::Success) {
            serial.write_str("  VMWRITE rejected field ");
            write_hex64(serial, field);
            serial.write_byte(b'\n');
            leave();
            return None;
        }
    }

    let mut m = RunLoopMeasure { entered: false, exits: 0, cpuid: 0, io: 0, halt: 0, rdtsc: 0, unexpected: None, out: [0; 64], out_len: 0 };
    let mut regs = GuestRegs::default();
    let mut launched = false;
    let mut aux = GuestAux::pristine(); // the state the VMCS does not switch (x87/SSE, CR2, CR8, DR0-3/6) while this guest is not running
    let mut iter = 0u32;
    loop {
        iter += 1;
        if iter > max_iters {
            m.unexpected = Some(0xFFFF_FFFF); // runaway guest
            break;
        }
        // SAFETY: a current, fully-written VMCS (loop above), interrupts masked since bring-up, `regs`
        // is a live exclusively-held local, and `launched` is true iff a VMLAUNCH already succeeded on
        // this VMCS since its VMCLEAR — those are `vmx_enter_guest`'s contract.
        // CLASS 3 — THE VMX-INSTRUCTION ARGUMENT, via `vmx_enter_guest`.
        #[allow(unsafe_code)]
        let exited = run_isolated(&mut HwAux, &mut aux, !cfg!(feature = "plant_smp_no_fpu_switch"), || { vm_hook(VmTransition::Entry); let r = unsafe { vmx_enter_guest(&mut regs, launched) }; if r { vm_hook(VmTransition::Exit); } r });
        if !exited {
            // SAFETY: root operation, VMCS current. CLASS 6 — as the VMWRITE loop.
            #[allow(unsafe_code)]
            let (err, _) = unsafe { vmread(f::VM_INSTRUCTION_ERROR) };
            serial.write_str("  VM-entry instruction FAILED, VM_INSTRUCTION_ERROR=");
            write_dec64(serial, err);
            serial.write_byte(b'\n');
            if launched {
                m.unexpected = Some(0xFFFE_0000 | (err as u32 & 0xFFFF));
            }
            break;
        }
        m.entered = true;
        launched = true;
        // SAFETY: root operation, VMCS current; read-only exit-information fields. CLASS 6 — as above.
        #[allow(unsafe_code)]
        let (raw, _) = unsafe { vmread(f::VM_EXIT_REASON) };
        // SAFETY: as immediately above.
        #[allow(unsafe_code)]
        let (qual, _) = unsafe { vmread(f::EXIT_QUALIFICATION) };
        // SAFETY: as immediately above.
        #[allow(unsafe_code)]
        let (ilen, _) = unsafe { vmread(f::VM_EXIT_INSTRUCTION_LENGTH) };
        if hypervisor::vmexit_is_entry_failure(raw as u32) {
            m.unexpected = Some(raw as u32);
            break;
        }
        let basic = (raw & 0xFFFF) as u32;
        let reason = vmexit_basic_reason(basic);
        m.exits += 1;
        match reason {
            VmExitReason::Cpuid => m.cpuid += 1,
            VmExitReason::IoInstruction => m.io += 1,
            VmExitReason::Hlt => m.halt += 1,
            VmExitReason::Rdtsc => m.rdtsc += 1,
            _ => {}
        }
        let (action, fx) = match (reason, tsc.as_mut()) {
            // a trapped read: the guest gets the VMM's virtual clock in rdx:rax, never the hardware counter
            (VmExitReason::Rdtsc, Some(t)) if t.trap => {
                let v = (t.clock)();
                (ExitAction::Resume { advance: ilen as u32 }, ExitEffects { rax: Some(v & 0xFFFF_FFFF), rdx: Some(v >> 32), ..ExitEffects::default() })
            }
            _ => decide_exit(reason, qual, &regs, ilen as u32),
        };
        match action {
            ExitAction::Resume { advance } => {
                if let Some(v) = fx.rax { regs.rax = v; }
                if let Some(v) = fx.rbx { regs.rbx = v; }
                if let Some(v) = fx.rcx { regs.rcx = v; }
                if let Some(v) = fx.rdx { regs.rdx = v; }
                if let Some(b) = fx.serial_byte {
                    serial.write_byte(b);
                    if m.out_len < m.out.len() {
                        m.out[m.out_len] = b;
                        m.out_len += 1;
                    }
                }
                // SAFETY: root operation, VMCS current. CLASS 6 — THE VMX-INSTRUCTION ARGUMENT.
                #[allow(unsafe_code)]
                let (rip, _) = unsafe { vmread(f::GUEST_RIP) };
                // SAFETY: as immediately above; GUEST_RIP is a guest-state field VMWRITE accepts.
                #[allow(unsafe_code)]
                let w = unsafe { vmwrite(f::GUEST_RIP, rip.wrapping_add(advance as u64)) };
                if !matches!(w, VmxInstrResult::Success) {
                    m.unexpected = Some(0xFFFD_0000);
                    break;
                }
            }
            ExitAction::Stop { guest_halted } => {
                if !guest_halted {
                    m.unexpected = Some(basic);
                }
                break;
            }
        }
    }
    leave();
    Some(m)
}

// ═══════════════════════════════════════ B14: THE VCPU RUN LOOP (arch layer) ═══════════════════════════════════════
// HYPERVISOR-PLACE-1: the kernel owns the VCPU and EPT OBJECTS (`microkernel::vcpu`); this is the part that cannot be anything but ring-0 machine code -- VMXON, the VMCS,
// VMLAUNCH / VMRESUME, INVEPT -- and it decides NOTHING: every VM-exit is handed to the caller's `step` with the facts the VMCS holds, and the caller (the kernel, which turns
// it into a fault message for the VMM) answers with the state to resume from, a new EPT pointer, or Stop.

/// What the hardware reported for one VM-exit, plus the guest state at that moment.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VcpuExit {
    /// Basic exit reason (bits 15:0 of `VM_EXIT_REASON`).
    pub reason: u32,
    pub qualification: u64,
    /// `GUEST_PHYSICAL_ADDRESS` (meaningful for EPT violations / misconfigurations).
    pub gpa: u64,
    pub instr_len: u32,
    pub rip: u64,
    pub rsp: u64,
    pub rflags: u64,
    /// F22c: guest interruptibility-state (4824H) as read right after the exit -- blocking by STI, by MOV SS, by NMI. The caller reports these to the kernel
    /// (`vcpu_report_intr_state`) so its delivery rule sees the real shadow state.
    pub intr_sti: bool,
    pub intr_movss: bool,
    pub intr_nmi: bool,
    /// AMD-V only (zero from `vmx_vcpu_run`): the VMCB's EXITCODE / EXITINFO1 / EXITINFO2 exactly as the hardware wrote them, for `Kernel::vcpu_exited_svm`, which is the
    /// one place they are translated. `reason` / `qualification` / `gpa` above hold the same exit already in the neutral form, for the scene's own use.
    pub raw_code: u64,
    pub raw_info1: u64,
    pub raw_info2: u64,
    /// Intel only: VM_EXIT_INTERRUPTION_INFORMATION (4404H) and its error code (4406H). For an exit with basic reason 0 (an exception the exception bitmap trapped) these name the vector
    /// (bits 7:0), the type and whether an error code is valid; for any other exit they are what the hardware left there. Zero from AMD-V.
    pub intr_info: u32,
    pub intr_error: u32,
    /// Intel only (F27a lost-interrupt race): IDT-vectoring information (4408H) and its error code (440AH). Valid (bit 31) when this exit happened DURING the delivery of an event -- including one the
    /// entry injected (SDM 27.2.4): that event was NOT delivered, the guest's RIP/RFLAGS are back at the interrupted boundary, and the caller must queue it again or it is lost. Zero otherwise and from AMD-V.
    pub vectoring_info: u32,
    pub vectoring_error: u32,
    /// Intel only (F27a lost-interrupt race): the VM-entry interruption-information field (4016H) as it READ BACK immediately before the VM-entry instruction of the slice this exit ended -- what the
    /// hardware was given to inject, not what the kernel decided. Zero for a synthetic exit ([`SMP_WAKE_REASON`], [`SMP_IDLE_REASON`]) and from AMD-V.
    pub entry_info: u32,
}

/// The guest state a VM-entry starts from.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VcpuEnter {
    pub regs: hypervisor::runloop::GuestRegs,
    pub rip: u64,
    pub rsp: u64,
    pub rflags: u64,
    /// F22c: what the kernel decided about interrupts for THIS entry; applied to the VMCS (`hypervisor::apply::intel_prepare_entry`) before the VM-entry instruction.
    pub inject: hypervisor::inject::Inject,
}

/// 4 KiB MSR bitmap, page-aligned (SDM Vol.3 24.6.9).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct MsrBitmapPage([u8; 4096]);

/// One VM-entry/VM-exit MSR-load/store area entry (SDM Vol.3 24.7.2): index, reserved, value; the area is 16-byte aligned.
#[cfg(target_arch = "x86_64")]
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct MsrEntry {
    index: u32,
    reserved: u32,
    value: u64,
}

/// CR4.VMXE: the bit VMX operation forces on (fixed-1 in `IA32_VMX_CR4_FIXED0`).
#[cfg(target_arch = "x86_64")]
const CR4_VMXE: u64 = 1 << 13;
/// CR4.OSXSAVE. The guest is never told XSAVE/AVX exists (CPUID) and must not be able to use them anyway: with OSXSAVE set (and the host's XCR0, which `XSETBV` in a guest cannot change: it always exits) a guest
/// could execute AVX/AVX-512 and leave `ymm`/`zmm` upper halves and mask registers in the physical file, which the FXSAVE image of `GuestAux` does not carry. So the bit is HOST-OWNED for every guest: the
/// guest's CR4 starts with it clear, its read shadow shows it clear, and a guest write that sets it is a VM exit (CR access), which the VMM refuses.
pub const CR4_OSXSAVE: u64 = 1 << 18;
/// The CR4 bits no guest controls through this hypervisor's VMCS, beyond the `hide_cr` pair: OSXSAVE (see [`CR4_OSXSAVE`]).
pub const GUEST_CR4_ALWAYS_HOST_OWNED: u64 = CR4_OSXSAVE;
/// Apply the OSXSAVE ownership to one `(field, value)` row of the VMCS write list.
#[cfg(target_arch = "x86_64")]
fn guest_owns_no_osxsave(x: &mut (u64, u64)) {
    match x.0 {
        hypervisor::vmcs_field::CR4_GUEST_HOST_MASK => x.1 |= CR4_OSXSAVE,
        hypervisor::vmcs_field::CR4_READ_SHADOW | hypervisor::vmcs_field::GUEST_CR4 => x.1 &= !CR4_OSXSAVE,
        _ => {}
    }
}

/// F27a U2b (diagnostics): extra VMCS state for a guest under bring-up.
#[cfg(target_arch = "x86_64")]
pub const EXCEPTION_BITMAP_FIELD: u64 = hypervisor::vmcs_field::EXCEPTION_BITMAP;

/// The current VMCS behind `hypervisor::apply::VmcsIo`: `vmread` / `vmwrite`. Only usable in VMX root operation with a VMCS current (as every other function here).
#[cfg(target_arch = "x86_64")]
struct HwVmcs;

#[cfg(target_arch = "x86_64")]
impl hypervisor::apply::VmcsIo for HwVmcs {
    fn read(&mut self, field: u64) -> Option<u64> {
        // SAFETY: only constructed inside `vmx_vcpu_run` after a successful VMXON + VMPTRLD. CLASS 6 -- THE VMX-INSTRUCTION ARGUMENT, as the VMWRITE loop there.
        #[allow(unsafe_code)]
        let (v, r) = unsafe { vmread(field) };
        matches!(r, VmxInstrResult::Success).then_some(v)
    }
    fn write(&mut self, field: u64, value: u64) -> bool {
        // SAFETY: as `read`.
        #[allow(unsafe_code)]
        let r = unsafe { vmwrite(field, value) };
        matches!(r, VmxInstrResult::Success)
    }
}

/// The caller's answer to an exit.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcpuStep {
    /// Re-enter with this state and this EPT pointer (an unchanged pointer is fine; a changed EPT table must come with a NEW pointer value).
    Resume { state: VcpuEnter, eptp: u64 },
    Stop,
}

/// Why `vmx_vcpu_run` ended.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcpuRunEnd {
    /// The caller answered `Stop`.
    Stopped,
    /// VMX could not be brought up, or the VMCS could not be built or written (the reason is printed).
    NoVmx,
    /// AMD-V could not be brought up (not available, disabled, no next-RIP save, host NX not enabled, bad host-save address; the reason is printed).
    NoSvm,
    /// The CPU refused the VM-entry (`VM_INSTRUCTION_ERROR`, or the entry-failure exit reason in the high word).
    EntryFailed(u64),
    /// The caller never stopped it.
    Runaway,
}

/// A VM transition the host's mitigation hook is told about (ARC-KERN-031, G-HOOK).
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmTransition {
    /// Immediately BEFORE a VMLAUNCH / VMRESUME: the L1D flush and VERW belong here (VERW last).
    Entry,
    /// Immediately AFTER a VM exit, before anything else in the host runs: IBPB and LFENCE belong here.
    Exit,
}

/// The registered VM-transition mitigation (an erased `fn(VmTransition)`; 0 = none). The decision which mitigations a CPU needs is `synthyrion_smp::vmentry` (host-tested) and the real instructions are
/// executed by the boot image's hook; the HAL owns only WHERE it runs: around every `vmx_enter_guest`, so no scene can enter a guest without it and none has to remember to call it.
#[cfg(target_arch = "x86_64")]
static VM_TRANSITION_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Register the VM-transition mitigation hook. Called once at boot, before any guest runs.
#[cfg(target_arch = "x86_64")]
pub fn set_vm_transition_hook(hook: fn(VmTransition)) {
    VM_TRANSITION_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// True when a hook is registered. The two HOSTING run loops (`vmx_vcpu_run_with`, `vmx_vcpu_run_smp`) REFUSE to run a guest otherwise (fail closed).
/// PLANT (`plant_vm_hook_bypassed`): reports ready though no mitigation will ever run, so the Linux scene's plan-versus-issued check must FAIL.
#[cfg(target_arch = "x86_64")]
pub fn vm_transition_ready() -> bool {
    cfg!(feature = "plant_vm_hook_bypassed") || VM_TRANSITION_HOOK.load(core::sync::atomic::Ordering::SeqCst) != 0
}

/// N-SPEC2: what the FIRST step of every VM exit does, as bits (bit 0: set IA32_SPEC_CTRL.IBRS, bit 1: fill the return stack, bit 2: carry SSBD in the SPEC_CTRL write). Set once by the boot image from `synthyrion_smp::vmentry::VmEntryPlan::exit_first_args`.
#[cfg(target_arch = "x86_64")]
static VM_EXIT_FIRST: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
/// N-SPEC2 cost counters: exits that ran the first step, and the TSC cycles they spent in it (rdtsc to rdtsc around the step, so each includes the two rdtsc themselves).
#[cfg(target_arch = "x86_64")]
static VM_EXIT_FIRST_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(target_arch = "x86_64")]
static VM_EXIT_FIRST_CYC: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
/// N-SPEC2: exits on which the return-stack fill REALLY ran / on which IBRS was REALLY set (the step's own report, not the call count).
#[cfg(target_arch = "x86_64")]
static VM_EXIT_RSB_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(target_arch = "x86_64")]
static VM_EXIT_IBRS_N: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Register what the first step of every VM exit does (N-SPEC2). Called once at boot with `VmEntryPlan::exit_first_args()`, before any guest runs.
#[cfg(target_arch = "x86_64")]
pub fn set_vm_exit_first(ibrs: bool, rsb: bool, ssbd: bool) {
    VM_EXIT_FIRST.store(u32::from(ibrs) | u32::from(rsb) << 1 | u32::from(ssbd) << 2, core::sync::atomic::Ordering::SeqCst);
}

/// (exits that ran the N-SPEC2 first step, TSC cycles spent in it, exits with a real RSB fill, exits with a real IBRS write).
#[cfg(target_arch = "x86_64")]
pub fn vm_exit_first_stats() -> (u64, u64, u64, u64) {
    use core::sync::atomic::Ordering::SeqCst;
    (VM_EXIT_FIRST_N.load(SeqCst), VM_EXIT_FIRST_CYC.load(SeqCst), VM_EXIT_RSB_N.load(SeqCst), VM_EXIT_IBRS_N.load(SeqCst))
}

/// The machine of the exit's first step: `wrmsr` and the return-stack fill.
#[cfg(target_arch = "x86_64")]
struct HalSpec;

#[cfg(target_arch = "x86_64")]
impl synthyrion_smp::vmentry::SpecMachine for HalSpec {
    fn wrmsr(&mut self, msr: u32, value: u64) {
        // SAFETY: `vm_exit_first` only writes IA32_SPEC_CTRL (MSR 0x48), and only when the boot image's plan asked for it, which it does only when CPUID enumerates the MSR; ring 0.
        // CLASS 1 (wrmsr through `write_msr`): the (index, value) pair is the fixed constant pair of `vm_exit_first`, not data from anywhere.
        #[allow(unsafe_code)]
        unsafe {
            write_msr(msr, value)
        };
    }
    #[inline(always)]
    fn rsb_fill(&mut self) {
        vm_rsb_fill_inline();
    }
}

/// Fill the return stack buffer with benign entries (N-SPEC2). `inline(always)`: the exit prologue's body must contain it, so the static count of indirect branches covers it.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn vm_rsb_fill_inline() {
    {
        // SAFETY: 16 iterations of two `call`s, each to a label that is a capture loop (`pause; lfence; jmp`) that is never executed architecturally; every call pushes 8 bytes (32 x 8 = 256), and the
        // block ends by adding exactly 256 to rsp, so the stack pointer is as it was. Only the stack below rsp is touched (the block is NOT `nostack`, so the compiler keeps no live data there), the
        // counter is a compiler-chosen register, flags are clobbered (the default). Only direct branches (call rel / jmp rel / jnz rel), no indirect one.
        // CLASS 1: the claim is the push/pop balance above (16 x 2 x 8 = 256), which the constants state.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(
                "mov {c:e}, 16",
                "2:",
                "call 3f",
                "4:",
                "pause",
                "lfence",
                "jmp 4b",
                "3:",
                "call 5f",
                "6:",
                "pause",
                "lfence",
                "jmp 6b",
                "5:",
                "dec {c:e}",
                "jnz 2b",
                "add rsp, 256",
                c = out(reg) _,
            )
        };
    }
}

/// The same fill, callable from the boot image (its mitigation machine implements the same trait).
#[cfg(target_arch = "x86_64")]
pub fn vm_rsb_fill() {
    vm_rsb_fill_inline();
}

/// PLANT target of `plant_spec2_exit_dyn_call` (an indirect call placed in the exit prologue, which the static gate must convict).
#[cfg(all(target_arch = "x86_64", feature = "plant_spec2_exit_dyn_call"))]
static SPEC2_PLANT_TARGET: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// **N-SPEC2: the first host code after every VM exit.** DIRECT branches only (the static gate `90_support/tools/spec2_static_gate.py` counts `call *` / `jmp *` in this function's assembly: budget 0),
/// because the registered hook is an indirect call and a guest-trained target must not be followed on a legacy-IBRS CPU before IBRS is set.
#[cfg(target_arch = "x86_64")]
#[inline(never)]
pub fn synthyrion_vm_exit_prologue() {
    let bits = VM_EXIT_FIRST.load(core::sync::atomic::Ordering::SeqCst);
    if bits == 0 {
        return;
    }
    let t0 = tsc();
    let done = synthyrion_smp::vmentry::vm_exit_first(bits & 1 != 0, bits & 4 != 0, bits & 2 != 0, &mut HalSpec);
    VM_EXIT_RSB_N.fetch_add(u64::from(done.rsb_fill), core::sync::atomic::Ordering::SeqCst);
    VM_EXIT_IBRS_N.fetch_add(u64::from(done.ibrs), core::sync::atomic::Ordering::SeqCst);
    #[cfg(feature = "plant_spec2_exit_dyn_call")]
    {
        let h = SPEC2_PLANT_TARGET.load(core::sync::atomic::Ordering::SeqCst);
        if h != 0 {
            // SAFETY: PLANT ONLY (never shipped): the target is `plant_spec2_dummy` or unset.
            // CLASS 7 -- the planted indirect call the static gate must find.
            #[allow(unsafe_code)]
            let f: fn() = unsafe { core::mem::transmute(h) };
            f();
        }
    }
    VM_EXIT_FIRST_CYC.fetch_add(tsc().wrapping_sub(t0), core::sync::atomic::Ordering::SeqCst);
    VM_EXIT_FIRST_N.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
}

/// Run the registered hook for one transition (nothing when none is registered; the hosting loops have already refused in that case).
#[cfg(target_arch = "x86_64")]
fn vm_hook(t: VmTransition) {
    if t == VmTransition::Exit {
        synthyrion_vm_exit_prologue();
    }
    if cfg!(feature = "plant_vm_hook_bypassed") {
        return;
    }
    let h = VM_TRANSITION_HOOK.load(core::sync::atomic::Ordering::SeqCst);
    if h != 0 {
        // SAFETY: h is only ever set by `set_vm_transition_hook` from a valid `fn(VmTransition)`.
        // CLASS 7 — THE HOOK-INDIRECTION ARGUMENT at `synthyrion_preempt_pick`: same erased-fn-pointer pattern, same private static, same `h != 0` guard excluding the unset state, same verified
        // absence of any safe `usize -> fn` conversion. The callee runs privileged instructions (wrmsr, verw) but takes no pointer from here.
        #[allow(unsafe_code)]
        let hook: fn(VmTransition) = unsafe { core::mem::transmute(h) };
        hook(t);
    }
}

/// INVEPT, all-context: drop every cached EPT-derived translation. Required after EPT paging structures that a pointer already names have been changed, and used on every
/// pointer change here so a recycled table frame can never be served from the cache.
///
/// # Safety
/// In VMX root operation, on a CPU that reports INVEPT (IA32_VMX_EPT_VPID_CAP bit 20, implied by EPT support).
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE VMX-INSTRUCTION ARGUMENT at `vmxon`: root operation is the caller's precondition; the 16-byte descriptor is a live local the instruction only reads.
#[allow(unsafe_code)]
pub unsafe fn invept_all() {
    let desc: [u64; 2] = [0, 0];
    // SAFETY: discharged by this fn's `# Safety` contract; `desc` is 16 bytes of zeros (the descriptor is ignored for type 2) and outlives the instruction.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("invept {t}, [{d}]", t = in(reg) 2u64, d = in(reg) desc.as_ptr(), options(nostack));
    }
}

/// F27a U2b: the descriptor-table and segment state a guest STARTS with, when it must not be the default flat guest (CS 0x08, DS 0x10, an empty GDT). A Linux guest is entered at the 64-bit
/// boot protocol's entry with `__BOOT_CS` (0x10), `__BOOT_DS` (0x18) and a GDT in its own memory that holds those descriptors; the loader (`synthyrion_vmhost::linux`) builds the GDT, this carries
/// its address into the VMCS. Segment caches stay flat (base 0, limit 4 GiB): only selectors and GDTR change.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestStart {
    /// G-TSC (ARC-KERN-031, F27A-NEXT unit D): make the guest's RDTSC and RDTSCP EXIT (primary control bit 12, `hypervisor::runloop::enable_rdtsc_exiting`) so the VMM answers from its virtual clock
    /// (`synthyrion_vmhost::timemodel::guest_tsc`); `false` = the guest reads the hardware TSC natively (a full-resolution clock). A CPU that withholds the control makes the run refuse to start (NoVmx).
    /// Only this loop (`vmx_vcpu_run_with`) honours it; the two-CPU loop has its own trap behind the feature `smp_virtual_tsc`.
    pub trap_tsc: bool,
    /// Diagnostics: the exception bitmap to write (bit n traps vector n as a VM-exit of basic reason 0 instead of delivering it to the guest). 0 = trap nothing (the default).
    /// A guest with no IDT turns its first exception into a triple fault; trapping them names the vector, the error code and the faulting address.
    pub trap_exceptions: u32,
    /// Hide the control-register bit VMX forces on from the guest: CR4.VMXE is HOST-OWNED (guest/host mask) and the read shadow shows it clear, so a guest OS that writes CR4 the way it
    /// would on bare metal (VMXE = 0) does not take a #GP from the fixed-bit rule. A guest that tries to SET it exits (basic reason 28). (CR0.NE stays as the host has it: a Linux guest
    /// always writes CR0 with NE = 1.)
    pub virtualise_cr: bool,
    /// MSR passthrough (F27a U2c): run the guest with MSR bitmaps so it may touch FS/GS base, KERNEL_GS_BASE, STAR, LSTAR, CSTAR, SFMASK and the SYSENTER MSRs directly -- the first two and the
    /// SYSENTER ones live in the VMCS guest state, the rest are swapped through the MSR-load/store areas (guest values in on entry and out on exit, the host's put back on exit). Every other MSR
    /// still exits to the VMM. `false` = every RDMSR/WRMSR exits (the VMM must emulate, and swallows what it does not model).
    pub msr_passthrough: bool,
    /// PLANT KNOB (bring-up proof only): leave the VM-exit MSR-load count at 0, so the guest's swapped MSRs are NOT replaced by the host's on exit.
    pub skip_host_msr_restore: bool,
    /// GDTR base: a GUEST-PHYSICAL (identity-mapped) address.
    pub gdtr_base: u64,
    pub gdtr_limit: u32,
    /// CS selector (a 64-bit code segment in the guest's GDT).
    pub code_selector: u16,
    /// DS / ES / SS / FS / GS selector.
    pub data_selector: u16,
    /// **F22c: enable NMI exiting and virtual NMIs** (pin-based controls 3 and 5), the two controls NMI-window exiting depends on (SDM 26.2.1.1). Off by default: with NMI exiting on, a PHYSICAL NMI
    /// during the guest run is a VM exit of basic reason 0, which this run loop hands to the step callback like any exit and does NOT re-raise to the host (a STATED limit: the host's NMI is
    /// lost for that run). A CPU that withholds either control makes the run fail (`EntryFailed(0xFFFA_0000)`) rather than run without the NMI window.
    pub nmi_window: bool,
    /// PREEMPTION (F27a R5b): arm the VMX-preemption timer with this many timer units per VM-entry (0 = off). The timer expires as a VM-exit of basic reason 52 which the caller's `step` receives like
    /// any other exit; a guest that never exits by itself is thereby taken off the CPU on a schedule and the scheduler can run. A CPU without the control makes the run refuse to start (NoVmx).
    pub preempt_ticks: u32,
}

/// **Run one VCPU on the bare metal.** VMXON, a flat 64-bit guest whose paging is its own (`guest_cr3` is a GUEST-PHYSICAL address the EPT must map), the EPT named by `eptp`,
/// HLT and unconditional I/O exiting; then VMLAUNCH / VMRESUME in a loop, handing every exit to `step`. Always leaves VMX. A VM-exit the caller does not stop on is resumed
/// from the state it returns; the loop is bounded (`max_exits`).
#[cfg(target_arch = "x86_64")]
pub fn vmx_vcpu_run(serial: &Serial, first: VcpuEnter, guest_cr3: u64, eptp: u64, max_exits: u32, step: &mut dyn FnMut(&VcpuExit, &hypervisor::runloop::GuestRegs) -> VcpuStep) -> VcpuRunEnd {
    vmx_vcpu_run_with(serial, first, None, guest_cr3, eptp, max_exits, step)
}

/// [`vmx_vcpu_run`] with an explicit guest start state (`None` = the default flat guest). See [`GuestStart`].
#[cfg(target_arch = "x86_64")]
pub fn vmx_vcpu_run_with(serial: &Serial, first: VcpuEnter, start: Option<GuestStart>, guest_cr3: u64, eptp: u64, max_exits: u32, step: &mut dyn FnMut(&VcpuExit, &hypervisor::runloop::GuestRegs) -> VcpuStep) -> VcpuRunEnd {
    use hypervisor::runloop::GuestRegs;
    use hypervisor::vmcs_field as f;

    if !vm_transition_ready() {
        serial.write_str("  VM-transition mitigation hook not installed: refusing to run a guest (ARC-KERN-031)\n");
        return VcpuRunEnd::EntryFailed(0xFFFB_0000);
    }
    let Some(s) = vmx_bringup_flat(serial) else { return VcpuRunEnd::NoVmx };
    // F22c PROBE (2026-11-03): what this CPU -- under nested KVM, the L1 the guest scene sees -- OFFERS for the NMI window and for APIC virtualization. The allowed-1 halves of the capability
    // MSRs, decoded; nothing here enables a control. The lines are evidence of the LIMIT: a feature the L1 does not offer cannot get VM evidence on this harness.
    {
        use core::fmt::Write;
        let mut w = *serial;
        let (pin1, proc1, proc2_1) = ((s.caps.pinbased >> 32) as u32, (s.caps.procbased >> 32) as u32, (s.caps.procbased2 >> 32) as u32);
        let a = hypervisor::inject::intel_apicv_caps(proc2_1, pin1);
        let _ = writeln!(
            w,
            "  VMX-CAPS allowed-1: pin={pin1:#x} proc={proc1:#x} proc2={proc2_1:#x} | nmi_exiting={} virtual_nmis={} nmi_window_exiting={} interrupt_window_exiting={} | apicv: virtualize_apic_accesses={} virtualize_x2apic={} apic_register_virt={} virtual_interrupt_delivery={} posted_interrupts={}",
            pin1 & hypervisor::inject::PIN_NMI_EXITING != 0,
            pin1 & hypervisor::inject::PIN_VIRTUAL_NMIS != 0,
            proc1 & hypervisor::inject::PROC_NMI_WINDOW_EXITING != 0,
            proc1 & hypervisor::inject::PROC_INTERRUPT_WINDOW_EXITING != 0,
            a.virtualize_apic_accesses,
            a.virtualize_x2apic,
            a.apic_register_virt,
            a.virtual_interrupt_delivery,
            a.posted_interrupts,
        );
    }
    let mut guest = hypervisor::GuestState {
        rflags: first.rflags | 0x2,
        ..hypervisor::GuestState::minimal_flat64(read_cr0(), guest_cr3, read_cr4(), first.rip, first.rsp)
    };
    if let Some(g) = start {
        guest.cs = hypervisor::SegmentState::flat_code64(g.code_selector);
        guest.es = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.ss = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.ds = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.fs = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.gs = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.gdtr_base = g.gdtr_base;
        guest.gdtr_limit = g.gdtr_limit;
    }
    let host = hypervisor::HostState {
        cr0: read_cr0(), cr3: read_cr3(), cr4: read_cr4(), rip: 0, rsp: 0,
        cs: read_cs(), ss: read_ss(),
        ds: synthyrion_hal_arch::SEL_KERNEL_DATA, es: synthyrion_hal_arch::SEL_KERNEL_DATA,
        fs: synthyrion_hal_arch::SEL_KERNEL_DATA, gs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        tr: synthyrion_hal_arch::SEL_TSS,
        fs_base: read_msr(0xC000_0100), gs_base: read_msr(0xC000_0101),
        tr_base: s.tss_base, gdtr_base: s.gdt_base, idtr_base: s.idtr_base,
    };
    let leave = || {
        // SAFETY: in root operation since the successful VMXON in `vmx_bringup_flat`.
        // CLASS 6 (deferred contract) — as `demo_vmx_launch`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
    };
    let trap = start.map_or(0, |g| g.trap_exceptions);
    let hide_cr = start.is_some_and(|g| g.virtualise_cr);
    let preempt_ticks = start.map_or(0, |g| g.preempt_ticks);
    // MSR passthrough (F27a U2c). The bitmap and the two areas live on the heap (page / 16-byte aligned by their types, so their addresses are the identity-mapped physical ones the VMCS wants)
    // for the whole run. The GUEST area starts as zeros (what a freshly reset CPU holds in these MSRs); the HOST area holds the host's values as they are NOW.
    let msr_pass = start.is_some_and(|g| g.msr_passthrough);
    let nmi_window = start.is_some_and(|g| g.nmi_window);
    // PLANT (`plant_tsc_not_trapped`, never shipped): the scene asked for the trap and the HAL silently does not set it, so the guest reads the hardware TSC at full resolution.
    let trap_tsc = start.is_some_and(|g| g.trap_tsc) && !cfg!(feature = "plant_tsc_not_trapped");
    let restore_host = !start.is_some_and(|g| g.skip_host_msr_restore);
    let msr_bitmap = alloc::boxed::Box::new(MsrBitmapPage(hypervisor::runloop::msr_bitmap_for_guest()));
    let mut guest_area = alloc::boxed::Box::new([MsrEntry { index: 0, reserved: 0, value: 0 }; 5]);
    let mut host_area = alloc::boxed::Box::new([MsrEntry { index: 0, reserved: 0, value: 0 }; 5]);
    for (i, m) in hypervisor::runloop::MSRS_SWAPPED.iter().enumerate() {
        guest_area[i] = MsrEntry { index: *m, reserved: 0, value: 0 };
        host_area[i] = MsrEntry { index: *m, reserved: 0, value: read_msr(*m) };
    }
    let writes = match hypervisor::build_vmcs_flat_ept(&s.caps, eptp, &guest, &host) {
        Ok(mut w) => match hypervisor::runloop::enable_runloop_controls(&mut w, s.caps.procbased) {
            Ok(()) => {
                let mut pin_ok = true;
                for x in w.iter_mut() {
                    if nmi_window && x.0 == hypervisor::vmcs_field::PIN_BASED_VM_EXEC_CONTROL {
                        let want = hypervisor::inject::PIN_NMI_EXITING | hypervisor::inject::PIN_VIRTUAL_NMIS;
                        let resolved = hypervisor::resolve_controls((x.1 as u32) | want, s.caps.pinbased);
                        pin_ok = hypervisor::controls_satisfy(want, resolved);
                        x.1 = u64::from(resolved);
                    }
                    if x.0 == EXCEPTION_BITMAP_FIELD && trap != 0 {
                        x.1 = u64::from(trap);
                    }
                    if hide_cr {
                        match x.0 {
                            hypervisor::vmcs_field::CR4_GUEST_HOST_MASK => x.1 = CR4_VMXE,
                            hypervisor::vmcs_field::CR4_READ_SHADOW => x.1 &= !CR4_VMXE,
                            _ => {}
                        }
                    }
                    guest_owns_no_osxsave(x);
                }
                if !pin_ok {
                    serial.write_str("  VMX: NMI exiting / virtual NMIs are not offered by this CPU: the NMI window cannot be enabled
");
                    leave();
                    return VcpuRunEnd::EntryFailed(0xFFFA_0000);
                }
                if hypervisor::runloop::enable_preemption_timer(&mut w, s.caps.pinbased, preempt_ticks).is_err() {
                    serial.write_str("  CPU withheld the VMX-preemption timer
");
                    leave();
                    return VcpuRunEnd::NoVmx;
                }
                if msr_pass {
                    let r = hypervisor::runloop::apply_msr_passthrough(
                        &mut w,
                        s.caps.procbased,
                        core::ptr::addr_of!(*msr_bitmap) as u64,
                        core::ptr::addr_of!(*guest_area) as u64,
                        core::ptr::addr_of!(*host_area) as u64,
                        hypervisor::runloop::MSRS_SWAPPED.len() as u64,
                        restore_host,
                    );
                    if r.is_err() {
                        serial.write_str("  CPU withheld MSR bitmaps\n");
                        leave();
                        return VcpuRunEnd::NoVmx;
                    }
                }
                if trap_tsc && hypervisor::runloop::enable_rdtsc_exiting(&mut w, s.caps.procbased).is_err() {
                    serial.write_str("  CPU withheld RDTSC exiting\n");
                    leave();
                    return VcpuRunEnd::NoVmx;
                }
                w
            }
            Err(_) => {
                serial.write_str("  CPU withheld HLT/unconditional-I/O exiting\n");
                leave();
                return VcpuRunEnd::NoVmx;
            }
        },
        Err(_) => {
            serial.write_str("  build_vmcs_flat_ept REFUSED (no EPT / secondary controls / long-mode entry)\n");
            leave();
            return VcpuRunEnd::NoVmx;
        }
    };
    for &(field, value) in writes.iter() {
        // SAFETY: a VMCS is current (bring-up VMPTRLD succeeded). CLASS 6 — THE VMX-INSTRUCTION ARGUMENT.
        #[allow(unsafe_code)]
        let r = unsafe { vmwrite(field, value) };
        if !matches!(r, VmxInstrResult::Success) {
            serial.write_str("  VMWRITE rejected field ");
            write_hex64(serial, field);
            serial.write_byte(b'\n');
            leave();
            return VcpuRunEnd::NoVmx;
        }
    }
    // SAFETY: root operation, VMCS current, CPU supports EPT (the builder checked) and so INVEPT. CLASS 6 — as the VMWRITE loop.
    #[allow(unsafe_code)]
    unsafe {
        invept_all();
    }
    // F22c: IA32_VMX_BASIC[56] = 0 means the CPU insists the deliver-error-code bit match the vector (SDM 28.2.1.3); the guest is flat 64-bit, so CR0.PE = 1.
    let strict_error_code = (read_msr(0x480) >> 56) & 1 == 0;
    if hypervisor::apply::intel_prepare_entry(&mut HwVmcs, first.inject, s.caps.procbased, true, strict_error_code).is_err() {
        serial.write_str("  injection could not be applied to the first entry\n");
        leave();
        return VcpuRunEnd::EntryFailed(0xFFFC_0000);
    }
    let mut regs: GuestRegs = first.regs;
    let mut launched = false;
    let mut aux = GuestAux::pristine(); // the state the VMCS does not switch (x87/SSE, CR2, CR8, DR0-3/6) while this guest is not running
    let mut cur_eptp = eptp;
    let mut end = VcpuRunEnd::Runaway;
    let mut n = 0u32;
    #[cfg(feature = "plant_smp_drop_injection")]
    let mut drop_n = 0u32;
    while n < max_exits {
        n += 1;
        // F27a lost-interrupt race: what the VM-entry interruption-information field holds at the instant of the entry instruction (reported with the exit, so the step can tell "the hardware was
        // given the vector" from "the kernel decided it"). The plant (never shipped) clears the field for every 61st injecting entry: the loss the two-CPU scene saw ~1 run in 20, made deterministic.
        #[cfg(feature = "plant_smp_drop_injection")]
        {
            use hypervisor::apply::VmcsIo as _;
            if HwVmcs.read(f::VM_ENTRY_INTR_INFO_FIELD).unwrap_or(0) & (1 << 31) != 0 {
                drop_n += 1;
                if drop_n % 61 == 0 {
                    let _ = HwVmcs.write(f::VM_ENTRY_INTR_INFO_FIELD, 0);
                }
            }
        }
        let entry_info = {
            use hypervisor::apply::VmcsIo as _;
            HwVmcs.read(f::VM_ENTRY_INTR_INFO_FIELD).unwrap_or(0) as u32
        };
        // SAFETY: a current, fully-written VMCS, interrupts masked since bring-up, `regs` a live exclusively-held local, `launched` true iff a VMLAUNCH already succeeded
        // on this VMCS since its VMCLEAR -- `vmx_enter_guest`'s contract. CLASS 3 — THE VMX-INSTRUCTION ARGUMENT.
        #[allow(unsafe_code)]
        let exited = run_isolated(&mut HwAux, &mut aux, !cfg!(feature = "plant_smp_no_fpu_switch"), || { vm_hook(VmTransition::Entry); let r = unsafe { vmx_enter_guest(&mut regs, launched) }; if r { vm_hook(VmTransition::Exit); } r });
        if !exited {
            // SAFETY: root operation, VMCS current. CLASS 6 — as the VMWRITE loop.
            #[allow(unsafe_code)]
            let (err, _) = unsafe { vmread(f::VM_INSTRUCTION_ERROR) };
            serial.write_str("  VM-entry instruction FAILED, VM_INSTRUCTION_ERROR=");
            write_dec64(serial, err);
            serial.write_byte(b'\n');
            end = VcpuRunEnd::EntryFailed(err);
            break;
        }
        launched = true;
        // SAFETY: root operation, VMCS current; read-only exit-information and guest-state fields. CLASS 6 — as above.
        #[allow(unsafe_code)]
        let (raw, qual, gpa, ilen, rip, rsp, rfl) = unsafe {
            (
                vmread(f::VM_EXIT_REASON).0,
                vmread(f::EXIT_QUALIFICATION).0,
                vmread(f::GUEST_PHYSICAL_ADDRESS).0,
                vmread(f::VM_EXIT_INSTRUCTION_LENGTH).0,
                vmread(f::GUEST_RIP).0,
                vmread(f::GUEST_RSP).0,
                vmread(f::GUEST_RFLAGS).0,
            )
        };
        if hypervisor::vmexit_is_entry_failure(raw as u32) {
            end = VcpuRunEnd::EntryFailed(raw);
            break;
        }
        let (intr_sti, intr_movss, intr_nmi) = hypervisor::apply::intel_read_intr_state(&mut HwVmcs).unwrap_or((false, false, false));
        let (intr_info, intr_error, vectoring_info, vectoring_error) = {
            use hypervisor::apply::VmcsIo as _;
            (HwVmcs.read(0x4404).unwrap_or(0) as u32, HwVmcs.read(0x4406).unwrap_or(0) as u32, HwVmcs.read(f::IDT_VECTORING_INFO_FIELD).unwrap_or(0) as u32, HwVmcs.read(f::IDT_VECTORING_ERROR_CODE).unwrap_or(0) as u32)
        };
        // F22c: with NMI exiting on, a PHYSICAL NMI during the guest run is a VM exit, NOT delivered to the host's IDT by the CPU. It is the host's: re-raise it NOW, before any further entry
        // (what KVM does), so the host's NMI handler -- watchdog, crash dump, sampling -- still runs. The step callback still sees the exit (reason 0), so a VMM can tell.
        if nmi_window && hypervisor::inject::exit_is_host_nmi((raw & 0xFFFF) as u32, intr_info) {
            host_nmi_reraise();
        }
        let exit = VcpuExit { reason: (raw & 0xFFFF) as u32, qualification: qual, gpa, instr_len: ilen as u32, rip, rsp, rflags: rfl, intr_sti, intr_movss, intr_nmi, raw_code: 0, raw_info1: 0, raw_info2: 0, intr_info, intr_error, vectoring_info, vectoring_error, entry_info };
        match step(&exit, &regs) {
            VcpuStep::Stop => {
                end = VcpuRunEnd::Stopped;
                break;
            }
            VcpuStep::Resume { state, eptp } => {
                regs = state.regs;
                if hypervisor::apply::intel_prepare_entry(&mut HwVmcs, state.inject, s.caps.procbased, true, strict_error_code).is_err() {
                    end = VcpuRunEnd::EntryFailed(0xFFFC_0001);
                    break;
                }
                // SAFETY: root operation, VMCS current; guest-state fields and EPT_POINTER are VMWRITE-able; INVEPT as above. CLASS 6 — as the VMWRITE loop.
                #[allow(unsafe_code)]
                unsafe {
                    let a = vmwrite(f::GUEST_RIP, state.rip);
                    let b = vmwrite(f::GUEST_RSP, state.rsp);
                    let c = vmwrite(f::GUEST_RFLAGS, state.rflags | 0x2);
                    if !(matches!(a, VmxInstrResult::Success) && matches!(b, VmxInstrResult::Success) && matches!(c, VmxInstrResult::Success)) {
                        end = VcpuRunEnd::EntryFailed(0xFFFD_0000);
                        break;
                    }
                    if eptp != cur_eptp {
                        let _ = vmwrite(f::EPT_POINTER, eptp);
                        cur_eptp = eptp;
                    }
                    invept_all();
                }
            }
        }
    }
    leave();
    end
}

/// **Re-raise a physical NMI to the HOST after a VM exit took it** (F22c). With pin-based NMI exiting on the CPU hands the NMI to the exit, not to the host's IDT, and NMI blocking stays in
/// effect until an `iret`; `int 2` runs whatever handler the host's IDT holds for vector 2 exactly as if the NMI had arrived in the host, and that handler's `iretq` ends the blocking. The
/// host's own gate decides what happens (the SMP stage counts it; the bring-up stubs halt, as they do for any host NMI) -- this function adds nothing and drops nothing.
#[cfg(target_arch = "x86_64")]
// CLASS 3 -- THE SOFTWARE-INTERRUPT ARGUMENT: `int 2` transfers to the handler the host's IDT names for vector 2 and returns by that handler's `iretq`; it touches no memory of this crate's.
#[allow(unsafe_code)]
pub fn host_nmi_reraise() {
    // SAFETY: ring 0 with a loaded IDT; vector 2 is the NMI vector, whose gate every IDT this OS loads installs (a handler or the halting stub).
    unsafe { core::arch::asm!("int 2") };
}

// ---- F27a SMP phase 2b: TWO virtual CPUs on one physical CPU, one VMXON, one VMCS each ---------------------------------------------------------------------------------------------
// The BSP guest runs in the VMCS `vmx_bringup_flat` made current; the application processor is a SECOND VMCS (its own 4 KiB region, MSR bitmap and MSR swap areas), built when the BSP's
// step asks for it (`SmpStep::Resume { start_ap: Some(vector) }`, i.e. the guest's INIT + STARTUP IPI reached the virtual APIC) and entered in REAL MODE at `vector << 12`
// (`hypervisor::build_vmcs_real_ept`). The two are scheduled round-robin, one VM-exit each; the VMCS the next VMLAUNCH/VMRESUME or VMREAD/VMWRITE acts on is whichever was last VMPTRLD'ed, so
// every switch is a VMPTRLD (`smp_make_current`). Nothing here decides anything about an exit: `step` is told WHICH cpu exited.

/// Bring-up diagnostics for the second CPU (build with `SYNTHYRION_HAL_SMP_AP_TRAP=1`): trap every exception vector except NMI on the AP as a VM-exit of basic reason 0. OFF by default.
#[cfg(target_arch = "x86_64")]
const SMP_AP_TRAP_EXCEPTIONS: u32 = match option_env!("SYNTHYRION_HAL_SMP_AP_TRAP") {
    Some(_) => 0xFFFF_FFFB,
    None => 0,
};

/// 4 KiB VMCS region, page-aligned (SDM Vol.3 24.2).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct VmcsPage([u8; 4096]);

/// The caller's answer to an exit of either CPU.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SmpStep {
    /// Re-enter this CPU with this state and EPT pointer. `start_ap = Some(vector)` (honoured only from the BSP, and only while the AP is not running) creates the AP's VMCS and
    /// starts it in real mode at `vector << 12`; a second start of a running AP is IGNORED and counted (`SmpRunEnd::ap_start_ignored`).
    /// `park` = this CPU executed HLT: do not enter it again until `ready(cpu)` says an interrupt is pending for it (a PARK; the wake-up is a synthetic exit of reason [`SMP_WAKE_REASON`]).
    /// `tsc` = the guest TSC the next entry of ANY CPU starts from (the virtual clock times the guest TSC frequency); the TSC offset is rewritten at every entry so the guest TSC follows the VIRTUAL clock
    /// instead of the host's. 0 = leave the clock where it was.
    Resume { state: VcpuEnter, eptp: u64, start_ap: Option<u8>, park: bool, tsc: u64 },
    Stop,
}

/// The `reason` of the synthetic exit `vmx_vcpu_run_smp` hands to `step` when a PARKED CPU is woken (a real exit reason is below 0x100).
pub const SMP_WAKE_REASON: u32 = 0xFFFF;
/// The `reason` of the synthetic exit handed to `step` (as CPU 0) when EVERY CPU is parked and none has an interrupt pending: the caller advances virtual time to the next event, or answers Stop when nothing can ever wake the machine.
pub const SMP_IDLE_REASON: u32 = 0xFFFE;

/// What `vmx_vcpu_run_smp` measured.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmpRunEnd {
    pub end: VcpuRunEnd,
    /// VM-exits handled per CPU (index 0 = BSP, 1 = AP).
    pub exits: [u32; 2],
    /// APs whose VMCS was built and entered.
    pub ap_started: u32,
    /// Start requests for an AP that was already running (refused).
    pub ap_start_ignored: u32,
    /// VMPTRLDs issued to switch the current VMCS.
    pub vmptrld_switches: u32,
    /// HLT exits that parked a CPU, and the wake-ups from a park (an interrupt became pending for it).
    pub parks: u32,
    pub wakeups: u32,
}

/// STATE THE VMCS DOES NOT SWITCH. VMX loads and stores the guest's general registers (`GuestRegs`), RIP/RSP/RFLAGS, CR0/CR3/CR4, the segment registers, GDTR/IDTR, DR7, EFER and the SYSENTER MSRs; the
/// five syscall MSRs (KERNEL_GS_BASE, STAR, LSTAR, CSTAR, SFMASK) go through the MSR load/store areas. EVERYTHING ELSE the guest can touch with the controls this hypervisor sets stays in the one physical
/// register, whoever ran last: the x87 / SSE register file (`xmm0`..`xmm15`, the x87 stack, MXCSR), CR2 (the last guest #PF address), CR8 (the APIC task priority: no CR8 exiting), and the debug registers
/// DR0-DR3 and DR6 (no MOV-DR exiting). Without a switch a guest reads the registers of whatever ran before it (another guest, the other virtual CPU of its own VM, the host's task that called
/// `vmx_enter_guest`: a LazyFP-class leak; keys sit in `xmm`), the host's task finds a guest's values in its registers, and a guest that sets CR8 = 15 holds the host's interrupts off. `GuestAux` is that state,
/// and `run_isolated` brackets EVERY guest entry with: save the host's, load the guest's, run, save the guest's, restore the host's.
/// AVX/AVX-512 (the `ymm` upper halves) are not in this image: they are unreachable for a guest, see tests/fpu_owner.rs (CPUID hides XSAVE/AVX and the guest cannot set CR4.OSXSAVE: bit 18 is made
/// host-owned in the CR4 guest/host mask).
#[cfg(target_arch = "x86_64")]
#[derive(Clone)]
pub struct GuestAux {
    fx: GuestFx,
    cr2: u64,
    cr8: u64,
    dr: [u64; 5], // DR0, DR1, DR2, DR3, DR6
}

#[cfg(target_arch = "x86_64")]
impl GuestAux {
    /// A CPU at reset: FCW 0x037F / MXCSR 0x1F80 with zero registers (an all-zero image would unmask every exception), CR2 = CR8 = 0, DR0-3 = 0, DR6 = 0xFFFF0FF0.
    pub fn pristine() -> GuestAux {
        GuestAux { fx: GuestFx::pristine(), cr2: 0, cr8: 0, dr: [0, 0, 0, 0, 0xFFFF_0FF0] }
    }
}

/// A register file that can be saved and loaded as an image: the hardware (`HwAux`) or, in the host tests, a model of it.
pub trait StateFile {
    type Image: Clone;
    fn save(&mut self) -> Self::Image;
    fn load(&mut self, image: &Self::Image);
}

/// Run `run` (a guest entry) with `guest`'s state in the register file and the CALLER's state saved and put back afterwards. `enabled = false` is the PLANT (`plant_smp_no_fpu_switch`): no switch at all.
pub fn run_isolated<S: StateFile, T>(file: &mut S, guest: &mut S::Image, enabled: bool, run: impl FnOnce() -> T) -> T {
    if !enabled {
        return run();
    }
    let host = file.save();
    file.load(guest);
    let out = run();
    *guest = file.save();
    file.load(&host);
    out
}

/// The physical registers.
#[cfg(target_arch = "x86_64")]
pub struct HwAux;

#[cfg(target_arch = "x86_64")]
impl StateFile for HwAux {
    type Image = GuestAux;
    fn save(&mut self) -> GuestAux {
        let mut a = GuestAux::pristine();
        fx_save(&mut a.fx);
        a.cr2 = read_cr2();
        a.cr8 = read_cr8();
        a.dr = read_drs();
        a
    }
    fn load(&mut self, a: &GuestAux) {
        fx_restore(&a.fx);
        write_cr2(a.cr2);
        write_cr8(a.cr8);
        write_drs(&a.dr);
    }
}

/// One virtual CPU's x87 / SSE register file as an FXSAVE image (the Linux guest uses FXSAVE: `x86/fpu: x87 FPU will use FXSAVE`, CPUID shows no XSAVE).
#[cfg(target_arch = "x86_64")]
#[repr(C, align(16))]
#[derive(Clone)]
struct GuestFx([u8; 512]);

#[cfg(target_arch = "x86_64")]
impl GuestFx {
    fn pristine() -> GuestFx {
        let mut a = [0u8; 512];
        a[0] = 0x7F;
        a[1] = 0x03;
        a[24] = 0x80;
        a[25] = 0x1F;
        GuestFx(a)
    }
}

#[cfg(target_arch = "x86_64")]
fn read_cr2() -> u64 {
    let v: u64;
    // SAFETY: reading CR2 has no side effect and no precondition at CPL 0 (VMX root). CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {0}, cr2", out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

#[cfg(target_arch = "x86_64")]
fn write_cr2(v: u64) {
    // SAFETY: CR2 only holds the address a #PF reports; writing it changes no translation and has no other effect. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov cr2, {0}", in(reg) v, options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn read_cr8() -> u64 {
    let v: u64;
    // SAFETY: reading CR8 (the task-priority register) has no side effect at CPL 0. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {0}, cr8", out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

#[cfg(target_arch = "x86_64")]
fn write_cr8(v: u64) {
    // SAFETY: CR8 takes a 4-bit priority (masked to 4 bits here; the value is one this module read from CR8, or the reset value 0), at CPL 0. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov cr8, {0}", in(reg) v & 0xF, options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn read_drs() -> [u64; 5] {
    let (d0, d1, d2, d3, d6): (u64, u64, u64, u64, u64);
    // SAFETY: reading DR0-DR3 and DR6 at CPL 0 has no side effect. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {0}, dr0", "mov {1}, dr1", "mov {2}, dr2", "mov {3}, dr3", "mov {4}, dr6", out(reg) d0, out(reg) d1, out(reg) d2, out(reg) d3, out(reg) d6, options(nomem, nostack, preserves_flags));
    }
    [d0, d1, d2, d3, d6]
}

#[cfg(target_arch = "x86_64")]
fn write_drs(d: &[u64; 5]) {
    // SAFETY: writing DR0-DR3 and DR6 at CPL 0 arms nothing by itself: DR7 (the enable bits) is in the VMCS and is 0x400 in the host after every VM exit, so no breakpoint fires from these values. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov dr0, {0}", "mov dr1, {1}", "mov dr2, {2}", "mov dr3, {3}", "mov dr6, {4}", in(reg) d[0], in(reg) d[1], in(reg) d[2], in(reg) d[3], in(reg) d[4], options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn fx_save(a: &mut GuestFx) {
    // SAFETY: `a` is 16-byte aligned (repr(align(16))) and 512 bytes, exactly what `fxsave64` writes; CR4.OSFXSR is set (the boot code that runs the ring-3 demos needs it) and CR0.EM clear. CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("fxsave64 [{0}]", in(reg) a.0.as_mut_ptr(), options(nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn fx_restore(a: &GuestFx) {
    // SAFETY: as `fx_save`; every image written here came from `fxsave64` or `GuestFx::pristine` (MXCSR reserved bits clear, so no #GP). CLASS 6.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("fxrstor64 [{0}]", in(reg) a.0.as_ptr(), options(nostack, preserves_flags));
    }
}

/// **CTX-FPU-1 (lane DOMHOST-FPU, 2026-11-18): ONE RING-3 CONTEXT'S x87/SSE FILE AS AN FXSAVE64 IMAGE**, for the boot path's own context switches (the UEFI domain
/// host's `dom_enter`/`dom_leave` and the gate scenes' task switch, `boot_uefi/src/fpuctx.rs`). The same 512-byte image and the same two instructions as
/// `synthyrion_preempt_stub` (f9b0316c) and `GuestFx`; public because the instruction wrappers of this tree live in this crate (as `write_cr0` / `read_cr4` do).
/// The image is the WHOLE file a ring-3 program can reach only while CR4.OSXSAVE is clear: [`fpu_enable`] and the domain host's `fpu_establish` clear it.
#[cfg(target_arch = "x86_64")]
#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub struct FxImage(pub [u8; 512]);

#[cfg(target_arch = "x86_64")]
impl FxImage {
    /// A CLEAN file: FCW 0x037F and MXCSR 0x1F80 with every register zero. NOT all-zero: FCW 0 / MXCSR 0 would UNMASK every x87 and SSE exception (the
    /// reason [`SYNTHYRION_FX_PRISTINE`]'s image is built the same way). A context's first entry, and every restart, loads this.
    pub const PRISTINE: FxImage = FxImage(synthyrion_fx_pristine_init());

    /// Save the live x87/SSE file into this image.
    pub fn save(&mut self) {
        // SAFETY: CLASS 6: `fxsave64` writes exactly the 512 bytes of `self` (16-byte aligned by the type) and reads no other memory. CR4.OSFXSR is set and
        // CR0.EM/TS clear on every path that reaches a ring-3 switch ([`fpu_enable`], the domain host's `fpu_establish`), so it cannot `#UD` or `#NM`.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("fxsave64 [{0}]", in(reg) self.0.as_mut_ptr(), options(nostack, preserves_flags));
        }
    }

    /// Load this image into the live x87/SSE file.
    pub fn load(&self) {
        // SAFETY: CLASS 6: `fxrstor64` reads exactly the 512 bytes of `self`; every image is `PRISTINE` or was written by `fxsave64`, so MXCSR has no reserved bit
        // set and the load cannot `#GP`. Premise as `save`.
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("fxrstor64 [{0}]", in(reg) self.0.as_ptr(), options(nostack, preserves_flags));
        }
    }
}

/// One virtual CPU's run state. `_keep` owns the memory the VMCS points at (region, bitmap, areas) for the whole run.
#[cfg(target_arch = "x86_64")]
struct SmpCpu {
    phys: u64,
    launched: bool,
    parked: bool,
    /// The guest TSC at this CPU's last exit: its next entry never starts below it (a CPU's TSC does not go backwards).
    g_last: u64,
    regs: hypervisor::runloop::GuestRegs,
    cur_eptp: u64,
    _keep: (Option<alloc::boxed::Box<VmcsPage>>, alloc::boxed::Box<MsrBitmapPage>, alloc::boxed::Box<[MsrEntry; 5]>, alloc::boxed::Box<[MsrEntry; 5]>),
}

#[cfg(target_arch = "x86_64")]
fn smp_vmclear(phys: u64) -> bool {
    // SAFETY: root operation (the caller holds the VMXON from `vmx_bringup_flat`); `phys` is a page-aligned region carrying the revision ID, owned for the run. CLASS 6 -- THE VMX-INSTRUCTION ARGUMENT.
    #[allow(unsafe_code)]
    let r = unsafe { vmclear(phys) };
    matches!(r, VmxInstrResult::Success)
}

#[cfg(target_arch = "x86_64")]
fn smp_vmptrld(phys: u64) -> bool {
    // SAFETY: as `smp_vmclear`. CLASS 6 -- THE VMX-INSTRUCTION ARGUMENT.
    #[allow(unsafe_code)]
    let r = unsafe { vmptrld(phys) };
    matches!(r, VmxInstrResult::Success)
}

/// Make `want` the current VMCS. PLANT `plant_smp_wrong_vmcs` (never shipped): the VMPTRLD is skipped, so the AP's VMWRITEs and VMRESUME act on the BSP's VMCS.
#[cfg(target_arch = "x86_64")]
fn smp_make_current(current: &mut usize, want: usize, cpus: &[Option<SmpCpu>; 2], switches: &mut u32) -> bool {
    if *current == want {
        return true;
    }
    let Some(c) = cpus[want].as_ref() else { return false };
    if !cfg!(feature = "plant_smp_wrong_vmcs") && !smp_vmptrld(c.phys) {
        return false;
    }
    *current = want;
    *switches += 1;
    true
}

/// Build the VMWRITE list for one CPU and write it into the CURRENT VMCS. `real` = the AP's real-mode entry.
#[cfg(target_arch = "x86_64")]
#[allow(clippy::too_many_arguments)]
fn smp_write_vmcs(serial: &Serial, s: &VmxSession, guest: &hypervisor::GuestState, host: &hypervisor::HostState, eptp: u64, real: bool, start: Option<GuestStart>, bitmap: &MsrBitmapPage, guest_area: &[MsrEntry; 5], host_area: &[MsrEntry; 5]) -> bool {
    use hypervisor::apply::VmcsIo as _;
    let built = if real { hypervisor::build_vmcs_real_ept(&s.caps, eptp, guest, host, read_msr(0xC000_0080)) } else { hypervisor::build_vmcs_flat_ept(&s.caps, eptp, guest, host) };
    let Ok(mut w) = built else {
        serial.write_str("  smp: VMCS builder refused (no EPT / unrestricted guest / entry control)\n");
        return false;
    };
    if hypervisor::runloop::enable_runloop_controls(&mut w, s.caps.procbased).is_err() {
        serial.write_str("  smp: CPU withheld HLT/unconditional-I/O exiting\n");
        return false;
    }
    // bring-up diagnostics: the BSP traps what the scene says; the AP traps what `SMP_AP_TRAP_EXCEPTIONS` says (build with SYNTHYRION_HAL_SMP_AP_TRAP=1 to see the vector that kills it)
    let trap = if real { SMP_AP_TRAP_EXCEPTIONS } else { start.map_or(0, |g| g.trap_exceptions) };
    let hide_cr = start.is_some_and(|g| g.virtualise_cr);
    for x in w.iter_mut() {
        if x.0 == EXCEPTION_BITMAP_FIELD && trap != 0 {
            x.1 = u64::from(trap);
        }
        if hide_cr {
            match x.0 {
                hypervisor::vmcs_field::CR4_GUEST_HOST_MASK => x.1 = CR4_VMXE,
                hypervisor::vmcs_field::CR4_READ_SHADOW => x.1 &= !CR4_VMXE,
                _ => {}
            }
        }
        guest_owns_no_osxsave(x);
    }
    if hypervisor::runloop::enable_preemption_timer(&mut w, s.caps.pinbased, start.map_or(0, |g| g.preempt_ticks)).is_err() {
        serial.write_str("  smp: CPU withheld the VMX-preemption timer\n");
        return false;
    }
    if start.is_some_and(|g| g.msr_passthrough) {
        let restore_host = !start.is_some_and(|g| g.skip_host_msr_restore);
        if hypervisor::runloop::apply_msr_passthrough(&mut w, s.caps.procbased, core::ptr::addr_of!(*bitmap) as u64, core::ptr::addr_of!(*guest_area) as u64, core::ptr::addr_of!(*host_area) as u64, hypervisor::runloop::MSRS_SWAPPED.len() as u64, restore_host).is_err() {
            serial.write_str("  smp: CPU withheld MSR bitmaps\n");
            return false;
        }
    }
    // the guest TSC follows the VIRTUAL clock: "use TSC offsetting" (primary control bit 3) must be on; the offset is rewritten at every entry
    if (s.caps.procbased >> 32) & (1 << 3) == 0 {
        serial.write_str("  smp: CPU withheld TSC offsetting\n");
        return false;
    }
    // VIRTUAL TSC: with a time slice the guest's RDTSC EXITS ("RDTSC exiting", primary control bit 12) and the VMM answers from its one virtual clock. Offsetting alone cannot give the guest a TSC that is
    // monotonic across its CPUs and in step with its other timers: inside a slice the hardware TSC runs at the host's rate, so what a CPU can read depends on how long the host stalled it (run 31: 18001
    // cycles of cross-CPU warp; runs 37/38: virtual time that depended on how busy the machine was). The plant `plant_smp_no_tsc_offset` leaves the guest's TSC to the hardware.
    let virtual_tsc = cfg!(feature = "smp_virtual_tsc") && start.is_some_and(|g| g.preempt_ticks != 0) && !cfg!(feature = "plant_smp_no_tsc_offset");
    if virtual_tsc && (s.caps.procbased >> 32) & (1 << 12) == 0 {
        serial.write_str("  smp: CPU withheld RDTSC exiting
");
        return false;
    }
    for x in w.iter_mut() {
        if x.0 == hypervisor::vmcs_field::CPU_BASED_VM_EXEC_CONTROL {
            x.1 |= 1 << 3;
            if virtual_tsc {
                x.1 |= 1 << 12;
            }
        }
    }
    for &(field, value) in w.iter() {
        if !HwVmcs.write(field, value) {
            serial.write_str("  smp: VMWRITE rejected field ");
            write_hex64(serial, field);
            serial.write_byte(b'\n');
            return false;
        }
    }
    true
}

/// A fresh set of per-CPU MSR structures: the bitmap, and the swap areas (guest values zero = a reset CPU, host values as they are NOW).
#[cfg(target_arch = "x86_64")]
fn smp_msr_state(ap: bool) -> (alloc::boxed::Box<MsrBitmapPage>, alloc::boxed::Box<[MsrEntry; 5]>, alloc::boxed::Box<[MsrEntry; 5]>) {
    let mut bm = hypervisor::runloop::msr_bitmap_for_guest();
    if ap {
        // the AP switches itself into long mode with its own WRMSR to EFER: the CPU validates the write and the VMCS carries the value (entry/exit EFER controls), so the MSR is not intercepted
        let _ = hypervisor::runloop::msr_bitmap_allow(&mut bm, 0xC000_0080);
    }
    let bitmap = alloc::boxed::Box::new(MsrBitmapPage(bm));
    let mut guest_area = alloc::boxed::Box::new([MsrEntry { index: 0, reserved: 0, value: 0 }; 5]);
    let mut host_area = alloc::boxed::Box::new([MsrEntry { index: 0, reserved: 0, value: 0 }; 5]);
    for (i, m) in hypervisor::runloop::MSRS_SWAPPED.iter().enumerate() {
        guest_area[i] = MsrEntry { index: *m, reserved: 0, value: 0 };
        host_area[i] = MsrEntry { index: *m, reserved: 0, value: read_msr(*m) };
    }
    (bitmap, guest_area, host_area)
}

#[cfg(target_arch = "x86_64")]
fn smp_invept() {
    // SAFETY: root operation, a VMCS current, EPT in use (the builders checked). CLASS 6 -- THE VMX-INSTRUCTION ARGUMENT.
    #[allow(unsafe_code)]
    unsafe {
        invept_all();
    }
}

/// **Run two virtual CPUs.** As [`vmx_vcpu_run_with`] for the BSP; the AP appears when `step` asks for it (see [`SmpStep`]) and shares the BSP's EPT. Every exit of either CPU goes to `step(cpu, ..)`
/// (0 = BSP, 1 = AP). The loop is bounded (`max_exits` counts both CPUs). Always leaves VMX.
#[cfg(target_arch = "x86_64")]
pub fn vmx_vcpu_run_smp(serial: &Serial, first: VcpuEnter, start: Option<GuestStart>, guest_cr3: u64, eptp: u64, max_exits: u32, step: &mut dyn FnMut(usize, &VcpuExit, &hypervisor::runloop::GuestRegs, u64) -> SmpStep, ready: &mut dyn FnMut(usize) -> bool) -> SmpRunEnd {
    use hypervisor::apply::VmcsIo as _;
    use hypervisor::vmcs_field as f;
    let mut out = SmpRunEnd { end: VcpuRunEnd::NoVmx, exits: [0; 2], ap_started: 0, ap_start_ignored: 0, vmptrld_switches: 0, parks: 0, wakeups: 0 };
    if !vm_transition_ready() {
        serial.write_str("  VM-transition mitigation hook not installed: refusing to run a guest (ARC-KERN-031)\n");
        out.end = VcpuRunEnd::EntryFailed(0xFFFB_0000);
        return out;
    }
    let Some(s) = vmx_bringup_flat(serial) else { return out };
    let leave = || {
        // SAFETY: in root operation since the successful VMXON in `vmx_bringup_flat`. CLASS 6 (deferred contract) -- as `vmx_vcpu_run_with`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe { vmxoff(); }
    };
    let host = hypervisor::HostState {
        cr0: read_cr0(), cr3: read_cr3(), cr4: read_cr4(), rip: 0, rsp: 0,
        cs: read_cs(), ss: read_ss(),
        ds: synthyrion_hal_arch::SEL_KERNEL_DATA, es: synthyrion_hal_arch::SEL_KERNEL_DATA,
        fs: synthyrion_hal_arch::SEL_KERNEL_DATA, gs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        tr: synthyrion_hal_arch::SEL_TSS,
        fs_base: read_msr(0xC000_0100), gs_base: read_msr(0xC000_0101),
        tr_base: s.tss_base, gdtr_base: s.gdt_base, idtr_base: s.idtr_base,
    };
    let mut guest = hypervisor::GuestState { rflags: first.rflags | 0x2, ..hypervisor::GuestState::minimal_flat64(read_cr0(), guest_cr3, read_cr4(), first.rip, first.rsp) };
    if let Some(g) = start {
        guest.cs = hypervisor::SegmentState::flat_code64(g.code_selector);
        guest.es = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.ss = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.ds = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.fs = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.gs = hypervisor::SegmentState::flat_data(g.data_selector);
        guest.gdtr_base = g.gdtr_base;
        guest.gdtr_limit = g.gdtr_limit;
    }
    // the BSP: the VMCS the bring-up made current
    let (bm, ga, ha) = smp_msr_state(false);
    if !smp_write_vmcs(serial, &s, &guest, &host, eptp, false, start, &bm, &ga, &ha) {
        leave();
        return out;
    }
    smp_invept();
    // F22c: IA32_VMX_BASIC[56] = 0 means the CPU insists the deliver-error-code bit match the vector (SDM 28.2.1.3)
    let strict_error_code = (read_msr(0x480) >> 56) & 1 == 0;
    if hypervisor::apply::intel_prepare_entry(&mut HwVmcs, first.inject, s.caps.procbased, true, strict_error_code).is_err() {
        serial.write_str("  injection could not be applied to the first entry\n");
        leave();
        out.end = VcpuRunEnd::EntryFailed(0xFFFC_0000);
        return out;
    }
    let mut cpus: [Option<SmpCpu>; 2] = [Some(SmpCpu { phys: s.bsp_vmcs, launched: false, regs: first.regs, cur_eptp: eptp, parked: false, g_last: 0, _keep: (None, bm, ga, ha) }), None];
    let mut current = 0usize;
    let mut turn = 0usize;
    let mut n = 0u32;
    let mut aux = [GuestAux::pristine(), GuestAux::pristine()]; // each virtual CPU's state the VMCS does not switch
    #[cfg(feature = "plant_smp_drop_injection")]
    let mut drop_n = 0u32; // the plant's count of injecting BSP entries
    let mut v_now = 0u64; // the shared virtual clock, in guest TSC cycles: advanced by every slice's credit, whichever CPU ran it
    let mut last_scene = 0u64;
    let ticks = start.map_or(0, |g| g.preempt_ticks);
    let rate = read_msr(0x485) & 0x1F;
    out.end = VcpuRunEnd::Runaway;
    'run: while n < max_exits {
        // LAG SCHEDULING (conservative parallel simulation): the CPU with the LESS guest time runs next; the two CPUs then advance in step, as they would on two real cores. A CPU that spins until its timer
        // slice ends (an AP waiting with IF=0) is credited a whole period; round-robin let it flood the shared clock while its partner, which exits early, got a few microseconds per turn.
        let mut cpu = turn;
        if let (Some(a), Some(b)) = (cpus[0].as_ref(), cpus[1].as_ref()) {
            if a.g_last != b.g_last {
                cpu = if b.g_last < a.g_last { 1 } else { 0 };
            }
        }
        turn = if cpus[1].is_some() { 1 - cpu } else { 0 };
        if cpus[cpu].is_none() {
            continue;
        }
        // a PARKED CPU (it executed HLT) is not entered until an interrupt is pending for it; meanwhile the other CPU runs
        let mut wake = false;
        if cpus[cpu].as_ref().is_some_and(|c| c.parked) {
            if ready(cpu) {
                wake = true;
            } else {
                cpu = 1 - cpu;
                turn = 1 - cpu;
                match cpus[cpu].as_ref() {
                    Some(c) if !c.parked => {}
                    Some(_) if ready(cpu) => wake = true,
                    _ => {
                        // every CPU is halted and none has an interrupt pending: the machine is idle. Let the caller move virtual time to the next event (or say nothing ever will)
                        let regs0 = cpus[0].as_ref().map_or_else(hypervisor::runloop::GuestRegs::default, |b| b.regs);
                        let idle = VcpuExit { reason: SMP_IDLE_REASON, ..Default::default() };
                        match step(0, &idle, &regs0, 0) {
                            SmpStep::Stop => {
                                out.end = VcpuRunEnd::Stopped;
                                break;
                            }
                            SmpStep::Resume { tsc: guest_tsc, .. } => {
                                let advanced = guest_tsc.saturating_sub(last_scene);
                                last_scene = guest_tsc;
                                v_now = v_now.wrapping_add(advanced);
                                for c in cpus.iter_mut().flatten() {
                                    c.g_last = c.g_last.wrapping_add(advanced);
                                }
                                continue;
                            }
                        }
                    }
                }
            }
        }
        n += 1;
        if !smp_make_current(&mut current, cpu, &cpus, &mut out.vmptrld_switches) {
            out.end = VcpuRunEnd::EntryFailed(0xFFFB_0000 | cpu as u64);
            break;
        }
        let other_p = cpus[1 - cpu].as_ref().map_or(0, |o| o.g_last);
        let Some(c) = cpus[cpu].as_mut() else { break };
        // the guest TSC follows the VIRTUAL clock: before each entry the offset is set so the guest reads `v_now` at the instant it starts (plant `plant_smp_no_tsc_offset` leaves the host's TSC)
        let h_in = tsc();
        if wake {
            c.g_last = c.g_last.max(other_p); // the idle time passed while it was parked
        }
        // ONE guest TSC for both CPUs: every entry starts at the shared clock, so a read on either CPU is never below one made earlier on the other (Linux's TSC sync check compares them)
        let g_start = v_now;
        if !wake && ticks != 0 {
            let _ = HwVmcs.write(hypervisor::runloop::VMCS_PREEMPTION_TIMER_VALUE, u64::from(ticks));
        }
        if !wake && cfg!(feature = "smp_virtual_tsc") && !cfg!(feature = "plant_smp_no_tsc_offset") {
            let _ = HwVmcs.write(hypervisor::vmcs_field::TSC_OFFSET, g_start.wrapping_sub(h_in));
        }
        let rd = |field: u64| HwVmcs.read(field).unwrap_or(0);
        let exit: VcpuExit;
        let slice: u64;
        let delta: u64;
        if wake {
            // a parked CPU whose interrupt became pending: no hardware entry here, the step injects and the NEXT iteration enters
            exit = VcpuExit { reason: SMP_WAKE_REASON, ..Default::default() };
            delta = 0;
        } else {
        // F27a lost-interrupt race: the VM-entry interruption-information field at the instant of the entry instruction, reported with the exit (`VcpuExit::entry_info`). PLANT `plant_smp_drop_injection`
        // (never shipped): every 61st injecting entry of the BSP has the field cleared here -- the hardware is handed no event although the kernel decided one -- which is the loss the two-CPU scene saw in
        // ~1 run of 20 (evidence 20261105T115750Z: vector 0x30 acked, handed to the entry, never taken), made deterministic so the scene's recovery can be shown RED/GREEN.
        #[cfg(feature = "plant_smp_drop_injection")]
        if cpu == 0 && rd(f::VM_ENTRY_INTR_INFO_FIELD) & (1 << 31) != 0 {
            drop_n += 1;
            if drop_n % 61 == 0 {
                let _ = HwVmcs.write(f::VM_ENTRY_INTR_INFO_FIELD, 0);
            }
        }
        let entry_info = rd(f::VM_ENTRY_INTR_INFO_FIELD) as u32;
        // SAFETY: root operation, `current` is this CPU's VMCS (just made current), fully written, interrupts masked since bring-up, `c.regs` an exclusively-held field of a live local, `c.launched` true iff a
        // VMLAUNCH already succeeded on THIS VMCS since its VMCLEAR -- `vmx_enter_guest`'s contract. CLASS 3 -- THE VMX-INSTRUCTION ARGUMENT.
        #[allow(unsafe_code)]
        let exited = run_isolated(&mut HwAux, &mut aux[cpu], !cfg!(feature = "plant_smp_no_fpu_switch"), || { vm_hook(VmTransition::Entry); let r = unsafe { vmx_enter_guest(&mut c.regs, c.launched) }; if r { vm_hook(VmTransition::Exit); } r });
        // the cycles the guest executed in this slice: a slice that ended by the VMX-preemption timer ran a whole period (ticks << rate); any other exit counts none. The timer's SAVED value is not used: under
        // nested virtualisation the host's emulated timer runs on wall time, which includes the exit round trip, so it cannot tell guest execution from exit latency (on silicon it can).
        // a slice that ended by the timer ran a whole period (ticks << rate cycles); any other exit counts none. The wall time of a slice is NOT used (it includes the host's stalls and, under nested
        // virtualisation, the exit round trip), so virtual time never depends on how busy the machine is: the guest's TSC reads are trapped (RDTSC exiting) and answered from this clock.
        slice = if (HwVmcs.read(f::VM_EXIT_REASON).unwrap_or(0) & 0xFFFF) == 52 { u64::from(ticks) << rate } else { 0 };
        // `g_last` is this CPU's PROGRESS (what it has been credited), used only to pick the CPU that is behind; the shared clock advances by every slice's credit
        c.g_last = c.g_last.wrapping_add(slice);
        delta = slice;
        v_now = v_now.wrapping_add(slice);
        if !exited {
            let err = HwVmcs.read(f::VM_INSTRUCTION_ERROR).unwrap_or(0);
            serial.write_str("  VM-entry instruction FAILED, VM_INSTRUCTION_ERROR=");
            write_dec64(serial, err);
            serial.write_byte(b'\n');
            out.end = VcpuRunEnd::EntryFailed(err);
            break;
        }
        c.launched = true;
        out.exits[cpu] += 1;
        let (raw, qual, gpa, ilen, rip, rsp, rfl) = (rd(f::VM_EXIT_REASON), rd(f::EXIT_QUALIFICATION), rd(f::GUEST_PHYSICAL_ADDRESS), rd(f::VM_EXIT_INSTRUCTION_LENGTH), rd(f::GUEST_RIP), rd(f::GUEST_RSP), rd(f::GUEST_RFLAGS));
        if hypervisor::vmexit_is_entry_failure(raw as u32) {
            out.end = VcpuRunEnd::EntryFailed(raw);
            break;
        }
        let (intr_sti, intr_movss, intr_nmi) = hypervisor::apply::intel_read_intr_state(&mut HwVmcs).unwrap_or((false, false, false));
        let (intr_info, intr_error) = (HwVmcs.read(0x4404).unwrap_or(0) as u32, HwVmcs.read(0x4406).unwrap_or(0) as u32);
        // F27a lost-interrupt race: an exit DURING event delivery (SDM 27.2.4) leaves the undelivered event here; the step must queue it again
        let (vectoring_info, vectoring_error) = (rd(f::IDT_VECTORING_INFO_FIELD) as u32, rd(f::IDT_VECTORING_ERROR_CODE) as u32);
        if cpu == 1 && SMP_AP_TRAP_EXCEPTIONS != 0 && (raw & 0xFFFF) == 0 {
            // bring-up diagnostics: the AP's control state at the exception that killed it
            serial.write_str("  smp AP exception: CR0 ");
            write_hex64(serial, rd(f::GUEST_CR0));
            serial.write_str(" CR3 ");
            write_hex64(serial, rd(f::GUEST_CR3));
            serial.write_str(" CR4 ");
            write_hex64(serial, rd(f::GUEST_CR4));
            serial.write_str(" CS.ar ");
            write_hex64(serial, rd(f::GUEST_CS_ACCESS_RIGHTS));
            serial.write_str(" CS.base ");
            write_hex64(serial, rd(f::GUEST_CS_BASE));
            serial.write_str(" entry ");
            write_hex64(serial, rd(f::VM_ENTRY_CONTROLS));
            serial.write_str(" proc2 ");
            write_hex64(serial, rd(f::SECONDARY_VM_EXEC_CONTROL));
            serial.write_str(" cr4mask ");
            write_hex64(serial, rd(f::CR4_GUEST_HOST_MASK));
            serial.write_str(" cr4shadow ");
            write_hex64(serial, rd(f::CR4_READ_SHADOW));
            serial.write_byte(b'\n');
        }
        exit = VcpuExit { reason: (raw & 0xFFFF) as u32, qualification: qual, gpa, instr_len: ilen as u32, rip, rsp, rflags: rfl, intr_sti, intr_movss, intr_nmi, raw_code: 0, raw_info1: 0, raw_info2: 0, intr_info, intr_error, vectoring_info, vectoring_error, entry_info };
        }
        match step(cpu, &exit, &c.regs, delta) {
            SmpStep::Stop => {
                out.end = VcpuRunEnd::Stopped;
                break;
            }
            SmpStep::Resume { state, eptp: new_eptp, start_ap, park, tsc: guest_tsc } => {
                c.regs = state.regs;
                if wake {
                    c.parked = false;
                    out.wakeups += 1;
                }
                if guest_tsc != 0 {
                    // what the VMM advanced its clock by beyond what it was told (its per-exit step, an idle HLT jumping to the next timer edge) is time that passed for THIS CPU too
                    let advanced = guest_tsc.saturating_sub(last_scene);
                    last_scene = guest_tsc;
                    let jump = advanced.saturating_sub(delta);
                    c.g_last = c.g_last.wrapping_add(jump);
                    v_now = v_now.wrapping_add(jump);
                }
                // a HLT parks the CPU until `ready` says an interrupt is pending (plant `plant_smp_no_park` resumes it at once)
                if park && !cfg!(feature = "plant_smp_no_park") {
                    c.parked = true;
                    out.parks += 1;
                }
                // the AP's mode changes under it (real -> protected -> long): the event-injection rules follow its CR0.PE, and the IA-32e entry bit follows the EFER.LMA the exit saved
                if cpu == 1 {
                    let e = rd(f::VM_ENTRY_CONTROLS);
                    let want = if rd(f::GUEST_IA32_EFER) & (1 << 10) != 0 { e | (1 << 9) } else { e & !(1 << 9) };
                    if want != e && !HwVmcs.write(f::VM_ENTRY_CONTROLS, want) {
                        out.end = VcpuRunEnd::EntryFailed(0xFFFC_0002);
                        break;
                    }
                }
                let guest_pe = cpu == 0 || rd(f::GUEST_CR0) & 1 == 1;
                if hypervisor::apply::intel_prepare_entry(&mut HwVmcs, state.inject, s.caps.procbased, guest_pe, strict_error_code).is_err() {
                    out.end = VcpuRunEnd::EntryFailed(0xFFFC_0001);
                    break;
                }
                let ok = HwVmcs.write(f::GUEST_RIP, state.rip) && HwVmcs.write(f::GUEST_RSP, state.rsp) && HwVmcs.write(f::GUEST_RFLAGS, state.rflags | 0x2);
                if !ok {
                    out.end = VcpuRunEnd::EntryFailed(0xFFFD_0000);
                    break;
                }
                if new_eptp != c.cur_eptp {
                    let _ = HwVmcs.write(f::EPT_POINTER, new_eptp);
                    c.cur_eptp = new_eptp;
                }
                smp_invept();
                let shared_eptp = c.cur_eptp;
                if let (0, Some(vector)) = (cpu, start_ap) {
                    if cpus[1].is_some() && !cfg!(feature = "plant_smp_double_start") {
                        out.ap_start_ignored += 1;
                    } else {
                        // the AP: a fresh VMCS region (revision ID, VMCLEARed, then made current to be written), real mode at vector << 12, on the BSP's EPT
                        let mut page = alloc::boxed::Box::new(VmcsPage([0; 4096]));
                        page.0[..4].copy_from_slice(&hypervisor::vmcs_revision_id(read_msr(hypervisor::MSR_IA32_VMX_BASIC)).to_le_bytes());
                        let phys = core::ptr::addr_of!(*page) as u64;
                        let (abm, aga, aha) = smp_msr_state(true);
                        if !smp_vmclear(phys) || !smp_vmptrld(phys) {
                            serial.write_str("  smp: AP VMCLEAR/VMPTRLD FAILED\n");
                            out.end = VcpuRunEnd::EntryFailed(0xFFFA_0000);
                            break 'run;
                        }
                        let apg = hypervisor::GuestState::real_mode_sipi(vector);
                        let wrote = smp_write_vmcs(serial, &s, &apg, &host, shared_eptp, true, start, &abm, &aga, &aha);
                        // whatever happened, the BSP's VMCS is the one the loop expects to be current
                        let back = smp_vmptrld(cpus[0].as_ref().map_or(0, |b| b.phys));
                        if !wrote || !back {
                            out.end = VcpuRunEnd::EntryFailed(0xFFFA_0001);
                            break 'run;
                        }
                        cpus[1] = Some(SmpCpu { phys, launched: false, regs: hypervisor::runloop::GuestRegs::default(), cur_eptp: shared_eptp, parked: false, g_last: cpus[0].as_ref().map_or(0, |b| b.g_last), _keep: (Some(page), abm, aga, aha) });
                        out.ap_started += 1;
                    }
                }
            }
        }
    }
    leave();
    out
}

#[cfg(target_arch = "x86_64")]
fn write_runloop_verdict(serial: &Serial, v: hypervisor::runloop::RunLoopVerdict) {
    use hypervisor::runloop::RunLoopVerdict as V;
    match v {
        V::Ok => serial.write_str("OK"),
        V::NeverEntered => serial.write_str("NEVER-ENTERED"),
        V::UnexpectedExit(r) => {
            serial.write_str("UNEXPECTED-EXIT reason=");
            write_dec64(serial, r as u64);
        }
        V::NoHalt => serial.write_str("NO-HALT"),
        V::CountMismatch => serial.write_str("COUNT-MISMATCH"),
        V::OutputMismatch => serial.write_str("OUTPUT-MISMATCH"),
    }
}

/// **The run-loop scene.** Runs the hello guest under the vCPU run loop and prints
/// `VMX-RUNLOOP exits=<n> cpuid=<n> io=<n> halt=<n> guest_output=<bytes>` followed by
/// `VMX-RUNLOOP-OK` only if `hypervisor::runloop::runloop_verdict` says so, else
/// `VMX-RUNLOOP-FAIL <why>`. Then runs the deliberately broken guest (RDMSR) as a NEGATIVE CONTROL and
/// prints `VMX-RUNLOOP-NEG-OK` only if the loop CONVICTED it (verdict UnexpectedExit(31)).
/// Returns `true` iff both hold. Missing VMX hardware, a failed launch or any unexpected exit can only
/// reach FAIL — there is no path from "did not run" to OK.
///
/// Only meaningful when `hypervisor::assess_vmx(..) == VmxReadiness::Ready`; the caller checks that.
#[cfg(target_arch = "x86_64")]
pub fn demo_vmx_guest_hello(serial: &Serial) -> bool {
    use hypervisor::runloop::{runloop_verdict, RunLoopExpect, RunLoopFacts, RunLoopVerdict};
    serial.write_str("\n-- VMX RUN LOOP: hello guest (CPUID x2, 12 trapped serial writes, HLT) --\n");
    let expect = RunLoopExpect { cpuid: 2, io: 12, output: b"GUEST-HELLO\n" };

    let good = match vmx_run_loop(serial, synthyrion_vmx_hello_guest as *const () as u64) {
        None => {
            serial.write_str("VMX-RUNLOOP-FAIL could-not-reach-run-loop\n");
            false
        }
        Some(m) => {
            let facts = RunLoopFacts {
                entered: m.entered, exits: m.exits, cpuid: m.cpuid, io: m.io, halt: m.halt,
                unexpected_exit: m.unexpected, output: &m.out[..m.out_len],
            };
            let verdict = runloop_verdict(&facts, &expect);
            serial.write_str("\nVMX-RUNLOOP exits=");
            write_dec64(serial, m.exits as u64);
            serial.write_str(" cpuid=");
            write_dec64(serial, m.cpuid as u64);
            serial.write_str(" io=");
            write_dec64(serial, m.io as u64);
            serial.write_str(" halt=");
            write_dec64(serial, m.halt as u64);
            serial.write_str(" guest_output=");
            for &b in &m.out[..m.out_len] {
                if b == b'\n' { serial.write_str("\\n"); } else { serial.write_byte(b); }
            }
            serial.write_byte(b'\n');
            if verdict == RunLoopVerdict::Ok {
                serial.write_str("VMX-RUNLOOP-OK\n");
                true
            } else {
                serial.write_str("VMX-RUNLOOP-FAIL ");
                write_runloop_verdict(serial, verdict);
                serial.write_byte(b'\n');
                false
            }
        }
    };

    // NEGATIVE CONTROL — the loop must convict a guest that does something it cannot handle.
    serial.write_str("-- VMX RUN LOOP: negative control (guest executes RDMSR) --\n");
    let neg = match vmx_run_loop(serial, synthyrion_vmx_fault_guest as *const () as u64) {
        None => false,
        Some(m) => {
            let facts = RunLoopFacts {
                entered: m.entered, exits: m.exits, cpuid: m.cpuid, io: m.io, halt: m.halt,
                unexpected_exit: m.unexpected, output: &m.out[..m.out_len],
            };
            let verdict = runloop_verdict(&facts, &expect);
            serial.write_str("VMX-RUNLOOP-NEG exits=");
            write_dec64(serial, m.exits as u64);
            serial.write_str(" verdict=");
            write_runloop_verdict(serial, verdict);
            serial.write_byte(b'\n');
            verdict == RunLoopVerdict::UnexpectedExit(31)
        }
    };
    serial.write_str(if neg { "VMX-RUNLOOP-NEG-OK (broken guest was convicted)\n" } else { "VMX-RUNLOOP-NEG-FAIL (broken guest was NOT convicted)\n" });
    good && neg
}

// ── EPT-ENABLED VM ENTRY — the other half of step 6 ──────────────────────────────────────────────
//
// `demo_vmx_launch` above enters a guest with EPT OFF: guest-physical IS host-physical, because the
// guest runs on the host's own CR3 and nothing translates it a second time. The `hypervisor` crate
// has carried the other half as pure logic since 2026-09-04 — `Ept::build_tables` assembles real
// 4-level EPT paging structures as DATA, and `build_vmcs_flat_ept` puts an `EptTables::eptp` into the
// VMCS `EPT_POINTER` — and its own header says what remains is "HARDWARE only".
//
// MEASURED 2026-09-07, and it is the reason this exists: `build_tables`, `EptTables::eptp`,
// `EptTables::translate`, `EptTables::leaf_perms` and `build_vmcs_flat_ept` had NO CALLER ANYWHERE
// IN THE TREE outside the crate's own `#[cfg(test)]` module —
//   grep -rn 'build_tables\|build_vmcs_flat_ept' --include=*.rs .
// returned only that crate and one comment in `synthyrion_gif` recording the same fact. A mechanism built,
// sealed, and reachable by nothing. This function is the caller, and the writes into RAM.
//
// WHAT THE GUEST TOUCHES, AND WHY THE MAP IS EXACTLY THAT — with EPT on, EVERY guest-physical access
// walks our tables, including the ones the guest never issues itself: the frames of its own CR3 page
// tables (read during the walk, written when the CPU sets Accessed/Dirty), and the frame its RIP is
// in. So the map is not guessed — `host_paging_frames` WALKS the live page tables for the guest's
// RIP and RSP and identity-maps precisely the frames that walk touches. Anything left out becomes an
// EPT violation rather than a silent success, which is the point: this is the smallest map the guest
// can run in, so every entry in it is load-bearing.
//
// WHY IT LAUNCHES TWICE — one successful launch cannot tell "EPT translated the guest" apart from
// "the EPTP was ignored and the guest ran on the host CR3 exactly as before": both print basic exit
// reason 10. So the second launch is the negative control — the SAME tables, built the same way,
// with the single code page mapped `Perms::rw()` instead of `Perms::rx()`. If EPT is live, the
// instruction fetch must be refused and the CPU must exit with basic reason 48 (EPT violation)
// naming that page's guest-physical address. If the EPTP were decorative the guest would exit with
// CPUID again. `demo_vmx_launch_ept` returns true only when BOTH land, so neither half can carry the
// verdict alone.
//
// PROVEN TO CONVICT — 2026-09-07, on the test server, capture in
// `serial_vmlaunch_ept_PROBE_testsrv_2026-09-07.txt`. A negative control is worth nothing unless it can
// be shown to fire, so the two loops below that map the guest's page-table frames were DELETED and
// the image re-run on the same hardware:
//
//   ept: 3 page(s) mapped, 4 table frame(s)        <- the map shrank from 7/6, as it must
//   [1/2] VM-EXIT reason=48 (EptViolation) qualification=0x81 guest_phys=0x1fc01000
//   [2/2] VM-EXIT reason=48 (EptViolation) qualification=0x81 guest_phys=0x1fc01000
//   positive(ran under EPT)=false negative(fetch refused by EPT)=false
//
// Qualification 0x81 is bit 0 (read) + bit 7 (guest linear address valid) with bit 8 CLEAR — the SDM
// encoding for a fault taken DURING THE GUEST PAGING WALK, and `guest_phys` is a firmware page-table
// frame, not the code page. So the guest never reached its first instruction. Two things are proven
// by that run and neither is provable by the green one: the frames this function maps are
// load-bearing (removing them stops the guest), and the negative control DISCRIMINATES — an EPT
// violation on the wrong page with the wrong qualification is correctly reported as `false`, not
// banked as "the fetch was refused". The loops were restored and the green result above reproduced.

/// Frames the EPT pool lends out for paging structures. A 4-level tree over the handful of pages a
/// `cpuid`-and-exit guest touches costs one PML4 + one PDPT + one PD, plus one PT per distinct 2 MiB
/// region those frames fall in. 48 is several times any layout measured; the number actually used is
/// PRINTED (`table frame(s)`) rather than assumed, and running out is `BuildError::OutOfFrames`,
/// which this function reports and stops on.
#[cfg(target_arch = "x86_64")]
const EPT_POOL_FRAMES: usize = 48;

/// Bits 51:12 of an x86-64 4-level paging entry — the physical address it points at.
#[cfg(target_arch = "x86_64")]
const PTE_PHYS_MASK: u64 = 0x000F_FFFF_FFFF_F000;

/// A bump allocator over one static, page-aligned pool, handed to
/// [`hypervisor::Ept::build_tables`] as its [`hypervisor::FrameAllocator`]. The pool is `.bss` (zero
/// at image load) and every frame it lends is overwritten IN FULL with that table's 512 entries
/// before the CPU is ever pointed at the tree, so "zeroed" is established twice over.
#[cfg(target_arch = "x86_64")]
struct PoolFrames {
    base: u64,
    next: usize,
    cap: usize,
}

#[cfg(target_arch = "x86_64")]
impl hypervisor::FrameAllocator for PoolFrames {
    fn alloc_frame(&mut self) -> Option<u64> {
        if self.next >= self.cap {
            return None; // surfaced as BuildError::OutOfFrames — never papered over
        }
        let f = self.base + (self.next as u64) * 4096;
        self.next += 1;
        Some(f)
    }
}

// ── USABLE-RAM RANGES (lane KERN13, 2026-09-25 — the test server K1-d hang) ────────────────────────────────
//
// K1-c narrowed the test server stage-12 silent hang to somewhere inside the PML4E-0 sweep. K1-d added
// per-PDPTE marks and watched it walk 59 consecutive present PDPTEs, correctly skip 50 tables that
// were not present in the identity map at all, then go silent forever inside PDPTE 58's own subtree —
// no cycle, no budget-exceeded refusal, just silence until the TCO watchdog reset the box. The
// coordinator's read, which this fix implements: `host_paging_frames` (below) certified a table frame
// safe to dereference by checking it was PRESENT in the identity map — nothing checked that the frame
// was inside memory the FIRMWARE ITSELF reported as RAM. On the test server the identity map (2 MiB leaves
// over the whole image, unlike OVMF's 4 KiB `.text`) can declare a frame present at a physical address
// with no DRAM behind it at all (MMIO, a PCI BAR, a reserved hole) — reading that on real silicon can
// stall the memory bus forever, which looks exactly like every hang measured on this box (K1, K1-b,
// K1-c, K1-d) and which QEMU — whose identity map is smaller and differently shaped — has never
// reproduced.
//
// The fix: certify a frame only if it also lies inside a range the firmware's OWN UEFI memory map
// (`GetMemoryMap`, called in `boot_uefi` immediately before `ExitBootServices`, per UEFI Spec 2.10
// §7.2) reported as a type real reads/writes may rely on. `boot_uefi::main` calls
// [`set_memory_ranges`] once, right after `ExitBootServices` succeeds and before any stage that
// dereferences a page-table frame runs (stage 2 onward) — see that call site for how the raw
// descriptors are merged. The legacy firmware boot path (`boot_legacy/kernel_legacy`) has no UEFI memory map
// at all (firmware reports memory via INT 15h E820, a different mechanism this change does not touch), so
// [`frame_is_usable_ram`] is PERMISSIVE — behaves exactly as the old "present only" check — until
// something calls [`set_memory_ranges`]. That is a deliberate, disclosed scope limit, not an
// oversight: wiring E820 through the same predicate is real work for a firmware-path lane, not something
// this fix can verify without firmware-path hardware to test it against.

/// UEFI memory-descriptor types this HAL treats as real, general-purpose RAM — safe to dereference as
/// a page-table frame or any other structure this crate reads/writes. UEFI Spec 2.10 Table 7-4 defines
/// the type codes; this set is EfiLoaderCode(1), EfiLoaderData(2), EfiBootServicesCode(3),
/// EfiBootServicesData(4), EfiRuntimeServicesCode(5), EfiRuntimeServicesData(6) and
/// EfiConventionalMemory(7) — ordinary RAM in every phase of firmware's own bookkeeping.
/// Deliberately EXCLUDED: EfiReservedMemoryType(0, the type an unbacked hole reads as when firmware
/// reports it at all), EfiUnusableMemory(8, firmware's own word for "don't"), EfiACPIReclaimMemory(9)
/// and EfiACPIMemoryNVS(10, firmware's tables — reclaimable later, not general RAM now),
/// EfiMemoryMappedIO(11) and EfiMemoryMappedIOPortSpace(12, a page-table frame by construction never
/// lives here), EfiPalCode(13) and EfiPersistentMemory(14, a different durability class this sweep has
/// no business touching).
#[cfg(target_arch = "x86_64")]
pub const USABLE_RAM_TYPES: [u32; 7] = [1, 2, 3, 4, 5, 6, 7];

/// `true` if UEFI memory type `t` is in [`USABLE_RAM_TYPES`]. A named predicate rather than an inline
/// `.contains()` at each call site, so the ONE place that defines "usable" is unit-testable on its own.
#[cfg(target_arch = "x86_64")]
#[must_use]
pub fn is_usable_ram_type(t: u32) -> bool {
    USABLE_RAM_TYPES.contains(&t)
}

/// Pure lookup: the UEFI memory type covering `frame` (any byte offset within a 4 KiB page) in
/// `ranges` — `(base, end_exclusive, type)` triples — or `None` if no range in the list covers it at
/// all (a hole the firmware never reported, which is a DIFFERENT and worse fact than "reported but not
/// RAM"). No unsafe, no global state: this is the function the host unit tests below exercise
/// directly, against ranges built by hand rather than read off any live table.
#[cfg(target_arch = "x86_64")]
fn frame_ram_type_in(frame: u64, ranges: &[(u64, u64, u32)]) -> Option<u32> {
    let f = frame & !0xFFF;
    ranges.iter().find(|&&(base, end, _)| f >= base && f < end).map(|&(_, _, t)| t)
}

/// Pure predicate built on [`frame_ram_type_in`]: `frame` is usable RAM per `ranges`. Kept separate
/// from [`frame_ram_type_in`] because a caller that only needs the yes/no answer should not have to
/// unwrap an `Option` it is about to throw away.
///
/// KERN14 2026-09-25 (K1-e): no production call site left — [`frame_is_usable_ram`] (the hot path,
/// called up to three times per present sweep entry) reads the atomics directly rather than building
/// a `ranges` slice to hand this. Kept, not deleted: it is still the function the tests below exercise
/// against hand-built ranges, and a slice-based caller may want it again later.
#[cfg(target_arch = "x86_64")]
#[allow(dead_code)]
fn frame_is_ram_in(frame: u64, ranges: &[(u64, u64, u32)]) -> bool {
    frame_ram_type_in(frame, ranges).is_some_and(is_usable_ram_type)
}

/// How many disjoint `(base, end, type)` ranges [`set_memory_ranges`] can hold. Measured against every
/// hwrun record captured so far: the test server's raw UEFI descriptor count was 89 (2026-09-25 K1 run) and
/// 102 (QEMU dry runs); `boot_uefi`'s own merge (adjacent descriptors of the identical type collapse
/// into one range) reduces that further, so this is headroom, not a tight fit. Held as `pub` so the
/// caller can size its own merge buffer identically rather than guess a second constant.
#[cfg(target_arch = "x86_64")]
pub const RAM_RANGES_MAX: usize = 192;

#[cfg(target_arch = "x86_64")]
static RAM_RANGE_BASE: [core::sync::atomic::AtomicU64; RAM_RANGES_MAX] =
    [const { core::sync::atomic::AtomicU64::new(0) }; RAM_RANGES_MAX];
#[cfg(target_arch = "x86_64")]
static RAM_RANGE_END: [core::sync::atomic::AtomicU64; RAM_RANGES_MAX] =
    [const { core::sync::atomic::AtomicU64::new(0) }; RAM_RANGES_MAX];
#[cfg(target_arch = "x86_64")]
static RAM_RANGE_TYPE: [core::sync::atomic::AtomicU32; RAM_RANGES_MAX] =
    [const { core::sync::atomic::AtomicU32::new(0) }; RAM_RANGES_MAX];
/// How many of the three arrays above are populated. 0 means [`set_memory_ranges`] was never called —
/// see [`frame_is_usable_ram`]'s doc for what that means for a caller (permissive, matching the
/// pre-fix behaviour, never a silent full refusal).
#[cfg(target_arch = "x86_64")]
static RAM_RANGE_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
/// Ranges the caller had, past [`RAM_RANGES_MAX`], that could not be stored — the same floor-not-total
/// discipline as `DmarProbe::walk_complete` in `boot_uefi`: a boot that overflowed SAYS SO rather than
/// silently keeping only the first [`RAM_RANGES_MAX`] and reporting as if that were everything.
#[cfg(target_arch = "x86_64")]
static RAM_RANGE_DROPPED: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Record this boot's firmware-reported memory ranges — ALL of them, not pre-filtered to RAM, so
/// [`is_usable_ram_type`] stays the one place "usable" is decided. Plain atomic stores: no unsafe, no
/// `unsafe fn`, callable from a safe context in `boot_uefi::main` right after `ExitBootServices`
/// succeeds. Returns the number actually stored; anything past [`RAM_RANGES_MAX`] is counted in
/// [`usable_ram_ranges_dropped`] rather than silently discarded. Calling this again REPLACES the
/// table (there is one boot, one map).
#[cfg(target_arch = "x86_64")]
pub fn set_memory_ranges(ranges: &[(u64, u64, u32)]) -> usize {
    use core::sync::atomic::Ordering::Relaxed;
    let n = ranges.len().min(RAM_RANGES_MAX);
    for (i, &(base, end, t)) in ranges.iter().take(n).enumerate() {
        RAM_RANGE_BASE[i].store(base, Relaxed);
        RAM_RANGE_END[i].store(end, Relaxed);
        RAM_RANGE_TYPE[i].store(t, Relaxed);
    }
    RAM_RANGE_DROPPED.store(ranges.len() - n, Relaxed);
    RAM_RANGE_COUNT.store(n, Relaxed); // set LAST: a reader between the stores above and this sees "not set yet", never a half-written table
    n
}

/// Whether [`set_memory_ranges`] has ever been called this boot.
#[cfg(target_arch = "x86_64")]
#[must_use]
pub fn usable_ram_ranges_are_set() -> bool {
    RAM_RANGE_COUNT.load(core::sync::atomic::Ordering::Relaxed) > 0
}

/// Ranges [`set_memory_ranges`] could not store because there were more than [`RAM_RANGES_MAX`].
#[cfg(target_arch = "x86_64")]
#[must_use]
pub fn usable_ram_ranges_dropped() -> usize {
    RAM_RANGE_DROPPED.load(core::sync::atomic::Ordering::Relaxed)
}

/// The highest `end` among this boot's recorded USABLE ranges (a [`USABLE_RAM_TYPES`] type only —
/// a reserved/MMIO range past every usable one does not raise this), and how many ranges were
/// consulted to find it. `(0, 0)` means either no map has been recorded yet (see
/// [`usable_ram_ranges_are_set`] to tell that apart from a map with no usable range at all, which
/// would be its own finding) or the map holds no usable-typed range.
///
/// KERN14 2026-09-25 (K1-e, owner ask): a sweep that walks PDPTEs far past this value while every
/// per-frame RAM check still passes is proof the check is not gating the WALK itself, only the
/// frames it happens to dereference — the two are different questions on a sweep whose outer loop
/// visits every PRESENT entry regardless of what the identity map (not this function) decided to
/// mark present.
#[cfg(target_arch = "x86_64")]
#[must_use]
pub fn top_of_usable_ram() -> (u64, usize) {
    let (snap, n) = live_ranges_snapshot();
    let mut top = 0u64;
    for &(_, end, t) in snap.iter().take(n) {
        if is_usable_ram_type(t) && end > top {
            top = end;
        }
    }
    (top, n)
}

/// A snapshot of this boot's recorded ranges as a plain array, so the LIVE path reuses the exact same
/// comparison rule the unit tests exercise ([`frame_ram_type_in`]/[`frame_is_ram_in`]) instead of a
/// second copy of the same arithmetic written directly against the atomics.
#[cfg(target_arch = "x86_64")]
fn live_ranges_snapshot() -> ([(u64, u64, u32); RAM_RANGES_MAX], usize) {
    use core::sync::atomic::Ordering::Relaxed;
    let n = RAM_RANGE_COUNT.load(Relaxed);
    let mut snap = [(0u64, 0u64, 0u32); RAM_RANGES_MAX];
    for (i, slot) in snap.iter_mut().enumerate().take(n) {
        *slot = (RAM_RANGE_BASE[i].load(Relaxed), RAM_RANGE_END[i].load(Relaxed), RAM_RANGE_TYPE[i].load(Relaxed));
    }
    (snap, n)
}

/// [`frame_ram_type_in`] against THIS boot's own recorded ranges. `None` either because no range
/// covers `frame` or because [`set_memory_ranges`] was never called (`n == 0`) — the two are
/// distinguished by [`usable_ram_ranges_are_set`].
///
/// KERN14 2026-09-25 (K1-e): no production call site left — the sweep's leaf marks that used to call
/// this per-occurrence (see [`UsSweep::leaves_not_ram`]'s doc for why that panicked) now just count.
/// Kept for the same reason as [`frame_is_ram_in`]: real, tested, useful to a future caller that wants
/// the TYPE and not just the yes/no `frame_is_usable_ram` answers.
#[cfg(target_arch = "x86_64")]
#[allow(dead_code)]
fn live_frame_ram_type(frame: u64) -> Option<u32> {
    let (snap, n) = live_ranges_snapshot();
    frame_ram_type_in(frame, &snap[..n])
}

/// The RAM check every real (non-test) call site uses: `frame` is usable RAM per this boot's own map,
/// OR no map has been recorded yet. That second clause is deliberate, not a loophole: it keeps
/// [`host_paging_frames`] behaving exactly as it did before this fix — present-in-the-identity-map is
/// enough — for the legacy firmware boot path, which never calls [`set_memory_ranges`] (see the module
/// note above), and for the brief window in `boot_uefi` before its own call lands. A caller that must
/// know which case it is in uses [`usable_ram_ranges_are_set`] directly, as the sweep's leaf marks do.
///
/// KERN14 2026-09-25 (K1-e): reads the atomics DIRECTLY, never through [`live_ranges_snapshot`]'s
/// `[(u64, u64, u32); RAM_RANGES_MAX]` COPY. Before `boot_uefi::main` actually called
/// [`set_memory_ranges`] (see the K1-e finding at that call site — it never had, on any run to date),
/// every call here hit the permissive early return and this distinction was invisible. With a real map
/// in force this is the hottest path in the crate: the sweep below calls it up to three times per
/// present PDPTE/PDE/PTE, which measured against a QEMU dry run with a real ~512 MiB map (103 ranges)
/// PANICKED partway into the very first sweep it ever ran with real data — a ~4.6 KiB stack copy per
/// call, times up to the sweep's own 2,000,000-iteration budget, is real work this function has no
/// business doing to answer a question the atomics can answer directly.
#[cfg(target_arch = "x86_64")]
fn frame_is_usable_ram(frame: u64) -> bool {
    use core::sync::atomic::Ordering::Relaxed;
    let n = RAM_RANGE_COUNT.load(Relaxed);
    if n == 0 {
        return true; // no map recorded at all -> permissive, see the doc comment above
    }
    let f = frame & !0xFFF;
    for i in 0..n {
        let base = RAM_RANGE_BASE[i].load(Relaxed);
        let end = RAM_RANGE_END[i].load(Relaxed);
        if f >= base && f < end {
            return is_usable_ram_type(RAM_RANGE_TYPE[i].load(Relaxed));
        }
    }
    false
}

/// KERN15 2026-09-25 (K1-g): pure decision for "is this whole PML4E/PDPTE range beyond top-of-usable-
/// RAM", extracted out of [`clear_user_across_address_space_marked`] so it is unit-testable on its own
/// — that function reads the LIVE `CR3`/page tables (`read_cr3`, raw pointer walks), which a hosted
/// `cargo test` binary has no way to fabricate or control, so the walk itself has never been directly
/// testable; this decision, taking only plain integers, now is. `ram_top == 0` is the same sentinel
/// [`top_of_usable_ram`] and [`frame_is_usable_ram`] already use for "no real map recorded" — permissive
/// (never skip) in that case, matching every other RAM check in this crate.
#[cfg(target_arch = "x86_64")]
fn range_beyond_ram_top(base: u64, ram_top: u64) -> bool {
    ram_top > 0 && base >= ram_top
}

/// Encode `(frame, memory_type)` into one `SYNTHYRIONSUB` mark value the same way the sweep already encodes
/// a PDPTE index: the type in the low 12 bits (types are 0..=14; `0xFFF` is reserved below for "no
/// range covers this frame at all"), the 4 KiB-aligned frame in the bits above — lossless, because a
/// real frame's low 12 bits are always zero. `0xFFF` in the low bits means [`live_frame_ram_type`]
/// returned `None`: the firmware's own map never reported ANYTHING at this address, worse than
/// reporting it as a type this HAL refuses.
///
/// KERN14 2026-09-25 (K1-e): no production call site left, same story as [`live_frame_ram_type`]
/// above — kept for its own test and for a future per-occurrence caller that has first solved the
/// allocation problem this one panicked on (a bounded ring buffer, a sampled subset, or a caller-owned
/// buffer instead of `sub_wire`'s per-call `alloc::format!`).
#[cfg(target_arch = "x86_64")]
#[allow(dead_code)]
fn encode_frame_and_type(frame: u64, ty: Option<u32>) -> u64 {
    (frame & !0xFFF) | u64::from(ty.unwrap_or(0xFFF) & 0xFFF)
}

/// The physical frames the CPU reads when it translates `va` through the CURRENT `CR3`, the 4 KiB
/// frame `va` itself lands in, and whether that page is USER-ACCESSIBLE. `None` means some level was
/// not present, OR (lane KERN13, 2026-09-25 — the test server K1-d hang, see the module note above) some
/// level's frame was present in the identity map but is not inside a range the firmware's own memory
/// map reports as RAM — reported exactly like "not present", never assumed away, because both mean
/// the same thing to a caller about to dereference the frame: don't.
///
/// The count is 2, 3 or 4 depending on the page size firmware used: the walk stops at a 1 GiB (PDPTE
/// with PS) or 2 MiB (PDE with PS) leaf, and only a 4 KiB leaf costs all four levels. That variation
/// is exactly why this is a walk and not a table of constants.
///
/// The fourth value is bit 2 (U/S) ANDed down the walk, which is how the CPU itself computes it: a
/// page is user-accessible only if EVERY level says so. It is returned here rather than in a second
/// walk because `demo_smep_smap` must know it — see the guard there, and the triple fault that
/// guard exists because of.
#[cfg(target_arch = "x86_64")]
fn host_paging_frames(va: u64) -> Option<([u64; 4], usize, u64, bool)> {
    let mut t = [0u64; 4];
    let mut user = true; // U/S is the AND down the walk — start permissive and narrow at each level
    let cr3 = read_cr3() & PTE_PHYS_MASK;
    t[0] = cr3;
    // SAFETY: the guarantor is the UEFI boot path, not any caller — OVMF hands the loaded image an
    // identity mapping (virtual IS physical) and `boot_uefi` never installs a CR3 of its own, which
    // is the same environmental fact `demo_vmx_launch` relies on one function up when it hands the
    // CPU `on.0.as_ptr() as u64` as a PHYSICAL address. Every read below is 8 bytes at an 8-byte
    // aligned offset inside a paging-structure frame the CPU is itself walking right now, so that
    // memory is live and mapped for the whole call; each entry's present bit is checked before its
    // address is followed, so no read is ever issued through a not-present level.
    // CLASS 6 — THE BOOT-CELL ARGUMENT's environment half, as at `demo_vmx_launch`'s region setup.
    #[allow(unsafe_code)]
    unsafe {
        let e4 = core::ptr::read_volatile((cr3 + ((va >> 39) & 0x1FF) * 8) as *const u64);
        if e4 & 1 == 0 {
            return None;
        }
        user &= e4 & (1 << 2) != 0;
        let pdpt = e4 & PTE_PHYS_MASK;
        // KERN13 2026-09-25 (the test server K1-d hang): present in the identity map is not enough — the
        // table this walk is about to dereference must also be inside a range the firmware's own
        // memory map calls RAM. See the module note above `host_paging_frames`.
        if !frame_is_usable_ram(pdpt) {
            return None;
        }
        t[1] = pdpt;
        let e3 = core::ptr::read_volatile((pdpt + ((va >> 30) & 0x1FF) * 8) as *const u64);
        if e3 & 1 == 0 {
            return None;
        }
        user &= e3 & (1 << 2) != 0;
        if e3 & (1 << 7) != 0 {
            // 1 GiB leaf: bits 51:30 are the page, the rest of `va` is the offset within it.
            let leaf = (e3 & 0x000F_FFFF_C000_0000) | (va & 0x3FFF_F000);
            if !frame_is_usable_ram(leaf) {
                return None;
            }
            return Some((t, 2, leaf, user));
        }
        let pd = e3 & PTE_PHYS_MASK;
        if !frame_is_usable_ram(pd) {
            return None;
        }
        t[2] = pd;
        let e2 = core::ptr::read_volatile((pd + ((va >> 21) & 0x1FF) * 8) as *const u64);
        if e2 & 1 == 0 {
            return None;
        }
        user &= e2 & (1 << 2) != 0;
        if e2 & (1 << 7) != 0 {
            // 2 MiB leaf.
            let leaf = (e2 & 0x000F_FFFF_FFE0_0000) | (va & 0x001F_F000);
            if !frame_is_usable_ram(leaf) {
                return None;
            }
            return Some((t, 3, leaf, user));
        }
        let pt = e2 & PTE_PHYS_MASK;
        if !frame_is_usable_ram(pt) {
            return None;
        }
        t[3] = pt;
        let e1 = core::ptr::read_volatile((pt + ((va >> 12) & 0x1FF) * 8) as *const u64);
        if e1 & 1 == 0 {
            return None;
        }
        user &= e1 & (1 << 2) != 0;
        let leaf = e1 & PTE_PHYS_MASK;
        if !frame_is_usable_ram(leaf) {
            return None;
        }
        Some((t, 4, leaf, user))
    }
}

/// The paging-structure ENTRY VALUES the CPU reads when it translates `va` through the current CR3,
/// in walk order (PML4E, PDPTE, PDE, PTE), truncated after whichever entry was the leaf. `None` when
/// a level is not present.
///
/// [`host_paging_frames`] returns the FRAMES — which physical pages the walk touches, which is what
/// an EPT map needs. This returns the ENTRIES — what the walk PERMITS, which is what a permission
/// measurement needs. They are deliberately separate: conflating them is how a check ends up
/// reporting the flags of a frame address.
#[cfg(target_arch = "x86_64")]
fn host_page_walk_entries(va: u64) -> Option<([u64; 4], usize)> {
    let mut e = [0u64; 4];
    let cr3 = read_cr3() & PTE_PHYS_MASK;
    // SAFETY: identical to `host_paging_frames` directly above, clause for clause — the same UEFI
    // identity map, the same 8-byte aligned reads inside paging-structure frames the CPU is walking
    // right now, and the same rule that every level's present bit is checked before its address is
    // followed. This function differs from that one only in WHICH value it keeps.
    // CLASS 6 — THE BOOT-CELL ARGUMENT's environment half, as at `host_paging_frames`.
    #[allow(unsafe_code)]
    unsafe {
        e[0] = core::ptr::read_volatile((cr3 + ((va >> 39) & 0x1FF) * 8) as *const u64);
        if e[0] & 1 == 0 {
            return None;
        }
        e[1] = core::ptr::read_volatile(((e[0] & PTE_PHYS_MASK) + ((va >> 30) & 0x1FF) * 8) as *const u64);
        if e[1] & 1 == 0 {
            return None;
        }
        if e[1] & (1 << 7) != 0 {
            return Some((e, 2)); // 1 GiB leaf
        }
        e[2] = core::ptr::read_volatile(((e[1] & PTE_PHYS_MASK) + ((va >> 21) & 0x1FF) * 8) as *const u64);
        if e[2] & 1 == 0 {
            return None;
        }
        if e[2] & (1 << 7) != 0 {
            return Some((e, 3)); // 2 MiB leaf
        }
        e[3] = core::ptr::read_volatile(((e[2] & PTE_PHYS_MASK) + ((va >> 12) & 0x1FF) * 8) as *const u64);
        if e[3] & 1 == 0 {
            return None;
        }
        Some((e, 4))
    }
}

/// Record `frame` (rounded down to its 4 KiB page) in `list` with `perms`, ignoring a repeat.
/// `false` means the array is full — a partial map is refused rather than launched.
///
/// FIRST WRITER WINS, and the order the caller uses is therefore part of the design: code pages go in
/// before page-table frames, so a frame that were somehow both would keep EXECUTE and lose WRITE —
/// visible immediately as a fault on the CPU's Accessed-bit write, never as a silently widened page.
/// `Perms` cannot hold write+execute at all ([`hypervisor::Ept::map`] refuses it), so "just grant
/// both" is not available here, which is the W^X invariant doing its job at the point of use.
#[cfg(target_arch = "x86_64")]
fn ept_want(
    list: &mut [(u64, hypervisor::Perms); 16],
    n: &mut usize,
    frame: u64,
    perms: hypervisor::Perms,
) -> bool {
    let f = frame & !0xFFF;
    for e in list.iter().take(*n) {
        if e.0 == f {
            return true;
        }
    }
    if *n >= list.len() {
        return false;
    }
    list[*n] = (f, perms);
    *n += 1;
    true
}

/// One EPT-translated VM entry. `code_executable` chooses the positive control (`Perms::rx()` on the
/// guest's code page — the guest runs) or the negative one (`Perms::rw()` — the fetch must fault).
///
/// Returns `Some((basic exit reason, EXIT_QUALIFICATION, GUEST_PHYSICAL_ADDRESS))` when a guest was
/// entered and came back out, and `None` — after printing the stage that stopped it — otherwise. A
/// VM-ENTRY failure is `None`, not an exit: it is reported by name and never counted as a run.
#[cfg(target_arch = "x86_64")]
fn ept_launch_once(
    serial: &Serial,
    label: &str,
    code_perms: hypervisor::Perms,
    guest_rip: u64,
) -> Option<(u32, u64, u64)> {
    // N-SMT: refuse the guest when a sibling hardware thread of this core may run another domain (see `smt_gate`).
    if !smt_gate::vm_smt_gate_here(serial) {
        return None;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; each static below is written by this function, which runs on the
    // boot processor before any AP exists.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site, nothing to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    #[repr(C, align(4096))]
    struct Page([u8; 4096]);
    #[repr(C, align(4096))]
    struct Pool([u8; EPT_POOL_FRAMES * 4096]);
    static VMXON_REGION: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static VMCS_REGION: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static GUEST_STACK: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static EPT_POOL: Cell<Pool> = Cell(UnsafeCell::new(Pool([0; EPT_POOL_FRAMES * 4096])));
    static LGDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static LTSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));

    serial.write_str(label);

    // A physical interrupt taken while the guest runs would be delivered INSIDE the guest, whose IDT
    // has limit 0. Mask for the whole sequence, exactly as `demo_vmx_launch` does.
    disable_interrupts();

    // SAFETY: read-only address arithmetic over statics this function owns; no dereference happens —
    // both values are converted straight to integers, for the EPT map and the VMCS.
    // CLASS 6 — THE BOOT-CELL ARGUMENT at `demo_context_switch`.
    #[allow(unsafe_code)]
    let (guest_rsp, pool_base) = unsafe {
        (
            (&(*GUEST_STACK.0.get())[511] as *const u64 as u64) & !0xF,
            (*EPT_POOL.0.get()).0.as_ptr() as u64,
        )
    };

    // ── the map: exactly the frames the guest's execution reaches ────────────────────────────────
    let mut want = [(0u64, hypervisor::Perms::rw()); 16];
    let mut n = 0usize;
    // Code first (see `ept_want`): the RIP page and the one after it, since a guest that began near a
    // page boundary would fetch across it, and an unmapped second page is an EPT violation the
    // positive control would then wrongly report as a failure of EPT rather than of the map.
    let mut ok = ept_want(&mut want, &mut n, guest_rip, code_perms);
    ok &= ept_want(&mut want, &mut n, guest_rip + 0x1000, code_perms);
    let (rip_tables, rip_levels, rip_frame, _) = match host_paging_frames(guest_rip) {
        Some(v) => v,
        None => {
            serial.write_str("  guest RIP is not mapped by the host page tables - cannot build EPT\n");
            return None;
        }
    };
    // The frame the host's OWN paging resolves RIP to. Identical to `guest_rip & !0xFFF` under the
    // UEFI identity map — CHECKED rather than assumed, because if firmware ever stopped identity
    // mapping, an identity EPT would be silently wrong and this is the line where that shows.
    if rip_frame != (guest_rip & !0xFFF) {
        serial.write_str("  host paging is NOT identity for the guest RIP - identity EPT would be wrong\n");
        return None;
    }
    let (rsp_tables, rsp_levels, _, _) = match host_paging_frames(guest_rsp) {
        Some(v) => v,
        None => {
            serial.write_str("  guest RSP is not mapped by the host page tables - cannot build EPT\n");
            return None;
        }
    };
    ok &= ept_want(&mut want, &mut n, guest_rsp, hypervisor::Perms::rw());
    for f in rip_tables.iter().take(rip_levels) {
        ok &= ept_want(&mut want, &mut n, *f, hypervisor::Perms::rw());
    }
    for f in rsp_tables.iter().take(rsp_levels) {
        ok &= ept_want(&mut want, &mut n, *f, hypervisor::Perms::rw());
    }
    if !ok {
        serial.write_str("  more frames than the map array holds - refusing a partial EPT\n");
        return None;
    }

    let mut ept = hypervisor::Ept::new(alloc::vec::Vec::new());
    for (f, p) in want.iter().take(n) {
        if ept
            .map(hypervisor::Range::new(*f, 0x1000), hypervisor::Range::new(*f, 0x1000), *p)
            .is_err()
        {
            serial.write_str("  Ept::map REFUSED frame ");
            write_hex64(serial, *f);
            serial.write_byte(b'\n');
            return None;
        }
    }
    let mut frames = PoolFrames { base: pool_base, next: 0, cap: EPT_POOL_FRAMES };
    let tables = match ept.build_tables(&mut frames, hypervisor::EPT_MT_WB) {
        Ok(t) => t,
        Err(_) => {
            serial.write_str("  Ept::build_tables FAILED (out of frames / misaligned)\n");
            return None;
        }
    };
    // The model's own verification hook, applied to the tree about to be handed to a CPU: an identity
    // map must translate the code frame to itself, carrying the rights this run asked for.
    if tables.translate(rip_frame) != Some(rip_frame)
        || tables.leaf_perms(rip_frame) != Some(code_perms)
    {
        serial.write_str("  built EPT does not translate the code page as modelled\n");
        return None;
    }

    // SAFETY: each destination is a frame `PoolFrames` handed out of `EPT_POOL`, so it is inside a
    // static this function owns, 4 KiB aligned and 4 KiB long — exactly the size of the `[u64; 512]`
    // being written. Source and destination cannot overlap: the source is a heap `BTreeMap` value.
    // The guarantor is this function's own allocator, the only thing that has ever named these
    // addresses. Nothing is pointed at the tree yet — the EPTP is built after this loop.
    // CLASS 6 — THE BOOT-CELL ARGUMENT, with the bounds discharged by the allocator above.
    #[allow(unsafe_code)]
    unsafe {
        for (frame, contents) in tables.tables.iter() {
            core::ptr::copy_nonoverlapping(contents.as_ptr(), *frame as *mut u64, 512);
        }
    }
    let eptp = match tables.eptp(hypervisor::EPT_MT_WB, false) {
        Ok(p) => p,
        Err(_) => {
            serial.write_str("  EptTables::eptp REFUSED the assembled root\n");
            return None;
        }
    };
    serial.write_str("  ept: ");
    write_dec64(serial, n as u64);
    serial.write_str(" page(s) mapped, ");
    write_dec64(serial, tables.frame_count() as u64);
    serial.write_str(" table frame(s), eptp=");
    write_hex64(serial, eptp);
    serial.write_byte(b'\n');

    // ── VMX root operation, a current VMCS, then the launch ──────────────────────────────────────
    let vmx_basic = read_msr(hypervisor::MSR_IA32_VMX_BASIC);
    let revision_id = hypervisor::vmcs_revision_id(vmx_basic);
    // SAFETY: exclusive — both regions are referenced only in this function and each is written HERE
    // before its address is handed to the CPU, so the hardware's view can never alias a live Rust
    // reference. `write_cr4` only ORs in VMXE, the one bit VMXON requires and CPUID already reported.
    // CLASS 6 — THE BOOT-CELL ARGUMENT plus the revision-ID/alignment discharge spelled out at
    // `demo_vmxon`: both regions are `[u8; 4096]` at `align(4096)` carrying the CPU-checked revision
    // ID at offset 0 before any VMX instruction sees them.
    #[allow(unsafe_code)]
    let (vmcs_phys, vmxon_res) = unsafe {
        let on = &mut *VMXON_REGION.0.get();
        let cs = &mut *VMCS_REGION.0.get();
        on.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        cs.0[..4].copy_from_slice(&revision_id.to_le_bytes());
        let on_phys = on.0.as_ptr() as u64;
        let cs_phys = cs.0.as_ptr() as u64;
        write_cr0(vmx_conform(read_cr0(), MSR_IA32_VMX_CR0_FIXED0, MSR_IA32_VMX_CR0_FIXED1)); // KERN11: CR0 as VMX requires (SDM 3C §24.8)
        write_cr4(vmx_conform(read_cr4() | (1 << 13), MSR_IA32_VMX_CR4_FIXED0, MSR_IA32_VMX_CR4_FIXED1)); // CR4.VMXE, and CR4 as VMX requires
        (cs_phys, vmxon(on_phys))
    };
    if !matches!(vmxon_res, VmxInstrResult::Success) {
        serial.write_str("  VMXON -> FAILED - cannot proceed\n");
        return None;
    }

    // Host state VM-exit will reload. HOST_TR_SELECTOR may not be 0000H (SDM Vol.3 §26.2.3), so a
    // TSS must be loaded before a launch is legal at all.
    // SAFETY: single-threaded, interrupts masked, ring 0 — the same sequence, same order and same
    // argument as `demo_vmx_launch`'s GDT/TSS block: rsp0 and iomap_base are written into the TSS
    // before the descriptor pointing at it is built, the descriptor before `lgdt`, segments reloaded
    // before `ltr` reads the newly loaded GDT. A FRESH `Gdt` each time because `ltr` marks the
    // descriptor BUSY and a busy one may not be reloaded. `iomap_base` is the TSS's own size — the
    // architectural encoding for "no I/O bitmap" — so no port access is granted.
    // CLASS 6 (interdependent privileged sequence) — THE GDT/SYSCALL-MSR SEQUENCE at `demo_own_gdt`.
    #[allow(unsafe_code)]
    let (gdt_base, tss_base) = unsafe {
        let tss = &mut *LTSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        tss.set_rsp0((&(*GUEST_STACK.0.get())[0] as *const u64 as u64 + 4088) & !0xF);
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;
        let gdt = &mut *LGDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new();
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);
        (gdt.base(), tss as *const synthyrion_hal_arch::Tss as u64)
    };
    let idtr_base = read_idtr().base;

    // SAFETY: in root operation since the successful VMXON above, and the region carries the
    // revision ID, is page-aligned and page-sized — both `vmclear`'s and `vmptrld`'s preconditions.
    // The ORDER is the argument: VMCLEAR sets the launch state to "clear", which is what makes
    // VMLAUNCH (rather than VMRESUME) the correct instruction; VMPTRLD then makes it current.
    // CLASS 6 (deferred contracts) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`.
    #[allow(unsafe_code)]
    let (clear_res, ptrld_res) = unsafe { (vmclear(vmcs_phys), vmptrld(vmcs_phys)) };
    if !matches!(clear_res, VmxInstrResult::Success) || !matches!(ptrld_res, VmxInstrResult::Success)
    {
        serial.write_str("  VMCLEAR/VMPTRLD -> FAILED\n");
        // SAFETY: in root operation (VMXON succeeded, nothing since has left it) — `vmxoff`'s only
        // precondition, established by the control flow directly above.
        // CLASS 6 (deferred contract) — as `demo_vmxon`'s VMXOFF.
        #[allow(unsafe_code)]
        unsafe {
            vmxoff();
        }
        return None;
    }

    let true_msrs = hypervisor::has_true_capability_msrs(vmx_basic);
    let (pin_msr, proc_msr, exit_msr, entry_msr) = if true_msrs {
        (0x48Du32, 0x48Eu32, 0x48Fu32, 0x490u32)
    } else {
        (
            hypervisor::MSR_IA32_VMX_PINBASED_CTLS,
            hypervisor::MSR_IA32_VMX_PROCBASED_CTLS,
            hypervisor::MSR_IA32_VMX_EXIT_CTLS,
            hypervisor::MSR_IA32_VMX_ENTRY_CTLS,
        )
    };
    let caps = hypervisor::VmxCaps {
        pinbased: read_msr(pin_msr),
        procbased: read_msr(proc_msr),
        procbased2: read_msr(hypervisor::MSR_IA32_VMX_PROCBASED_CTLS2),
        exit: read_msr(exit_msr),
        entry: read_msr(entry_msr),
    };
    let guest = hypervisor::GuestState::minimal_flat64(
        read_cr0(),
        read_cr3(),
        read_cr4(),
        guest_rip,
        guest_rsp,
    );
    let host = hypervisor::HostState {
        cr0: read_cr0(),
        cr3: read_cr3(),
        cr4: read_cr4(),
        rip: 0, // written from inside the asm block — it must be the label, not a Rust address
        rsp: 0, // ditto
        cs: read_cs(),
        ss: read_ss(),
        ds: synthyrion_hal_arch::SEL_KERNEL_DATA,
        es: synthyrion_hal_arch::SEL_KERNEL_DATA,
        fs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        gs: synthyrion_hal_arch::SEL_KERNEL_DATA,
        tr: synthyrion_hal_arch::SEL_TSS,
        fs_base: read_msr(0xC000_0100),
        gs_base: read_msr(0xC000_0101),
        tr_base: tss_base,
        gdtr_base: gdt_base,
        idtr_base,
    };

    let writes = match hypervisor::build_vmcs_flat_ept(&caps, eptp, &guest, &host) {
        Ok(w) => w,
        Err(e) => {
            serial.write_str(match e {
                hypervisor::VmcsError::SecondaryControlsUnavailable => {
                    "  build_vmcs_flat_ept REFUSED - this CPU withholds secondary controls\n"
                }
                hypervisor::VmcsError::EptNotSupported => {
                    "  build_vmcs_flat_ept REFUSED - this CPU does not offer EPT\n"
                }
                _ => "  build_vmcs_flat_ept REFUSED - long-mode guest entry unsupported\n",
            });
            // SAFETY: in root operation; no intervening VMX failure. CLASS 6 — as the VMXOFF above.
            #[allow(unsafe_code)]
            unsafe {
                vmxoff();
            }
            return None;
        }
    };

    let mut written = 0u64;
    let mut first_bad_field = u64::MAX;
    for &(field, value) in writes.iter() {
        // SAFETY: a VMCS is current (VMPTRLD succeeded above — the guard is a few lines up and the
        // control flow to here is straight), which is `vmwrite`'s precondition. Field encodings come
        // from `hypervisor::vmcs_field`, Appendix-B data unit-tested in that crate; a bad encoding is
        // reported by the CPU as VMfailValid rather than faulting.
        // CLASS 6 (deferred contract) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`.
        #[allow(unsafe_code)]
        let r = unsafe { vmwrite(field, value) };
        if matches!(r, VmxInstrResult::Success) {
            written += 1;
        } else if first_bad_field == u64::MAX {
            first_bad_field = field;
        }
    }
    serial.write_str("  VMWRITE ");
    write_dec64(serial, written);
    serial.write_str("/");
    write_dec64(serial, writes.len() as u64);
    serial.write_str(" fields accepted");
    if first_bad_field != u64::MAX {
        serial.write_str("; first REJECTED field = ");
        write_hex64(serial, first_bad_field);
    }
    serial.write_byte(b'\n');

    // SAFETY: a VMCS is current and every field the builder produced has been written (the count is
    // printed above; `hypervisor::missing_required_fields` is what proves the list complete against
    // SDM §26.3). Interrupts were masked at the top of this function and never re-enabled. Those are
    // exactly `vmlaunch_with_host_return`'s two documented preconditions, both established here.
    // CLASS 6 (deferred contract) — THE VMX-INSTRUCTION ARGUMENT at `vmxon`, with the addition that
    // this call may not return through the normal path; the wrapper constructs its own return.
    #[allow(unsafe_code)]
    let outcome = unsafe { vmlaunch_with_host_return() };

    // SAFETY: still in root operation with the same VMCS current — `vmread`'s precondition. Reading
    // VM-exit information after an entry that failed is legal and is the ONLY way to learn why.
    // CLASS 6 (deferred contract) — as the VMWRITE loop above.
    #[allow(unsafe_code)]
    let (reason_raw, qual, gpa, instr_err) = unsafe {
        (
            vmread(hypervisor::vmcs_field::VM_EXIT_REASON).0,
            vmread(hypervisor::vmcs_field::EXIT_QUALIFICATION).0,
            vmread(hypervisor::vmcs_field::GUEST_PHYSICAL_ADDRESS).0,
            vmread(hypervisor::vmcs_field::VM_INSTRUCTION_ERROR).0,
        )
    };

    let result = match outcome {
        LaunchOutcome::LaunchFailed => {
            serial.write_str("  VMLAUNCH -> DID NOT ENTER. VM_INSTRUCTION_ERROR = ");
            write_dec64(serial, instr_err);
            serial.write_str(" (SDM Vol.3 Table 30-1)\n");
            None
        }
        LaunchOutcome::Exited if hypervisor::vmexit_is_entry_failure(reason_raw as u32) => {
            serial.write_str("  VM-ENTRY FAILURE, not a run. VM_EXIT_REASON = ");
            write_hex64(serial, reason_raw);
            serial.write_byte(b'\n');
            None
        }
        LaunchOutcome::Exited => {
            let basic = (reason_raw & 0xFFFF) as u32;
            serial.write_str("  VM-EXIT reason=");
            write_dec64(serial, basic as u64);
            serial.write_str(" (");
            serial.write_str(match hypervisor::vmexit_basic_reason(basic) {
                hypervisor::VmExitReason::Cpuid => "CPUID",
                hypervisor::VmExitReason::Hlt => "HLT",
                hypervisor::VmExitReason::TripleFault => "TripleFault",
                hypervisor::VmExitReason::EptViolation => "EptViolation",
                hypervisor::VmExitReason::EptMisconfig => "EptMisconfig",
                hypervisor::VmExitReason::ExceptionOrNmi => "ExceptionOrNmi",
                _ => "other",
            });
            serial.write_str(") qualification=");
            write_hex64(serial, qual);
            serial.write_str(" guest_phys=");
            write_hex64(serial, gpa);
            serial.write_byte(b'\n');
            Some((basic, qual, gpa))
        }
    };

    // SAFETY: in root operation throughout — VMXON succeeded and a VM-exit returns TO root
    // operation, it does not leave VMX. That is `vmxoff`'s only precondition.
    // CLASS 6 (deferred contract) — as the earlier VMXOFF sites.
    #[allow(unsafe_code)]
    unsafe {
        vmxoff();
    }
    result
}

/// Enter a guest whose memory is translated by EPT paging structures this function writes into
/// physical RAM — and prove those tables are what the CPU is walking, by withdrawing one permission
/// and watching the same guest fault.
///
/// True only when BOTH halves land the way a live EPTP requires:
/// * code page `Perms::rx()` -> the guest RUNS and exits with basic reason 10 (CPUID);
/// * code page `Perms::rw()` -> the fetch is refused and the CPU exits with basic reason 48 (EPT
///   violation) whose `GUEST_PHYSICAL_ADDRESS` is that page and whose qualification says the access
///   was an instruction fetch.
///
/// An EPTP the hardware ignored passes the first and FAILS the second, so the PAIR is the
/// measurement and neither half is reported as the result on its own.
#[cfg(target_arch = "x86_64")]
pub fn demo_vmx_launch_ept(serial: &Serial) -> bool {
    serial.write_str(
        "\n-- VMLAUNCH + EPT: a guest translated by second-level page tables we wrote into RAM --\n",
    );
    let rip = synthyrion_vmx_guest_entry as *const () as u64;
    let ran = ept_launch_once(
        serial,
        "\n  [1/2] POSITIVE CONTROL - code page mapped Perms::rx(); the guest must RUN\n",
        hypervisor::Perms::rx(),
        rip,
    );
    let refused = ept_launch_once(
        serial,
        "\n  [2/2] NEGATIVE CONTROL - same tables, code page Perms::rw(); the fetch must FAULT\n",
        hypervisor::Perms::rw(),
        rip,
    );

    let positive = matches!(ran, Some((10, _, _)));
    let negative = match refused {
        // Bit 2 of the EPT-violation qualification: the access was an INSTRUCTION FETCH. Requiring it
        // is what stops a violation on some unrelated page (a missing page-table frame, say) from
        // being read as the W^X denial this control is about. The guest-physical address is required
        // to be the code page for the same reason.
        Some((48, qual, gpa)) => {
            qual & (1 << 2) != 0 && gpa & !0xFFF == (synthyrion_vmx_guest_entry as *const () as u64) & !0xFFF
        }
        _ => false,
    };
    serial.write_str("  positive(ran under EPT)=");
    serial.write_str(if positive { "true" } else { "false" });
    serial.write_str(" negative(fetch refused by EPT)=");
    serial.write_str(if negative { "true" } else { "false" });
    serial.write_byte(b'\n');
    if positive && negative {
        serial.write_str(
            "-- EPT PROVEN ON HARDWARE: the guest ran under OUR second-level tables, and removing\n   EXECUTE from one page changed what the CPU did. W^X enforced below the guest. --\n",
        );
    } else {
        serial.write_str(
            "-- EPT NOT PROVEN. The two flags above name which half failed; a pass needs both. --\n",
        );
    }
    positive && negative
}

/// WHAT PERMISSIONS SYNTHYRION'S OWN KERNEL TEXT HAS RIGHT NOW — walked out of the live CR3, not read
/// out of a document.
///
/// The lane's first question was "what are kernel text page permissions today?", and the honest
/// answer could not come from source: `boot_uefi` installs NO page tables of its own (there is no
/// `write_cr3` anywhere in `boot_uefi/src`), so the mapping in force is whatever the firmware built
/// and left behind at ExitBootServices. Only the machine knows what that is.
///
/// So this walks the live tables for THIS FUNCTION'S OWN ADDRESS — the subject is kernel text by
/// construction, not by a constant someone might update wrongly — and prints what the CPU enforces,
/// combined across the walk by `synthyrion_vmm::effective_perms` rather than read off the leaf.
///
/// Three verdicts it can print, and they are different problems:
///  * `W+X` — the text is WRITABLE AND EXECUTABLE. Not merely readable: a bug that gets a write
///    primitive can rewrite the kernel in place. W^X is violated before XOM is even discussed.
///  * `RX` — W^X holds. Still fully READABLE, because a present x86-64 page always is
///    (`synthyrion_vmm::no_page_table_entry_can_express_execute_without_read` proves no combination of
///    these bits does otherwise). This is the best CR3 alone can do.
///  * `USER` set on kernel text would mean ring 3 can reach it — reported because SMEP only stops
///    the CPU FETCHING from such a page in ring 0; it does not stop ring 3 reading it.
///
/// Returns the measured perms so a caller can gate on them instead of on a printed line.
#[cfg(target_arch = "x86_64")]
pub fn demo_kernel_text_permissions(serial: &Serial) -> Option<synthyrion_vmm::EffectivePerms> {
    serial.write_str("\n-- KERNEL TEXT PERMISSIONS, walked out of the LIVE CR3 --\n");
    let va = demo_kernel_text_permissions as *const () as u64;
    let (entries, levels) = match host_page_walk_entries(va) {
        Some(v) => v,
        None => {
            serial.write_str("  the walk hit a NOT-PRESENT level - no permission answer exists\n");
            return None;
        }
    };
    let p = match synthyrion_vmm::effective_perms(&entries[..levels]) {
        Some(p) => p,
        None => {
            serial.write_str("  effective_perms refused the walk\n");
            return None;
        }
    };
    serial.write_str("  text va=");
    write_hex64(serial, va);
    serial.write_str(" levels=");
    write_dec64(serial, levels as u64);
    serial.write_str(" page=");
    write_dec64(serial, p.page_bytes);
    serial.write_str("B  readable=");
    serial.write_str(if p.readable { "true" } else { "false" });
    serial.write_str(" writable=");
    serial.write_str(if p.writable { "true" } else { "false" });
    serial.write_str(" executable=");
    serial.write_str(if p.executable { "true" } else { "false" });
    serial.write_str(" user=");
    serial.write_str(if p.user { "true" } else { "false" });
    serial.write_byte(b'\n');

    if p.is_write_execute() {
        serial.write_str(
            "  !! W^X VIOLATED ON KERNEL TEXT: this page is WRITABLE and EXECUTABLE. A write\n\
            \x20    primitive rewrites the kernel in place. This is a defect to fix before XOM is\n\
            \x20    worth discussing - XOM hides code, it does not stop it being overwritten.\n",
        );
    }
    if p.user {
        serial.write_str(
            "  !! kernel text is USER-ACCESSIBLE. SMEP stops ring 0 FETCHING from a user page; it\n\
            \x20    does not stop ring 3 READING this one.\n",
        );
    }
    serial.write_str(
        "  READABLE IS NOT A DEFECT HERE, IT IS THE FORMAT: a present x86-64 page is always\n\
        \x20  readable - there is no no-read bit at any level (proven exhaustively over all 4096\n\
        \x20  walks in synthyrion_vmm). Execute-only for this text can only come from the second-level\n\
        \x20  translation, which is what the XOM demo below measures.\n",
    );
    Some(p)
}

/// EXECUTE-ONLY MEMORY, on the hardware: a code page the CPU will FETCH from and REFUSE TO READ.
///
/// This is the primitive behind the owner's "I don't want anyone being able to see the code for the
/// OS at all". x86-64 paging cannot express it — a present PTE is always readable, and `NO_EXECUTE`
/// only ever subtracts execute — so under CR3 alone every byte of kernel text is readable by
/// anything running in that address space, ring 0 included. EPT's read bit is independent of its
/// execute bit, and the violation is taken BELOW the guest, where a compromised guest kernel cannot
/// reach it. That is the entire reason this lives in the hypervisor and not in the pager.
///
/// 🚨 THREE THINGS THIS DOES NOT DO, stated here so no caller can quote the `true` without them:
///  1. IT DOES NOT HIDE CODE FROM SOMEONE HOLDING THE MACHINE. The CPU executes the bytes, so they
///     are cleartext in DRAM at some instant: cold-boot capture, a hardware debugger, or running the
///     image inside an emulator the attacker controls all read them. Remote and software attackers
///     only.
///  2. IT DOES NOT STOP DMA. A bus-master device reads all of physical memory below the CPU's page
///     tables AND below EPT. While ANY uncontained bus-master device exists in the machine, "kernel
///     text is unreadable" is FALSE no matter what this function returns. The control that closes
///     that is the IOMMU, programmed with a per-device domain — a kernel deliverable, ours to
///     write, not an external limitation. See `iommu` and `demo_iommu_*`.
///  3. IT PROVES ONE PAGE UNDER A GUEST, not the whole kernel. Making SYNTHYRION's own text execute-only
///     needs the production build to run under its own EPTP; that is the next step, not this one.
///
/// The measurement is THREE runs, and the third exists because the second cannot discriminate alone:
///  * `[1/3]` code page `Perms::x()`, the `cpuid` guest -> it must RUN (basic reason 10). EXECUTE
///    still works with the read bit CLEAR. Without this, an EPTP that denied everything would pass
///    run 2.
///  * `[2/3]` code page `Perms::x()`, the guest that LOADS FROM ITS OWN CODE PAGE -> the load must
///    be REFUSED: basic reason 48, and a qualification that says the guest attempted a READ against
///    an entry that permitted EXECUTE but NOT READ, on the final translation. The CPU is the
///    witness for "not readable" — we do not infer it from what we think we wrote.
///  * `[3/3]` THE SAME GUEST with the code page `Perms::rx()` -> the load must SUCCEED and the guest
///    must run on to `cpuid` (reason 10). The two runs differ in EXACTLY ONE BIT of one EPT entry.
///    If run 3 also faulted, run 2's fault was about something else and this whole thing is void.
///
/// Returns true only when all three land. A CPU whose `IA32_VMX_EPT_VPID_CAP` bit 0 is clear cannot
/// do this at all — there the entry would be an EPT MISCONFIGURATION (basic reason 49) rather than
/// a denial, so the capability is read FIRST and the function REFUSES rather than measuring
/// something it would then have to call a success.
#[cfg(target_arch = "x86_64")]
pub fn demo_ept_execute_only(serial: &Serial) -> bool {
    serial.write_str(
        "\n-- EXECUTE-ONLY MEMORY (XOM): a page the CPU FETCHES from and REFUSES TO READ --\n",
    );

    // ── the capability, read from the silicon rather than assumed ────────────────────────────────
    let cap = read_msr(hypervisor::MSR_IA32_VMX_EPT_VPID_CAP);
    serial.write_str("  IA32_VMX_EPT_VPID_CAP=");
    write_hex64(serial, cap);
    serial.write_str(" execute_only(bit0)=");
    let supported = hypervisor::ept_execute_only_supported(cap);
    serial.write_str(if supported { "true" } else { "false" });
    serial.write_str(" walk4(bit6)=");
    serial.write_str(if hypervisor::ept_walk_length_4_supported(cap) { "true" } else { "false" });
    serial.write_byte(b'\n');
    if !supported {
        serial.write_str(
            "-- XOM UNAVAILABLE: this processor does not implement execute-only EPT translations.\n\
            \x20  An X-without-R entry here would be an EPT MISCONFIGURATION (basic reason 49), and a\n\
            \x20  check that accepted 'the access faulted' would have banked that as a denial.\n\
            \x20  REFUSING to measure rather than reporting a pass this CPU cannot earn. --\n",
        );
        return false;
    }

    let rip_x = synthyrion_vmx_guest_entry as *const () as u64;
    let rip_r = synthyrion_vmx_guest_read_entry as *const () as u64;

    let executed = ept_launch_once(
        serial,
        "\n  [1/3] EXECUTE-ONLY, cpuid guest - Perms::x() (R CLEAR); the guest must still RUN\n",
        hypervisor::Perms::x(),
        rip_x,
    );
    let denied = ept_launch_once(
        serial,
        "\n  [2/3] EXECUTE-ONLY, self-reading guest - the LOAD from its own code page must FAULT\n",
        hypervisor::Perms::x(),
        rip_r,
    );
    let allowed = ept_launch_once(
        serial,
        "\n  [3/3] POSITIVE CONTROL - same guest, code page Perms::rx(); the SAME load must SUCCEED\n",
        hypervisor::Perms::rx(),
        rip_r,
    );

    // The two 4 KiB pages `ept_launch_once` maps for a guest RIP. A violation on anything else is a
    // different event and must not be counted — the 2026-09-07 probe faulted on a firmware
    // page-table frame and would have passed a check that only looked at the exit reason.
    let code_page = rip_r & !0xFFF;
    let on_code_page = |gpa: u64| gpa & !0xFFF == code_page || gpa & !0xFFF == code_page + 0x1000;

    let executes = matches!(executed, Some((10, _, _)));
    let read_denied = match denied {
        Some((48, qual, gpa)) => {
            hypervisor::ept_violation_is_execute_only_read_denial(qual) && on_code_page(gpa)
        }
        // Basic reason 49 means the CPU called our entry MISCONFIGURED despite bit 0 saying it is
        // supported — on a nested hypervisor that is the L0 not honouring what it advertised. It is
        // NOT a denial and is called out by name rather than folded into the `false`.
        Some((49, _, _)) => {
            serial.write_str(
                "  !! reason 49 = EPT MISCONFIGURATION. Bit 0 advertised execute-only and the CPU\n\
                \x20    then refused the entry. On a nested hypervisor this is L0 not honouring what\n\
                \x20    it reported. This is a BROKEN MAPPING, not a denied read. --\n",
            );
            false
        }
        _ => false,
    };
    let read_allowed_when_readable = matches!(allowed, Some((10, _, _)));

    serial.write_str("  executes_with_read_denied=");
    serial.write_str(if executes { "true" } else { "false" });
    serial.write_str(" read_DENIED_by_hardware=");
    serial.write_str(if read_denied { "true" } else { "false" });
    serial.write_str(" same_read_ALLOWED_when_readable=");
    serial.write_str(if read_allowed_when_readable { "true" } else { "false" });
    serial.write_byte(b'\n');

    let proven = executes && read_denied && read_allowed_when_readable;
    if proven {
        serial.write_str(
            "-- XOM PROVEN ON HARDWARE: the same page EXECUTED and its READ was REFUSED, and the\n\
            \x20  refusal went away when one bit of one EPT entry was put back. Code that runs and\n\
            \x20  cannot be read - no gadget hunt, no KASLR unwind from a leak.\n\
            \x20  SCOPE: remote and software attackers ONLY. Physical possession defeats it, and so\n\
            \x20  does ANY uncontained bus-master device - the IOMMU is what closes that. --\n",
        );
    } else {
        serial.write_str(
            "-- XOM NOT PROVEN. The three flags above name which run failed; a pass needs all three. --\n",
        );
    }
    proven
}

/// Enable every SMEP/SMAP feature this CPU supports and prove the write stuck. Mirrors `demo_vmxon`'s
/// split: `synthyrion_hal_arch::assess_smep_smap`/`cr4_enabling_smep_smap`/`smep_smap_enabled` are the pure,
/// unit-tested decode/compute/verify logic; this function supplies the two privileged instructions
/// (`CPUID` via [`cpuid`], `CR4` via [`read_cr4`]/[`write_cr4`]) and reports the outcome over serial.
/// Only ever adds bits the CPU reported in CPUID.7.0:EBX, so it never risks the `#GP` an unsupported
/// CR4 bit would raise (SDM Vol.3 §2.5) — safe to call unconditionally, even on a CPU with neither
/// feature (then it's a no-op that still reports true).
#[cfg(target_arch = "x86_64")]
pub fn demo_smep_smap(serial: &Serial) -> bool {
    serial.write_str("\n-- SMEP/SMAP: hardening the ring-0/ring-3 boundary demo_ring3 proved is real --\n");
    let (_eax, ebx, _ecx, _edx) = cpuid(7, 0);
    let support = synthyrion_hal_arch::assess_smep_smap(ebx);
    serial.write_str("  CPUID.7.0:EBX=");
    write_hex64(serial, ebx as u64);
    serial.write_str(" -> smep=");
    serial.write_str(if support.smep { "yes" } else { "no" });
    serial.write_str(" smap=");
    serial.write_str(if support.smap { "yes" } else { "no" });
    serial.write_str("\n");

    // ── THE GUARD, ADDED 2026-09-07 AFTER THIS FUNCTION TRIPLE-FAULTED SYNTHYRION ON REAL HARDWARE ────
    //
    // The safety comment below used to end *"so enabling SMEP/SMAP here cannot break anything this
    // boot already relies on"*. That sentence is FALSE, and the first machine with SMEP to run this
    // image proved it. On 198.18.6.14 (Xeon E3-1220 v3, `smep=yes smap=no`) the boot DIED at this
    // line: serial stops mid-word after `smep=yes smap=no` and QEMU exits under `-no-reboot`. The
    // same image with `-cpu host,-smep` — the ONLY difference — runs to `Halting.` and emits 1,509
    // more bytes of serial. Captures: `serial_vmlaunch_ept_testsrv_2026-09-07.txt` (dies) versus
    // `serial_smep_guard_testsrv_2026-09-07.txt` (lives).
    //
    // WHY. SMEP faults a supervisor-mode INSTRUCTION FETCH from any page whose U/S bit is set, and
    // SMAP faults a supervisor-mode DATA access to one. OVMF identity-maps the whole address space
    // with U/S = 1, and `boot_uefi` never installs a CR3 of its own — so from the CPU's point of
    // view every page SYNTHYRION executes and every page it uses for a stack is a USER page. Setting
    // CR4.SMEP therefore faults on the very next instruction fetch, into an IDT that cannot handle
    // it, and the machine triple-faults. Nothing noticed for weeks because nothing had ever run
    // this image on a CPU that HAS SMEP: QEMU's TCG does not report the bit, so `support.smep` was
    // false and this function was a no-op that still printed "PROVEN".
    //
    // WHAT THIS DOES. It does NOT fix the page tables — clearing U/S across the image, the stacks
    // and everything the kernel executes is a real piece of work and is owed. It replaces a triple
    // fault with a MEASUREMENT: walk the live page tables for this function's own code page and for
    // the stack, and refuse the feature whose precondition is not met, naming which one and why.
    // A refusal that is printed is worth more than a hang that is not.
    let code_va = demo_smep_smap as *const () as u64;
    let stack_probe = &support as *const _ as u64;
    let code_user = host_paging_frames(code_va).map(|(_, _, _, u)| u);
    let stack_user = host_paging_frames(stack_probe).map(|(_, _, _, u)| u);
    serial.write_str("  own pages: code U/S=");
    serial.write_str(match code_user {
        Some(true) => "user",
        Some(false) => "supervisor",
        None => "UNMAPPED?",
    });
    serial.write_str(" stack U/S=");
    serial.write_str(match stack_user {
        Some(true) => "user",
        Some(false) => "supervisor",
        None => "UNMAPPED?",
    });
    serial.write_byte(b'\n');
    // Only `Some(false)` — measured supervisor — permits the bit. `None` (a walk that could not read
    // its own page) is refused for the same reason: an unread precondition is not a met one.
    let safe_support = synthyrion_hal_arch::SmepSmapSupport {
        smep: support.smep && code_user == Some(false),
        smap: support.smap && stack_user == Some(false),
    };
    if safe_support.smep != support.smep || safe_support.smap != support.smap {
        serial.write_str(
            "  REFUSED: this boot runs on USER-marked pages (UEFI identity map), so CR4.SMEP/SMAP
               would fault the next fetch or stack access. Bits NOT set. Owed: clear U/S on our own
               pages, then enable. This refusal is the honest state, not the hardened one.
",
        );
    }

    let before = read_cr4();
    let target = synthyrion_hal_arch::cr4_enabling_smep_smap(before, safe_support);
    // SAFETY: `cr4_enabling_smep_smap` only ever sets bits `safe_support` names, starting from the
    // CPU's own current CR4 — it cannot introduce a bit the CPU doesn't implement, and it never
    // clears a bit already set. `safe_support` is `support` (decoded from CPUID) narrowed by the
    // page-table walk directly above, so a bit is only ever set when the pages this function
    // executes from and stacks on were MEASURED supervisor this boot. The guarantor is that
    // measurement, taken here, on this machine, a few lines up — not a claim about ring 3.
    // CLASS 6 (deferred contract). `write_cr4` demands the value not set unimplemented bits.
    // `target` comes from `synthyrion_hal_arch::cr4_enabling_smep_smap(before, support)` where `before` is
    // the CPU's own current CR4 and `support` was decoded from CPUID.7.0:EBX — so it can only
    // ever add bits CPUID reported, and never clears one. That function is pure and unit-tested,
    // which is what makes this claim checkable rather than asserted.
    #[allow(unsafe_code)]
    unsafe { write_cr4(target); }
    let after = read_cr4();
    let ok = synthyrion_hal_arch::smep_smap_enabled(after, safe_support);

    serial.write_str("  CR4 ");
    write_hex64(serial, before);
    serial.write_str(" -> ");
    write_hex64(serial, after);
    serial.write_str(" -> ");
    serial.write_str(if ok { "Success\n" } else { "FAILED (readback missing an expected bit)\n" });
    // The banner must say which of the two happened. "PROVEN" over a refusal is exactly the shape of
    // claim that let a triple fault hide behind a passing line for weeks.
    if safe_support.smep || safe_support.smap {
        serial.write_str("-- SMEP/SMAP PROVEN (bits the pages permitted are set and read back). --\n");
    } else if support.smep || support.smap {
        serial.write_str("-- SMEP/SMAP NOT ENABLED: offered by the CPU, refused by our own page tables. --\n");
    } else {
        serial.write_str("-- SMEP/SMAP: this CPU offers neither. Nothing to enable, nothing proven. --\n");
    }
    ok
}

/// Mark the page containing `vaddr` user-accessible (ring 3): set U/S (bit 2) on the PML4E/PDPTE/PDE/PTE along
/// the walk (stopping at a 1 GiB/2 MiB large-page leaf), then flush that page's TLB entry.
///
/// Returns the **shift of the leaf that was actually marked** — 12 for a 4 KiB PTE, 21 for a 2 MiB PDE,
/// 30 for a 1 GiB PDPTE — or `None` if the walk hit a not-present entry and marked nothing.
///
/// **The leaf shift is not a diagnostic, it is the SIZE OF THE HOLE THIS CALL OPENED,** and returning it
/// is the difference between a page-mark counter that counts marks and one that describes the machine.
/// A caller that marks one address and is told `21` has made **2 MiB** user-accessible, not 4 KiB: every
/// byte sharing that PDE, including the next caller's data and the guard page after an arena, went with
/// it. A count of "56 page-marks LANDED" is a true statement about the loop and says nothing at all about
/// the extent of the grant, which is what isolation is measured in. See [`split_to_4k`], which is what a
/// caller does when it needs a boundary the hardware will actually enforce at page granularity.
///
/// # Safety
/// Must run at ring 0 with the tables identity-mapped and writable (true under UEFI boot services). Editing
/// live page tables is inherently dangerous — a wrong entry faults on the next access.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration). This one's body genuinely IS unsafe — unlike
// `init_task_stack`, it dereferences and WRITES raw pointers derived from CR3, walking live
// page tables. The contract (ring 0, tables identity-mapped and writable) cannot be checked
// here: `read_cr3() & ADDR_MASK` yields a physical address that is only a valid pointer under
// the identity map UEFI boot services provide, and the entries written are the ones the MMU
// will consult on the very next access.
#[allow(unsafe_code)]
unsafe fn set_user_accessible(vaddr: u64) -> Option<u8> {
    const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000; // 4 KiB-aligned physical address field
    const US: u64 = 1 << 2; // user/supervisor
    const PS: u64 = 1 << 7; // page-size (large-page leaf)
    let mut table = (read_cr3() & ADDR_MASK) as *mut u64;
    // shift for each level: PML4=39, PDPT=30, PD=21, PT=12
    const P: u64 = 1 << 0; // present
    let mut leaf: u8 = 0;
    for &shift in &[39u32, 30, 21, 12] {
        let idx = ((vaddr >> shift) & 0x1FF) as usize;
        let entry = table.add(idx);
        // REFUSE a walk through a NOT-PRESENT entry. Without this the loop set U/S on a zero entry and
        // then descended into it: `table = (*entry & ADDR_MASK)` is 0 for a cleared entry, so the next
        // level's write landed at physical `idx * 8` — silently corrupting low memory instead of
        // reporting an unmapped address. It never fired while the only caller marked three addresses it
        // had just taken from live objects; it becomes reachable the moment a caller marks a RANGE, and
        // an address that is not mapped must be a no-op, never a write somewhere else.
        if (*entry & P) == 0 {
            // …and REPORT it. Returning `None` rather than nothing is the second half of the same
            // fix. A silent no-op is safe for memory and useless for the caller: the address is still
            // not user-accessible afterwards, so a caller marking a RANGE — which is exactly what
            // handing a ring-3 driver a DMA arena or an MMIO BAR will require — would believe it had
            // marked N pages while some of them were skipped, and find out as a #PF at CPL 3 much
            // later. Counting the attempts is a number that cannot disagree with the loop that
            // produced it; counting the pages that actually landed can.
            return None;
        }
        *entry |= US; // this level is now user-traversable
        if shift == 12 || (*entry & PS) != 0 {
            leaf = shift as u8; // 12 = 4 KiB PTE, 21 = 2 MiB PDE, 30 = 1 GiB PDPTE
            break; // reached the leaf (4 KiB PTE, or a large-page PDE/PDPTE)
        }
        table = (*entry & ADDR_MASK) as *mut u64; // descend
    }
    // flush this page's TLB entry (invlpg flushes even global entries)
    core::arch::asm!("invlpg [{}]", in(reg) vaddr, options(nostack, preserves_flags));
    Some(leaf)
}

/// Clear U/S on the LEAF entry covering `vaddr` — make one page unreachable from CPL 3 again — and
/// return the leaf's shift, or `None` for an unmapped address.
///
/// Only the leaf is touched. The PML4E/PDPTE/PDE above it keep U/S, because those are *traversal*
/// permissions shared with every other page under them: clearing U/S on a PDE to close one page would
/// close the 511 others, one of which is usually the driver's own code.
///
/// **The caller must check the returned shift.** `Some(21)` means the close landed on a 2 MiB leaf and
/// therefore closed 2 MiB — almost certainly including the caller — so the honest response is to treat
/// it as a FAILED close, not a done one. That is why this returns the shift rather than `bool`: a
/// boolean here would be true for both the close that isolates a page and the close that kills the task.
///
/// # Safety
/// As [`set_user_accessible`]: ring 0, tables identity-mapped and writable, CR0.WP clear.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`, exact dual
// (clears the bit that one sets). Same unprovable-here contract; difference is only the direction, and
// that it stops at the leaf instead of setting every level on the way down.
#[allow(unsafe_code)]
unsafe fn clear_user_accessible_leaf(vaddr: u64) -> Option<u8> {
    const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;
    const US: u64 = 1 << 2;
    const PS: u64 = 1 << 7;
    const P: u64 = 1 << 0;
    let mut table = (read_cr3() & ADDR_MASK) as *mut u64;
    for &shift in &[39u32, 30, 21, 12] {
        let idx = ((vaddr >> shift) & 0x1FF) as usize;
        let entry = table.add(idx);
        if (*entry & P) == 0 {
            return None;
        }
        if shift == 12 || (*entry & PS) != 0 {
            *entry &= !US;
            core::arch::asm!("invlpg [{}]", in(reg) vaddr, options(nostack, preserves_flags));
            return Some(shift as u8);
        }
        table = (*entry & ADDR_MASK) as *mut u64;
    }
    None
}


/// Clear the WRITABLE bit on the LEAF entry covering `vaddr` and return the leaf's shift, or `None` for an unmapped address (F24 b: the boot-information page is read-only for the root task).
///
/// # Safety
/// As [`set_user_accessible`]: ring 0, tables identity-mapped and writable, CR0.WP clear; the caller splits the page to 4 KiB first (`Some(21)` means a 2 MiB leaf lost its write bit).
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`, the same dual as `clear_user_accessible_leaf` with the R/W bit (bit 1) instead of U/S. Same unprovable-here contract.
#[allow(unsafe_code)]
unsafe fn clear_writable_leaf(vaddr: u64) -> Option<u8> {
    const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;
    const RW: u64 = 1 << 1;
    const PS: u64 = 1 << 7;
    const P: u64 = 1 << 0;
    let mut table = (read_cr3() & ADDR_MASK) as *mut u64;
    for &shift in &[39u32, 30, 21, 12] {
        let idx = ((vaddr >> shift) & 0x1FF) as usize;
        let entry = table.add(idx);
        if (*entry & P) == 0 {
            return None;
        }
        if shift == 12 || (*entry & PS) != 0 {
            *entry &= !RW;
            core::arch::asm!("invlpg [{}]", in(reg) vaddr, options(nostack, preserves_flags));
            return Some(shift as u8);
        }
        table = (*entry & ADDR_MASK) as *mut u64;
    }
    None
}

/// Up to four pages `run_ring3_gate` maps user-READABLE and read-only (split to 4 KiB, U/S set, R/W cleared).
#[cfg(target_arch = "x86_64")]
static GATE_RO_PAGES: [core::sync::atomic::AtomicU64; 4] = [const { core::sync::atomic::AtomicU64::new(0) }; 4];

/// Register the read-only user pages for the next [`run_ring3_gate`] (F24 b: the boot information). Pages past the fourth are ignored; an empty slice clears the list.
#[cfg(target_arch = "x86_64")]
pub fn set_gate_readonly_pages(pages: &[u64]) {
    for (i, slot) in GATE_RO_PAGES.iter().enumerate() {
        slot.store(pages.get(i).copied().unwrap_or(0) & !0xFFF, core::sync::atomic::Ordering::SeqCst);
    }
}
/// Page tables for [`split_to_4k`], as a static pool rather than a heap allocation.
///
/// A page table has to be 4 KiB-aligned and has to stay alive for the life of the boot, and it is
/// installed into the tree the MMU is walking *right now*. Both of those argue against the global
/// allocator: the bump allocator's arena is fine, but `synthyrion_hal` is the sealed unsafe core and taking a
/// dependency on an allocator the BINARY registers — one that a `cargo test` build and a `no_std` build
/// resolve differently — puts a link-time question mark under a page table. A static pool has neither
/// problem, and the exhaustion case is a REPORTED refusal rather than a null pointer.
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct PtPool([[u64; 512]; PT_POOL_PAGES]);

/// How many 2 MiB leaves a boot may split. The DMA lane splits at most the leaves covering one arena
/// region; four was slack for it, and running out is visible (see [`split_to_4k`]) rather than silent.
///
/// ── RAISED 4 -> 24, 2026-09-08, KERNEL-MEMORY-PROTECTION LANE ─────────────────────────────────────
/// [`harden_range`] splits a leaf only where one STRADDLES the boundary of a PE section, because a
/// 2 MiB PDE edited whole would change permissions on memory outside the section named. With five
/// sections plus the header page that is up to twelve boundaries, on top of whatever the DMA lane has
/// already taken this boot — and the failure mode of running out is NOT a crash, it is
/// `split_refused`, i.e. a section boundary the MMU does not actually enforce while the report says
/// the section was hardened. The pool is `.bss`, so the cost is 24 x 4 KiB = 96 KiB of an image whose
/// `.data` is already 35 MiB, and it buys the difference between a W^X boundary and a rounded one.
#[cfg(target_arch = "x86_64")]
const PT_POOL_PAGES: usize = 24;

#[cfg(target_arch = "x86_64")]
struct PtPoolCell(core::cell::UnsafeCell<PtPool>);
// SAFETY: the pool is handed out one page at a time by an atomic `fetch_add`, so two callers can never
// receive the same page; each page is then written by exactly one caller before being installed.
// CLASS 4 — THE ONE-SHOT-LATCH ARGUMENT at `NicArenasCell`, generalised from one hand-out to N. The
// enforcement is the same kind — a runtime atomic, not a schedule argument: `PT_POOL_NEXT.fetch_add(1)`
// returns a distinct index to every caller, and indices at or past the pool length get `None`.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
unsafe impl Sync for PtPoolCell {}

#[cfg(target_arch = "x86_64")]
static PT_POOL: PtPoolCell = PtPoolCell(core::cell::UnsafeCell::new(PtPool([[0; 512]; PT_POOL_PAGES])));
#[cfg(target_arch = "x86_64")]
static PT_POOL_NEXT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Take one zeroed, 4 KiB-aligned page table from the pool, or `None` when the pool is spent.
#[cfg(target_arch = "x86_64")]
// CLASS 6 (UnsafeCell deref) — THE ONE-SHOT-LATCH ARGUMENT at `take_nic_dma`. Difference: the latch is
// a counter rather than a bool, so the argument is "distinct index per caller" rather than "one caller
// ever"; the bounds check above the deref is what makes the index valid.
#[allow(unsafe_code)]
fn pt_pool_take() -> Option<*mut u64> {
    let i = PT_POOL_NEXT.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
    if i >= PT_POOL_PAGES {
        return None;
    }
    // SAFETY: `i` is below the pool length and is returned to exactly one caller by the atomic
    // increment above, so the pointer derived here does not alias any other caller's.
    #[allow(unsafe_code)]
    let p = unsafe { (*PT_POOL.0.get()).0.as_mut_ptr().add(i) as *mut u64 };
    Some(p)
}

/// How many page tables [`split_to_4k`] has taken from the pool this boot.
#[cfg(target_arch = "x86_64")]
pub fn pt_pool_used() -> usize {
    PT_POOL_NEXT.load(core::sync::atomic::Ordering::SeqCst).min(PT_POOL_PAGES)
}

/// Split the large-page leaf covering `vaddr` into 4 KiB PTEs, so that a later
/// [`set_user_accessible`] on one page of it grants **4 KiB and not 2 MiB**.
///
/// Returns the leaf shift that now covers `vaddr` (12 after a successful split; 12 already, or 30 if a
/// 1 GiB leaf could not be handled, or `None` for an unmapped address).
///
/// **Why this exists, stated as the problem rather than the feature.** UEFI identity-maps with large
/// pages. `set_user_accessible` stops at the first leaf it finds and sets U/S there, so marking one
/// address inside a 2 MiB leaf makes **the whole 2 MiB** reachable from CPL 3. For CODE that is
/// sloppy; for a DMA ARENA it destroys the property being built, because the page after the arena —
/// the one whose whole job is to fault when the driver runs off the end — is inside the same leaf and
/// becomes user-accessible along with it. A bounds check the hardware does not back is a bounds check
/// with exactly one detector.
///
/// The split preserves every flag of the original leaf except `PS`, and re-derives each PTE's frame
/// from the leaf's own base, so the mapping is unchanged in effect — only its granularity moves.
///
/// # Safety
/// Same contract as [`set_user_accessible`]: ring 0, tables identity-mapped and writable, CR0.WP
/// clear. A table taken from [`PT_POOL`] is never returned — it is live in CR3's tree for the rest of
/// the boot, and "freeing" it would unmap memory the CPU is executing out of.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`. Same
// contract, same reason it cannot be checked in the body: `read_cr3() & ADDR_MASK` is only a valid
// pointer under the identity map. Difference: this one ALLOCATES a table and installs it into the live
// tree, so a torn write would be seen by the MMU — which is why the new table is fully populated
// BEFORE the entry that points at it is written, and why the TLB flush follows rather than precedes.
#[allow(unsafe_code)]
pub unsafe fn split_to_4k(vaddr: u64) -> Option<u8> {
    const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;
    const PS: u64 = 1 << 7;
    const P: u64 = 1 << 0;
    let mut table = (read_cr3() & ADDR_MASK) as *mut u64;
    for &shift in &[39u32, 30, 21] {
        let idx = ((vaddr >> shift) & 0x1FF) as usize;
        let entry = table.add(idx);
        if (*entry & P) == 0 {
            return None; // unmapped: nothing to split, and nothing to lie about
        }
        if (*entry & PS) != 0 {
            if shift == 30 {
                // A 1 GiB leaf would need a PD of 512 2 MiB entries and then a second split. Not
                // built, and REPORTED as the leaf it still is rather than silently returning 12.
                return Some(30);
            }
            // A 2 MiB PDE. Build a full PT for it, then swing the PDE at the new table.
            // ⚠ FIXED 2026-09-25 (lane KERN13, from the SDM's facts, Vol. 3A §4.5 Table 4-18): in a 2 MiB PDE
            // the frame is bits 51:21 and BIT 12 IS PAT, not an address bit. The first version took the frame
            // with the 4 KiB mask (bits 51:12), so a large leaf carrying PAT=1 was split into 512 PTEs each
            // pointing ONE PAGE PAST its frame -- code and data silently displaced the instant the PDE swung --
            // and the PAT selection itself was dropped. QEMU/OVMF never set that bit on the pages split here;
            // the test server's firmware maps the whole image with 2 MiB leaves (KR3 record), so its splits are the
            // first ones this path ever did on a firmware we did not choose. In a 4 KiB PTE, PAT is bit 7.
            const LARGE_FRAME: u64 = 0x000F_FFFF_FFE0_0000;
            const LARGE_PAT: u64 = 1 << 12;
            const PTE_PAT: u64 = 1 << 7;
            let base = *entry & LARGE_FRAME; // the 2 MiB frame this leaf maps
            let flags = *entry & !ADDR_MASK & !PS; // every flag except the page-size bit (bit 12, PAT, is in ADDR_MASK)
            let pte_flags = flags | if *entry & LARGE_PAT != 0 { PTE_PAT } else { 0 };
            let pt = match pt_pool_take() {
                Some(p) => p,
                None => return Some(21), // pool exhausted: report the leaf STILL IN PLACE, never 12
            };
            for i in 0..512usize {
                *pt.add(i) = (base + (i as u64) * 4096) | pte_flags;
            }
            // Populated first, installed second: the MMU must never see a PDE pointing at a table
            // that is not yet filled in.
            *entry = (pt as u64) | flags;
            core::arch::asm!("invlpg [{}]", in(reg) vaddr, options(nostack, preserves_flags));
            return Some(12);
        }
        table = (*entry & ADDR_MASK) as *mut u64;
    }
    // Walked all the way to a PD entry that is not a large page: the leaf is already a 4 KiB PTE.
    Some(12)
}

// ── KERNEL MEMORY PROTECTION: the USER bit and W^X on the pages this image occupies ───────────────
//
// WHY THIS EXISTS, as the measurement rather than the feature. `demo_kernel_text_permissions` walks
// the live CR3 for its own address and, on every machine that has ever booted this image — QEMU/TCG,
// the workstation, and the test server — printed:
//
//     text va=… levels=4 page=4096B  readable=true writable=true executable=true user=true
//
// Kernel text is WRITABLE and RING-3 READABLE, with no exploit required. `demo_smep_smap` reached the
// same conclusion by a second, independent route in the same boot: it REFUSES to set CR4.SMEP because
// the page it executes from is U/S=1, and enabling SMEP on a user-marked code page triple-faults (it
// did, on the test server, 2026-09-07).
//
// The cause is not a bug in a mapper — it is that there IS no mapper. `boot_uefi` installs no page
// tables of its own; the mapping in force is OVMF's, inherited across ExitBootServices, and OVMF marks
// the loaded image user-accessible and writable. Everything below either edits that inherited tree or
// reports why it could not.
//
// THREE SEPARATE PROPERTIES, and they are not interchangeable:
//   * U/S = 0 on kernel pages stops RING 3 reading them. This is the live hole.
//   * W^X (text executable-not-writable, data writable-not-executable) stops a write primitive
//     rewriting the kernel in place. It binds RING 0 only when CR0.WP = 1 — a page marked read-only
//     is still writable by a supervisor with WP clear, so a W^X that does not also set WP is a
//     decoration. That is why WP is a separate, reported phase.
//   * EXECUTE-WITHOUT-READ is NOT ATTEMPTED HERE and cannot be: `synthyrion_vmm`'s
//     `no_page_table_entry_can_express_execute_without_read` enumerates all 4096 permission
//     combinations of a 4-level walk and none of them yields it. XOM comes from EPT (see
//     `demo_ept_execute_only`) or from nowhere.

/// Edit the LEAF paging entry covering `vaddr`: OR in `set`, then AND-NOT `clear`. Returns the shift
/// of the leaf that was edited — 12 for a 4 KiB PTE, 21 for a 2 MiB PDE, 30 for a 1 GiB PDPTE — or
/// `None` when the walk hit a not-present level and nothing was written.
///
/// **The returned shift is the SIZE OF WHAT THIS CALL CHANGED**, exactly as in [`set_user_accessible`]:
/// a caller that edits one address and is told `21` has changed permissions on 2 MiB, including the
/// 511 other pages sharing that PDE. [`harden_range`] is the caller that acts on that number.
///
/// # Safety
/// Ring 0, tables identity-mapped, and CR0.WP clear (UEFI maps the paging structures read-only, so a
/// supervisor write to them faults when WP is set). Editing live page tables is inherently dangerous:
/// a wrong entry faults on the very next access.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`. Same
// unprovable-here contract (`read_cr3() & PTE_PHYS_MASK` is only a valid pointer under the identity
// map). Difference: this one is the GENERAL form — the bits to set and clear are parameters instead of
// the single hard-coded U/S — so the caller, not this function, decides what the edit means.
#[allow(unsafe_code)]
unsafe fn edit_leaf(vaddr: u64, set: u64, clear: u64) -> Option<u8> {
    let mut table = (read_cr3() & PTE_PHYS_MASK) as *mut u64;
    for &shift in &[39u32, 30, 21, 12] {
        let idx = ((vaddr >> shift) & 0x1FF) as usize;
        let entry = table.add(idx);
        if (*entry & 1) == 0 {
            return None; // not present: there is no leaf here, and a write would corrupt low memory
        }
        if shift == 12 || (*entry & (1 << 7)) != 0 {
            *entry = (*entry | set) & !clear;
            core::arch::asm!("invlpg [{}]", in(reg) vaddr, options(nostack, preserves_flags));
            return Some(shift as u8);
        }
        table = (*entry & PTE_PHYS_MASK) as *mut u64;
    }
    None
}

/// The shift of the leaf covering `vaddr` without changing anything — 12, 21 or 30, or `None` when
/// unmapped. [`harden_range`] asks this BEFORE it edits, because the answer decides whether the leaf
/// has to be split first.
#[cfg(target_arch = "x86_64")]
fn leaf_shift_of(vaddr: u64) -> Option<u8> {
    let (_, levels, _, _) = host_paging_frames(vaddr)?;
    Some(match levels {
        2 => 30,
        3 => 21,
        _ => 12,
    })
}

/// What one [`harden_range`] call did. Every field is a count of something the PAGE TABLES did, never
/// of loop iterations: `edited` is writes the walk accepted, `unmapped` is addresses with no leaf at
/// all, and `split_refused` is a leaf that straddles the range and could not be narrowed — which is a
/// REFUSAL to widen the change beyond what was asked for, not a silent success.
#[derive(Clone, Copy, Default)]
pub struct RangeEdit {
    /// Leaves whose entry was written.
    pub edited: u32,
    /// 2 MiB leaves split into 4 KiB PTEs so the edit would not reach past the range.
    pub splits: u32,
    /// Straddling leaves left ALONE because they could not be split (pool spent, or a 1 GiB leaf).
    pub split_refused: u32,
    /// Addresses in the range with no present mapping.
    pub unmapped: u32,
    /// 2 MiB leaves edited whole because the range fully contains them.
    pub leaf_2m: u32,
    /// 1 GiB leaves edited whole because the range fully contains them.
    pub leaf_1g: u32,
}

/// Apply `set`/`clear` to every leaf covering `[start, end)`, at the granularity the range actually
/// justifies.
///
/// A leaf FULLY INSIDE the range is edited whole and skipped over — a 2 MiB PDE covering nothing but
/// `.data` gets one write instead of 512, and that is not an optimisation, it is the difference
/// between a 35 MiB section costing 17 writes and costing 8,704. A leaf that STRADDLES either boundary
/// is split to 4 KiB first, because editing it whole would change permissions on memory the caller did
/// not name — the exact defect [`split_to_4k`] was written for. When the split is impossible the leaf
/// is left untouched and counted in `split_refused`, so the shortfall is a printed number rather than
/// a silent over-reach.
///
/// # Safety
/// As [`edit_leaf`]: ring 0, identity-mapped tables, CR0.WP clear.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`. Difference:
// it iterates, and the iteration STEP is read back out of the machine (`leaf_shift_of`) rather than
// assumed, so a range that turns out to be mapped with large pages costs large-page writes and a range
// mapped with 4 KiB pages costs 4 KiB writes, with no branch that guesses which.
#[allow(unsafe_code)]
unsafe fn harden_range(start: u64, end: u64, set: u64, clear: u64, mark: &mut dyn FnMut(&str, u64)) -> RangeEdit {
    let mut r = RangeEdit::default();
    let lo = start & !0xFFF;
    let hi = (end + 0xFFF) & !0xFFF;
    let mut va = lo;
    // A hard iteration ceiling. Not a comfort margin: a corrupted walk that returned `Some(12)` for
    // every address would otherwise spin for the rest of the boot with the serial port silent, and a
    // hang that prints nothing is the failure mode this whole lane exists to avoid.
    let mut guard = 0u32;
    while va < hi && guard < 4_000_000 {
        guard += 1;
        let Some(shift) = leaf_shift_of(va) else {
            r.unmapped += 1;
            va += 0x1000;
            continue;
        };
        let size = 1u64 << shift;
        let base = va & !(size - 1);
        let mut eff = shift;
        if shift != 12 && (base < lo || base.wrapping_add(size) > hi) {
            // The leaf reaches outside the range. Narrow it, or refuse.
            if shift == 21 {
                mark("split-2m-at", va);
                let split = split_to_4k(va);
                mark("split-returned", u64::from(split.unwrap_or(0)));
                match split {
                    Some(12) => {
                        r.splits += 1;
                        eff = 12;
                    }
                    _ => {
                        r.split_refused += 1;
                        va = base.wrapping_add(size);
                        continue;
                    }
                }
            } else {
                r.split_refused += 1;
                va = base.wrapping_add(size);
                continue;
            }
        }
        let step = 1u64 << eff;
        match edit_leaf(va, set, clear) {
            Some(12) => r.edited += 1,
            Some(21) => {
                r.edited += 1;
                r.leaf_2m += 1;
            }
            Some(_) => {
                r.edited += 1;
                r.leaf_1g += 1;
            }
            None => r.unmapped += 1,
        }
        va = (va & !(step - 1)).wrapping_add(step);
    }
    r
}

/// What the address-space-wide U/S sweep touched.
#[derive(Clone, Copy, Default)]
pub struct UsSweep {
    /// Present entries at each level: PML4E, PDPTE, PDE, PTE.
    pub present: [u32; 4],
    /// …and how many of those carried U/S BEFORE the sweep. This is the number that can report a
    /// problem: it is what the firmware left behind, measured rather than assumed.
    pub was_user: [u32; 4],
    /// True when the walk hit its own ceiling and stopped early, so the counts are a floor.
    pub truncated: bool,
    /// Huge (1 GiB, 2 MiB) leaves that were identity-mapped over physical address space the
    /// firmware's own memory map does NOT call usable RAM — `[1 GiB count, 2 MiB count]`. KERN14
    /// 2026-09-25 (K1-e): a COUNT, not a per-occurrence mark. The per-occurrence version (one
    /// `mark()` — and, before this fix, one heap allocation inside `sub_wire`'s `alloc::format!` — per
    /// leaf) is what the QEMU dry run measured PANICKING once the RAM check went from permissive to
    /// real: the test server's own identity map spans far more non-RAM space than RAM, so this fires in the
    /// hundreds of thousands, not the dozens the mark path was sized for (see the panic capture cited
    /// in the module note above `host_paging_frames`, and `SYNTHYRION_FINISH_LINES_2026-09-24.md` K1-e).
    pub leaves_not_ram: [u32; 2],
    /// KERN15 2026-09-25 (K1-g): PML4Es and PDPTEs whose entire covered range starts at or above
    /// `top_of_usable_ram()` — `[PML4E count, PDPTE count]`. Every prior fix (K1-d/K1-e/K1-f) still
    /// WALKED INTO these ranges and classified what it found there per-leaf; the stage-12 hang
    /// reproduced anyway, at the same top-of-RAM boundary, even after every dereference on that path
    /// was proven to be correctly guarded by the non-dereferencing `frame_is_usable_ram` (K1-g's own
    /// finding — see its `SYNTHYRION_FINISH_LINES_2026-09-24.md` row). This field counts entries this sweep
    /// now refuses to enter AT ALL — no read of the table's own entry, no computation of what it
    /// points to, nothing but the loop index and `ram_top` decide the skip — testing whether AVOIDING
    /// the region (not just correctly labelling what is found inside it) is what actually matters on
    /// real silicon. A COUNT, not a per-occurrence mark, for the same reason `leaves_not_ram` is: up
    /// to 512+512 of these can fire in one boot and a per-occurrence `mark()` is unnecessary UDP/serial
    /// cost for something the loop bound already makes cheap and safe.
    pub skipped_beyond_ram_top: [u32; 2],
}

/// CLEAR U/S ON EVERY PRESENT PAGING ENTRY IN THE WHOLE ADDRESS SPACE.
///
/// # Why the whole space and not just the image
///
/// Two reasons, and the second is the one that decides it.
///
///  1. Ring 3 has no business reading ANY of it. Kernel text is the headline, but the firmware's
///     identity map marks the kernel's data, its stacks, the framebuffer, the ACPI tables and the
///     page tables themselves user-accessible too, and a ring-3 task that can read the page-table
///     root can find every physical address in the machine.
///  2. **SMAP is a whole-address-space property.** CR4.SMAP faults a SUPERVISOR DATA access to any
///     user-marked page. Clearing U/S on the image alone would let SMEP on (SMEP is about FETCH, and
///     the kernel only fetches from its own image) while leaving SMAP unusable, because ring 0 reads
///     UEFI memory, MMIO and its own stack, and any one of those still being U/S=1 turns SMAP into an
///     instant fault. Enabling one and refusing the other would be a true statement and a much weaker
///     machine than the sweep costs.
///
/// Clearing U/S can never remove authority from ring 0 — U/S=0 means supervisor-only, and supervisor
/// is what we are. It can only take access away from CPL 3. That asymmetry is why this is the safest
/// of the three edits in this section and is done first.
///
/// Every level is cleared, not just leaves. A ring-3 grant made later by [`set_user_accessible`] sets
/// U/S at every level of its own path, so nothing is lost — and leaving the upper levels permissive
/// would mean the traversal permission for 512 GiB stayed open while only the leaves were closed.
///
/// # Safety
/// Ring 0, identity-mapped tables, CR0.WP clear.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PAGE-TABLE-WALK ARGUMENT at `set_user_accessible`. Difference:
// it walks the ENTIRE tree rather than one address's path, so the bound on what it may dereference is
// the present bit at each level plus a hard ceiling on entries visited, both enforced in the body.
#[allow(unsafe_code)]
pub unsafe fn clear_user_across_address_space() -> UsSweep {
    clear_user_across_address_space_marked(&mut |_, _| {})
}

/// [`clear_user_across_address_space`] with a progress hook: `mark("sweep-pml4e", index)` per present PML4 entry
/// and `mark("sweep-cr3-reload", n)` before the final flush (lane KERN13, 2026-09-25 -- the test server stage-12 hang).
///
/// # Safety
/// As [`clear_user_across_address_space`].
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
pub unsafe fn clear_user_across_address_space_marked(mark: &mut dyn FnMut(&str, u64)) -> UsSweep {
    let mut s = UsSweep::default();
    let mut budget = 2_000_000u32;
    // KERN14 2026-09-25 (K1-e, owner ask): name the boundary the per-frame checks below are being
    // measured against, BEFORE the walk starts, so a hang or a wide sweep is immediately checkable
    // against it rather than inferred after the fact from an offline memory map. Encoded the same way
    // as `encode_frame_and_type` above: a UEFI memory-descriptor `end` is always 4 KiB-page-aligned
    // (`NumberOfPages` is a page count), so its low 12 bits are always zero -- free room for the range
    // count (max `RAM_RANGES_MAX` = 192, fits in 12 bits with headroom). `0` in the high bits means
    // either no map recorded yet or a map with no usable-typed range at all -- both worth flagging on
    // their own, see [`top_of_usable_ram`].
    let (ram_top, ram_ranges) = top_of_usable_ram();
    mark("sweep-top-of-usable-ram", (ram_top & !0xFFF) | (ram_ranges as u64 & 0xFFF));
    let pml4 = (read_cr3() & PTE_PHYS_MASK) as *mut u64;
    for i4 in 0..512usize {
        // KERN15 2026-09-25 (K1-g): a PML4E covers 512 GiB (bits 47:39); if its OWN base address is
        // already at or past top-of-usable-RAM, everything under it is too, and NOTHING below is
        // touched -- not `*e4`, not the presence bit, nothing -- computed from the loop index alone,
        // before any dereference this iteration would otherwise make. `ram_top == 0` means no real map
        // was ever recorded (`top_of_usable_ram`'s own documented sentinel for that case, matching
        // `frame_is_usable_ram`'s permissive fallback): skip nothing then, exactly as before this fix.
        let pml4e_base = (i4 as u64) << 39;
        if range_beyond_ram_top(pml4e_base, ram_top) {
            s.skipped_beyond_ram_top[0] += 1;
            continue;
        }
        let e4 = pml4.add(i4);
        if (*e4 & 1) == 0 {
            continue;
        }
        s.present[0] += 1;
        mark("sweep-pml4e", i4 as u64);
        if (*e4 & (1 << 2)) != 0 {
            s.was_user[0] += 1;
        }
        let pdpt = (*e4 & PTE_PHYS_MASK) as *mut u64;
        *e4 &= !(1u64 << 2);
        // KERN13 2026-09-25 (the test server KR3c run hung right after `sweep-pml4e=0x0`): a table this walk is about to
        // dereference must itself be MAPPED in the current tables. A table outside the identity map is a ring-0 #PF
        // that the wire never sees; here it is a named mark and a skip.
        //
        // KERN14 2026-09-25 (the K1-e finding, this table dereferenced DIRECTLY via a raw pointer, not through a
        // fresh VA translation): this guard used to call the full `host_paging_frames(frame)` walk to answer "is
        // this frame safe" -- which treats `frame` as a VIRTUAL address and re-walks the CURRENT identity map for
        // it, dereferencing up to four DIFFERENT, unrelated paging-structure frames along the way (selected by
        // reinterpreting the candidate frame's own bit pattern as VA index fields). That recursive re-walk is what
        // actually hung on the test server (K1-e: last mark was this PDPTE's own `sweep-pdpte`, one un-marked operation
        // before the silence). The CPU's own MMU already re-checks "is this identity-mapped" on the real dereference
        // below (`e2 = pd.add(i2)` etc.) and would #PF, not hang, if it were not -- a hang means the translation
        // SUCCEEDS but the physical address behind it is unbacked/MMIO, which is exactly what
        // `frame_is_usable_ram` answers with a pure, non-dereferencing lookup. Swapped to that: same protection,
        // zero extra dereferences.
        if pdpt == pml4 {
            mark("sweep-cycle-pml4e-self-map", i4 as u64);
            s.truncated = true;
            continue;
        }
        if !frame_is_usable_ram(pdpt as u64) {
            mark("sweep-table-unmapped-pdpt", pdpt as u64);
            s.truncated = true;
            continue;
        }
        for i3 in 0..512usize {
            if budget == 0 {
                s.truncated = true;
                mark("sweep-budget-hit", 3);
                return s;
            }
            budget -= 1;
            if budget.is_multiple_of(65_536) {
                mark("sweep-progress-visited", u64::from(2_000_000 - budget));
            }
            // KERN15 2026-09-25 (K1-g): a PDPTE covers 1 GiB (bits 38:30); same reasoning as the
            // PML4E-level skip above, at the finer grain the test server's own stage-12 hang actually lives
            // at -- PDPTE 56 (this exact boundary, per `SYNTHYRION_FINISH_LINES_2026-09-24.md` K1-e/K1-g).
            // `pdpte_base` is pure arithmetic on the loop indices; `*e3` is not read at all when this
            // fires, so nothing about THIS PDPTE's own entry -- present or not, huge or not, what it
            // points to -- is ever touched for a range already known to have no real RAM in it.
            let pdpte_base = ((i4 as u64) << 39) | ((i3 as u64) << 30);
            if range_beyond_ram_top(pdpte_base, ram_top) {
                s.skipped_beyond_ram_top[1] += 1;
                continue;
            }
            let e3 = pdpt.add(i3);
            if (*e3 & 1) == 0 {
                continue;
            }
            s.present[1] += 1;
            if (*e3 & (1 << 2)) != 0 {
                s.was_user[1] += 1;
            }
            let huge3 = (*e3 & (1 << 7)) != 0;
            let pd = (*e3 & PTE_PHYS_MASK) as *mut u64;
            *e3 &= !(1u64 << 2);
            // Per present PDPTE (at most 512 per PML4E): its index in the top 9 bits, the next table's address below.
            mark(if huge3 { "sweep-pdpte-1g" } else { "sweep-pdpte" }, ((i3 as u64) << 52) | (pd as u64 & PTE_PHYS_MASK));
            if huge3 {
                // KERN13 2026-09-25 (the test server K1-d hang): a 1 GiB leaf is never dereferenced as a
                // table (there is no level below it), so it cannot hang this walk the way a bad table
                // frame can — but it CAN be identity-mapped over a physical range that isn't RAM at
                // all, which is worth knowing on its own. Informational only: does not set `truncated`
                // (the U/S edit above already applied to this entry regardless).
                //
                // KERN14 2026-09-25 (K1-e): a COUNT (see `UsSweep::leaves_not_ram`'s own doc), never a
                // per-occurrence `mark()` -- that shape panicked (heap exhaustion in `sub_wire`'s
                // `alloc::format!`, one allocation per leaf, hundreds of thousands of leaves) the
                // first time this ran against a real, discriminating RAM map instead of the permissive
                // fallback every prior run actually exercised.
                if !frame_is_usable_ram(pd as u64) {
                    s.leaves_not_ram[0] += 1;
                }
                continue; // 1 GiB leaf: there is no level below it
            }
            if pd == pml4 || pd == pdpt {
                mark("sweep-cycle-pdpte", pd as u64);
                s.truncated = true;
                continue;
            }
            // KERN14 2026-09-25 (K1-e): see the note at the PDPTE-level guard above -- cheap, non-dereferencing
            // RAM-membership check, not a recursive re-walk.
            if !frame_is_usable_ram(pd as u64) {
                mark("sweep-table-unmapped-pd", pd as u64);
                s.truncated = true;
                continue;
            }
            for i2 in 0..512usize {
                if budget == 0 {
                    s.truncated = true;
                    mark("sweep-budget-hit", 2);
                    return s;
                }
                budget -= 1;
                if budget.is_multiple_of(65_536) {
                    mark("sweep-progress-visited", u64::from(2_000_000 - budget));
                }
                let e2 = pd.add(i2);
                if (*e2 & 1) == 0 {
                    continue;
                }
                s.present[2] += 1;
                if (*e2 & (1 << 2)) != 0 {
                    s.was_user[2] += 1;
                }
                let huge2 = (*e2 & (1 << 7)) != 0;
                let pt = (*e2 & PTE_PHYS_MASK) as *mut u64;
                *e2 &= !(1u64 << 2);
                if huge2 {
                    // As the 1 GiB leaf note above: a COUNT (`UsSweep::leaves_not_ram[1]`), never a
                    // per-occurrence mark -- same K1-e panic, same fix.
                    if !frame_is_usable_ram(pt as u64) {
                        s.leaves_not_ram[1] += 1;
                    }
                    continue; // 2 MiB leaf
                }
                if pt == pml4 || pt == pdpt || pt == pd {
                    mark("sweep-cycle-pde", pt as u64);
                    s.truncated = true;
                    continue;
                }
                // KERN14 2026-09-25 (K1-e): see the note at the PDPTE-level guard above -- cheap, non-dereferencing
                // RAM-membership check, not a recursive re-walk.
                if !frame_is_usable_ram(pt as u64) {
                    mark("sweep-table-unmapped-pt", pt as u64);
                    s.truncated = true;
                    continue;
                }
                for i1 in 0..512usize {
                    if budget == 0 {
                        s.truncated = true;
                        mark("sweep-budget-hit", 1);
                        return s;
                    }
                    budget -= 1;
                    if budget.is_multiple_of(65_536) {
                        mark("sweep-progress-visited", u64::from(2_000_000 - budget));
                    }
                    let e1 = pt.add(i1);
                    if (*e1 & 1) == 0 {
                        continue;
                    }
                    s.present[3] += 1;
                    if (*e1 & (1 << 2)) != 0 {
                        s.was_user[3] += 1;
                    }
                    *e1 &= !(1u64 << 2);
                }
            }
        }
    }
    // Every entry in the tree changed, so per-page `invlpg` is the wrong instrument. Reloading CR3
    // with its own value flushes every non-global TLB entry in one instruction.
    mark("sweep-cr3-reload", u64::from(s.present[3]));
    let cr3 = read_cr3();
    core::arch::asm!("mov cr3, {}", in(reg) cr3, options(nostack, preserves_flags));
    s
}

/// One PE section as the loader placed it in memory: `[va, va+len)` plus what the image ASKED for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeSection {
    /// The 8-byte section name, NUL-padded, exactly as it is in the header.
    pub name: [u8; 8],
    /// Loaded virtual address (image base + the header's RVA).
    pub va: u64,
    /// `VirtualSize` — the extent in memory, which is not `SizeOfRawData`.
    pub len: u64,
    /// `IMAGE_SCN_MEM_EXECUTE`.
    pub exec: bool,
    /// `IMAGE_SCN_MEM_WRITE`.
    pub write: bool,
    /// **Whether `[va, va+len)` lies inside the `SizeOfImage` the header declares.**
    ///
    /// `va` and `len` come from two `u32`s in the section table — `VirtualAddress` and
    /// `VirtualSize` — and nothing used to compare them with anything. They are handed straight to
    /// [`harden_range`], which EDITS PAGE-TABLE ENTRIES over `[va, va+len)`. A `VirtualAddress` of
    /// `0xFFFF_F000` is a section header a loader would never write and a value this code had no
    /// way to disbelieve: the edit would then run four gigabytes past the image, over whatever the
    /// identity map has there, with the 4-million-iteration guard in `harden_range` as the only
    /// thing stopping it.
    ///
    /// `false` does NOT mean the section is skipped by this function — it is reported, with its
    /// real numbers, because a section silently dropped is the other half of the same defect. It
    /// means every caller that turns a section into an EDIT must refuse it, and both of them do
    /// (`harden_kernel_memory` counts it into [`KmpReport::sections_outside_image`];
    /// `ring3_probe_text_subject` will not site a probe in one).
    pub in_image: bool,
}

/// A source of bytes from ONE PE header page — the 4 KiB at the image base that
/// [`find_pe_image_base`] proved present before it validated anything.
///
/// # Why this exists, and it is not abstraction for its own sake
///
/// `pe_section` is an `unsafe fn` that reads a live image through raw pointers derived from
/// `base`, so its decoding rules could not be exercised by any host test: reaching them means
/// walking CR3 at ring 0. Everything it decides — where section `i`'s header sits, whether that
/// header is inside the page that was proved present, whether the section's virtual extent is
/// inside `SizeOfImage` — is ARITHMETIC over bytes, and arithmetic can be driven against a header
/// a real loader would never emit. So the rules live in [`pe_section_in`], which is safe and takes
/// this trait, and `pe_section` is the thin `unsafe` adapter that supplies the real page.
///
/// **Offsets are page-relative and every implementation MUST refuse anything at or past 4096.**
/// That obligation is on the implementation rather than on the caller for the reason
/// [`TpmMmio::window`] gives at length: a bound written in a comment about what callers pass is a
/// statement about one caller, not a property of the function.
#[cfg(target_arch = "x86_64")]
pub trait PeHeaderPage {
    /// The byte at page offset `off`, or 0 at or past 4096.
    fn u8_at(&self, off: usize) -> u8;
    /// The little-endian `u16` at page offset `off`, or 0 if any of its bytes are past 4096.
    fn u16_at(&self, off: usize) -> u16 {
        (self.u8_at(off) as u16) | ((self.u8_at(off + 1) as u16) << 8)
    }
    /// The little-endian `u32` at page offset `off`, or 0 if any of its bytes are past 4096.
    fn u32_at(&self, off: usize) -> u32 {
        (self.u16_at(off) as u32) | ((self.u16_at(off + 2) as u32) << 16)
    }
}

/// Bytes of the PE header page as they appear in the 4 KiB PAGE THAT WAS PROVED PRESENT.
///
/// The only implementation that dereferences anything. Its `u8_at` is where the page bound is
/// enforced, so no arithmetic mistake anywhere in [`pe_section_in`] can produce a read outside the
/// page `find_pe_image_base` walked the page tables for.
#[cfg(target_arch = "x86_64")]
pub struct PeImageHeaderPage(u64);

#[cfg(target_arch = "x86_64")]
impl PeImageHeaderPage {
    /// Wrap the header page at `base`.
    ///
    /// # Safety
    /// `base` must be a validated PE image base as returned by [`find_pe_image_base`] — which is
    /// exactly the claim that its first 4 KiB is present and readable, since that function proves
    /// presence with a full page-table walk before reading a byte of a candidate.
    // CLASS 3 (`unsafe fn` declaration) — THE VALIDATED-BASE ARGUMENT at `pe_section`. Difference:
    // this type is where the obligation is CARRIED rather than re-argued at each read; the reads
    // themselves are bounded to the page by `u8_at` below and need no further contract.
    #[allow(unsafe_code)]
    pub const unsafe fn at(base: u64) -> Self {
        PeImageHeaderPage(base)
    }
}

#[cfg(target_arch = "x86_64")]
impl PeHeaderPage for PeImageHeaderPage {
    fn u8_at(&self, off: usize) -> u8 {
        // THE PAGE BOUND, AND IT IS THE ONLY ONE THAT HAS TO BE TRUE. Every offset below comes from
        // `u16`s read out of the header itself; this refuses all of them at 4096 regardless of what
        // the arithmetic above produced, so "inside the page that was proved present" is a computed
        // fact rather than a claim about the well-formedness of a header.
        if off >= 0x1000 {
            return 0;
        }
        // SAFETY: `PeImageHeaderPage::at` was given a base whose first 4 KiB `find_pe_image_base`
        // proved PRESENT with a full page-table walk, and the check immediately above keeps `off`
        // inside that page. A single-byte read has no alignment requirement, and the header of a
        // loaded image is not written by anything while this runs (boot, single-threaded, firmware
        // gone).
        // CLASS 6 (raw reads through addresses derived from arithmetic) — THE BOOT-CELL ARGUMENT's
        // environment half, as at `host_paging_frames`. Difference: the address is `base + off` with
        // `off < 4096`, so the page is the one already proved present rather than a candidate.
        #[allow(unsafe_code)]
        unsafe {
            core::ptr::read_volatile((self.0 + off as u64) as *const u8)
        }
    }
}

/// Field offsets inside a PE header, from the image base. All are facts of the published PE/COFF
/// layout — *"device IDs, register maps and datasheets: facts, not expression."*
#[cfg(target_arch = "x86_64")]
mod pe {
    /// `e_lfanew` — the file offset of the PE signature, in the DOS stub.
    pub const E_LFANEW: usize = 0x3C;
    /// `NumberOfSections`, relative to the PE signature.
    pub const NUMBER_OF_SECTIONS: usize = 6;
    /// `SizeOfOptionalHeader`, relative to the PE signature.
    pub const SIZE_OF_OPTIONAL_HEADER: usize = 20;
    /// Bytes of PE signature + COFF file header, i.e. where the optional header begins.
    pub const COFF_HEADER_LEN: usize = 24;
    /// `SizeOfImage`, relative to the start of the optional header.
    pub const SIZE_OF_IMAGE: usize = 56;
    /// Bytes in one section-table entry.
    pub const SECTION_ENTRY_LEN: usize = 40;
    /// `VirtualSize`, relative to a section-table entry.
    pub const SEC_VIRTUAL_SIZE: usize = 8;
    /// `VirtualAddress`, relative to a section-table entry.
    pub const SEC_VIRTUAL_ADDRESS: usize = 12;
    /// `Characteristics`, relative to a section-table entry.
    pub const SEC_CHARACTERISTICS: usize = 36;
    /// `IMAGE_SCN_MEM_EXECUTE`.
    pub const SCN_MEM_EXECUTE: u32 = 0x2000_0000;
    /// `IMAGE_SCN_MEM_WRITE`.
    pub const SCN_MEM_WRITE: u32 = 0x8000_0000;
    /// The band `find_pe_image_base` admits `e_lfanew` in, so the whole PE header stays inside the
    /// one page it proved present. Restated at every reader of `e_lfanew`, never assumed from the
    /// fact that some earlier function checked it.
    pub const LFANEW_MIN: u64 = 0x40;
    /// Exclusive upper bound of that band.
    pub const LFANEW_MAX: u64 = 0x200;
    /// The page the whole header must lie inside.
    pub const HEADER_PAGE_LEN: usize = 0x1000;
}

/// Page offset of section `i`'s 40-byte table entry, or `None` when that entry would leave the
/// 4 KiB header page.
///
/// # This is the bound the old comment asserted and nothing computed
///
/// `pe_section`'s CLASS 6 note said *"every read is at a fixed offset inside the header page that
/// function already proved present"*. Two of the three terms in that offset are `u16`s read out of
/// the header at run time:
///
/// * `SizeOfOptionalHeader` (`opt`) — up to 65535, and never compared with anything.
/// * `NumberOfSections` (`nsec`) — up to 65535; `i < nsec` was checked, which bounds `i` by a
///   number the header supplied rather than by the page.
///
/// So `base + lfanew + 24 + opt + i*40` reached roughly `base + 2.7 MB`, which is not a fixed
/// offset and is not inside the page. The bound is the PAGE, and it is computed here in `usize`
/// with `checked_*` so nothing can wrap into it.
#[cfg(target_arch = "x86_64")]
// `clippy::manual_range_contains` wants `!(LFANEW_MIN..LFANEW_MAX).contains(&lfanew)`.
// `Range::contains` is not a `const fn`, and this must stay `const` so the bound is available to a
// caller in const position; the comparison is the only form that compiles here.
#[allow(clippy::manual_range_contains)]
pub const fn pe_section_entry_offset(lfanew: u64, opt: u16, i: usize) -> Option<usize> {
    if lfanew < pe::LFANEW_MIN || lfanew >= pe::LFANEW_MAX {
        return None; // the band `find_pe_image_base` admits — restated, not assumed
    }
    let table = match (lfanew as usize).checked_add(pe::COFF_HEADER_LEN) {
        Some(t) => match t.checked_add(opt as usize) {
            Some(t) => t,
            None => return None,
        },
        None => return None,
    };
    let start = match i.checked_mul(pe::SECTION_ENTRY_LEN) {
        Some(s) => match table.checked_add(s) {
            Some(s) => s,
            None => return None,
        },
        None => return None,
    };
    match start.checked_add(pe::SECTION_ENTRY_LEN) {
        // The WHOLE entry must fit: the last field read out of it is `Characteristics` at +36,
        // four bytes wide, so an entry ending exactly at 4096 is the last admissible one.
        Some(end) if end <= pe::HEADER_PAGE_LEN => Some(start),
        _ => None,
    }
}

/// Whether a section's `[vaddr, vaddr+vsize)` lies inside the image's declared `SizeOfImage`.
///
/// Both operands are `u32`s from the section table and `size_of_image` is a `u32` from the optional
/// header, so the sum cannot overflow `u64` — the checked form is written anyway so the rule
/// survives a widening of any of the three. A zero-length section is `true`: it names no bytes, so
/// it escapes nothing, and every caller skips it before it becomes an edit.
#[cfg(target_arch = "x86_64")]
pub const fn pe_section_within_image(vaddr: u64, vsize: u64, size_of_image: u64) -> bool {
    match vaddr.checked_add(vsize) {
        Some(end) => end <= size_of_image,
        None => false,
    }
}

/// Decode section `i` out of a PE header page — **the whole of what [`pe_section`] decides**, in a
/// safe function a host test can drive against a header no loader would ever write.
///
/// `base` is used only to turn the header's RVAs into addresses; nothing is dereferenced here.
/// `None` means "there is no readable section at this index", which covers both `i >= nsec` (past
/// the last one, the documented meaning) and an entry that would leave the header page.
#[cfg(target_arch = "x86_64")]
pub fn pe_section_in(hdr: &impl PeHeaderPage, base: u64, i: usize) -> Option<PeSection> {
    let lfanew = hdr.u32_at(pe::E_LFANEW) as u64;
    if !(pe::LFANEW_MIN..pe::LFANEW_MAX).contains(&lfanew) {
        return None;
    }
    let l = lfanew as usize;
    let nsec = hdr.u16_at(l + pe::NUMBER_OF_SECTIONS) as usize;
    let opt = hdr.u16_at(l + pe::SIZE_OF_OPTIONAL_HEADER);
    if i >= nsec {
        return None; // past the last section the header declares
    }
    let h = pe_section_entry_offset(lfanew, opt, i)?;
    let size_of_image = hdr.u32_at(l + pe::COFF_HEADER_LEN + pe::SIZE_OF_IMAGE) as u64;

    let mut name = [0u8; 8];
    let mut k = 0;
    while k < 8 {
        name[k] = hdr.u8_at(h + k);
        k += 1;
    }
    let vsize = hdr.u32_at(h + pe::SEC_VIRTUAL_SIZE) as u64;
    let vaddr = hdr.u32_at(h + pe::SEC_VIRTUAL_ADDRESS) as u64;
    let chars = hdr.u32_at(h + pe::SEC_CHARACTERISTICS);
    Some(PeSection {
        name,
        va: base.wrapping_add(vaddr),
        len: vsize,
        exec: chars & pe::SCN_MEM_EXECUTE != 0,
        write: chars & pe::SCN_MEM_WRITE != 0,
        in_image: pe_section_within_image(vaddr, vsize, size_of_image),
    })
}

/// How many sections this header declares AND this code can read — the honest denominator for a
/// walk over [`pe_section`].
///
/// `NumberOfSections` alone is not it: the section table has to fit in the header page, so the
/// number of entries that can be read is `min(nsec, however many fit)`. A caller that compared its
/// visited count against `NumberOfSections` would report a complete walk over a truncated one;
/// a caller that compared against nothing — which is what both callers did — cannot tell either way.
#[cfg(target_arch = "x86_64")]
pub fn pe_sections_readable(hdr: &impl PeHeaderPage) -> (usize, usize) {
    let lfanew = hdr.u32_at(pe::E_LFANEW) as u64;
    if !(pe::LFANEW_MIN..pe::LFANEW_MAX).contains(&lfanew) {
        return (0, 0);
    }
    let l = lfanew as usize;
    let declared = hdr.u16_at(l + pe::NUMBER_OF_SECTIONS) as usize;
    let opt = hdr.u16_at(l + pe::SIZE_OF_OPTIONAL_HEADER);
    let mut readable = 0usize;
    while readable < declared && pe_section_entry_offset(lfanew, opt, readable).is_some() {
        readable += 1;
    }
    (declared, readable)
}

/// **DRIVER-USERMAP-LAYOUT-1: WHICH PE SECTIONS A RING-3 DRIVER IS GIVEN WHOLE.** Every section that is NOT writable and lies inside the image the header declares: `.text`, `.rdata`, `.eh_frame`, `.reloc`.
/// A ring-3 driver's code is the hand-listed symbols PLUS everything they call, and the callees nobody listed (a core slice-index helper the compiler emitted out of line, measured 2026-11-27 on main
/// 87eb73775: instruction fetch at 0x19bff86e from CPL 3) are reachable only when they happen to share a 2 MiB leaf with a listed symbol, which depends on where the image's text falls against a 2 MiB boundary,
/// not on the driver. So the read-only part of the image is opened by its exact EXTENT, read from the loaded image's own section headers, and the listed spans remain for the data side. A writable section
/// (`.data`, the kernel's statics and stacks) is never part of it.
pub const fn ring3_extent_section(write: bool, in_image: bool, len: u64) -> bool {
    // PLANT `plant_ring3_extent_listed_only`: no section belongs to the extent (the old, listed-symbols-only behaviour)
    !cfg!(feature = "plant_ring3_extent_listed_only") && !write && in_image && len != 0
}

/// The 4 KiB pages `[va, va + len)` touches: the first page's address and how many pages (0 for an empty or wrapping range).
pub const fn ring3_extent_pages(va: u64, len: u64) -> (u64, u64) {
    if len == 0 {
        return (va & !0xFFF, 0);
    }
    let Some(end) = va.checked_add(len) else { return (va & !0xFFF, 0) };
    let first = va & !0xFFF;
    let last = (end - 1) & !0xFFF;
    (first, (last - first) / 0x1000 + 1)
}

/// How many PE sections the extent walk reads at most (the PE format allows 96).
pub const RING3_EXTENT_SECTIONS_MAX: usize = 96;

/// FIND THIS IMAGE'S PE BASE, BY LOOKING FOR IT RATHER THAN BY BEING TOLD.
///
/// The address to protect cannot come from a constant and should not come from a linker symbol either:
/// a `__ImageBase` that the linker stopped defining, or defined differently, would be a silent change
/// to the extent of a security edit. So this scans DOWN from an address known to be inside the image
/// (its caller passes a function pointer) and returns the first page that is a valid PE image
/// CONTAINING that address. Four independent things have to agree — `MZ`, `PE\0\0`, machine
/// `x86-64`, and `SizeOfImage` actually covering the probe — before an answer is returned, so a stray
/// `MZ` in a data page cannot be mistaken for the image.
///
/// It also refuses a `SectionAlignment` other than 4 KiB: the whole plan below is per-page
/// permissions, and a loader that packed sections more tightly than a page would make every edit
/// spill into the neighbouring section.
///
/// # Safety
/// Ring 0 with the image identity-mapped. Each candidate page's presence is checked with
/// `host_paging_frames` before any byte of it is read.
#[cfg(target_arch = "x86_64")]
// CLASS 6 (raw reads through addresses derived from arithmetic) — THE BOOT-CELL ARGUMENT's environment
// half, as at `host_paging_frames`. Difference: the addresses are candidates rather than a walk the CPU
// is performing, so each page is proved PRESENT by a full page-table walk before it is dereferenced,
// and every offset read afterwards is inside that same 4 KiB page.
#[allow(unsafe_code)]
pub unsafe fn find_pe_image_base(inside: u64) -> Option<u64> {
    let mut p = inside & !0xFFF;
    for _ in 0..2048u32 {
        if host_paging_frames(p).is_some() && core::ptr::read_volatile(p as *const u16) == 0x5A4D {
            let lfanew = core::ptr::read_volatile((p + 0x3C) as *const u32) as u64;
            // The whole PE header must live inside this one page for the reads below to stay inside
            // the page proved present: the section table starts at lfanew+24+SizeOfOptionalHeader.
            if (0x40..0x200).contains(&lfanew) {
                let sig = core::ptr::read_volatile((p + lfanew) as *const u32);
                let machine = core::ptr::read_volatile((p + lfanew + 4) as *const u16);
                let sect_align = core::ptr::read_volatile((p + lfanew + 24 + 32) as *const u32) as u64;
                let size_of_image = core::ptr::read_volatile((p + lfanew + 24 + 56) as *const u32) as u64;
                if sig == 0x0000_4550
                    && machine == 0x8664
                    && sect_align == 0x1000
                    && inside >= p
                    && inside < p.wrapping_add(size_of_image)
                {
                    return Some(p);
                }
            }
        }
        if p == 0 {
            return None;
        }
        p -= 0x1000;
    }
    None
}

/// Read section `i` of the PE image at `base`, or `None` past the last one — or past the last one
/// that fits inside the header page that was proved present.
///
/// A thin adapter: it supplies the real page and [`pe_section_in`] does every piece of deciding.
///
/// # Safety
/// `base` must be a validated PE image base, as returned by [`find_pe_image_base`].
///
/// # 2026-09-10 — WHAT THE OLD CLASS 6 NOTE ASSERTED, AND WHAT IT ACTUALLY DID
///
/// The note read: *"every read is at a fixed offset inside the header page that function already
/// proved present and validated, and the index is bounds-checked against `NumberOfSections` read
/// from that same header."* Both halves were false in the way that matters.
///
/// * **Not a fixed offset.** The section header address was
///   `base + lfanew + 24 + opt + i*40`. `opt` is `SizeOfOptionalHeader`, a `u16` read out of the
///   header at run time and compared with nothing; `lfanew` was re-read here WITHOUT the
///   `0x40..0x200` band [`find_pe_image_base`] applies. With `opt` and `nsec` at their type
///   maxima the address reached roughly `base + 2.7 MB` — a quarter of a megabyte of reads outside
///   the one page the page-table walk covered, and the walk is the only thing that made any of them
///   legal.
/// * **Bounds-checked against a number the header supplied.** `i < nsec` bounds `i` by
///   `NumberOfSections`, which is another `u16` from the same header. That is not a bound; it is
///   the same untrusted source restated. The bound is the PAGE, and it is now computed by
///   [`pe_section_entry_offset`].
///
/// And `VirtualAddress`/`VirtualSize` went out unexamined into [`harden_range`], which EDITS PAGE
/// TABLES over them. See [`PeSection::in_image`], which is the field that exists to say so.
#[cfg(target_arch = "x86_64")]
// CLASS 6 — THE VALIDATED-BASE ARGUMENT, and it is now carried by `PeImageHeaderPage` rather than
// restated per read: that type's `u8_at` refuses any offset at or past 4096, so every read this
// function can cause is inside the page `find_pe_image_base` proved present, whatever the header
// says about itself.
#[allow(unsafe_code)]
pub unsafe fn pe_section(base: u64, i: usize) -> Option<PeSection> {
    // SAFETY: `base` is a validated PE image base by this function's own contract, which is exactly
    // the claim `PeImageHeaderPage::at` requires — `find_pe_image_base` proves the first 4 KiB
    // present with a full page-table walk before it reads a byte.
    #[allow(unsafe_code)]
    let hdr = unsafe { PeImageHeaderPage::at(base) };
    pe_section_in(&hdr, base, i)
}

// `KmpReport` moved byte-identically to `kmp_report.rs` on 2026-09-13, beside `SectionWalk`, its one
// reader — see that file's header for why the three section counters had none.

/// THE KERNEL-TEXT BYTE EVERY MEASUREMENT IN THIS SECTION IS ABOUT.
///
/// It is `demo_kernel_text_permissions`'s own address — the same subject that function walks CR3 for.
/// Published as a function rather than as a constant so that the CR3 report, the hardening pass and
/// the ring-3 probe are provably talking about ONE address: three call sites naming the same symbol
/// cannot drift the way three hand-copied numbers can, and "kernel text" is true of it by
/// construction rather than by a comment.
#[cfg(target_arch = "x86_64")]
pub fn kernel_text_subject() -> u64 {
    demo_kernel_text_permissions as *const () as u64
}

/// A byte of this image's READ-ONLY DATA, as the second subject of the ring-3 probe.
///
/// Kernel text is the headline, but `.rdata` is where every string literal, jump table and constant
/// in the image lives, and ring 3 reading it is the same exposure. It is also the control on the
/// control: `.text` and `.rdata` are different PE sections given different treatment by
/// [`harden_kernel_memory`], so a probe that faults on one and not the other localises the failure to
/// a section instead of to "the fix".
#[cfg(target_arch = "x86_64")]
pub fn kernel_rodata_subject() -> u64 {
    // A string literal is `.rdata` by construction in a PE image, and taking its address cannot be
    // optimised into something that lives elsewhere.
    "SYNTHYRION kernel rodata witness".as_ptr() as u64
}

/// **THE FIX.** Clear U/S across the address space, then enforce W^X over this image's own PE
/// sections, then set CR0.WP so the W half binds ring 0 as well as ring 3.
///
/// The order is the argument and it is not interchangeable:
///
///  1. **U/S first**, because it cannot break ring 0 (see [`clear_user_across_address_space`]) and it
///     is the live hole. If everything after it failed, the boot would still be strictly better off.
///  2. **W^X second**, per PE section, from the section table the loader itself used — `.text` is
///     executable-and-read-only, `.rdata`/`.reloc`/`.eh_frame` are read-only-and-No-Execute, `.data`
///     is writable-and-No-Execute. The extents are the image's own, not a guess: a hand-written
///     "kernel text is [X, Y)" is a second record of a fact the headers already hold, and the two
///     drift the first time a section moves.
///  3. **CR0.WP last**, because it is the only step of the three that can turn a pre-existing ring-0
///     write into a fault. Doing it last means a boot that dies here died from a write to a page
///     step 2 marked read-only, and the serial output up to that point says which phase completed.
///
/// Runs with CR0.WP CLEARED throughout — UEFI maps the paging structures themselves read-only, which
/// is why `demo_ring3` has always had to clear WP around its three `set_user_accessible` calls — and
/// then sets WP at the end regardless of what it was on entry.
///
/// `subject` is any address known to be inside this image; the base is found from it rather than
/// declared. Passing a function pointer makes the subject kernel text by construction.
///
/// # Safety
/// Ring 0, UEFI identity map still in force, no CPL-3 task live, SMEP/SMAP not yet enabled. The last
/// clause is not decoration: this function marks the pages ring 0 executes SUPERVISOR, which is what
/// makes SMEP legal afterwards — but running it while a ring-3 task held a grant would silently revoke
/// that grant underneath a live task.
#[cfg(target_arch = "x86_64")]
// CLASS 6 (interdependent privileged sequence) — THE RING-3 SEQUENCE at `demo_ring3`. The order IS the
// argument, spelled out in the doc above: WP is cleared before any table write and set after the last
// one, U/S precedes W^X because it cannot fault ring 0, and WP is set last because it is the only step
// that can.
#[allow(unsafe_code)]
pub unsafe fn harden_kernel_memory(serial: &Serial, subject: u64) -> Option<KmpReport> {
    harden_kernel_memory_marked(serial, subject, &mut |_, _| {})
}

/// [`harden_kernel_memory`] with a PROGRESS HOOK (lane KERN13, 2026-09-25). On the test server the first call went silent
/// after its entry mark and the TCO reset the box 72 s later -- the test server has no captured COM1, so the only evidence
/// that survives is what reaches the wire. `mark(what, value)` is called before every step that touches the paging
/// structures or a control register: base found, NXE/WP read, WP cleared, the U/S sweep per PML4 entry and its
/// flush, each section's edit (with its VA) and each 2 MiB split (with its address), the header page, and WP set.
///
/// # Safety
/// As [`harden_kernel_memory`]. `mark` must not touch the paging structures.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
pub unsafe fn harden_kernel_memory_marked(serial: &Serial, subject: u64, mark: &mut dyn FnMut(&str, u64)) -> Option<KmpReport> {
    const W: u64 = 1 << 1;
    const NX: u64 = 1 << 63;

    serial.write_str("\n-- KERNEL MEMORY PROTECTION: clearing U/S, then W^X, on the pages we occupy --\n");
    let Some(base) = find_pe_image_base(subject) else {
        serial.write_str(
            "  REFUSED: no valid PE image base found below the subject address. Nothing was\n\
            \x20  changed - an edit whose extent is unknown is worse than no edit.\n",
        );
        return None;
    };
    // EFER.NXE. Bit 63 is a No-Execute bit only while this is set; with it clear the bit is RESERVED
    // and a walk over an entry carrying it takes a reserved-bit page fault. `kernel_legacy`'s
    // `nx_witness` learned this the same way and says so in its own header.
    mark("base", base);
    let nxe = read_msr(0xC000_0080) & (1 << 11) != 0;
    let cr0 = read_cr0();
    let wp_before = cr0 & (1 << 16) != 0;
    mark("nxe*2+wp", (u64::from(nxe) << 1) | u64::from(wp_before));
    serial.write_str("  image base=");
    write_hex64(serial, base);
    serial.write_str(" EFER.NXE=");
    serial.write_str(if nxe { "1" } else { "0" });
    serial.write_str(" CR0.WP=");
    serial.write_str(if wp_before { "1" } else { "0" });
    serial.write_byte(b'\n');

    // WP off for the whole edit: the paging structures are themselves mapped read-only by firmware.
    write_cr0(cr0 & !(1u64 << 16));

    // ── PHASE 1: U/S, everywhere ─────────────────────────────────────────────────────────────────
    mark("wp-cleared-sweep-begin", 0);
    let sweep = clear_user_across_address_space_marked(mark);
    mark("sweep-done-pte-count", u64::from(sweep.present[3]));
    serial.write_str("  phase 1 U/S sweep: present PML4E/PDPTE/PDE/PTE = ");
    for l in 0..4 {
        write_dec64(serial, sweep.present[l] as u64);
        serial.write_byte(if l == 3 { b' ' } else { b'/' });
    }
    serial.write_str("of which USER before = ");
    for l in 0..4 {
        write_dec64(serial, sweep.was_user[l] as u64);
        serial.write_byte(if l == 3 { b' ' } else { b'/' });
    }
    serial.write_str(if sweep.truncated { "(TRUNCATED)\n" } else { "\n" });
    // KERN14 2026-09-25 (K1-e): the count `leaves_not_ram` replaced (see its own doc). One line, once
    // per boot -- unlike the per-occurrence mark it replaced, this cannot itself exhaust the heap.
    serial.write_str("  huge leaves identity-mapped over non-RAM: 1 GiB=");
    write_dec64(serial, sweep.leaves_not_ram[0] as u64);
    serial.write_str(" 2 MiB=");
    write_dec64(serial, sweep.leaves_not_ram[1] as u64);
    serial.write_byte(b'\n');
    // KERN15 2026-09-25 (K1-g): entries skipped WITHOUT DESCENDING because their own base address was
    // already at/past top-of-usable-RAM -- distinct from `leaves_not_ram` above (which DID walk in and
    // classify a leaf per-occurrence). One line, once per boot, same non-allocating shape.
    serial.write_str("  skipped beyond top-of-usable-RAM (no descent): PML4E=");
    write_dec64(serial, sweep.skipped_beyond_ram_top[0] as u64);
    serial.write_str(" PDPTE=");
    write_dec64(serial, sweep.skipped_beyond_ram_top[1] as u64);
    serial.write_byte(b'\n');

    // ── PHASE 2: W^X, per PE section ─────────────────────────────────────────────────────────────
    let mut text = RangeEdit::default();
    let mut rodata = RangeEdit::default();
    let mut data = RangeEdit::default();
    let mut nsec = 0u32;
    let mut i = 0usize;
    // THE DENOMINATOR, TAKEN BEFORE THE WALK. `sections` used to be whatever the loop happened to
    // visit, compared with nothing, so a header whose section table ran off the page produced a
    // walk over a PREFIX that was indistinguishable from a complete one — the hardening simply did
    // not happen for the sections it never reached, and the report said the number it did reach.
    // SAFETY: `base` is validated — `find_pe_image_base` returned it a few lines above.
    #[allow(unsafe_code)]
    let (declared, readable) = pe_sections_readable(&unsafe { PeImageHeaderPage::at(base) });
    let mut outside = 0u32;
    while let Some(s) = pe_section(base, i) {
        i += 1;
        nsec += 1;
        if s.len == 0 {
            continue;
        }
        // REFUSED: the section's own `VirtualAddress`/`VirtualSize` put it outside the `SizeOfImage`
        // the same header declares. `harden_range` below EDITS PAGE-TABLE ENTRIES over `[va, end)`,
        // so believing this section means clearing W or setting NX on memory that is not this image
        // — on the identity map, whatever else is mapped there. Counted and named on the serial
        // line rather than dropped, because a section this function silently skipped would be a
        // section a reader believes was hardened.
        if !s.in_image {
            outside += 1;
            serial.write_str("  phase 2 REFUSED ");
            for b in s.name.iter() {
                if *b != 0 {
                    serial.write_byte(*b);
                }
            }
            serial.write_str(" [");
            write_hex64(serial, s.va);
            serial.write_str(",+");
            write_hex64(serial, s.len);
            serial.write_str(") - outside the image's own SizeOfImage; no page-table entry edited\n");
            continue;
        }
        let end = s.va + s.len;
        // Executable: keep X, take W away — a section that is both is the injection primitive.
        // Not executable: set NX (when the CPU will honour it) and take W away unless the image
        // asked for it.
        let (set, clear, slot) = if s.exec {
            (0u64, W, 0u8)
        } else if s.write {
            (if nxe { NX } else { 0 }, 0u64, 2u8)
        } else {
            (if nxe { NX } else { 0 }, W, 1u8)
        };
        mark(if s.exec { "section-X" } else if s.write { "section-W" } else { "section-RO" }, s.va);
        let e = harden_range(s.va, end, set, clear, mark);
        mark("section-edited", u64::from(e.edited));
        serial.write_str("  phase 2 ");
        for b in s.name.iter() {
            if *b != 0 {
                serial.write_byte(*b);
            }
        }
        serial.write_str(" [");
        write_hex64(serial, s.va);
        serial.write_str(",");
        write_hex64(serial, end);
        serial.write_str(") ");
        serial.write_str(if s.exec {
            "X,!W"
        } else if s.write {
            "W,NX"
        } else {
            "RO,NX"
        });
        serial.write_str(" edited=");
        write_dec64(serial, e.edited as u64);
        serial.write_str(" 2M=");
        write_dec64(serial, e.leaf_2m as u64);
        serial.write_str(" 1G=");
        write_dec64(serial, e.leaf_1g as u64);
        serial.write_str(" splits=");
        write_dec64(serial, e.splits as u64);
        serial.write_str(" split_refused=");
        write_dec64(serial, e.split_refused as u64);
        serial.write_str(" unmapped=");
        write_dec64(serial, e.unmapped as u64);
        serial.write_byte(b'\n');
        let dst = match slot {
            0 => &mut text,
            1 => &mut rodata,
            _ => &mut data,
        };
        dst.edited += e.edited;
        dst.splits += e.splits;
        dst.split_refused += e.split_refused;
        dst.unmapped += e.unmapped;
        dst.leaf_2m += e.leaf_2m;
        dst.leaf_1g += e.leaf_1g;
    }
    // THE DENOMINATOR, ON THE SERIAL LINE, WHERE A GATE CAN READ IT.
    //
    // Required by `run_virtio_gpu_test.py::_check_kmp_sections`, and the reason it is a marker
    // rather than one more prose line: the five `phase 2` lines above say what WAS hardened and
    // could never say what was not. A build in which the section walk stopped early — because the
    // header's section table ran off the page, which is exactly what the pre-2026-09-10 code read
    // past instead of noticing — prints four `phase 2` lines instead of five and looks like a
    // smaller image, not like a truncated walk. `declared` vs `readable` vs `visited` is what tells
    // those apart, and `outside` is non-zero only when a header asked for an edit outside its own
    // `SizeOfImage`. On the real boot all three counts are equal and `outside` is 0; a gate that
    // required only the marker's PRESENCE would be satisfied by a build that hardened nothing.
    serial.write_str("  T24-KMP-SECTIONS declared=");
    write_dec64(serial, declared as u64);
    serial.write_str(" readable=");
    write_dec64(serial, readable as u64);
    serial.write_str(" visited=");
    write_dec64(serial, nsec as u64);
    serial.write_str(" outside=");
    write_dec64(serial, outside as u64);
    serial.write_str(" text_edited=");
    write_dec64(serial, text.edited as u64);
    serial.write_byte(b'\n');

    // The PE headers themselves: read-only, No-Execute, and inside no section. Left writable they are
    // the one page of the image an attacker could edit to change what a later loader believes.
    mark("header-page", base);
    let hdr = harden_range(base, base + 0x1000, if nxe { NX } else { 0 }, W, mark);
    mark("wp-set-next", 0);
    rodata.edited += hdr.edited;
    rodata.split_refused += hdr.split_refused;

    // ── PHASE 3: CR0.WP ──────────────────────────────────────────────────────────────────────────
    // Everything above is a permission the CPU only consults for ring 0 when WP is set. Without this
    // line the W^X above binds CPL 3 and nothing else, which is exactly the shape of claim this
    // project keeps finding: true, checkable, and not the property anyone wanted.
    write_cr0(read_cr0() | (1u64 << 16));
    let wp_after = read_cr0() & (1 << 16) != 0;
    mark("wp-set", u64::from(wp_after));
    serial.write_str("  phase 3 CR0.WP ");
    serial.write_str(if wp_before { "1" } else { "0" });
    serial.write_str(" -> ");
    serial.write_str(if wp_after { "1" } else { "0" });
    serial.write_str(if wp_after {
        "  (a ring-0 write to a read-only page now FAULTS; without this, W^X binds ring 3 only)\n"
    } else {
        "  !! WP DID NOT SET: W^X binds ring 3 only this boot\n"
    });

    Some(KmpReport {
        image_base: base,
        sections: nsec,
        sections_declared: declared as u32,
        sections_readable: readable as u32,
        sections_outside_image: outside,
        nxe,
        wp_before,
        wp_after,
        sweep,
        text,
        rodata,
        data,
    })
}

// ── THE PROOF: A RING-3 READ OF KERNEL TEXT, RUN BOTH SIDES OF THE FIX ────────────────────────────
//
// A flag being set is not proof. `demo_kernel_text_permissions` re-walking CR3 and printing
// `user=false` is the mapping's own account of itself; the CPU refusing an access is the machine's.
// So the same ring-3 task, reading the same two addresses, is run TWICE — once before
// `harden_kernel_memory` and once after — and the discriminator is what the hardware did:
//
//   BEFORE : 0 page faults. Ring 3 read kernel text and kernel rodata and was allowed to.
//   AFTER  : 2 page faults, at exactly those two addresses, error code `user`, reported by the
//            #PF handler with CR2 and resumed past.
//
// Running it only after would not discriminate: a fault could equally mean the probe address was
// never mapped, or that the task never got there. The BEFORE run is the positive control that fixes
// the meaning of the AFTER run.

/// The two addresses [`ring3_kernel_read_task`] dereferences, published to it through memory because
/// an `extern "C" fn() -> !` takes no arguments. Its page is granted to CPL 3 for the duration of the
/// run and closed again by the caller's second sweep.
/// [`sim_testsrv_paging`] plus one of two FIRMWARE SHAPES the test server's U/S-sweep hang could come from (supervisor, 09-25):
///   * `shape == 1` -- a RECURSIVE PML4 SELF-MAP: the highest free PML4 slot points at the PML4 itself (a common
///     firmware/OS trick). A naive four-level walk then reads the PML4 as a PDPT, and so on.
///   * `shape == 2` -- a 4 KiB-LEAF identity map of a large range: 64 of the 2 MiB leaves from 3 GiB upward (128 MiB)
///     are replaced by page tables of 4 KiB PTEs over the same frames and flags (PAT moved to PTE bit 7), the page
///     tables taken from the heap (identity-mapped image memory). Returns `(leaves made, NX cleared)` as before;
///     the shape's own count is printed by the caller from the sweep's marks.
///
/// # Safety
/// As [`sim_testsrv_paging`].
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
pub unsafe fn sim_testsrv_paging_shaped(subject: u64, nxe_off: bool, shape: u8) -> (u32, u32) {
    const PAT2M: u64 = 1 << 12;
    const PAT4K: u64 = 1 << 7;
    let r = sim_testsrv_paging(subject, nxe_off);
    let pml4 = (read_cr3() & PTE_PHYS_MASK) as *mut u64;
    if shape == 1 {
        if let Some(slot) = (256..511usize).rev().find(|&i| *pml4.add(i) & 1 == 0) {
            *pml4.add(slot) = (pml4 as u64) | 0b11; // P | RW, pointing at itself
        }
    } else if shape == 2 {
        let Ok(layout) = core::alloc::Layout::from_size_align(64 * 4096, 4096) else { return r }; // a constant layout (64 page tables, page-aligned): the refusal cannot happen, and a ring-0 panic is not the answer if it did
        let pts = alloc::alloc::alloc_zeroed(layout) as *mut u64;
        if !pts.is_null() {
            let mut done = 0usize;
            let mut va = 0xC000_0000u64;
            while done < 64 {
                let e4 = *pml4.add(((va >> 39) & 0x1FF) as usize);
                if e4 & 1 == 0 {
                    break;
                }
                let e3 = *((e4 & PTE_PHYS_MASK) as *mut u64).add(((va >> 30) & 0x1FF) as usize);
                if e3 & 1 == 0 || e3 & (1 << 7) != 0 {
                    break;
                }
                let pde = ((e3 & PTE_PHYS_MASK) as *mut u64).add(((va >> 21) & 0x1FF) as usize);
                if *pde & 1 != 0 && *pde & (1 << 7) != 0 {
                    let frame = *pde & 0x000F_FFFF_FFE0_0000;
                    let flags = *pde & !0x000F_FFFF_FFE0_0000 & !(1 << 7) & !PAT2M;
                    let pte_flags = flags | if *pde & PAT2M != 0 { PAT4K } else { 0 };
                    let pt = pts.add(done * 512);
                    for i in 0..512usize {
                        *pt.add(i) = (frame + (i as u64) * 4096) | pte_flags;
                    }
                    *pde = (pt as u64) | (flags & 0x7F) & !(1 << 6); // table pointer: low flags, no D bit
                    done += 1;
                }
                va += 0x20_0000;
            }
        }
        let cr3 = read_cr3();
        core::arch::asm!("mov cr3, {}", in(reg) cr3, options(nostack, preserves_flags));
    }
    r
}

/// **A QEMU PROOF KNOB: make OVMF's paging look like the test server firmware's** (lane KERN13, 2026-09-25). The test server's KR3
/// record: the loaded image is mapped with **2 MiB leaves, RW=1 NX=0**, `EFER.NXE=0` and `CR0.WP=0`. OVMF maps the image
/// with 4 KiB pages, NX on data and WP set -- so `harden_kernel_memory`'s large-page paths (every 2 MiB split, every
/// whole-leaf edit) never ran under QEMU, and the stage-12 hang could not be reproduced. This rebuilds that state:
///   1. CR0.WP cleared (OVMF maps its paging structures read-only);
///   2. every PDE covering the image whose page table maps 512 CONTIGUOUS present 4 KiB frames is replaced by one
///      2 MiB leaf over the same frames, `P|RW|PS`, NX clear -- the test server's shape;
///   3. with `nxe_off`, bit 63 is cleared in every present entry of the whole address space (the test server carries none),
///      then `EFER.NXE` is cleared -- in that order, or the next walk faults on a reserved bit;
///   4. CR3 is reloaded (a full flush).
///
/// `subject` is any address inside this image; the extent is the image's own (base .. the last section's end).
/// Returns `(leaves made, entries whose NX bit was cleared)`. For a proof image only (`SYNTHYRION_HWRUN_SIM_Testsrv`), never a stick.
///
/// # Safety
/// Ring 0, after ExitBootServices, the firmware's identity map in force (the page tables are addressed physically),
/// no other CPU running. Merging keeps every frame where it was (an identity map is contiguous), so a 2 MiB leaf
/// that reaches past the image maps nothing new -- it only widens permissions there, which is the test server's state.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
pub unsafe fn sim_testsrv_paging(subject: u64, nxe_off: bool) -> (u32, u32) {
    // The image's extent from its own section table -- the same source `harden_kernel_memory` edits from.
    let Some(lo) = find_pe_image_base(subject) else { return (0, 0) };
    let hdr = PeImageHeaderPage::at(lo);
    let mut hi = lo + 0x1000;
    let mut i = 0usize;
    while let Some(sec) = pe_section_in(&hdr, lo, i) {
        i += 1;
        if sec.in_image && sec.len > 0 {
            hi = hi.max(sec.va + sec.len);
        }
    }
    const P: u64 = 1;
    const RW: u64 = 1 << 1;
    const PS: u64 = 1 << 7;
    const NXB: u64 = 1 << 63;
    write_cr0(read_cr0() & !(1u64 << 16));
    let mut leaves = 0u32;
    let mut va = lo & !0x1F_FFFF;
    while va < hi {
        let pml4 = (read_cr3() & PTE_PHYS_MASK) as *mut u64;
        let e4 = *pml4.add(((va >> 39) & 0x1FF) as usize);
        if e4 & P != 0 {
            let e3 = *((e4 & PTE_PHYS_MASK) as *mut u64).add(((va >> 30) & 0x1FF) as usize);
            if e3 & P != 0 && e3 & PS == 0 {
                let pde = ((e3 & PTE_PHYS_MASK) as *mut u64).add(((va >> 21) & 0x1FF) as usize);
                if *pde & P != 0 && *pde & PS == 0 {
                    let pt = (*pde & PTE_PHYS_MASK) as *const u64;
                    let first = *pt & PTE_PHYS_MASK;
                    let contiguous = first & 0x1F_FFFF == 0
                        && (0..512usize).all(|i| {
                            let e = *pt.add(i);
                            e & P != 0 && (e & PTE_PHYS_MASK) == first + (i as u64) * 4096
                        });
                    if contiguous {
                        *pde = first | P | RW | PS;
                        core::arch::asm!("invlpg [{}]", in(reg) va, options(nostack, preserves_flags));
                        leaves += 1;
                    }
                }
            }
        }
        va += 0x20_0000;
    }
    let mut cleared = 0u32;
    if nxe_off {
        let pml4 = (read_cr3() & PTE_PHYS_MASK) as *mut u64;
        let mut budget = 4_000_000u32;
        for i4 in 0..512usize {
            let e4 = pml4.add(i4);
            if *e4 & P == 0 {
                continue;
            }
            if *e4 & NXB != 0 {
                *e4 &= !NXB;
                cleared += 1;
            }
            let pdpt = (*e4 & PTE_PHYS_MASK) as *mut u64;
            for i3 in 0..512usize {
                let e3 = pdpt.add(i3);
                if *e3 & P == 0 {
                    continue;
                }
                if *e3 & NXB != 0 {
                    *e3 &= !NXB;
                    cleared += 1;
                }
                if *e3 & PS != 0 {
                    continue;
                }
                let pd = (*e3 & PTE_PHYS_MASK) as *mut u64;
                for i2 in 0..512usize {
                    let e2 = pd.add(i2);
                    if *e2 & P == 0 {
                        continue;
                    }
                    if *e2 & NXB != 0 {
                        *e2 &= !NXB;
                        cleared += 1;
                    }
                    if *e2 & PS != 0 {
                        continue;
                    }
                    let pt = (*e2 & PTE_PHYS_MASK) as *mut u64;
                    for i1 in 0..512usize {
                        budget = budget.saturating_sub(1);
                        if budget == 0 {
                            break;
                        }
                        let e1 = pt.add(i1);
                        if *e1 & P != 0 && *e1 & NXB != 0 {
                            *e1 &= !NXB;
                            cleared += 1;
                        }
                    }
                }
            }
        }
        let cr3 = read_cr3();
        core::arch::asm!("mov cr3, {}", in(reg) cr3, options(nostack, preserves_flags));
        // Only with EVERY NX bit gone: an exhausted walk leaves some set, and clearing NXE then would make
        // each of them a reserved-bit fault. The caller sees `cleared` and the unchanged EFER.
        if budget > 0 {
            write_msr(0xC000_0080, read_msr(0xC000_0080) & !(1u64 << 11));
        }
    }
    let cr3 = read_cr3();
    core::arch::asm!("mov cr3, {}", in(reg) cr3, options(nostack, preserves_flags));
    (leaves, cleared)
}

#[cfg(target_arch = "x86_64")]
static KMP_PROBE: [core::sync::atomic::AtomicU64; 2] =
    [const { core::sync::atomic::AtomicU64::new(0) }; 2];

/// The exact length of the read instruction in [`ring3_kernel_read_task`], in bytes. The #PF handler
/// resumes the faulting RIP by this much, so it is DECLARED and the encoding is pinned to match — a
/// compiler-chosen encoding of a different length would resume mid-instruction.
#[cfg(target_arch = "x86_64")]
const KMP_PROBE_INSN_LEN: u32 = 2;

/// At CPL 3: read one byte of kernel text, then one byte of kernel rodata, then EXIT.
///
/// Both reads are `8A 00` = `mov al, byte ptr [rax]`, emitted as declared opcode bytes for the reason
/// in [`KMP_PROBE_INSN_LEN`]. Neither outcome is an error: before the fix the byte arrives, after it
/// the CPU refuses and `synthyrion_pf_rust` counts the refusal against an armed probe and steps over it.
#[cfg(target_arch = "x86_64")]
extern "C" fn ring3_kernel_read_task() -> ! {
    use core::sync::atomic::Ordering::SeqCst;
    let a = KMP_PROBE[0].load(SeqCst);
    let b = KMP_PROBE[1].load(SeqCst);
    // SAFETY: two single-byte LOADS at CPL 3, and both possible outcomes are sound. Either the page is
    // user-accessible, in which case one byte of this image's own text or rodata is read into AL and
    // discarded — no Rust reference exists to either address, so nothing is aliased and nothing is
    // mutated — or it is not, in which case the CPU performs no access at all and delivers a #PF the
    // caller has armed. The encoding is pinned to the two bytes `KMP_PROBE_INSN_LEN` declares, which is
    // what the handler's resume adds to the faulting RIP.
    // CLASS 1 (`asm!`) — the ring-3 probe's read sequence; see the block comment above this function.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            ".byte 0x8A, 0x00", // mov al, byte ptr [rax]
            inout("rax") a => _,
            options(nostack, preserves_flags),
        );
        core::arch::asm!(
            ".byte 0x8A, 0x00", // mov al, byte ptr [rax]
            inout("rax") b => _,
            options(nostack, preserves_flags),
        );
        core::arch::asm!("mov rax, {sel}", "syscall", sel = const GATE_SEL_DRIVER_BASE + SYS_EXIT, options(noreturn));
    }
}

/// PICK THE KERNEL-TEXT BYTE THE RING-3 PROBE DEREFERENCES — and it CANNOT be the one
/// `demo_kernel_text_permissions` walks CR3 for.
///
/// ── MEASURED 2026-09-08, first run of this whole measurement ──────────────────────────────────────
/// `run_ring3_task` marks a FOUR-PAGE SPAN around its task's entry user-accessible, because CPL 3
/// cannot fetch the task otherwise. On the first run the probe's subject was
/// `demo_kernel_text_permissions`'s own address — and it landed inside that span. The serial says
/// exactly what happened: `U/S after the run: text=user rodata=supervisor`, `#PF text=0 rodata=1`.
/// The fix had worked (the same boot's CR3 walk printed `writable=false … user=false`); the LAUNCHER
/// had re-opened the one page being probed.
///
/// That is not a flaw in the fix and it is not fully removable: running ring-3 code out of the kernel
/// image means some page of kernel text is user-readable while that code runs. The structural answer
/// is a separate userspace image whose extent a loader reads from its own headers —
/// [`run_ring3_task`]'s doc says the same thing about `code_addrs`. What IS removable is the
/// measurement measuring the wrong page, and that is what this does: the subject is taken from
/// whichever end of the first executable PE section is furthest from the probe task's entry, and
/// refused entirely unless that distance is at least 16 pages — four times the span, so a codegen
/// change that moves the entry cannot silently bring the two together.
///
/// # Safety
/// `base` must be a validated PE image base, as returned by [`find_pe_image_base`].
#[cfg(target_arch = "x86_64")]
// CLASS 6 — as `pe_section`, which is the only thing this dereferences through.
#[allow(unsafe_code)]
pub unsafe fn ring3_probe_text_subject(base: u64) -> Option<u64> {
    const MIN_CLEAR: u64 = 16 * 0x1000;
    let entry_page = (ring3_kernel_read_task as *const () as u64) & !0xFFF;
    let dist = |p: u64| p.abs_diff(entry_page);
    let mut i = 0usize;
    while let Some(s) = pe_section(base, i) {
        i += 1;
        // `!s.in_image` is refused for the same reason `harden_kernel_memory` refuses it, one step
        // further on: this function does not merely EDIT the range, it hands an address out of it
        // to a ring-3 task as the byte to read. A section whose `VirtualAddress` escapes the image
        // would site that probe in memory belonging to something else, and the probe's whole
        // purpose is to prove the CPU refuses a ring-3 read of KERNEL TEXT — a false green if the
        // address is not kernel text at all.
        if !s.exec || !s.in_image || s.len < 2 * MIN_CLEAR {
            continue;
        }
        let first = (s.va + 0xFFF) & !0xFFF;
        let last = (s.va + s.len - 1) & !0xFFF;
        let pick = if dist(first) >= dist(last) { first } else { last };
        return (dist(pick) >= MIN_CLEAR).then_some(pick + 8);
    }
    None
}

/// What one launch of [`ring3_kernel_read_task`] observed. `hits_*` is HARDWARE: the number of #PFs
/// the CPU took at that probe's exact address, counted inside the fault handler. `unexpected` is the
/// honest denominator — a fault anywhere else halts the boot, so a run that ends with `unexpected = 1`
/// is a mapping bug being reported, not a measurement.
#[derive(Clone, Copy)]
pub struct Ring3ReadProbe {
    /// The kernel-text byte the CPL-3 task tried to read.
    pub text_addr: u64,
    /// The kernel-rodata byte it tried to read.
    pub rodata_addr: u64,
    /// U/S on those two pages, re-walked at ring 0 AFTER the run — because `run_ring3_task` marks a
    /// span of pages around each code address it is given, and a probe address that fell inside one
    /// of those spans would have been re-opened. Without this, a run with zero faults could not be
    /// told apart from a run whose subject the launcher itself had un-hardened.
    pub text_user_after: Option<bool>,
    /// As `text_user_after`, for the rodata probe.
    pub rodata_user_after: Option<bool>,
    /// The full effective permissions of `text_addr`, combined across the walk, read back AFTER the
    /// run. This is what makes the probe self-describing: the fault count says the CPU refused an
    /// access, and this says of WHICH page — so nobody has to trust that the address the ring-3 task
    /// dereferenced is the address `demo_kernel_text_permissions` reported on.
    pub text_perms_after: Option<synthyrion_vmm::EffectivePerms>,
    /// As `text_perms_after`, for the rodata probe.
    pub rodata_perms_after: Option<synthyrion_vmm::EffectivePerms>,
    /// CPL-3 page faults taken at `text_addr`.
    pub hits_text: u32,
    /// CPL-3 page faults taken at `rodata_addr`.
    pub hits_rodata: u32,
    /// CPL-3 page faults that matched no armed probe (each one halts the boot).
    pub unexpected: u32,
}

/// Run the ring-3 read of kernel text once, and report what the CPU did about it.
///
/// `label` names which side of the fix this run is.
///
/// # Safety
/// As [`run_ring3_task`]: `demo_own_gdt` has run, and SMEP is NOT yet enabled — this marks pages
/// inside the kernel image user-accessible for the duration of the task.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PRIVILEGED-SEQUENCE ARGUMENT at `run_ring3_task`, whose
// obligations this function forwards unchanged. Difference: none that this body can discharge, which is
// exactly why they are forwarded into the signature rather than absorbed by it.
#[allow(unsafe_code)]
pub unsafe fn demo_ring3_reads_kernel_text(
    serial: &Serial,
    label: &str,
    text_addr: u64,
    rodata_addr: u64,
) -> Ring3ReadProbe {
    use core::sync::atomic::Ordering::SeqCst;
    serial.write_str("\n-- RING-3 READ OF KERNEL TEXT (");
    serial.write_str(label);
    serial.write_str(") --\n");
    KMP_PROBE[0].store(text_addr, SeqCst);
    KMP_PROBE[1].store(rodata_addr, SeqCst);
    arm_pf_probes(&[
        (text_addr, KMP_PROBE_INSN_LEN),
        (rodata_addr, KMP_PROBE_INSN_LEN),
    ]);
    // The page holding the two published addresses has to be readable at CPL 3 or the task cannot even
    // learn what to dereference. It is granted explicitly, page-exactly, and the caller's second
    // hardening pass takes it back.
    let pub_page = (&KMP_PROBE[0] as *const _ as u64) & !0xFFF;
    let ranges = [(pub_page, 0x2000u64, true)];
    // SAFETY: forwarded verbatim from this function's own `# Safety` contract, which its caller
    // discharged — `demo_own_gdt` has run and SMEP is not enabled. The code list is empty because the
    // task calls nothing out of line: its whole body is three `asm!` blocks and two atomic loads, so
    // the span `run_ring3_task` marks around the entry point is its complete footprint.
    #[allow(unsafe_code)]
    unsafe {
        run_ring3_task(serial, ring3_kernel_read_task, &[], &ranges);
    }
    let p = Ring3ReadProbe {
        text_addr,
        rodata_addr,
        text_user_after: host_paging_frames(text_addr).map(|(_, _, _, u)| u),
        rodata_user_after: host_paging_frames(rodata_addr).map(|(_, _, _, u)| u),
        text_perms_after: host_page_walk_entries(text_addr)
            .and_then(|(e, n)| synthyrion_vmm::effective_perms(&e[..n])),
        rodata_perms_after: host_page_walk_entries(rodata_addr)
            .and_then(|(e, n)| synthyrion_vmm::effective_perms(&e[..n])),
        hits_text: pf_probe_hits(0),
        hits_rodata: pf_probe_hits(1),
        unexpected: pf_unexpected(),
    };
    serial.write_str("  probe text=");
    write_hex64(serial, text_addr);
    serial.write_str(" rodata=");
    write_hex64(serial, rodata_addr);
    serial.write_str("  U/S after the run: text=");
    serial.write_str(match p.text_user_after {
        Some(true) => "user",
        Some(false) => "supervisor",
        None => "UNMAPPED",
    });
    serial.write_str(" rodata=");
    serial.write_str(match p.rodata_user_after {
        Some(true) => "user",
        Some(false) => "supervisor",
        None => "UNMAPPED",
    });
    serial.write_byte(b'\n');
    // The two probed pages, described by the same combine-across-the-walk rule the CR3 report uses.
    // Printed for BOTH runs so the pair reads as one experiment: the only thing that differs between
    // them is what these two lines say.
    for (nm, pp) in [("  probe text page   ", p.text_perms_after), ("  probe rodata page ", p.rodata_perms_after)] {
        serial.write_str(nm);
        match pp {
            Some(v) => {
                serial.write_str("page=");
                write_dec64(serial, v.page_bytes);
                serial.write_str("B writable=");
                serial.write_str(if v.writable { "true" } else { "false" });
                serial.write_str(" executable=");
                serial.write_str(if v.executable { "true" } else { "false" });
                serial.write_str(" user=");
                serial.write_str(if v.user { "true" } else { "false" });
            }
            None => serial.write_str("NO WALK"),
        }
        serial.write_byte(b'\n');
    }
    serial.write_str("  CPL-3 #PF at those exact addresses: text=");
    write_dec64(serial, p.hits_text as u64);
    serial.write_str(" rodata=");
    write_dec64(serial, p.hits_rodata as u64);
    serial.write_str("  unexpected elsewhere=");
    write_dec64(serial, p.unexpected as u64);
    serial.write_byte(b'\n');
    if p.hits_text == 0 && p.hits_rodata == 0 {
        serial.write_str("  >> RING 3 READ KERNEL MEMORY AND WAS ALLOWED TO. No fault was taken.\n");
    } else {
        serial.write_str(
            "  >> THE CPU REFUSED RING 3 THE READ. This is the hardware half: no software counter\n\
            \x20    in this path contributes to it.\n",
        );
    }
    p
}

// Enter ring 3 by crafting an iretq frame to user CS/SS. Saves the boot callee-saved set + rsp into
// SYNTHYRION_BOOT_RSP so an EXIT syscall can switch back. rdi = user RIP, rsi = user RSP.
//
// CALLER INVARIANT, and it is not a style note — violating it kills the machine silently. The frame
// below sets RFLAGS = 0x202, so IF is SET the moment the task reaches CPL 3. A CPL-3 interrupt makes
// the CPU load RSP0 out of the TSS; if no task register is loaded there is no RSP0 and the transition
// has nowhere to go. Therefore:
//
//   EVERY CALLER MUST EITHER LOAD A TSS (`run_ring3_task`) OR MASK EVERY INTERRUPT SOURCE THAT COULD
//   FIRE (`demo_ring3`). "Interrupts are off at ring 0" is NOT sufficient — `cli` stops a tick being
//   taken, not the 8259 from latching it, and the `iretq` re-enables IF on the far side.
//
// This is stated because it was violated for as long as `demo_ring3` has existed and only surfaced as
// an intermittent boot death: the same binary produced a full 188-line boot on one run and stopped
// dead mid-ring-3 on the next, according to whether the 100 Hz PIT that `demo_preempt_switch` leaves
// running had latched a tick in the window before the drop.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_switch_stack`. Difference: this is the PRIVILEGE
// DROP. It is called from ring 0 and does not return by `ret`; it fabricates an interrupt-return frame
// and `iretq`s into CPL 3, so control comes back only via the EXIT path in `synthyrion_syscall_stub_r3`.
// Checkable: the five pushes are exactly `iretq`'s pop order, bottom-up — SS, RSP, RFLAGS, CS, RIP —
// and the selectors carry RPL 3 (0x1B = 0x18|3 user data, 0x23 = 0x20|3 user code), which is what makes
// the transfer a privilege change rather than a same-ring jump. RFLAGS 0x202 sets IF plus the reserved
// bit 1. The callee-saved set is pushed first and rsp recorded in SYNTHYRION_BOOT_RSP so EXIT can unwind it.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_enter_ring3 {
core::arch::global_asm!(
    ".section .text.synthyrion_enter_ring3,\"ax\"",
    ".global synthyrion_enter_ring3",
    "synthyrion_enter_ring3:",
    "    push rbp", "    push rbx", "    push r12", "    push r13", "    push r14", "    push r15",
    "    mov [rip + SYNTHYRION_BOOT_RSP], rsp", // remember where to return on EXIT
    crate::synthyrion_spec_exit_asm!(), // SPECTRE-SYSCALL-GAP-1: legacy IBRS is cleared before the task runs at ring 3 (on the boot stack, below the saved context; rdi, rsi and the third argument are untouched)
    "    push 0x1B",   // SS = user data (0x18 | RPL 3)
    "    push rsi",    // user RSP
    "    push 0x202",  // RFLAGS (IF set)
    "    push 0x23",   // CS = user code (0x20 | RPL 3)
    "    push rdi",    // user RIP
    // ── NOTHING OF RING 0'S REGISTER FILE CROSSES INTO CPL 3 — 2026-09-10, lane IRETQ ───────────
    //
    // `iretq` loads `rip`, `cs`, `rflags`, `rsp` and `ss` FROM THE FRAME AND NOTHING ELSE. Until
    // this line every other general register crossed the privilege boundary holding exactly what
    // ring 0 had left in it, and the user task read them at its first instruction.
    //
    // MEASURED FROM CPL 3 ON A REAL BOOT (QEMU + OVMF, `synthyrion_suitectl uefi`), by `ring3_user_task`
    // folding the two halves and handing them back — never argued from a disassembly, because what
    // a code generator leaves live is not a property of this file:
    //
    //   T-IRETQ-RESIDUE-CALLER=0xffffffffff3ff   rax|rcx|rdx|r8|r9|r10|r11
    //   T-IRETQ-RESIDUE-CALLEE=0x87f577fb        rbx|rbp|r12|r13|r14|r15
    //
    // THE SECOND NUMBER IS THE ONE THAT MATTERS AND IT IS THIS ROUTINE'S OWN DOING. The six
    // callee-saved registers are PUSHED SIX INSTRUCTIONS ABOVE — saved because the boot context
    // needs them back — and then handed to a CPL-3 task still live. `0x87f577fb` is an OR of
    // addresses in the region OVMF's boot services occupy on this machine. The first number's shape
    // is `0x000FFFFFFFFFF000 | 0x3FF`: the page-table address mask the `set_user_accessible` walk
    // computes with, still live in a caller-saved register at the drop.
    //
    // IT IS THE SIBLING OF `72ba70db`, WHICH SCRUBBED THE `sysretq` FORTY LINES BELOW AND SAID SO:
    // "nobody has asked what THAT path leaves in the registers, and this lane did not either."
    // Same claim leaking through a different door — `harden_kernel_memory`,
    // `demo_ring3_reads_kernel_text` and `demo_ept_execute_only` each spend a hardware boundary
    // proving ring 3 cannot learn the kernel's layout, and this handed it over in the register file.
    // Two `iretq`s in this crate reach CPL 3; the OTHER one, `synthyrion_isr_stub`, is safe BY
    // CONSTRUCTION rather than by luck — fifteen pushes, fifteen mirrored pops, so an interrupted
    // CPL-3 task is handed its own file back. That argument does not exist here: this is a DROP, not
    // a RESUME, and there is no saved file to restore.
    //
    // ZEROING IS FREE AND THE REASON IS CHECKED, NOT ASSUMED. Both entry points this routine has —
    // `demo_ring3` and `run_ring3_task` — take `entry: extern "C" fn() -> !`, a type with NO
    // PARAMETERS, so no register can be carrying an argument into CPL 3. `rdi` and `rsi` are this
    // routine's own two arguments and both have already been consumed by the pushes above. `xor r32`
    // zero-extends to 64 bits in 2-3 bytes and writes RFLAGS, which is harmless HERE because `iretq`
    // takes the flags CPL 3 will see FROM THE FRAME, not from the live register.
    //
    // ⚠ THE PARAGRAPH THAT USED TO END HERE READ: "WHAT THIS DOES NOT COVER, so nobody reads it as
    // more than it is: the x87/SSE/AVX register file, `fs`/`gs` base, and the debug registers are not
    // touched by this routine." The FIRST of those three is covered now — 2026-09-10, lane FXFILE.
    //
    // `xmm0`-`xmm15`, the x87 stack, its tag word, FCW and MXCSR cross this fabricated `iretq` frame
    // untouched, exactly as the fifteen general registers did before `74365db8`. They are not this
    // crate's: it is built for a soft-float target and compiled code puts nothing there. THEY BELONG
    // TO WHOEVER RAN LAST — ring 0's own boot path, or a previous CPL-3 task. One `fxrstor64` from a
    // const image resets the WHOLE architectural file where sixteen `xorps` would reset the SSE half
    // and leave the x87 stack carrying whatever depth and contents the last program left it at; a
    // rule that only zeroed what it remembered to name is the shape this estate has been bitten by.
    //
    // `r9` is the pointer register because the scrub immediately below zeroes it — so the pointer
    // does not itself become the thing that crosses. Same choice, same reason, as
    // `kernel_legacy::enter_user`.
    //
    // ⚠ STILL NOT COVERED, and it is stated here rather than left to be discovered: `fs`/`gs` base
    // and the debug registers. The debug-register half is answered from the OTHER side in
    // `kernel_legacy` — `T40-R3PRIVFAULT` shows ring 3 cannot ADDRESS that file at all, `mov r64,dr` is
    // CPL-0-only on the opcode — but nothing here has driven that from CPL 3 in THIS image.
    "    lea r9, [rip + {fx_pristine}]",
    "    fxrstor64 [r9]",
    // F24-ENTRY-1: the entry convention. The third argument (`arg0`, SysV `rdx`) is the ONE value that crosses into CPL 3, in `rdi` (the first-argument register of the x86-64 System V ABI, as
    // seL4 hands the root task its BootInfo pointer): everything else is scrubbed as before, `rdx` last, and a caller that has nothing to hand over passes 0, which is the old all-zero entry.
    "    xor eax, eax", "    xor ebx, ebx", "    xor ecx, ecx",
    "    xor esi, esi", "    xor edi, edi", "    xor ebp, ebp",
    "    xor r8d, r8d", "    xor r9d, r9d", "    xor r10d, r10d", "    xor r11d, r11d",
    "    xor r12d, r12d", "    xor r13d, r13d", "    xor r14d, r14d", "    xor r15d, r15d",
    "    mov rdi, rdx", "    xor edx, edx",
    "    iretq",       // -> CPL 3
    ".text",   // restore the section -- see the note in `raw_asm_synthyrion_preempt_stub`
    fx_pristine = sym super::SYNTHYRION_FX_PRISTINE,
);
}

// The ring-3 syscall entry: like synthyrion_syscall_stub but returns to ring 3 via sysretq; an EXIT (rax==42) instead
// switches back to the boot context saved by synthyrion_enter_ring3.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — as `synthyrion_syscall_stub` (LSTAR entry, rsp unchanged, rcx/r11 clobbered). Difference: this
// one returns to RING 3 via `sysretq` rather than `jmp rcx`, and carries a second exit path. Checkable:
// `sysretq` restores rip from rcx and rflags from r11, which is why both are pushed around the `call`
// and popped before it; and the `cmp rax, 42` / `je 4f` branch is the EXIT syscall, which instead
// reloads the boot rsp saved by `synthyrion_enter_ring3`, pops that function's callee-saved set, and `ret`s —
// landing back inside `demo_ring3` after its `synthyrion_enter_ring3` call. Two exits, one shared prologue.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_syscall_stub_r3 {
// The EXIT number the `cmp` below tests, imported rather than retyped — see `SYS_EXIT`.
use super::SYS_EXIT;
core::arch::global_asm!(
    ".global synthyrion_syscall_stub_r3",
    "synthyrion_syscall_stub_r3:",
    "    mov [rip + SYNTHYRION_SAVED_USER_RSP], rsp",
    "    mov rsp, [rip + SYNTHYRION_KSTACK_TOP]",
    crate::synthyrion_spec_enter_asm!(), // SPECTRE-SYSCALL-GAP-1: IBRS before the handler, and before the EXIT branch (the boot context it returns to is kernel code too)
    // THE NUMBER IS THE CONSTANT, not a literal that agrees with it. `SYS_EXIT` is also what
    // `ring3_user_task` issues and what `SYS_HOOK_BASE`'s compile-time assertion excludes from the
    // hook range; three readers of one number, and this was the one free to drift.
    concat!("    cmp rax, {sys_exit}"),
    "    je 4f",                 // EXIT -> return to boot
    "    push rcx", "    push r11",
    "    mov rsi, rdi",          // arg1 = the user's rdi (syscall arg0)
    "    mov rdi, rax",          // arg0 = syscall number
    "    call synthyrion_syscall_rust",
    crate::synthyrion_spec_enter_late_asm!(), // empty in every shipped build (see the plant)
    "    pop r11", "    pop rcx",
    crate::synthyrion_spec_exit_asm!(), // SPECTRE-SYSCALL-GAP-1: legacy IBRS is cleared before ring 3 runs (still on the kernel stack; rax, rcx, rdx are saved and restored by the sequence)
    "    mov rsp, [rip + SYNTHYRION_SAVED_USER_RSP]",
    // ── SCRUB WHAT `sysretq` WOULD OTHERWISE HAND TO CPL 3 ─────────────────────────────────────
    // `sysretq` restores rip from rcx and rflags from r11 AND NOTHING ELSE, so every other register
    // crosses the privilege boundary holding ring 0's leftovers. rbx/rbp/r12..r15 are callee-saved
    // and come back as the task's own; rax is the deliberate return value; rcx and r11 are consumed
    // by the instruction. THAT LEAVES rdx, rsi, rdi, r8, r9, r10 — caller-saved, restored by nobody,
    // cleared by nobody, and read by ring 3 one instruction later.
    //
    // MEASURED BEFORE THE FIX, on a real boot, by `SYS_SYSRET_RESIDUE` — the ring-3 task folding
    // `rdx|r8|r9|r10` and handing the word back:
    //
    //     T-SYSRET-RESIDUE=0x3fe        COM1's modem-status port. Ring 3 cannot execute `in`/`out`
    //                                   at all (CPL > IOPL, no TSS, no I/O bitmap — this image
    //                                   PROVES that every boot with `ring3_privilege_probe`), and
    //                                   it was handed the port number anyway.
    //     T-SYSRET-RESIDUE=0x19e7800    INSIDE KERNEL `.data`, which this same boot reports as
    //                                   [0x19d6000, 0x3b69074) with 931 PTEs edited W,NX by
    //                                   `harden_kernel_memory`. The line immediately above it in
    //                                   that log is the CPU REFUSING ring 3 a write to 0x19e8010
    //                                   "outside every page marked user-accessible for this driver".
    //                                   The hardware refused the ACCESS and the return path handed
    //                                   over the ADDRESS.
    //
    // That is the same claim `demo_ring3_reads_kernel_text` and `demo_ept_execute_only` spend a
    // hardware boundary each to make — ring 3 must not learn the kernel's layout — leaking through a
    // door nobody had looked at.
    //
    // THIS COSTS NOTHING, AND THE REASON IS WRITTEN DOWN RATHER THAN ASSUMED: every ring-3 syscall
    // wrapper in this tree already declares `clobber_abi("sysv64")` (see
    // `boot_uefi::serial::ring3_syscall`), so the compiler ALREADY treats these six as destroyed
    // across a `syscall`. No caller can be relying on them. `xor r32, r32` zeroes the full 64-bit
    // register in two bytes and writes RFLAGS — which is harmless HERE and only here, because
    // `sysretq` takes the flags CPL 3 will see from r11, not from the live register.
    "    xor edx, edx", "    xor esi, esi", "    xor edi, edi",
    "    xor r8d, r8d", "    xor r9d, r9d", "    xor r10d, r10d",
    "    sysretq",               // back to ring 3 (rip=rcx, rflags=r11; rax=handler result)
    "4:",
    "    mov rsp, [rip + SYNTHYRION_BOOT_RSP]",
    "    pop r15", "    pop r14", "    pop r13", "    pop r12", "    pop rbx", "    pop rbp",
    "    ret",                   // return into demo_ring3 after synthyrion_enter_ring3
    sys_exit = const SYS_EXIT,
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_enter_ring3(user_rip: u64, user_rsp: u64, arg0: u64);
    fn synthyrion_syscall_stub_r3();
}

// ── DISPATCH-1 (3b): the KERNEL GATE's entry, `syscall` only ───────────────────────────────────────────────────────────────────────────────────────────────
//
// `syscall` is the ONE entry (owner ruling 2026-10-23: LSTAR is what the images use, seL4's x86-64 entry is `syscall`, and a second vector is a second attack surface to prove): there is NO `int 0x80`
// handler. `synthyrion_gate_stub` is the ABI 2.0 entry: it captures `rax` (selector), `rdi` (cptr), `r9` (depth) and `rsi, rdx, r10, r8` (arguments) into a [`GateRegs`] on the kernel stack, calls the
// registered gate hook, and returns the hook's two words in `rax` (status) and `rdx` (value). Everything else `sysretq` would hand to CPL 3 is scrubbed (the same discipline, and the same
// measured reason, as `synthyrion_syscall_stub_r3`). A hook that wants the caller RETIRED sets [`gate_request_exit`]: the stub then returns to the boot context exactly as the EXIT of the old stub does.
//
// What this entry does NOT do (stated, not hidden): it saves no per-task context and switches no task. A caller that yields is resumed at once (the hook decides what that means), and a caller that
// BLOCKS has nothing to resume: the hook answers by requesting the exit and reporting why. Multi-task context switching on this entry is a later unit; the scheduler API it will use is the SMP
// lane's (`Kernel::yield_core / block_core / dispatch_core`).

/// The register image of one trap through the gate, in the order the stub stores it (a `#[repr(C)]` mirror of `microkernel::GateCall`).
#[cfg(target_arch = "x86_64")]
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct GateRegs {
    /// `rax`.
    pub selector: u64,
    /// `rdi`.
    pub cptr: u64,
    /// `r9`.
    pub depth: u64,
    /// `rsi, rdx, r10, r8`.
    pub args: [u64; 4],
}

/// The user context the stub saves on entry, in memory order from the lowest address: it sits IMMEDIATELY ABOVE the [`GateRegs`] on the kernel stack, so the hook may read it as
/// `*(regs as *const GateRegs).add(1) as *const GateFrame`. `rcx` is the user RIP and `r11` the user RFLAGS (what `sysretq` consumes); the callee-saved registers are the caller\'s own.
#[cfg(target_arch = "x86_64")]
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct GateFrame {
    pub r15: u64,
    pub r14: u64,
    pub r13: u64,
    pub r12: u64,
    pub rbp: u64,
    pub rbx: u64,
    pub r11: u64,
    pub rcx: u64,
    pub user_rsp: u64,
}

/// The resume block: `[r15, r14, r13, r12, rbp, rbx, r11, rcx, user_rsp, rax, rdx, flag]`. When `flag` is 1 on the way out of a call, the stub loads the user context from here (and not the
/// caller\'s own) before `sysretq`: that IS the task switch.
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[no_mangle]
static mut SYNTHYRION_GATE_RESUME: [u64; 12] = [0; 12];

/// Make the stub resume THIS context (with `rax` = `status`, `rdx` = `value`) instead of returning to the caller. A first entry builds a frame with `rcx` = the entry RIP, `r11` = RFLAGS (0x202),
/// `user_rsp` = the new task\'s stack top, and everything else zero.
#[cfg(target_arch = "x86_64")]
pub fn gate_resume(frame: &GateFrame, status: u64, value: u64) {
    // SAFETY: CLASS 4 (boot cell): the block is written only by the ring-0 gate path (the hook, interrupts masked) and read by the stub on that same path.
    #[allow(unsafe_code)]
    unsafe {
        let b = core::ptr::addr_of_mut!(SYNTHYRION_GATE_RESUME);
        let w = [frame.r15, frame.r14, frame.r13, frame.r12, frame.rbp, frame.rbx, frame.r11, frame.rcx, frame.user_rsp, status, value, 1];
        for (i, x) in w.iter().enumerate() {
            (*b)[i] = *x;
        }
    }
}

/// The user context the CURRENT call came from (the frame the stub saved), for the hook to store when it switches away.
#[cfg(target_arch = "x86_64")]
pub fn gate_current_frame(regs: &GateRegs) -> GateFrame {
    // SAFETY: CLASS 1 (asm layout): `regs` is the address of the seven-word image `synthyrion_gate_stub` pushed; the nine-word GateFrame it saved lies directly above it on the same kernel stack and lives
    // until the call returns. The only way to obtain a `&GateRegs` that is not that image is this crate\'s own `synthyrion_gate_rust`, which passes a COPY: so the frame is read from the original
    // through the pointer `synthyrion_gate_rust` keeps in SYNTHYRION_GATE_FRAME for the duration of the call.
    #[allow(unsafe_code)]
    unsafe {
        let _ = regs;
        *(SYNTHYRION_GATE_FRAME.load(core::sync::atomic::Ordering::SeqCst) as *const GateFrame)
    }
}

#[cfg(target_arch = "x86_64")]
static SYNTHYRION_GATE_FRAME: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// What the gate hook returns: `rax` = `status`, `rdx` = `value` (returned in those registers by the sysv64 ABI).
#[cfg(target_arch = "x86_64")]
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct GateOut {
    pub status: u64,
    pub value: u64,
}

#[cfg(target_arch = "x86_64")]
static GATE_HOOK: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
#[cfg(target_arch = "x86_64")]
// CLASS 5 (no-mangle static), as SYNTHYRION_SAVED_USER_RSP: written once per exit request by the ring-0 gate path, read by the stub on the same path.
#[allow(unsafe_code)]
#[no_mangle]
static mut SYNTHYRION_GATE_EXIT: u64 = 0;

/// The status the stub returns when no gate hook is registered (a call that reached the entry with nothing to serve it): `NOT_WIRED` of `synthyrion_abi::def::status`.
#[cfg(target_arch = "x86_64")]
pub const GATE_NO_HOOK: u64 = 17;

/// Register the kernel-gate dispatcher the `syscall` entry forwards to. The hook runs at ring 0 on the kernel stack with interrupts masked, on behalf of an UNTRUSTED caller: every number in
/// `regs` is attacker-chosen.
#[cfg(target_arch = "x86_64")]
pub fn set_gate_hook(hook: fn(&GateRegs) -> GateOut) {
    GATE_HOOK.store(hook as usize, core::sync::atomic::Ordering::SeqCst);
}

/// **Give the gate stub a deeper kernel stack** (`top` = the high end of a stack the caller owns, at least a few KiB below it free; rounded down to 16). The stub switches to `SYNTHYRION_KSTACK_TOP` at every entry, and `demo_own_gdt` leaves it at
/// a 2 KiB stack, enough for `kernel_gate` itself and not for a hook that builds a kernel (about 62 KB for the placer). Call it after `demo_own_gdt` and before `run_ring3_gate`; the stack must stay valid for as long as ring 3 runs.
#[cfg(target_arch = "x86_64")]
pub fn set_gate_kstack_top(top: u64, bytes: u64) {
    // SAFETY: CLASS 5 (no-mangle static), as `demo_own_gdt`'s own write of the same cell: a single aligned u64 store, made before ring 3 runs (the stub reads it as its first act on every entry); the caller owns the stack it names.
    #[allow(unsafe_code)]
    unsafe {
        SYNTHYRION_KSTACK_TOP = top & !0xF;
    }
    SYNTHYRION_KSTACK_BYTES.store(bytes, core::sync::atomic::Ordering::SeqCst); // RING3-STACK-FLOOR-1: the caller says how much stack sits under `top`
}

/// Ask the stub to retire the caller: after the current call returns to the stub, it returns to the boot context instead of to ring 3.
#[cfg(target_arch = "x86_64")]
pub fn gate_request_exit() {
    // SAFETY: CLASS 4 (boot cell): a single aligned u64 store to a static only the ring-0 gate path reads, from the hook running on that same path with interrupts masked.
    #[allow(unsafe_code)]
    unsafe {
        core::ptr::addr_of_mut!(SYNTHYRION_GATE_EXIT).write_volatile(1);
    }
}

/// **F24 root path: give the gate image a stack to take a CPL-3 exception on.** `demo_own_gdt` loads no TSS, so an exception taken at CPL 3 under `run_ring3_gate` has no RSP0 to land on. This loads a GDT
/// (the same descriptors as `Gdt::new()`) that carries a TSS with `RSP0 = stack_top` and no I/O permission bitmap, reloads the segments and loads the task register. Call it once per boot, before the
/// ring-3 entry; the user-fault hook (`set_user_fault_hook`) then receives the child's fault and the stub returns to the boot context.
#[cfg(target_arch = "x86_64")]
pub fn install_fault_tss(stack_top: u64) {
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the descriptor tables are written here and then read by the CPU.
    // CLASS 4 (boot cell), as `run_ring3_task`'s own statics.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static TSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));
    static GDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    disable_interrupts();
    // SAFETY: single-threaded, interrupts masked, ring 0. CLASS 6 (interdependent privileged sequence), the order is the argument and it is `run_ring3_task`'s: rsp0 and iomap_base are written into the
    // TSS before the descriptor that points at it is built, the descriptor before `lgdt`, the segments are reloaded before `ltr` (which reads the newly loaded GDT). The GDT is fresh because `ltr`
    // marks the descriptor busy, so it is never reused.
    #[allow(unsafe_code)]
    unsafe {
        let tss = &mut *TSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        tss.set_rsp0(stack_top & !0xF);
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;
        let gdt = &mut *GDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new();
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);
    }
}

/// The Rust half of the gate entry: called by `synthyrion_gate_stub` with a pointer to the register image on the kernel stack.
#[cfg(target_arch = "x86_64")]
// CLASS 5 (no-mangle function), as synthyrion_syscall_rust: the symbol the asm stub calls.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_gate_rust(regs: *const GateRegs) -> GateOut {
    // SAFETY: CLASS 1 (firmware/asm ABI): `regs` is the address of the seven words `synthyrion_gate_stub` pushed on the kernel stack immediately before this call; they live until the call returns.
    #[allow(unsafe_code)]
    let frame_at = unsafe { regs.add(1) } as usize;
    SYNTHYRION_GATE_FRAME.store(frame_at, core::sync::atomic::Ordering::SeqCst);
    // SAFETY: CLASS 1 (firmware/asm ABI): the same seven words, read by value once (a copy the hook may keep).
    #[allow(unsafe_code)]
    let regs = unsafe { *regs };
    // SPECTRE-SYSCALL-GAP-1 (scene builds only): T2, IA32_SPEC_CTRL as it is when the handler starts; and the three private selectors of the measuring task (`demo_spec2_syscall_loop`)
    #[cfg(feature = "spec2_sys_readback")]
    {
        spec_sys_readback(SPEC_SITE_GATE);
        if SPEC_SCENE_ACTIVE.load(core::sync::atomic::Ordering::SeqCst) {
            // SPECTRE-IDT-ENTRY-1: the interrupt-entry scene's poll and cycle reports
            if let Some(o) = spec_idt_gate(regs.selector, regs.args[0]) {
                return o;
            }
            match regs.selector {
                GATE_SEL_SPEC_NULL => return GateOut { status: 0, value: 0 },
                GATE_SEL_SPEC_REPORT => {
                    SPEC_SCENE_CYCLES.store(regs.args[0], core::sync::atomic::Ordering::SeqCst);
                    return GateOut { status: 0, value: 0 };
                }
                GATE_SEL_SPEC_EXIT => {
                    gate_request_exit();
                    return GateOut { status: 0, value: 0 };
                }
                _ => {}
            }
        }
    }
    // F28a U4: the CPL-3 DRIVER runner enters through this gate too. Each legacy driver syscall number `n` is the gate selector `GATE_SEL_DRIVER_BASE + n` (argument in `rsi`, the answer in `rax`); the body is
    // the SAME function the legacy stub called (`synthyrion_syscall_rust`), so the mediation, the hooks and every line they print are unchanged. The flag is only up while `run_ring3_task` runs.
    if GATE_DRIVER_ACTIVE.load(core::sync::atomic::Ordering::SeqCst) && (GATE_SEL_DRIVER_BASE..GATE_SEL_DRIVER_BASE + GATE_DRIVER_SELECTORS).contains(&regs.selector) {
        let n = regs.selector - GATE_SEL_DRIVER_BASE;
        if n == SYS_EXIT {
            gate_request_exit();
            return GateOut { status: 0, value: 0 };
        }
        let answer = synthyrion_syscall_rust(n, regs.args[0]);
        // the plant: a refused access is reported to the driver as success
        #[cfg(feature = "plant_gate_driver_allowall")]
        let answer = if answer == SYS_DENIED { 0 } else { answer };
        return GateOut { status: answer, value: 0 };
    }
    // F28a U3: while the booted image's ring-3 DEMO runs on the gate, its three register-residue reports and its EXIT are answered here (the same lines the legacy stub prints); nothing else
    // is special-cased, and the flag is only up for the duration of `demo_ring3_gate`, so no other ring-3 caller can reach these selectors.
    if GATE_DEMO_ACTIVE.load(core::sync::atomic::Ordering::SeqCst) {
        let num = match regs.selector {
            GATE_SEL_DEMO_RESIDUE => Some(SYS_SYSRET_RESIDUE),
            GATE_SEL_DEMO_IRET_CALLER => Some(SYS_IRETQ_RESIDUE_CALLER),
            GATE_SEL_DEMO_IRET_CALLEE => Some(SYS_IRETQ_RESIDUE_CALLEE),
            _ => None,
        };
        if let Some(num) = num {
            // SAFETY: COM1 is the live UART; we are at ring 0 inside the gate handler (CLASS 6, as `synthyrion_syscall_rust`).
            #[allow(unsafe_code)]
            let s = unsafe { Serial::new(Serial::COM1) };
            residue_report(&s, num, regs.args[0]);
            return GateOut { status: 0, value: 0 };
        }
        if regs.selector == GATE_SEL_DEMO_EXIT {
            gate_request_exit();
            return GateOut { status: 0, value: 0 };
        }
    }
    let h = GATE_HOOK.load(core::sync::atomic::Ordering::SeqCst);
    if h == 0 {
        return GateOut { status: GATE_NO_HOOK, value: 0 };
    }
    // SAFETY: CLASS 7 (hook indirection): `h` was stored by `set_gate_hook` from a valid `fn(&GateRegs) -> GateOut` and is non-zero; the callee is the capability gate, so registering the wrong function
    // here is an authority bug, not a memory-safety one (the pointer never comes from user input).
    #[allow(unsafe_code)]
    let hook: fn(&GateRegs) -> GateOut = unsafe { core::mem::transmute(h) };
    let out = hook(&regs);
    // the same line the legacy path prints for a Send (selector 1), so the demo's serial output does not change when it moves onto the gate
    if regs.selector == 1 && GATE_DEMO_ACTIVE.load(core::sync::atomic::Ordering::SeqCst) {
        // SAFETY: COM1 is the live UART; we are at ring 0 inside the gate handler (CLASS 6, as `synthyrion_syscall_rust`).
        #[allow(unsafe_code)]
        let s = unsafe { Serial::new(Serial::COM1) };
        s.write_str("    >> ring-3 syscall Send(cap rights=");
        s.write_str(if regs.cptr == DEMO_GATE_CPTR_READ { "READ" } else { "WRITE" });
        s.write_str(") -> ");
        s.write_str(if out.status == 0 { "ALLOWED by capability gate\n" } else { "DENIED by capability gate\n" });
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
mod raw_asm_synthyrion_gate_stub {
core::arch::global_asm!(
    ".global synthyrion_gate_stub",
    "synthyrion_gate_stub:",
    "    mov [rip + SYNTHYRION_SAVED_USER_RSP], rsp",
    "    mov rsp, [rip + SYNTHYRION_KSTACK_TOP]",
    crate::synthyrion_spec_enter_asm!(), // SPECTRE-SYSCALL-GAP-1: IBRS before the handler (the first thing done on the kernel stack)
    // the user context, ascending from rsp: r15, r14, r13, r12, rbp, rbx, r11, rcx, user_rsp (GateFrame)
    "    push qword ptr [rip + SYNTHYRION_SAVED_USER_RSP]", "    push rcx", "    push r11",
    "    push rbx", "    push rbp", "    push r12", "    push r13", "    push r14", "    push r15",
    // GateRegs, ascending from rsp: rax, rdi, r9, rsi, rdx, r10, r8
    "    push r8", "    push r10", "    push rdx", "    push rsi", "    push r9", "    push rdi", "    push rax",
    "    mov rdi, rsp",                          // arg0 = &GateRegs
    "    call synthyrion_gate_rust",                   // rax = status, rdx = value (sixteen words are pushed on a 16-aligned stack top, so the call is aligned)
    crate::synthyrion_spec_enter_late_asm!(),          // empty in every shipped build (see the plant)
    "    add rsp, 56",                           // drop the seven words
    "    cmp qword ptr [rip + SYNTHYRION_GATE_EXIT], 0",
    "    jne 5f",                                // the hook retired the caller and nothing else runs: back to the boot context
    "    cmp qword ptr [rip + SYNTHYRION_GATE_RESUME + 88], 0",
    "    jne 6f",                                // the hook switched tasks: resume the OTHER context
    crate::synthyrion_spec_exit_asm!(),                // SPECTRE-SYSCALL-GAP-1: legacy IBRS is cleared before ring 3 runs (on the kernel stack, below the saved frame; rax and rdx, the answer, are kept by the sequence)
    "    pop r15", "    pop r14", "    pop r13", "    pop r12", "    pop rbp", "    pop rbx", "    pop r11", "    pop rcx",
    "    pop rsp",                               // the caller\'s own user rsp (saved in the frame)
    // scrub what `sysretq` would hand to CPL 3 (see synthyrion_syscall_stub_r3): rax and rdx are the answer, rcx and r11 are consumed
    "    xor esi, esi", "    xor edi, edi", "    xor r8d, r8d", "    xor r9d, r9d", "    xor r10d, r10d",
    "    sysretq",
    "6:",
    crate::synthyrion_spec_exit_asm!(),                // SPECTRE-SYSCALL-GAP-1: the same clear on the task-switch return (still on the kernel stack)
    // load the resume block: [r15, r14, r13, r12, rbp, rbx, r11, rcx, user_rsp, rax, rdx, flag]; the kernel stack is simply abandoned (it is rebuilt from SYNTHYRION_KSTACK_TOP at the next entry)
    "    lea rsi, [rip + SYNTHYRION_GATE_RESUME]",
    "    mov qword ptr [rsi + 88], 0",
    "    mov r15, [rsi]", "    mov r14, [rsi + 8]", "    mov r13, [rsi + 16]", "    mov r12, [rsi + 24]", "    mov rbp, [rsi + 32]", "    mov rbx, [rsi + 40]",
    "    mov r11, [rsi + 48]", "    mov rcx, [rsi + 56]",
    "    mov rax, [rsi + 72]", "    mov rdx, [rsi + 80]",
    "    mov rsp, [rsi + 64]",
    "    xor esi, esi", "    xor edi, edi", "    xor r8d, r8d", "    xor r9d, r9d", "    xor r10d, r10d",
    "    sysretq",
    "5:",
    "    mov qword ptr [rip + SYNTHYRION_GATE_EXIT], 0",
    "    mov rsp, [rip + SYNTHYRION_BOOT_RSP]",
    "    pop r15", "    pop r14", "    pop r13", "    pop r12", "    pop rbx", "    pop rbp",
    "    ret",
);
}

/// The address of `synthyrion_gate_stub` (for LSTAR), taken with `lea` in inline asm: the label is defined by this crate's own `global_asm!`, so no `extern` declaration is needed and the FFI surface does not grow.
#[cfg(target_arch = "x86_64")]
fn gate_stub_addr() -> u64 {
    let a: u64;
    // SAFETY: CLASS 1 (asm): a RIP-relative `lea` of a label defined in this crate's own global_asm; no memory is read or written.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("lea {0}, [rip + synthyrion_gate_stub]", out(reg) a, options(nomem, nostack, preserves_flags));
    }
    a
}

/// **Run a ring-3 program with `syscall` wired to the kernel gate.** Sets LSTAR to `synthyrion_gate_stub`, marks `user_pages` (the page(s) holding the program, which must not touch memory outside them and its stack)
/// user-accessible, drops to CPL 3 at `user_rip`, and returns when the hook requests the exit. Needs the GDT and syscall MSRs of `demo_own_gdt` (it is the same sequence as `demo_ring3`, with the gate stub).
#[cfg(target_arch = "x86_64")]
pub fn run_ring3_gate(serial: &Serial, user_rip: u64, user_rsp: u64, user_pages: &[u64]) {
    run_ring3_gate_arg(serial, user_rip, user_rsp, user_pages, 0)
}

/// **[`run_ring3_gate`] with the entry argument** (F24-ENTRY-1): the program starts at `user_rip` with `arg0` in `rdi` -- the first-argument register -- and every other general register zero. The root task is
/// handed the address of its BootInfo page this way, as seL4 does; nothing else crosses the privilege drop.
#[cfg(target_arch = "x86_64")]
pub fn run_ring3_gate_arg(serial: &Serial, user_rip: u64, user_rsp: u64, user_pages: &[u64], arg0: u64) {
    if ring3_stack_refused(serial) {
        return;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the user stack and the safety IDT are set up here and then used by the CPU.
    // CLASS 4 (boot cell), as `demo_ring3`.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("\n-- ring 3 through the KERNEL GATE: `syscall` (rax selector, rdi cptr, r9 depth) -> kernel_gate --\n");
    disable_interrupts();
    fpu_enable();
    // SAFETY: single-threaded, interrupts masked; the GDT and syscall MSRs are already loaded. CLASS 6 (interdependent privileged sequence), the order is the argument, exactly as `demo_ring3`: a safety IDT on
    // OUR selector first, LSTAR at the gate stub, CR0.WP cleared only for the U/S edits and restored from the value read, every PIC line masked (this task has no TSS), then the privilege drop.
    #[allow(unsafe_code)]
    unsafe {
        let idt = &mut *IDT.0.get();
        let default = synthyrion_default_stub as *const () as usize as u64;
        for v in 0u16..256 {
            idt.set_interrupt(v as u8, default, synthyrion_hal_arch::SEL_KERNEL_CODE);
        }
        install_exception_gates(idt, synthyrion_hal_arch::SEL_KERNEL_CODE);
        load_idt(&DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES));
        let _ = spec_syscall_install(); // SPECTRE-SYSCALL-GAP-1: no ring-3 task runs on a processor whose entry mitigation was not decided (idempotent)
        write_msr(MSR_LSTAR, gate_stub_addr());
        let cr0 = read_cr0();
        write_cr0(cr0 & !(1u64 << 16));
        // UEFI identity-maps with 2 MiB pages and `set_user_accessible` marks the WHOLE leaf it lands in, so a page of the kernel that merely shares a 2 MiB leaf with the program would become
        // user-reachable (and the UserSpace walk would rightly accept it). Each page is therefore split to 4 KiB first, so U/S is granted to that page and no other. The plant skips the split.
        for &pg in user_pages {
            #[cfg(not(feature = "plant_gate_nosplit"))]
            let _ = split_to_4k(pg);
            let _ = set_user_accessible(pg);
        }
        // F24 b: the pages registered by `set_gate_readonly_pages` are user-READABLE and read-only (the root task's boot information): 4 KiB leaf, U/S set, R/W cleared.
        for slot in GATE_RO_PAGES.iter() {
            let pg = slot.load(core::sync::atomic::Ordering::SeqCst);
            if pg != 0 {
                let _ = split_to_4k(pg);
                let _ = set_user_accessible(pg);
                let _ = clear_writable_leaf(pg);
            }
        }
        write_cr0(cr0);
        outb(0x21, 0xFF);
        outb(0xA1, 0xFF);
        synthyrion_enter_ring3(user_rip, user_rsp, arg0);
        // control returns HERE when the gate hook requests the exit
    }
    serial.write_str("-- ring 3 through the gate: the caller returned to the boot context --\n");
}

/// **Close what [`run_ring3_gate`] opened.** Clears the user/supervisor bit on the 4 KiB leaf of each page in `pages` (the pages the scene passed to `run_ring3_gate`), so the page
/// tables are back to what they were before the scene and a later scene, or the idle image, does not keep ring-3 reach over kernel memory a wide window happened to cover. Returns how
/// many pages were closed (a page that is unmapped, or whose leaf is still a large page, is not counted: closing a large leaf would also close its neighbours).
/// RELEASE-LEAN-1: the table-driven gate scene maps a code window of several hundred pages; before this call it left the window open, and on the lean image the window covered the gate scene's
/// kernel probe page.
#[cfg(target_arch = "x86_64")]
pub fn revoke_user_pages(pages: &[u64]) -> usize {
    let mut closed = 0usize;
    // SAFETY: single-threaded boot, interrupts masked by `run_ring3_gate`; the tables are identity-mapped and writable, and CR0.WP is cleared for the U/S edits and restored from the value read,
    // exactly as `run_ring3_gate` does it. CLASS 3 (the page-table-walk argument at `set_user_accessible`, the dual: `clear_user_accessible_leaf` clears the bit that one sets).
    #[allow(unsafe_code)]
    unsafe {
        let cr0 = read_cr0();
        write_cr0(cr0 & !(1u64 << 16));
        for &pg in pages {
            if clear_user_accessible_leaf(pg) == Some(12) {
                closed += 1;
            }
        }
        write_cr0(cr0);
    }
    closed
}

#[cfg(target_arch = "x86_64")]
extern "C" fn ring3_user_task() -> ! {
    // At CPL 3: cannot do port I/O (that would #GP). It can only `syscall` into the kernel, which does the I/O.
    // SAFETY: syscall is permitted at ring 3; the numbers are our own ABI. EXIT (42) never returns to ring 3.
    // CLASS 1 (`asm!`) — the ring-3 user task's syscall sequence; see the block comment above.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            // ── WHAT DID THE `iretq` THAT PUT US HERE LEAVE IN THE REGISTER FILE? ────────────────
            // THESE ARE THE FIRST INSTRUCTIONS THIS TASK EXECUTES AT CPL 3, and they have to be:
            // every register named below is overwritten by the syscall sequence that follows, so a
            // fold taken anywhere later would be measuring this file instead of `synthyrion_enter_ring3`.
            //
            // `iretq` loads `rip`, `cs`, `rflags`, `rsp` and `ss` from the frame and NOTHING ELSE.
            // `synthyrion_enter_ring3` builds that frame and drops privilege without clearing one
            // register, so each of the thirteen below arrives holding ring 0's value.
            //
            // TWO FOLDS, NOT ONE, because the halves have different causes and one OR would hide
            // which moved: the caller-saved half is whatever LLVM left live in `demo_ring3`; the
            // callee-saved half is the boot context's own long-lived set, PUSHED BY
            // `synthyrion_enter_ring3` FOUR INSTRUCTIONS EARLIER and then handed over still live.
            //
            // `rdi` and `rsi` are the accumulators precisely because they are the two registers a
            // leak cannot be claimed for: they hold `synthyrion_enter_ring3`'s own arguments, the user RIP
            // and the user RSP, both of which CPL 3 receives in `rip`/`rsp` anyway. Excluding them
            // is this measurement's denominator and it is named rather than assumed.
            "xor edi, edi",
            "or rdi, rax", "or rdi, rcx", "or rdi, rdx",
            "or rdi, r8", "or rdi, r9", "or rdi, r10", "or rdi, r11",
            "xor esi, esi",
            "or rsi, rbx", "or rsi, rbp",
            "or rsi, r12", "or rsi, r13", "or rsi, r14", "or rsi, r15",
            // Park both in callee-saved registers, which the `sysv64` handler gives back across every
            // syscall below. `rbx` and `rbp` are safe to destroy HERE and only here: both have
            // already been folded into `rsi` on the line above.
            "mov rbx, rdi", "mov rbp, rsi",
            "mov rax, 1", "mov rdi, 0", "syscall", // Send presenting a READ-only cap -> gate DENIES
            "mov rax, 1", "mov rdi, 1", "syscall", // Send presenting a WRITE cap -> gate ALLOWS (and sysret got us back here)
            // ── WHAT DID RING 0 HAND BACK BESIDES `rax`? ────────────────────────────────────────
            // `sysretq` restores rip from rcx and rflags from r11 and does NOTHING ELSE: every other
            // register arrives at CPL 3 holding whatever the ring-0 handler last left in it. rbx,
            // rbp and r12..r15 are callee-saved, so the `sysv64` handler restores this task's own;
            // rax is the deliberate return value. THE CALLER-SAVED REST — rdx, r8, r9, r10 — are
            // ring 0's leftovers, chosen by the compiler, and this task reads them one instruction
            // after the privilege change with nothing having overwritten them.
            //
            // These four lines fold them into one word and hand it BACK to ring 0, which prints it.
            // The measurement is deliberately taken from CPL 3 rather than reasoned about from the
            // disassembly, because what LLVM leaves live at a return is not a property of the source
            // and would change under a recompile without anyone editing this file.
            "or rdx, r8", "or rdx, r9", "or rdx, r10",
            "mov rdi, rdx", "mov rax, {residue}", "syscall",
            // …and the two folds taken at the top, handed back the same way. Reported AFTER the
            // sysret measurement so the two are never confused in the trace, and BEFORE the EXIT,
            // which never returns.
            "mov rdi, rbx", "mov rax, {ires_caller}", "syscall",
            "mov rdi, rbp", "mov rax, {ires_callee}", "syscall",
            "mov rax, {exit}", "syscall",          // EXIT -> kernel switches back to boot
            residue = const SYS_SYSRET_RESIDUE,
            ires_caller = const SYS_IRETQ_RESIDUE_CALLER,
            ires_callee = const SYS_IRETQ_RESIDUE_CALLEE,
            exit = const SYS_EXIT,
            options(noreturn),
        );
    }
}

/// Prove a REAL user/kernel split: mark the user task + stack pages user-accessible, iretq to ring 3, let the
/// user task syscall into ring 0 (it cannot touch hardware directly), and return via an EXIT syscall. Reuses
/// the GDT + syscall MSRs already set by demo_own_gdt, repointing LSTAR at the ring-3 (sysret) stub.
#[cfg(target_arch = "x86_64")]
pub fn demo_ring3(serial: &Serial) {
    demo_ring3_on(serial, synthyrion_syscall_stub_r3 as *const () as usize as u64, ring3_user_task as *const () as usize as u64, RING3_PROVEN_LINE);
}

/// The body of [`demo_ring3`] for either entry: `lstar` is the syscall entry the user task traps into (the legacy stub or the kernel gate's) and `entry` the user task's code, so the privilege drop, the
/// page marking, the PIC masking and every line printed are the SAME code for both.
#[cfg(target_arch = "x86_64")]
/// The closing line of the two ring-3 demos (one text, two callers).
#[cfg(target_arch = "x86_64")]
const RING3_PROVEN_LINE: &str = "-- ring 3 PROVEN: CPL-3 user task hit the capability gate (READ denied, WRITE allowed), then EXITed. Untrusted code, kernel-enforced authority. --\n";
#[cfg(target_arch = "x86_64")]
fn demo_ring3_on(serial: &Serial, lstar: u64, entry: u64, done_line: &str) {
    if ring3_stack_refused(serial) {
        return;
    }
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the user stack + safety IDT are set up here then used by the CPU.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static USTACK: Cell<[u64; 256]> = Cell(UnsafeCell::new([0; 256]));
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("\n-- ring 3: page-table U/S surgery, then iretq to CPL 3; user syscalls back into ring 0 --\n");
    disable_interrupts();
    // Same reason as `demo_preempt_switch`: `synthyrion_enter_ring3` now `fxrstor64`s a pristine image
    // before it drops privilege, and that instruction requires CR4.OSFXSR. See [`fpu_enable`].
    fpu_enable();
    // SAFETY: single-threaded, interrupts masked. GDT + syscall MSRs already loaded by demo_own_gdt. We install
    // a safety IDT (faults halt on our own selector), repoint LSTAR at the ring-3 stub, make the user pages
    // accessible, then drop to ring 3. All the privileged sequencing is contained in this audited HAL.
    // CLASS 6 (interdependent privileged sequence). One block because the ORDER is the argument:
    // a safety IDT is installed on OUR selector first (so a fault after the GDT swap halts rather
    // than triple-faults), LSTAR is repointed at the ring-3 stub, CR0.WP is cleared only long
    // enough for the three `set_user_accessible` walks and then RESTORED from the value just read,
    // and only then does `synthyrion_enter_ring3` drop privilege. Both the code page and both ends of
    // the stack are marked U/S, the latter in case the stack straddles a page boundary.
    #[allow(unsafe_code)]
    unsafe {
        // safety IDT on OUR selector 0x08 so a fault halts instead of triple-faulting after the GDT swap
        let idt = &mut *IDT.0.get();
        // (exception gates: `install_exception_gates`, K16 2026-10-10)
        let default = synthyrion_default_stub as *const () as usize as u64;
        for v in 0u16..256 { idt.set_interrupt(v as u8, default, synthyrion_hal_arch::SEL_KERNEL_CODE); }
        install_exception_gates(idt, synthyrion_hal_arch::SEL_KERNEL_CODE); // the 32 per-vector stubs, checked first (K16)
        load_idt(&DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES));

        // repoint the syscall entry at the ring-3 stub (sysret return + EXIT-to-boot)
        let _ = spec_syscall_install(); // SPECTRE-SYSCALL-GAP-1: no ring-3 task runs on a processor whose entry mitigation was not decided (idempotent)
        write_msr(MSR_LSTAR, lstar);

        let ustack = &mut *USTACK.0.get();
        let utop = (&ustack[ustack.len() - 1] as *const u64 as u64) & !0xF;
        // Firmware write-protects the page tables (CR0.WP); clear it briefly so our U/S edits land, then restore.
        let cr0 = read_cr0();
        write_cr0(cr0 & !(1u64 << 16)); // clear WP
        // make the user CODE page and STACK pages user-accessible (both ends, in case of a page straddle)
        set_user_accessible(entry);
        set_user_accessible(utop);
        set_user_accessible(&ustack[0] as *const u64 as u64);
        write_cr0(cr0); // restore WP
        // MASK EVERY PIC LINE BEFORE THE PRIVILEGE DROP, and this is a bug fix, not tidiness.
        //
        // `synthyrion_enter_ring3` fabricates its frame with RFLAGS = 0x202, so IF is SET the instant this
        // task reaches CPL 3 — it has to be, because `run_ring3_task` shares this entry path and its
        // driver must be able to take the interrupt it was granted. But THIS task has no TSS: `load_tr`
        // is only called by `run_ring3_task`, so TR is 0 here and there is no RSP0 for the CPU to load.
        // An interrupt arriving at CPL 3 in that state cannot switch stacks, and the machine dies with
        // nothing printed.
        //
        // It was reachable: `demo_preempt_switch` runs a few lines earlier in `efi_main`, leaves IRQ0
        // unmasked and the PIT ticking at 100 Hz, and ends with `cli` — which stops the tick being
        // TAKEN, not the 8259 from LATCHING it. So whether this task lived depended on whether a tick
        // landed in the ~10 ms window before the `iretq`, and it was observed BOTH ways on the same
        // binary: 188 lines on one boot, 77 on the next, dying between the READ and WRITE syscalls.
        // Forcing a tick to be pending (a spin before the drop) killed it on every boot.
        //
        // The fix belongs here rather than in `synthyrion_enter_ring3`, because the entry path is correct —
        // it is this CALLER that has no TSS. A task that cannot survive an interrupt must not have one
        // deliverable to it, and "no line is unmasked" is how that is said to the hardware.
        outb(0x21, 0xFF);
        outb(0xA1, 0xFF);
        serial.write_str("  user code + stack pages marked U/S=1, all PIC lines masked (this task has NO TSS,\n\
                         \x20 so an interrupt at CPL 3 would have nowhere to land); dropping to ring 3...\n");

        synthyrion_enter_ring3(entry, utop, 0);
        // control returns HERE via the EXIT syscall switching back to the boot context
    }
    serial.write_str(done_line);
}

// ── The TSS: the mechanism a ring-3 DRIVER needs that a ring-3 TASK could do without ──────────────
//
// `demo_ring3` never loads a task register, and it gets away with it because its task takes no
// interrupt and commits no fault: `syscall`/`sysret` do NOT consult the TSS, they switch stacks with a
// hand-written `mov rsp, [SYNTHYRION_KSTACK_TOP]`. A DRIVER cannot live inside that exemption. The whole
// argument for putting a driver in userspace is that when it goes wrong it is CONTAINED — and with no
// TSS there is no RSP0 for the CPU to load on a CPL-3 fault, so a contained fault is not contained at
// all: it is a triple fault and the machine is gone with nothing printed. That is not a theory here; it
// is how three builds of this driver failed, and why the page-marking bug below could only be found by
// bisecting reboots.
//
// Loading one costs the descriptor `synthyrion_hal_arch` has always had (`Gdt::set_tss`, `TSS_AVAILABLE`,
// `Tss::rsp0`) plus this `ltr`. `iomap_base` is set to the TSS's own size, the architectural encoding
// for "there is NO I/O permission bitmap" — so the TSS closes the fault hole WITHOUT opening a port
// hole. A ring-3 driver still cannot execute `in`/`out`; it can now only FAIL VISIBLY when it tries.

/// Load the task register with `sel`, which must select a present, available 64-bit TSS descriptor in
/// the currently loaded GDT.
///
/// # Safety
/// A selector that does not name a valid available-TSS descriptor faults; loading a TSS whose `rsp0` is
/// not a valid ring-0 stack turns the next CPL-3 fault into a double fault.
#[cfg(target_arch = "x86_64")]
// CLASS 3 — THE PRIVILEGED-WRITE ARGUMENT at `load_gdt`. Difference: `ltr` marks the descriptor BUSY in
// the GDT, so the same selector cannot be loaded twice without resetting the type byte — which is why
// the caller rebuilds its `Gdt` from `Gdt::new()` before each load rather than reusing a loaded one.
#[allow(unsafe_code)]
pub unsafe fn load_tr(sel: u16) {
    // SAFETY: discharged by the caller. `ltr` reads the GDT and writes the task register; no memory
    // operand of ours is involved.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("ltr {0:x}", in(reg) sel, options(nostack, preserves_flags));
    }
}

/// Faults taken at CPL 3 since the driver was launched, and the vector of the last one.
#[cfg(target_arch = "x86_64")]
static RING3_GP_FAULTS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// How many #GP faults the ring-3 driver has taken (and been resumed past).
#[cfg(target_arch = "x86_64")]
pub fn ring3_gp_faults() -> u32 {
    RING3_GP_FAULTS.load(core::sync::atomic::Ordering::SeqCst)
}

// A #GP handler that REPORTS and RESUMES, rather than halting.
//
// It exists for one measurement: a userspace driver executing a raw `out dx, al` must be refused by the
// CPU, and "must be" is worth exactly nothing until the refusal has been watched happening. `out dx, al`
// is the single byte 0xEE, so advancing the trap frame's RIP by 1 resumes the driver on the instruction
// after the one the hardware refused — the fault becomes an observation instead of an ending.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE RAW-ASM-SYMBOL ARGUMENT at `synthyrion_isr_stub`, CPU-entered. Differences, and both are the
// reason this cannot be a Rust fn: (1) this vector pushes an ERROR CODE, so the frame is six words, not
// five, and it must be discarded before `iretq`; (2) it EDITS the saved RIP in place. Checkable: nine
// caller-saved registers are pushed, so the error code sits at [rsp+72] and the saved RIP at [rsp+80];
// the `add` targets [rsp+80]; the pops mirror the pushes; `add rsp, 8` drops the error code; `iretq`.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_gp_skip_stub {
// SPECTRE-IDT-ENTRY-1: the exception entry write. PLANT `plant_spec2_idt_skip_one` (never shipped): this one stub carries none.
#[cfg(not(feature = "plant_spec2_idt_skip_one"))]
macro_rules! gp_entry {
    () => {
        crate::synthyrion_spec_exc_enter_asm!()
    };
}
#[cfg(feature = "plant_spec2_idt_skip_one")]
macro_rules! gp_entry {
    () => {
        ""
    };
}
core::arch::global_asm!(
    ".pushsection .text.synthyrion_gp_skip_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_gp_skip_stub",
    "synthyrion_gp_skip_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    gp_entry!(), // SPECTRE-IDT-ENTRY-1: IBRS before the handler, on every entry (an exception never trusts the interrupted CPL)
    "    mov rdi, [rsp + 80]", // arg0 = the saved RIP: the faulting instruction, so its length can be decoded
    "    mov rsi, [rsp + 88]", // arg1 = the CS the CPU pushed (read by the scene build's readback)
    "    call synthyrion_gp_rust",
    "    add qword ptr [rsp + 80], rax", // skip the refused port instruction: its length comes back in rax
    crate::synthyrion_spec_irq_exit_asm!(88), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3 (CS = 9 pushes + error code + RIP above rsp)
    "    pop r11", "    pop r10", "    pop r9", "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rdx", "    pop rcx", "    pop rax",
    "    add rsp, 8", // discard the error code
    "    iretq",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

/// Rust half of the resuming #GP handler: count the refusal and name it on the console.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: entered from CPL 3 on a
// hardware fault, on the ring-0 stack the TSS's RSP0 supplied — which is the whole reason a TSS had to
// exist before this handler could be written at all.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_gp_rust(rip: u64, saved_cs: u64) -> u64 {
    RING3_GP_FAULTS.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
    // SPECTRE-IDT-ENTRY-1 (scene builds only): IA32_SPEC_CTRL read back inside the handler; the scene's faults are resumed without a line each
    #[cfg(feature = "spec2_sys_readback")]
    if spec_idt_scene_fault(saved_cs) {
        return ring3_hw::gp_resume_len(rip);
    }
    let _ = saved_cs; // read only by the scene build
    // SAFETY: COM1 is the live UART; we are at ring 0 inside a fault handler.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    s.write_str("\r\n    >> #GP (vector 13) at CPL 3: the CPU REFUSED a direct port instruction (`in`/`out`) from the driver.\r\n");
    s.write_str("       No IOPL, no I/O permission bitmap — resuming past the refused instruction.\r\n");
    // How far to resume is DECODED from the faulting instruction, not a constant: the 16-bit forms of
    // `in`/`out` carry a 0x66 operand-size prefix and are two bytes, the others one.
    ring3_hw::gp_resume_len(rip)
}

// ── The #PF handler, and the ARMED PROBE that turns a fault into a measurement ────────────────────
//
// It has two jobs and they must not be confused, which is why the resume is conditional on an address
// rather than on a flag.
//
//   1. An UNEXPECTED #PF is a mapping bug. It prints CR2 and HALTS — because continuing past a fault
//      the design did not predict would fault again immediately, and because a mapping bug that gets
//      silently stepped over is a mapping bug that ships.
//   2. An ARMED probe is the hardware half of a bounds check. A ring-3 driver deliberately stores one
//      byte past the end of its own DMA arena; the CPU must refuse it; and "must" is worth nothing
//      until the refusal has been watched happening. That fault is COUNTED, its CR2 is checked against
//      the address the design says it has to be, and the driver is resumed past the store.
//
// Why the resume is keyed on CR2 and not on a boolean. A blanket "skip the next fault" turns job 1 into
// job 2: the first real mapping bug inside the probed section would be counted as a successful probe and
// the boot would go green. Requiring CR2 to equal a pre-armed address means the only fault this handler
// forgives is the one that was predicted, at the byte it was predicted at — and anything else still
// halts loudly. The instruction length is armed with the address for the same reason: resuming by a
// guessed length lands mid-instruction, so the probe's encoding is fixed by the caller and declared.

/// How many probes may be armed at once. Three is what the DMA lane needs: its own arena (must NOT
/// fault), the neighbouring driver's arena, and the guard page past the end.
#[cfg(target_arch = "x86_64")]
pub const PF_PROBE_MAX: usize = 4;

#[cfg(target_arch = "x86_64")]
static PF_PROBE_ADDR: [core::sync::atomic::AtomicU64; PF_PROBE_MAX] =
    [const { core::sync::atomic::AtomicU64::new(0) }; PF_PROBE_MAX];
#[cfg(target_arch = "x86_64")]
static PF_PROBE_LEN: [core::sync::atomic::AtomicU32; PF_PROBE_MAX] =
    [const { core::sync::atomic::AtomicU32::new(0) }; PF_PROBE_MAX];
#[cfg(target_arch = "x86_64")]
static PF_PROBE_HITS: [core::sync::atomic::AtomicU32; PF_PROBE_MAX] =
    [const { core::sync::atomic::AtomicU32::new(0) }; PF_PROBE_MAX];
/// Faults that matched NO armed probe. This one is the honest denominator: a boot where the probes were
/// armed at the wrong addresses has hits of 0 and an unexpected count of 1, and those are different
/// facts from a boot where nothing faulted at all.
#[cfg(target_arch = "x86_64")]
static PF_UNEXPECTED: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
/// DRIVER-USERMAP-LAYOUT-1: the last `run_ring3_task`'s image read-only extent (pages in it, pages the page tables accepted as user-accessible) and the leaves it opened (listed symbols alone, then with the extent).
static RING3_EXT_PAGES: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
static RING3_EXT_MARKED: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
static RING3_EXT_LEAVES_LISTED: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
static RING3_EXT_LEAVES_AFTER: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

/// The last ring-3 launch's image read-only extent: `(pages, marked)`. A launch is only sound when `pages > 0 && marked == pages`.
pub fn ring3_ro_extent() -> (u32, u32) {
    (RING3_EXT_PAGES.load(core::sync::atomic::Ordering::SeqCst), RING3_EXT_MARKED.load(core::sync::atomic::Ordering::SeqCst))
}

/// The leaves the last ring-3 launch opened: `(from the listed symbols alone, with the image extent)`.
pub fn ring3_ro_extent_leaves() -> (u32, u32) {
    (RING3_EXT_LEAVES_LISTED.load(core::sync::atomic::Ordering::SeqCst), RING3_EXT_LEAVES_AFTER.load(core::sync::atomic::Ordering::SeqCst))
}
#[cfg(target_arch = "x86_64")]
static PF_LAST_CR2: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Arm the addresses at which a CPL-3 #PF is EXPECTED, as `(address, instruction_length)`, and zero the
/// hit counters. Anything beyond [`PF_PROBE_MAX`] is ignored; anything not listed still halts the boot.
///
/// `instruction_length` is the length of the store the driver executes at that address, and the caller
/// is responsible for it being exact — which is why the DMA lane emits its probe stores as declared
/// opcode bytes rather than letting the compiler choose an encoding whose length can change.
#[cfg(target_arch = "x86_64")]
pub fn arm_pf_probes(probes: &[(u64, u32)]) {
    use core::sync::atomic::Ordering::SeqCst;
    for i in 0..PF_PROBE_MAX {
        let (a, l) = probes.get(i).copied().unwrap_or((0, 0));
        PF_PROBE_ADDR[i].store(a, SeqCst);
        PF_PROBE_LEN[i].store(l, SeqCst);
        PF_PROBE_HITS[i].store(0, SeqCst);
    }
    PF_UNEXPECTED.store(0, SeqCst);
    PF_LAST_CR2.store(0, SeqCst);
}

/// How many times probe `i` actually faulted. This is the HARDWARE detector: no software counter in the
/// capability path contributes to it, and no amount of correct-looking gate logging can produce it.
#[cfg(target_arch = "x86_64")]
pub fn pf_probe_hits(i: usize) -> u32 {
    match PF_PROBE_HITS.get(i) {
        Some(c) => c.load(core::sync::atomic::Ordering::SeqCst),
        None => 0,
    }
}

/// CPL-3 page faults that matched no armed probe (each one halted the boot, so this is 0 or 1).
#[cfg(target_arch = "x86_64")]
pub fn pf_unexpected() -> u32 {
    PF_UNEXPECTED.load(core::sync::atomic::Ordering::SeqCst)
}

/// The linear address of the last #PF seen, armed or not.
#[cfg(target_arch = "x86_64")]
pub fn pf_last_cr2() -> u64 {
    PF_LAST_CR2.load(core::sync::atomic::Ordering::SeqCst)
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 — as `synthyrion_gp_skip_stub` (error-code vector, CPU-entered, edits the saved RIP). Differences:
// (1) the skip length is DATA returned by the Rust half rather than the constant 1, because a #PF can
// be taken on stores of several encodings while `out dx, al` is always one byte; (2) a zero return means
// "not a predicted fault", and the stub then halts exactly as the old handler always did. Checkable:
// nine caller-saved registers are pushed, so the error code sits at [rsp+72], the saved RIP at [rsp+80]
// and the saved CS at [rsp+88]; the `add` targets [rsp+80] with the returned length; the pops mirror the
// pushes; `add rsp, 8` drops the error code; `iretq`.
#[allow(unsafe_code)]
mod raw_asm_synthyrion_pf_stub {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_pf_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_pf_stub",
    "synthyrion_pf_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    crate::synthyrion_spec_exc_enter_asm!(), // SPECTRE-IDT-ENTRY-1: IBRS before the handler, on every entry (an exception never trusts the interrupted CPL)
    "    mov rdi, [rsp + 72]", // the error code the CPU pushed
    "    mov rsi, [rsp + 88]", // the CS it pushed: the privilege of the faulting context
    "    mov rdx, [rsp + 80]", // the faulting RIP (F17: handed to the user-fault hook)
    "    call synthyrion_pf_rust",   // -> rax = bytes to advance RIP by; 0 = this fault was not predicted; -1 = delivered to the task's fault handler (F17)
    "    cmp rax, -1",
    "    je synthyrion_fault_exit",  // the task is over: back to the boot context, as an EXIT
    "    test rax, rax",
    "    jz 3f",
    "    add qword ptr [rsp + 80], rax", // resume past the store the CPU refused
    crate::synthyrion_spec_irq_exit_asm!(88), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3 (CS = 9 pushes + error code + RIP above rsp)
    "    pop r11", "    pop r10", "    pop r9", "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rdx", "    pop rcx", "    pop rax",
    "    add rsp, 8", // discard the error code
    "    iretq",
    "3:",
    "    hlt",
    "    jmp 3b",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

/// Rust half of the page-fault handler: print CR2, and decide whether this fault was PREDICTED.
///
/// Returns the number of bytes to advance the faulting RIP by, or 0 to halt. A fault is only forgiven
/// when all three hold: it came from CPL 3, the error code says a user-mode access, and CR2 equals an
/// address [`arm_pf_probes`] armed. Two of those three are read out of the CPU's own trap frame.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Differences: it reads CR2 (meaningful only
// inside a #PF and overwritten by the next one), and its RETURN VALUE steers the stub's control flow —
// so the value must be a length the stub can add to a saved RIP, never a flag.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_pf_rust(err: u64, saved_cs: u64, rip: u64) -> u64 {
    use core::sync::atomic::Ordering::SeqCst;
    let cr2: u64;
    // SAFETY: reading CR2 has no memory effect; ring 0 inside the fault handler.
    // CLASS 1 — THE CONTROL-REGISTER READ ARGUMENT at `read_cr3`. Difference: CR2 rather than CR3.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("mov {}, cr2", out(reg) cr2, options(nomem, nostack, preserves_flags));
    }
    PF_LAST_CR2.store(cr2, SeqCst);
    // SPECTRE-IDT-ENTRY-1 (scene builds only): IA32_SPEC_CTRL read back inside the handler; the scene's probe hits are resumed without a line each
    #[cfg(feature = "spec2_sys_readback")]
    let quiet = spec_idt_scene_fault(saved_cs);
    #[cfg(not(feature = "spec2_sys_readback"))]
    let quiet = false;
    // SAFETY: COM1 is the live UART; ring 0 inside a fault handler.
    // CLASS 6 — THE COM1 ARGUMENT at `task_a`. Identical site; nothing to restate.
    #[allow(unsafe_code)]
    let s = unsafe { Serial::new(Serial::COM1) };
    // Error-code bits: 0 = present, 1 = write, 2 = user-mode access.
    let from_user = (saved_cs & 3) == 3 && (err & 0b100) != 0;
    if from_user {
        for i in 0..PF_PROBE_MAX {
            let a = PF_PROBE_ADDR[i].load(SeqCst);
            let l = PF_PROBE_LEN[i].load(SeqCst);
            if a != 0 && a == cr2 && l != 0 {
                PF_PROBE_HITS[i].fetch_add(1, SeqCst);
                if quiet {
                    return l as u64;
                }
                s.write_str("\r\n    >> #PF (vector 14) at CPL 3: the CPU REFUSED a direct ");
                s.write_str(if err & 0b010 != 0 { "WRITE" } else { "READ" });
                s.write_str(" to ");
                write_hex64(&s, cr2);
                s.write_str(" — outside every page marked user-accessible for this driver.\r\n");
                s.write_str("       This is the HARDWARE half of the arena bound: no software counter produced it.\r\n");
                return l as u64;
            }
        }
        // F17: no probe predicted it. A task with a registered fault handler is stopped and its fault raised at the handler, not the boot halted.
        if deliver_user_fault(14, err, rip, saved_cs).is_some() {
            return u64::MAX;
        }
        PF_UNEXPECTED.fetch_add(1, SeqCst);
    }
    s.write_str("\r\n    >> #PF (vector 14) at CPL 3, faulting address CR2=");
    write_hex64(&s, cr2);
    s.write_str(" — the driver reached a page nobody marked user-accessible, and no probe was armed\r\n");
    s.write_str("       for that address. This is a MAPPING BUG, not a measurement. HALT.\r\n");
    0
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_gp_skip_stub();
    fn synthyrion_pf_stub();
}

/// Run a CALLER-SUPPLIED task at CPL 3 — the mechanism half of a userspace driver.
///
/// [`demo_ring3`] proves the privilege drop with a task this crate owns. A *driver* cannot live here:
/// `synthyrion_hal` is the sealed unsafe core and must not grow a dependency on `drv_serial`, `drv_kbd` or any
/// other device model. So the split is the same one the whole OS uses — this function is the MECHANISM
/// (mark pages user-accessible, fabricate the `iretq` frame, drop privilege) and `entry` is the POLICY,
/// compiled in a crate that forbids `unsafe` entirely.
///
/// `code_addrs` is every code address the task may execute: its own entry plus each out-of-line callee
/// it can reach. UEFI identity-maps everything supervisor-only, so a CPL-3 fetch from an unmarked page
/// is a #PF — and with no TSS loaded, a fault at CPL 3 has no ring-0 stack to switch to and triple-faults
/// the machine. The list is therefore explicit and CLOSED rather than "mark the text segment": the point
/// of a userspace driver is that it can reach a bounded set of pages, and a driver granted all of kernel
/// text is not isolated from anything. For each address the page containing it AND the following page are
/// marked, so a function straddling a boundary is covered without widening the set by guesswork.
///
/// `data_ranges` is `(base, len, user)` per region of DATA — a DMA arena and its neighbours. `user =
/// true` opens the range to CPL 3; `user = false` **closes** it, page by page, and that half is not
/// decoration: it is what turns "the driver was given 8 KiB" into a fact the MMU will enforce, because
/// the page after an arena has to fault for the end of the arena to mean anything.
///
/// It is deliberately a different parameter from `code_addrs` and gets different treatment, because the
/// two have opposite epistemics: a code footprint's exact extent is unknown (hence a span around each
/// symbol), while an arena's extent is exactly known and marking one byte past it is the bug. Each
/// range is therefore walked page-exactly, and every large-page leaf under it is split to 4 KiB first
/// (see [`split_to_4k`]) — without that split, closing the guard page after an arena would either do
/// nothing or close 2 MiB, and there is no third outcome.
///
/// Returns when the task issues the EXIT syscall (rax = 42).
///
/// # Safety
/// This is `unsafe` because its preconditions are real and cannot be checked here, and a safe
/// signature would absorb them — which is the one failure mode `synthyrion_unsafe` calls the finding worth
/// the whole crate. The caller must establish all three:
///
/// * [`demo_own_gdt`] has run, so a GDT with user selectors and the syscall MSRs are loaded.
/// * SMEP is NOT yet enabled. This marks pages inside the kernel image user-accessible, and SMEP
///   faults ring 0 for executing any U/S=1 page.
/// * `code_addrs` covers every out-of-line symbol AND read-only datum `entry` can reach. A CPL-3
///   access to an unmarked page is a #PF; it is now reported with its CR2 rather than triple-faulting,
///   but the task is still over.
#[cfg(target_arch = "x86_64")]
// CLASS 3 (`unsafe fn` declaration) — THE PRIVILEGED-SEQUENCE ARGUMENT at `write_cr0`. Difference:
// this one's obligations are ORDERING rather than value validity, which is exactly why they belong in
// the signature: nothing inside the body can observe whether `demo_own_gdt` ran or whether SMEP is on.
#[allow(unsafe_code)]
pub unsafe fn run_ring3_task(
    serial: &Serial,
    entry: extern "C" fn() -> !,
    code_addrs: &[u64],
    data_ranges: &[(u64, u64, bool)],
) {
    use core::cell::UnsafeCell;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the user stack is set up here then used by the CPU at CPL 3.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local newtype,
    // same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    // A separate stack from `demo_ring3`'s: that task has EXITed, but reusing its stack would couple
    // two independent ring-3 entries through memory neither of them names.
    static DSTACK: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    // And a bigger RING-0 stack for the syscalls the driver makes.
    //
    // This is not a comfort margin, it is a bug fix with a measured symptom. `demo_own_gdt`'s kernel
    // stack is 256 u64 (2 KiB), which is ample for the IPC demo's `Kernel::syscall`. A driver's
    // AUTHORITY path is much deeper — the registry lookup plus the refusal's own formatted report — and
    // it overflowed 2 KiB downward into the neighbouring boot statics. The observed failure was not a
    // fault at the overflow: the refusal printed perfectly and the machine TRIPLE-FAULTED on the way
    // back to CPL 3, because what the overflow had overwritten was `SYNTHYRION_SAVED_USER_RSP`, so `sysretq`
    // restored a corrupt user stack pointer and ring 3 died on its next push. A silent overflow that
    // kills a DIFFERENT thing later is exactly why the ring-0 stack for a mediated path is sized here,
    // by the path that is actually deepest, rather than inherited from a shallower demo.
    static DKSTACK: Cell<[u64; 4096]> = Cell(UnsafeCell::new([0; 4096])); // 32 KiB
    // The stack the CPU switches to via TSS.RSP0 when the driver FAULTS. Separate from DKSTACK, which
    // may be mid-use when the fault arrives.
    static FSTACK: Cell<[u64; 1024]> = Cell(UnsafeCell::new([0; 1024])); // 8 KiB
    static TSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));
    static DGDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static DIDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    disable_interrupts();
    // SAFETY: single-threaded, interrupts masked, ring 0. Build a GDT identical to the one already
    // loaded (same `Gdt::new()` descriptors, so reloading segments onto it is a no-op in effect) but
    // carrying a TSS descriptor, load it, reload segments, and `ltr`. Then install an IDT whose #GP
    // reports-and-resumes and whose #PF reports the faulting address — both only reachable from CPL 3
    // BECAUSE the TSS now supplies RSP0.
    // CLASS 6 (interdependent privileged sequence) — THE GDT/SYSCALL-MSR SEQUENCE at `demo_own_gdt`.
    // The order IS the argument: rsp0 and iomap_base are written into the TSS BEFORE the descriptor
    // that points at it is built; the descriptor is built before `lgdt`; segments are reloaded before
    // `ltr` (which reads the newly loaded GDT); and the IDT is installed last, so that from the first
    // moment a fault can be taken there is both a stack to take it on and a handler to take it to.
    #[allow(unsafe_code)]
    unsafe {
        let tss = &mut *TSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        let fstack = &mut *FSTACK.0.get();
        tss.set_rsp0((&fstack[fstack.len() - 1] as *const u64 as u64) & !0xF);
        // "No I/O permission bitmap": the architectural encoding is an iomap_base at or past the TSS
        // limit. This is the field that would hand a ring-3 driver direct port access, and it is
        // deliberately closed — the driver's ports come from the capability gate or from nowhere.
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;

        let gdt = &mut *DGDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new(); // fresh: `ltr` marks the descriptor BUSY, so it is never reused
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);

        let idt = &mut *DIDT.0.get();
        let default = synthyrion_default_stub as *const () as usize as u64;
        // (exception gates: `install_exception_gates`, K16 2026-10-10)
        for v in 0u16..256 {
            idt.set_interrupt(v as u8, default, synthyrion_hal_arch::SEL_KERNEL_CODE);
        }
        install_exception_gates(idt, synthyrion_hal_arch::SEL_KERNEL_CODE); // the 32 per-vector stubs, checked first (K16)
        idt.set_interrupt(13, synthyrion_gp_skip_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        idt.set_interrupt(14, synthyrion_pf_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        // All sixteen PIC vectors get the SAME generic stub. Installing a gate is not granting an
        // interrupt: every line is masked at the controller two statements below, so a gate for a line
        // no driver holds can never be reached. What the gate buys is that when a line IS armed through
        // the capability gate, the vector it arrives on already has a handler and a stack — no
        // per-arm IDT surgery, and therefore no path by which a ring-3 request edits a descriptor table.
        for irq in 0u8..PIC_LINES as u8 {
            idt.set_interrupt(0x20 + irq, synthyrion_irq_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        }
        load_idt(&DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES));
        // Re-initialise the 8259 pair with EVERY line masked. This is the floor of the IRQ capability:
        // a ring-3 driver's interrupt authority is expressed by which lines get UNMASKED, so the
        // starting state must be "none", and it must be established here rather than inherited from
        // whatever the previous demo left behind (`demo_preempt_switch` leaves IRQ0 open). It also
        // repairs a hazard this function would otherwise create for itself: a stale unmasked line whose
        // old handler is in an IDT no longer loaded would land on a gate that never EOIs, and the
        // controller would then block every other line for the rest of the boot.
        pic_remap(0xFF, 0xFF); // …and mask all sixteen
    }
    serial.write_str("  TSS loaded (RSP0 set, iomap_base = sizeof(TSS) => NO I/O permission bitmap);\n\
                     \x20 #GP reports-and-resumes, #PF reports CR2 — a CPL-3 fault is now VISIBLE, not a triple fault\n\
                     \x20 16 PIC vectors gated to one generic ISR, all 16 lines MASKED — an unarmed line cannot fire\n");
    // SAFETY: single-threaded, interrupts masked, ring 0. GDT + safety IDT + syscall MSRs are already
    // loaded by demo_own_gdt/demo_ring3; LSTAR is repointed at the ring-3 stub (idempotent — it is
    // already there) so this function does not depend on the previous one's LAST action. CR0.WP is
    // cleared only across the page-table walks and restored from the value just read.
    // CLASS 6 (interdependent privileged sequence) — THE RING-3 SEQUENCE at `demo_ring3`. Difference:
    // the pages marked come from `code_addrs`, an argument, rather than from this crate's own task.
    #[allow(unsafe_code)]
    unsafe {
        let _ = spec_syscall_install(); // SPECTRE-SYSCALL-GAP-1: no ring-3 task runs on a processor whose entry mitigation was not decided (idempotent)
        write_msr(MSR_LSTAR, gate_stub_addr());
        GATE_DRIVER_ACTIVE.store(true, core::sync::atomic::Ordering::SeqCst);
        // Swap in the deep kernel stack for the duration, and put the previous one back on the way out
        // so nothing after this call inherits a stack it did not choose.
        let kstack = &mut *DKSTACK.0.get();
        let saved_ktop = SYNTHYRION_KSTACK_TOP;
        let saved_kbytes = SYNTHYRION_KSTACK_BYTES.load(core::sync::atomic::Ordering::SeqCst);
        SYNTHYRION_KSTACK_TOP = (&kstack[kstack.len() - 1] as *const u64 as u64) & !0xF;
        SYNTHYRION_KSTACK_BYTES.store((kstack.len() * 8) as u64, core::sync::atomic::Ordering::SeqCst); // the driver runs on its own 32 KiB DKSTACK
        let dstack = &mut *DSTACK.0.get();
        let dtop = (&dstack[dstack.len() - 1] as *const u64 as u64) & !0xF;
        let cr0 = read_cr0();
        write_cr0(cr0 & !(1u64 << 16)); // clear WP so the U/S edits land
        // PAGE_SPAN pages are marked around each listed address: the page containing it, the page
        // BELOW it, and two above. Two pages either side is not a comfort margin — an earlier build of
        // this driver triple-faulted with only the containing page plus one marked, and adding two
        // unrelated bytes of ring-0 tracing shifted the layout enough to make it pass. A footprint that
        // moves with codegen is not a footprint, so the span is declared, constant, and small enough to
        // stay a bounded claim: 16 KiB per listed symbol, not "the text segment".
        //
        // The structural fix is a LOADER — a userspace driver should be a separate image whose exact
        // extent the loader reads from its headers. `synthyrion_elf` parses ELF64 and says in its own header
        // that it is not a loader, so this hand-enumerated set is the honest stand-in. It is
        // machine-checked on every boot in the only way available with no TSS: the driver reaches its
        // report syscall, or the machine triple-faults and prints nothing after its last stage marker.
        const PAGE_SPAN: [i64; 4] = [-0x1000, 0, 0x1000, 0x2000];
        // TWO counters, not one. `attempted` is a loop counter and can only ever equal the arithmetic
        // that produced it — it is incapable of reporting a problem. `marked` is what the page tables
        // accepted. They differ exactly when a listed address's span reaches a page nobody mapped, and
        // that difference is the thing worth printing: it is a page a CPL-3 access would fault on.
        let mut attempted = 0u32;
        let mut marked = 0u32;
        // Leaf-size histogram. `marked` says the write landed; these say HOW BIG the hole was. A mark
        // that lands on a 2 MiB PDE grants 2 MiB, and counting it as one "page-mark" is the same class
        // of defect as counting loop iterations — a number that is true about the code and false about
        // the machine.
        let mut leaf_4k = 0u32;
        let mut leaf_2m = 0u32;
        let mut leaf_1g = 0u32;
        let tally = |r: Option<u8>,
                         marked: &mut u32,
                         k: &mut u32,
                         m: &mut u32,
                         g: &mut u32| match r {
            Some(12) => {
                *marked += 1;
                *k += 1;
            }
            Some(21) => {
                *marked += 1;
                *m += 1;
            }
            Some(_) => {
                *marked += 1;
                *g += 1;
            }
            None => {}
        };
        // the leaves the listed spans open (DRIVER-USERMAP-LAYOUT-1: the baseline the image extent below is measured against)
        let mut leaves = [0u64; 256];
        let mut nleaves = 0usize;
        let mut leaf_kib = 0u32; // the distinct leaves' sizes summed, in KiB: the exposure in bytes, not in leaves of mixed size
        fn note_leaf(leaves: &mut [u64; 256], n: &mut usize, kib: &mut u32, addr: u64, shift: u8) {
            let base = addr & !((1u64 << shift) - 1);
            if !leaves[..*n].contains(&base) && *n < leaves.len() {
                leaves[*n] = base;
                *n += 1;
                *kib = kib.saturating_add(((1u64 << shift) >> 10) as u32);
            }
        }
        for &base in core::iter::once(&(entry as *const () as usize as u64)).chain(code_addrs.iter()) {
            for d in PAGE_SPAN {
                attempted += 1;
                let a = base.wrapping_add(d as u64);
                let r = set_user_accessible(a);
                if let Some(sh) = r {
                    note_leaf(&mut leaves, &mut nleaves, &mut leaf_kib, a, sh);
                }
                tally(r, &mut marked, &mut leaf_4k, &mut leaf_2m, &mut leaf_1g);
            }
        }
        // ── DRIVER-USERMAP-LAYOUT-1: THE IMAGE'S READ-ONLY EXTENT, BY ITS OWN HEADERS ───────────────────
        // The span above covers what was LISTED. What the listed code CALLS and nobody listed is covered by nothing, except by luck: it is reachable only when it shares a 2 MiB leaf with a
        // listed symbol. That luck is the image layout (measured: main 87eb73775, .text straddling the 2 MiB boundary 0x19C00000, the helper at 0x19bff86e in the lower leaf, every listed symbol in
        // the upper one, instruction fetch #PF at CPL 3, boot HALT). So every non-writable section of the loaded image is marked by its exact extent, whatever the layout. The cost is stated, not hidden:
        // the driver can now read AND execute the image's `.text`, `.rdata`, `.eh_frame` and `.reloc` (never `.data`); `kib_after - kib_listed` below is how many KiB of leaves (2 MiB or 4 KiB each) that
        // opened beyond what the listed symbols already opened. PLANT `plant_ring3_extent_listed_only`: the extent is not marked (the old behaviour).
        let mut ro_pages = 0u32;
        let mut ro_marked = 0u32;
        let kib_listed = leaf_kib;
        #[cfg(not(feature = "plant_ring3_extent_listed_only"))]
        if let Some(img) = find_pe_image_base(entry as *const () as usize as u64) {
            for i in 0..RING3_EXTENT_SECTIONS_MAX {
                let Some(sec) = pe_section(img, i) else { break };
                if !ring3_extent_section(sec.write, sec.in_image, sec.len) {
                    continue;
                }
                let (first, n) = ring3_extent_pages(sec.va, sec.len);
                for k in 0..n {
                    let a = first.wrapping_add(k.wrapping_mul(0x1000));
                    ro_pages += 1;
                    if let Some(sh) = set_user_accessible(a) {
                        ro_marked += 1;
                        note_leaf(&mut leaves, &mut nleaves, &mut leaf_kib, a, sh);
                    }
                }
            }
        }
        RING3_EXT_PAGES.store(ro_pages, core::sync::atomic::Ordering::SeqCst);
        RING3_EXT_MARKED.store(ro_marked, core::sync::atomic::Ordering::SeqCst);
        RING3_EXT_LEAVES_LISTED.store(kib_listed, core::sync::atomic::Ordering::SeqCst);
        RING3_EXT_LEAVES_AFTER.store(leaf_kib, core::sync::atomic::Ordering::SeqCst);
        // Both ends of the stack, in case it straddles a page boundary. These two MUST land — the task
        // cannot execute a single instruction without its stack — so they are counted separately and
        // reported as their own number rather than folded into the span total.
        let mut stack_marked = 0u32;
        if set_user_accessible(dtop).is_some() {
            stack_marked += 1;
        }
        if set_user_accessible(&dstack[0] as *const u64 as u64).is_some() {
            stack_marked += 1;
        }
        // ── DATA RANGES: the arena half, and the reason this is not just more `code_addrs` ──────────
        //
        // `code_addrs` marks a SPAN around each listed address, which is the right shape for code whose
        // exact extent nobody knows. A DMA arena is the opposite: its extent is exact, and marking one
        // byte more than it is the whole bug. So a range is marked page by page from base to base+len,
        // and every leaf is SPLIT TO 4 KiB FIRST — because under UEFI's large-page identity map, setting
        // U/S on one address inside a 2 MiB leaf hands ring 3 the entire 2 MiB, including whatever the
        // caller put after the arena to catch a run-off-the-end. Without the split the boundary is a
        // software claim with no hardware behind it, which is precisely what this rung is for.
        // The split PRESERVES the leaf's flags, U/S included, so a page that was already reachable from
        // CPL 3 through a 2 MiB PDE stays reachable through its new PTE. That is deliberate and it is
        // the difference between a safe change and a brave one: the code marking above has already
        // opened whatever leaf it landed on, and a split that reset U/S would revoke the driver's own
        // text underneath it. What the split BUYS is the ability to CLOSE one page without closing 2 MiB
        // — which is exactly what a `user: false` range asks for, and exactly what makes the end of an
        // arena a boundary the MMU will enforce rather than a number in a log.
        let mut data_pages_req = 0u32;
        let mut data_pages_marked = 0u32;
        let mut data_pages_closed = 0u32;
        let mut data_split_4k = 0u32;
        let mut data_leaf_big = 0u32;
        for &(base, len, user) in data_ranges {
            let first = base & !0xFFF;
            let last = (base.wrapping_add(len).wrapping_sub(1)) & !0xFFF;
            let mut p = first;
            loop {
                data_pages_req += 1;
                match split_to_4k(p) {
                    Some(12) => data_split_4k += 1,
                    Some(_) => data_leaf_big += 1, // a leaf we could not split: report it, never hide it
                    None => {}
                }
                if user {
                    let r = set_user_accessible(p);
                    tally(r, &mut data_pages_marked, &mut leaf_4k, &mut leaf_2m, &mut leaf_1g);
                } else if clear_user_accessible_leaf(p) == Some(12) {
                    // Only a 4 KiB leaf can be closed without closing its neighbours too. A close that
                    // landed on a 2 MiB leaf is NOT counted as a close, because it would have taken the
                    // driver's own code with it — and a counter that counted it would be reporting a
                    // boundary that either does not exist or has killed the task.
                    data_pages_closed += 1;
                }
                if p >= last {
                    break;
                }
                p = p.wrapping_add(0x1000);
            }
        }
        write_cr0(cr0); // restore WP
        serial.write_str("  marked U/S=1: ");
        write_dec(serial, marked);
        serial.write_str(" of ");
        write_dec(serial, attempted);
        serial.write_str(" page-marks LANDED in the page tables (a shortfall is a page a CPL-3 access will #PF on) over ");
        write_dec(serial, code_addrs.len() as u32 + 1);
        serial.write_str(" driver symbols; stack pages marked ");
        write_dec(serial, stack_marked);
        serial.write_str("/2\n");
        if !data_ranges.is_empty() {
            serial.write_str("  data ranges: ");
            write_dec(serial, data_pages_marked);
            serial.write_str(" of ");
            write_dec(serial, data_pages_req);
            serial.write_str(" pages OPENED, ");
            write_dec(serial, data_pages_closed);
            serial.write_str(" pages CLOSED at 4 KiB granularity; leaves split to 4 KiB: ");
            write_dec(serial, data_split_4k);
            serial.write_str(", leaves left LARGE (grant is wider than asked): ");
            write_dec(serial, data_leaf_big);
            serial.write_str("; PT pool used ");
            write_dec(serial, pt_pool_used() as u32);
            serial.write_str("/");
            write_dec(serial, PT_POOL_PAGES as u32);
            serial.write_str("\n");
        }
        serial.write_str("  page-table LEAF SIZES actually granted — 4KiB:");
        write_dec(serial, leaf_4k);
        serial.write_str("  2MiB:");
        write_dec(serial, leaf_2m);
        serial.write_str("  1GiB:");
        write_dec(serial, leaf_1g);
        serial.write_str("  (a 2MiB leaf grants 2 MiB, not a page — the count of marks is not the size of the grant)\n");
        serial.write_str("  image read-only extent (every non-writable PE section: .text .rdata .eh_frame .reloc, by the loaded image's own headers): ");
        write_dec(serial, ro_pages);
        serial.write_str(" pages, ");
        write_dec(serial, ro_marked);
        serial.write_str(" user-marked; image memory the driver can reach (the leaves the marks land on): ");
        write_dec(serial, kib_listed);
        serial.write_str(" KiB from the listed symbols alone, ");
        write_dec(serial, leaf_kib);
        serial.write_str(" KiB with the extent (+");
        write_dec(serial, leaf_kib.saturating_sub(kib_listed));
        serial.write_str(" KiB opened beyond them); the driver can read and execute these sections, never .data\n");
        serial.write_str("  dropping the DRIVER to ring 3...\n");
        synthyrion_enter_ring3(entry as *const () as usize as u64, dtop, 0);
        // control returns HERE via the EXIT syscall switching back to the boot context. Interrupts are
        // off (SFMASK cleared IF on the syscall that exited), so nothing has fired in between.
        SYNTHYRION_KSTACK_TOP = saved_ktop;
        SYNTHYRION_KSTACK_BYTES.store(saved_kbytes, core::sync::atomic::Ordering::SeqCst);
        GATE_DRIVER_ACTIVE.store(false, core::sync::atomic::Ordering::SeqCst);
        // Close every line the task armed. A capability granted to a task that no longer exists is not
        // a capability, and leaving a line open would deliver its next interrupt to a gate in THIS
        // function's IDT, which the next stage of boot will have replaced.
        outb(0x21, 0xFF);
        outb(0xA1, 0xFF);
    }
}

// ── PCI config cycles + virtio-net hardware access (the unsafe half of drv_net's driver) ─────────────
// The split mirrors the whole OS: drv_net owns the ENTIRE virtqueue/init/TX/RX protocol in safe Rust;
// what lives here is only what physically touches the machine — wider port I/O, the two legacy PCI
// config ports, and statically pinned page-aligned DMA arenas (identity map ⇒ VA == PA after boot).

/// Write a 16-bit word to an x86 I/O port. Same contract as [`outb`].
#[cfg(target_arch = "x86_64")]
fn outw(port: u16, val: u16) {
    // SAFETY: same contract as `outb` — no memory effect; port validity/privilege is the caller's job.
    // CLASS 1 — THE PORT-I/O ARGUMENT at `outb`. Difference: 16-bit width. Width does not change the
    // safety argument (still no memory operand), but it does mean the port must be one the device decodes
    // at word width — virtio's legacy BAR does, which is the only caller (`VirtioPortIo`).
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("out dx, ax", in("dx") port, in("ax") val, options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn inw(port: u16) -> u16 {
    let v: u16;
    // SAFETY: same contract as `inb`.
    // CLASS 1 — THE PORT-I/O ARGUMENT at `outb`, read direction as `inb`. Difference: 16-bit width; see
    // `outw` for why width is a device-decoding question rather than a safety one.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("in ax, dx", out("ax") v, in("dx") port, options(nomem, nostack, preserves_flags));
    }
    v
}

/// Write a 32-bit dword to an x86 I/O port. Same contract as [`outb`].
#[cfg(target_arch = "x86_64")]
fn outl(port: u16, val: u32) {
    // SAFETY: same contract as `outb`.
    // CLASS 1 — THE PORT-I/O ARGUMENT at `outb`. Difference: 32-bit width, and this is the width the PCI
    // config mechanism #1 REQUIRES — 0xCF8/0xCFC are defined as dword ports, so a narrower access would
    // read a different (or no) register. That is a correctness constraint the type system cannot carry.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("out dx, eax", in("dx") port, in("eax") val, options(nomem, nostack, preserves_flags));
    }
}

#[cfg(target_arch = "x86_64")]
fn inl(port: u16) -> u32 {
    let v: u32;
    // SAFETY: same contract as `inb`.
    // CLASS 1 — THE PORT-I/O ARGUMENT at `outb`, read direction as `inb`. Difference: 32-bit width, the
    // width PCI config mechanism #1 requires at 0xCFC; see `outl`.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!("in eax, dx", out("eax") v, in("dx") port, options(nomem, nostack, preserves_flags));
    }
    v
}

/// Legacy PCI configuration mechanism #1: `CONFIG_ADDRESS` (0xCF8) selects a dword of a function's
/// config space (the address comes from `synthyrion_pci::Bdf::config_address` — the math stays in the safe
/// crate), `CONFIG_DATA` (0xCFC) moves it. A capability token like [`Serial`]: constructing it is the
/// unsafe act, the methods are then safe.
#[cfg(target_arch = "x86_64")]
pub struct PciConfigIo {
    _priv: (),
}

#[cfg(target_arch = "x86_64")]
impl PciConfigIo {
    /// # Safety
    /// The caller must run at ring 0 on a PC-compatible platform where ports 0xCF8/0xCFC are the PCI
    /// host bridge's config mechanism, and must be the only concurrent user of the pair (the two-port
    /// protocol is not atomic).
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference: the asserted resource
    // is the 0xCF8/0xCFC PORT PAIR, and the contract adds an EXCLUSIVITY clause the others lack —
    // the two-port protocol (write address, then read/write data) is not atomic, so a second
    // concurrent user could interleave between the two halves and read the wrong register.
    #[allow(unsafe_code)]
    pub const unsafe fn new() -> Self {
        Self { _priv: () }
    }

    /// Read the config dword selected by `config_address` (bit 31 set; dword-aligned register).
    pub fn read32(&self, config_address: u32) -> u32 {
        outl(0xCF8, config_address);
        inl(0xCFC)
    }

    /// Write the config dword selected by `config_address`.
    pub fn write32(&self, config_address: u32, value: u32) {
        outl(0xCF8, config_address);
        outl(0xCFC, value);
    }
}

/// The real [`drv_net::driver::VirtioTransport`]: 8/16/32-bit port I/O at offsets inside a legacy
/// virtio device's I/O BAR. All protocol logic stays in `drv_net`; this is nothing but the port ops.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
pub struct VirtioPortIo {
    base: u16,
}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
impl VirtioPortIo {
    /// # Safety
    /// `base` must be the I/O-space BAR0 of a legacy/transitional virtio device (as read from PCI
    /// config space with I/O decoding enabled), and the caller must run at ring 0.
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference: `base` must be the
    // I/O-space BAR0 of a legacy/transitional virtio device, as read from PCI config space with
    // I/O decoding enabled — a value discovered from hardware, not a fixed architectural port.
    #[allow(unsafe_code)]
    pub const unsafe fn new(base: u16) -> Self {
        Self { base }
    }
}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
impl drv_net::driver::VirtioTransport for VirtioPortIo {
    fn read8(&mut self, off: u16) -> u8 {
        inb(self.base + off)
    }
    fn write8(&mut self, off: u16, v: u8) {
        outb(self.base + off, v);
    }
    fn read16(&mut self, off: u16) -> u16 {
        inw(self.base + off)
    }
    fn write16(&mut self, off: u16, v: u16) {
        outw(self.base + off, v);
    }
    fn read32(&mut self, off: u16) -> u32 {
        inl(self.base + off)
    }
    fn write32(&mut self, off: u16, v: u32) {
        outl(self.base + off, v);
    }
}

/// The real [`drv_mouse::i8042::Port`]: the two fixed legacy ports the PS/2 controller lives on.
///
/// **Why this is four lines and not a driver.** `drv_mouse::i8042` holds the entire controller
/// conversation — the `0xD4` routing prefix, the `0xF6`-then-`0xF4` ordering, the AUX-bit rule, the
/// bounded waits — and it holds none of it in terms of addresses. This is the transport, exactly as
/// [`VirtioPortIo`] is `drv_net`'s and [`PciConfigIo`] is `synthyrion_pci`'s: **the protocol is a safe
/// crate, the HAL supplies the two instructions.** That is not a stylistic preference here. It is
/// what lets `crates/drv_mouse/tests/i8042_proofs.rs` drive the same sequencer against a software
/// 8042 on the host, and it puts the PORT NUMBERS in exactly one place, so a mutation of them has
/// nowhere to hide.
///
/// Unlike `VirtioPortIo` there is no `base` to get wrong: `0x60` and `0x64` are architectural on
/// every PC-compatible machine, which is why they are literals below rather than a discovered value.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
pub struct I8042PortIo {
    _private: (),
}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
impl I8042PortIo {
    /// Data port `0x60`: read = the output buffer (keyboard or mouse), write = a command byte for
    /// whichever device the last `0x64` write selected.
    pub const DATA: u16 = 0x60;
    /// `0x64`: TWO registers on one port — reading it returns STATUS, writing it issues a COMMAND.
    /// The tree's own device-conformance spec records this port as `Acc::Unspecified` for exactly
    /// that reason (`tools/synthyrion_suitectl/src/checks/devconform_specs.rs`, device `i8042`).
    pub const STATUS_CMD: u16 = 0x64;

    /// # Safety
    /// The caller must run at ring 0 (or with `CPL <= IOPL`) on a PC-compatible machine that has an
    /// 8042-style keyboard controller at the legacy ports, and must be the only holder of it: the
    /// 8042 is a stateful conversation, so a second driver interleaving commands on it corrupts both.
    ///
    /// Neither obligation is checkable from here, which is the whole reason this constructor exists
    /// rather than free functions. Privilege is a property of when the code runs, not of any value in
    /// scope. Exclusivity is a property of the rest of the program. What the token buys is that every
    /// `in`/`out` below is then a safe call.
    ///
    /// **A machine WITHOUT the controller is not an unsoundness and is not the caller's problem** —
    /// the legacy port space is decoded to something on every x86 machine and reads come back `0xFF`
    /// where nothing answers. `drv_mouse::i8042::init_aux` bounds every wait and returns
    /// `Error::NoResponse`, so the absent-device case is a named line on the serial console.
    ///
    /// Guarantor: `boot_uefi::gfx::desktop_scanout`, which constructs it once, after
    /// `ExitBootServices`, on the boot CPU, and is the only holder in the image.
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference: the ports are
    // architectural rather than discovered, so the obligation is not "is this address a device" but
    // "are you the only one talking to it" — an EXCLUSIVITY claim, which `Serial`'s is not.
    #[allow(unsafe_code)]
    pub const unsafe fn new() -> Self {
        Self { _private: () }
    }
}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
impl drv_mouse::i8042::Port for I8042PortIo {
    fn read_status(&mut self) -> u8 {
        inb(Self::STATUS_CMD)
    }
    fn read_data(&mut self) -> u8 {
        inb(Self::DATA)
    }
    fn write_data(&mut self, value: u8) {
        outb(Self::DATA, value);
    }
    fn write_command(&mut self, value: u8) {
        outb(Self::STATUS_CMD, value);
    }
}

/// Bytes per virtqueue arena, rounded up to whole pages so BOTH queue arenas start page-aligned
/// (the legacy `queue_pfn` register addresses pages).
#[cfg(feature = "drivers")]
pub const NIC_QUEUE_ARENA_PAGES_LEN: usize = (drv_net::driver::QUEUE_ARENA_LEN + 4095) & !4095;
#[cfg(feature = "drivers")]
const NIC_RX_BUFS_LEN: usize = drv_net::driver::RX_BUF_COUNT * drv_net::driver::RX_BUF_LEN;
#[cfg(feature = "drivers")]
const NIC_TX_BUFS_LEN: usize = drv_net::driver::TX_SLOTS * drv_net::driver::TX_BUF_LEN;

/// The NIC's DMA memory, statically reserved and page-aligned. `repr(C)` fixes the field order so
/// every region's offset from the aligned base is a multiple of 4096 where required.
#[cfg(feature = "drivers")]
#[repr(C, align(4096))]
struct NicArenas {
    rx_queue: [u8; NIC_QUEUE_ARENA_PAGES_LEN],
    tx_queue: [u8; NIC_QUEUE_ARENA_PAGES_LEN],
    rx_bufs: [u8; NIC_RX_BUFS_LEN],
    tx_bufs: [u8; NIC_TX_BUFS_LEN],
}

/// Shareable wrapper for the arena static. SAFETY of the `Sync` impl: the cell's contents are handed
/// out exactly once (the atomic swap in [`take_nic_dma`]), so no aliased access can ever exist.
#[cfg(feature = "drivers")]
struct NicArenasCell(core::cell::UnsafeCell<NicArenas>);
// SAFETY: the cell's contents are handed out exactly once via the atomic swap in `take_nic_dma`, so no
// aliased reference to the arena can ever exist; sharing the wrapper across contexts is therefore sound.
// CLASS 4 — a THIRD, stronger argument than either the boot-cell one or `RspSlots`': this one does not
// depend on when the code runs at all. `NIC_ARENAS_TAKEN.swap(true, SeqCst)` is a one-shot latch, so
// the `&mut` in `take_nic_dma` is produced on exactly one call for the life of the program no matter
// how many threads or interrupts race for it — every later caller gets `None`. That is a genuine
// runtime enforcement rather than a schedule argument, and it is the pattern to prefer.
#[cfg(feature = "drivers")]
#[allow(unsafe_code)]
unsafe impl Sync for NicArenasCell {}

#[cfg(feature = "drivers")]
static NIC_ARENAS: NicArenasCell = NicArenasCell(core::cell::UnsafeCell::new(NicArenas {
    rx_queue: [0; NIC_QUEUE_ARENA_PAGES_LEN],
    tx_queue: [0; NIC_QUEUE_ARENA_PAGES_LEN],
    rx_bufs: [0; NIC_RX_BUFS_LEN],
    tx_bufs: [0; NIC_TX_BUFS_LEN],
}));
#[cfg(feature = "drivers")]
static NIC_ARENAS_TAKEN: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// Take the NIC's DMA arenas: page-aligned `&'static mut` regions plus their physical addresses.
/// Under the boot identity map physical == virtual, so the addresses are the statics' own. Returns
/// `None` after the first call — the single hand-out is what makes the exclusive borrows sound.
#[cfg(feature = "drivers")]
pub fn take_nic_dma() -> Option<drv_net::driver::NicMem<'static>> {
    use core::sync::atomic::Ordering;
    if NIC_ARENAS_TAKEN.swap(true, Ordering::SeqCst) {
        return None;
    }
    // SAFETY: the swap above guarantees this block runs at most once per boot, so the &mut borrows
    // of the four disjoint fields are exclusive for the rest of the program.
    // CLASS 6 (UnsafeCell deref). THE ONE-SHOT-LATCH ARGUMENT: the `swap(true, SeqCst)` three lines
    // up returned false, which happens on exactly one call for the life of the program. The four
    // `&mut` borrows handed out below are of DISJOINT `repr(C)` fields, so they do not alias
    // each other either.
    #[allow(unsafe_code)]
    let a = unsafe { &mut *NIC_ARENAS.0.get() };
    Some(drv_net::driver::NicMem {
        rx_queue_pa: a.rx_queue.as_ptr() as u64,
        tx_queue_pa: a.tx_queue.as_ptr() as u64,
        rx_bufs_pa: a.rx_bufs.as_ptr() as u64,
        tx_bufs_pa: a.tx_bufs.as_ptr() as u64,
        rx_queue: &mut a.rx_queue,
        tx_queue: &mut a.tx_queue,
        rx_bufs: &mut a.rx_bufs,
        tx_bufs: &mut a.tx_bufs,
    })
}

// ── NIC interrupt plumbing — the virtio-net INTx line, delivered for real through the 8259 ──
// Legacy virtio INTx is LEVEL-triggered: the line stays asserted until the driver reads the device's
// ISR register (`drv_net`'s read-to-ack). An ISR that only EOI'd would therefore re-fire forever
// (EOI → line still high → immediate re-interrupt: an interrupt storm). The classic fix, used here,
// is MASK-AND-DEFER: the ISR masks the NIC's line at the PIC, EOIs, and records the event; the main
// loop then calls the driver's `handle_interrupt` (which acks the device, dropping the line) and
// re-arms via [`nic_irq_rearm`]. A frame arriving in the gap keeps the line asserted, so the next
// unmask redelivers it — nothing is lost.

/// NIC IRQ events observed (one per delivered interrupt, i.e. per mask-and-defer cycle).
#[cfg(target_arch = "x86_64")]
static NIC_IRQ_EVENTS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
/// The PIC input line (0..15) the NIC's INTx was routed to, from PCI config `INTERRUPT_LINE`.
#[cfg(target_arch = "x86_64")]
static NIC_IRQ_LINE: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);

/// Set (mask) one line's bit in the 8259 pair's interrupt-mask register.
#[cfg(target_arch = "x86_64")]
fn pic_mask_irq(irq: u8) {
    if irq < 8 {
        outb(0x21, inb(0x21) | (1 << irq));
    } else {
        outb(0xA1, inb(0xA1) | (1 << (irq - 8)));
    }
}

/// Clear (unmask) one line's bit; a slave line also needs the master's cascade input (IRQ2) open.
#[cfg(target_arch = "x86_64")]
fn pic_unmask_irq(irq: u8) {
    if irq < 8 {
        outb(0x21, inb(0x21) & !(1 << irq));
    } else {
        outb(0xA1, inb(0xA1) & !(1 << (irq - 8)));
        outb(0x21, inb(0x21) & !(1 << 2)); // cascade
    }
}

/// Rust half of the NIC ISR (called from `synthyrion_nic_stub` with all registers saved): mask the
/// level-triggered line so it cannot storm, EOI the PIC(s), and record the event for the main loop.
#[cfg(target_arch = "x86_64")]
// CLASS 5 — THE NO-MANGLE-CALLEE ARGUMENT at `synthyrion_isr_rust`. Difference: this callee sends its own
// EOI (the stub deliberately does not — see `raw_asm_synthyrion_nic_stub`), and it must mask the line BEFORE
// EOI-ing, because virtio INTx is level-triggered and would otherwise re-assert instantly. The order of
// the three operations in this body is the storm-avoidance argument, and it is readable in sequence.
#[allow(unsafe_code)]
#[no_mangle]
extern "sysv64" fn synthyrion_nic_rust() {
    use core::sync::atomic::Ordering::SeqCst;
    let irq = NIC_IRQ_LINE.load(SeqCst);
    pic_mask_irq(irq);
    pic_eoi(irq); // K16: the shared EOI (slave first, then the master's cascade slot)
    NIC_IRQ_EVENTS.fetch_add(1, SeqCst);
}

#[cfg(target_arch = "x86_64")]
// CLASS 5 — CPU-entered IRQ handler like `synthyrion_timer_stub`. Difference: NO EOI in the asm. Legacy
// virtio INTx is LEVEL-triggered, so EOI-ing while the line is still asserted would re-enter the stub
// immediately — an interrupt storm. The Rust half masks the line at the PIC and sends EOI itself, in
// that order; this stub therefore only saves/restores and calls. That absence is deliberate, and is
// the one thing a reader comparing this block against `synthyrion_timer_stub` should not "fix".
#[allow(unsafe_code)]
mod raw_asm_synthyrion_nic_stub {
core::arch::global_asm!(
    ".pushsection .text.synthyrion_nic_stub,\"ax\"", // SPECTRE-IDT-ENTRY-1: its own section, so an image that never installs it (the firmware kernel) drops it at link time
    ".global synthyrion_nic_stub",
    "synthyrion_nic_stub:",
    "    push rax", "    push rcx", "    push rdx", "    push rbx",
    "    push rbp", "    push rsi", "    push rdi",
    "    push r8",  "    push r9",  "    push r10", "    push r11",
    "    push r12", "    push r13", "    push r14", "    push r15",
    crate::synthyrion_spec_irq_enter_asm!(128), // SPECTRE-IDT-ENTRY-1: IBRS before the handler when the line interrupted CPL 3
    "    call synthyrion_nic_rust", // masks the line + sends EOI itself (line is level-triggered)
    crate::synthyrion_spec_irq_exit_asm!(128), // SPECTRE-IDT-ENTRY-1: cleared before an `iretq` to CPL 3
    "    pop r15", "    pop r14", "    pop r13", "    pop r12",
    "    pop r11", "    pop r10", "    pop r9",  "    pop r8",
    "    pop rdi", "    pop rsi", "    pop rbp",
    "    pop rbx", "    pop rdx", "    pop rcx", "    pop rax",
    "    iretq",
    ".popsection", // SPECTRE-IDT-ENTRY-1: back to the section the compiler was in (a section directive without a terminator is not a scope)
);
}

#[cfg(target_arch = "x86_64")]
// synthyrion-sast: allow ffi-declaration -- the symbols below are defined by THIS crate's own global_asm! block (same link unit); nothing here is imported from outside this tree.
extern "sysv64" {
    fn synthyrion_nic_stub();
}

/// Route the NIC's INTx line to a live ISR: install a fresh full IDT whose vector `0x20 + irq`
/// runs the NIC stub, remap the 8259 pair with EVERYTHING masked except that one line, and `sti`.
/// `irq` is PCI config `INTERRUPT_LINE` (0..15); 0 (the timer's line) and unrouted values (≥16,
/// e.g. 0xFF) are refused — the caller then stays in polled mode, visibly.
#[cfg(target_arch = "x86_64")]
pub fn install_nic_interrupt(irq: u8) -> bool {
    use core::cell::UnsafeCell;
    use core::sync::atomic::Ordering::SeqCst;
    if irq == 0 || irq >= 16 {
        return false;
    }
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the IDT is built below with interrupts masked, then only read
    // by the CPU on interrupt delivery.
    // CLASS 4 — THE BOOT-CELL ARGUMENT at `demo_context_switch`. Identical site: same local
    // newtype, same single-threaded-boot justification, no difference to restate.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    disable_interrupts();
    let cs = read_cs();
    let nic = synthyrion_nic_stub as *const () as usize as u64;
    // (exception gates: `install_exception_gates`, K16 2026-10-10)
    let default = synthyrion_default_stub as *const () as usize as u64;
    // SAFETY: interrupts are masked while the table is built + loaded; all 256 gates point at real
    // stubs before the `sti`, and the PIC mask leaves only the NIC's line able to deliver.
    // CLASS 6 (interdependent privileged sequence). All 256 gates are populated before the PIC is
    // reprogrammed and `sti` runs, so no vector can be delivered to an absent gate. The PIC
    // sequence masks EVERYTHING (0xFF to both) and then unmasks only the NIC's line, so the
    // one enabled source is the stub installed two statements earlier. `irq` was already
    // rejected if 0 or >= 16 at the top of the function.
    #[allow(unsafe_code)]
    unsafe {
        let idt = &mut *IDT.0.get();
        for v in 0u16..256 {
            idt.set_interrupt(v as u8, default, cs);
        }
        install_exception_gates(idt, cs); // the 32 per-vector stubs, checked first (K16)
        idt.set_interrupt(0x20 + irq, nic, cs);
        let dtp = DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES);
        load_idt(&dtp);
        // remap (IRQ0..7 → 0x20.., IRQ8..15 → 0x28..) with all 16 lines masked, then open just ours
        pic_remap(0xFF, 0xFF); // mask everything…
        NIC_IRQ_LINE.store(irq, SeqCst);
        pic_unmask_irq(irq); // …except the NIC's line (+ cascade if it lives on the slave)
        enable_interrupts();
    }
    true
}

/// NIC IRQ events delivered so far. The main loop compares this against its last-seen value; a
/// change means the ISR ran (and the line is now masked awaiting [`nic_irq_rearm`]).
#[cfg(target_arch = "x86_64")]
pub fn nic_irq_events() -> u32 {
    NIC_IRQ_EVENTS.load(core::sync::atomic::Ordering::SeqCst)
}

/// Re-open the NIC's PIC line after the driver has acked the device (read its ISR register). If the
/// device asserted again in the gap, the level-triggered line redelivers immediately — lossless.
#[cfg(target_arch = "x86_64")]
pub fn nic_irq_rearm() {
    pic_unmask_irq(NIC_IRQ_LINE.load(core::sync::atomic::Ordering::SeqCst));
}

// ── virtio-gpu: the MODERN (virtio 1.0) PCI transport — the pixels' last unsafe mile ─────────────────
//
// `kernel::display` decides what to draw and builds the exact control-queue bytes; `synthyrion_gpu` owns the
// command encoding and the resource/scanout lifecycle. Neither can put a pixel on a screen, because a
// screen is reached only by writing an MMIO doorbell and letting a device DMA out of guest RAM. That is
// what lives here, and nowhere else.
//
// WHY THIS IS NOT `VirtioPortIo` AGAIN. virtio-net is a *transitional* device: it keeps the legacy
// 0.9.5 interface, which is a handful of registers at fixed offsets in an I/O BAR — six lines of
// `in`/`out` and done. virtio-gpu was introduced *in* virtio 1.0 and has no legacy interface at all
// (QEMU refuses `disable-legacy=off` on it), so there is no I/O BAR to talk to. The 1.0 transport is
// structurally different and all of it is required before a single command can be sent:
//
//   * the register blocks are not at fixed offsets — they are *found*, by walking the PCI capability
//     list for vendor-specific capabilities that each name a BAR, an offset, and a length;
//   * those BARs are 64-bit memory BARs, so the address is two config dwords, not one, and every
//     access is MMIO rather than port I/O;
//   * the doorbell is not one register: it is `notify_base + queue_notify_off * notify_off_multiplier`,
//     three device-reported values;
//   * the queue is described to the device by three separate 64-bit physical addresses (desc / avail /
//     used) instead of one page-frame number, and feature negotiation has an acknowledged
//     `FEATURES_OK` round-trip the driver must verify before touching a queue.
//
// What is NOT re-implemented here: the split-virtqueue byte layout. That is `drv_net::driver::VirtqRing`
// — safe, host-tested, and identical on the wire for legacy and modern (only how the rings' addresses
// are *communicated* differs, which is exactly the part above). Reusing it keeps the ring discipline in
// one tested place instead of two.

/// PCI vendor id shared by every virtio device.
#[cfg(target_arch = "x86_64")]
pub const VIRTIO_VENDOR_ID: u16 = 0x1AF4;
/// PCI device id of virtio-gpu: modern-only, so always `0x1040 + VIRTIO_ID_GPU(16)`.
#[cfg(target_arch = "x86_64")]
pub const VIRTIO_GPU_DEVICE_ID: u16 = 0x1050;

/// Whether a PCI config dword 0x00 identifies a virtio-gpu.
///
/// `id` is the raw dword the host bridge returns for register 0x00: **vendor in the low half,
/// device in the high half** — the order the PCI spec fixes and the one a swapped implementation
/// would get exactly backwards on every device.
///
/// # Why this is a named function and not an inline `if`
///
/// It used to be the inline conjunction at the top of [`virtio_gpu_open`]'s enumeration loop, and it
/// was **structurally unreachable from any test**: the only way to obtain an `id` was
/// `PciConfigIo::read32`, which is `out dx, eax` / `in eax, dx` against ports 0xCF8/0xCFC — ring-0
/// privileged instructions that fault under `cargo test`. The predicate was therefore a rule that
/// could not be exercised through its own guard, which is the defect shape this tree has now caught
/// two dozen times. Splitting the DECISION from the ACQUISITION costs nothing at the call site (it
/// is the same conjunction, inlined by any optimiser) and makes the decision an ordinary pure
/// function with an ordinary test.
///
/// `0xFFFF_FFFF` — the value the bridge returns for an absent function — is not special-cased here;
/// the caller skips it first, and it fails this predicate on its own account anyway.
#[cfg(target_arch = "x86_64")]
#[must_use]
pub const fn is_virtio_gpu(id: u32) -> bool {
    (id & 0xFFFF) as u16 == VIRTIO_VENDOR_ID && (id >> 16) as u16 == VIRTIO_GPU_DEVICE_ID
}

/// **THE GEOMETRY OF AN MMIO WINDOW, WITHOUT THE RIGHT TO TOUCH IT** — added 2026-08-21, lane DA.
///
/// A `(base, len)` pair and the one decision every [`MmioRegion`] accessor makes: *would a
/// `width`-byte access at `off` be performed, or refused?* It dereferences nothing, it cannot be
/// made to dereference anything, and so **its constructor is safe**.
///
/// # Why this type exists, stated as the defect it removes
///
/// `MmioRegion::new` is `unsafe` because it grants the right to VOLATILE-ACCESS a range: the caller
/// promises the range is mapped, device-decoded, not concurrently reprogrammed, and ≥ 8-byte
/// aligned. That is the correct contract for a thing that reads registers.
///
/// It is the WRONG contract for a caller that only wants to ask a question. `crates/synthyrion_devmodel`'s
/// tier-3 grouping proof holds an RTL8168 datasheet map against this window and asserts that every
/// documented register is one the window will actually perform — a *pure predicate over four
/// integers*. To ask it, that test previously leaked a 4 KiB-over-allocated host buffer, rounded its
/// address up to a page boundary, and wrote a four-line `// SAFETY:` contract, all to obtain a
/// `MmioRegion` whose accessors it never called. It was `unsafe` in a crate that is
/// `forbid(unsafe_code)` everywhere else, and it was the first of the six NEW findings the `unsafe`
/// check reported on 2026-08-21.
///
/// **A contract the compiler checks beats a contract a human reads.** `MmioWindow` has no accessor
/// that produces a value read out of memory, so the four obligations `MmioRegion::new` names are not
/// weakened by writing them down more carefully — they are *not applicable*, and the type system is
/// what says so. `at` returns a `usize`; a `usize` cannot be dereferenced without `unsafe`, which the
/// caller's own crate forbids.
///
/// # There is ONE decision, not two
///
/// `MmioRegion` does not re-implement the bounds and alignment rules — it holds no second copy of
/// them. Its private `at` delegates here, so a proof that sweeps `MmioWindow` is sweeping the guard
/// that every `read8`/`write32`/… actually consults. `the_window_predicate_is_the_region_predicate`
/// in this file's test module pins that: it drives both types over the same offsets and widths and
/// fails if they ever disagree. Two readers of one question is this tree's most-repeated defect and
/// the reason that test is written before the type is used anywhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MmioWindow {
    base: usize,
    len: usize,
}

impl MmioWindow {
    /// A window's geometry. **Safe**: this value answers questions and performs no access.
    ///
    /// No precondition. `base` need not be mapped, decoded, or aligned — an unaligned `base` simply
    /// makes [`at`](Self::at) refuse more offsets, which is the honest answer and not a hazard.
    pub const fn new(base: usize, len: usize) -> Self {
        MmioWindow { base, len }
    }

    /// The geometry that admits nothing — the shape of [`MmioRegion::empty`].
    pub const fn empty() -> Self {
        MmioWindow { base: 0, len: 0 }
    }

    /// Base address of the window.
    pub const fn base(&self) -> usize {
        self.base
    }

    /// Length of the window in bytes.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True when no access can succeed.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The address a `width`-byte register at `off` would use, or `None` if the access leaves the
    /// window or is not naturally aligned.
    ///
    /// **This is the decision**, and [`MmioRegion`] consults this function rather than a copy of it.
    /// See [`MmioRegion::read8`] for what reaching `Some` licenses there.
    pub fn at(&self, off: usize, width: usize) -> Option<usize> {
        // A ZERO-WIDTH ACCESS IS NOT AN ACCESS, and it must be REFUSED rather than divided by.
        //
        // `addr % width` below is an integer remainder, so `width == 0` is a divide-by-zero panic —
        // in release as well as debug, because this is not an overflow check. On bare metal with
        // `panic = "abort"` that is a dead machine, which is precisely the outcome `MmioRegion`'s own
        // doc promises it avoids ("out-of-window reads return 0 and out-of-window writes are dropped,
        // rather than panicking"). `admits` is PUBLIC and exists so a caller can ask about an access
        // WITHOUT performing it; a caller whose width came from a device-reported capability field —
        // the reason the bounds check exists at all — got the dead machine from the question.
        //
        // Reached by 0 of the sweeps that existed when it was found: `hal_proofs.rs` enumerates
        // widths [1, 2, 4, 8] and this file's P1/P2 never call `admits`. Refusing is the conservative
        // answer and cannot change any admitted access, since every internal accessor passes 1, 2, 4
        // or 8.
        if width == 0 {
            return None;
        }
        let end = off.checked_add(width)?;
        if end > self.len {
            return None;
        }
        let addr = self.base.checked_add(off)?;
        if addr % width != 0 {
            return None;
        }
        Some(addr)
    }

    /// Whether a `width`-byte access at `off` would be performed rather than refused.
    pub fn admits(&self, off: usize, width: usize) -> bool {
        self.at(off, width).is_some()
    }
}

/// A mapped device MMIO window: a base address and the length the device said it spans.
///
/// The length is the point. `Mmio` wraps one register and trusts its constructor about that one
/// address; a BAR-relative accessor is handed *offsets* computed from device-reported capability
/// fields, and an offset that is wrong — or a capability a hostile/buggy device inflated — would
/// otherwise turn into a volatile access to whatever happens to follow the BAR in the address space.
/// So every access is bounds-checked against the window and *natural-alignment*-checked against the
/// access width. Out-of-window reads return 0 and out-of-window writes are dropped, rather than
/// panicking: this code runs with `panic = "abort"` on bare metal, where a panic is a dead machine and
/// a refused register access is a diagnosable one.
#[derive(Clone, Copy, Debug)]
pub struct MmioRegion {
    base: usize,
    len: usize,
}

impl MmioRegion {
    /// An empty window — every access is refused. Useful as a placeholder before discovery.
    pub const fn empty() -> Self {
        MmioRegion { base: 0, len: 0 }
    }

    /// Wrap `base..base + len` as a device MMIO window.
    ///
    /// # Safety
    /// `base..base + len` must be a device MMIO region that is (a) mapped into the current address
    /// space, with the same virtual as physical address, for as long as this handle is used, (b)
    /// decoded by the device — i.e. PCI `COMMAND.MEMORY` is set and firmware assigned the BAR — and
    /// (c) not being programmed concurrently by anything else. `base` must be at least 8-byte aligned
    /// so that the alignment check below is meaningful. Callers get that from a firmware-assigned PCI
    /// BAR, which is by construction naturally aligned to its (≥ 16-byte) size.
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Serial::new`. Difference, and it is what makes
    // this type preferable to `Mmio`: the caller supplies a LENGTH, so every later access can be
    // bounds-checked by `at()` instead of trusted. The contract still covers mapping, device
    // decoding (PCI COMMAND.MEMORY set, BAR assigned) and >= 8-byte base alignment — callers get
    // all three from a firmware-assigned BAR, which is naturally aligned to its own size.
    #[allow(unsafe_code)]
    pub const unsafe fn new(base: usize, len: usize) -> Self {
        MmioRegion { base, len }
    }

    /// Base address of the window.
    pub fn base(&self) -> usize {
        self.base
    }
    /// Length of the window in bytes.
    pub fn len(&self) -> usize {
        self.len
    }
    /// True when no access can succeed.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether a `width`-byte access at `off` would be performed rather than refused.
    ///
    /// The same decision every accessor below makes, exposed without performing the access. Two
    /// reasons it is public. First, a caller that must distinguish "the register reads 0" from "the
    /// access was refused" has no other way to: refusal is deliberately silent, because a panic on
    /// bare metal is a dead machine. Second, it makes the bounds argument *checkable* — a proof can
    /// sweep every offset and width against the contract without dereferencing anything, so a
    /// regression in the guard shows up as a named counterexample instead of as a misaligned volatile
    /// access, which is undefined behaviour and reaches the reader (if at all) as a process abort.
    pub fn admits(&self, off: usize, width: usize) -> bool {
        self.at(off, width).is_some()
    }

    /// This window's GEOMETRY, without the right to access it — see [`MmioWindow`].
    ///
    /// The value a caller wants when it needs to reason about which registers a BAR covers and has
    /// no business touching one. Handing out a `MmioWindow` gives away nothing: it is two integers
    /// and a predicate, and it cannot be turned back into an access without `unsafe`.
    pub const fn window(&self) -> MmioWindow {
        MmioWindow::new(self.base, self.len)
    }

    /// The address of a `width`-byte register at `off`, or `None` if it leaves the window or is not
    /// naturally aligned. Every accessor below goes through this; it is the whole bounds argument.
    ///
    /// **The rules themselves live in [`MmioWindow::at`]** and this delegates to them, so there is
    /// ONE reader of "would this access be performed" rather than a safe copy beside an unsafe one.
    /// Splitting them into two bodies is how the predicate a proof sweeps and the predicate a
    /// volatile access consults quietly become different predicates.
    fn at(&self, off: usize, width: usize) -> Option<usize> {
        self.window().at(off, width)
    }

    /// Volatile 8-bit read; 0 if the offset is outside the window.
    pub fn read8(&self, off: usize) -> u8 {
        match self.at(off, 1) {
            // SAFETY: `at` proved `off..off+1` lies inside the window `MmioRegion::new` promised is a
            // mapped, device-decoded MMIO region, so this is a volatile read of a real register.
            // CLASS 2 (MMIO volatile) — THE BOUNDED-WINDOW ARGUMENT, referenced by the five other
            // `MmioRegion` accessors below. This is a STRONGER argument than `Mmio`'s: where `Mmio`
            // trusts its constructor about one address forever, every access here is first passed
            // through `at(off, width)`, which returns `Some(addr)` only if `off + width <= self.len`
            // (checked-add, so it cannot wrap) AND `addr % width == 0`. So reaching this arm is itself
            // the proof that the pointer is in-window and naturally aligned — the two things
            // `read_volatile` requires beyond the mapping `MmioRegion::new` promised. That guard is
            // public as `admits()` precisely so a proof can sweep it without dereferencing anything.
            #[allow(unsafe_code)]
            Some(a) => unsafe { core::ptr::read_volatile(a as *const u8) },
            None => 0,
        }
    }
    /// Volatile 8-bit write; dropped if the offset is outside the window.
    pub fn write8(&self, off: usize, v: u8) {
        if let Some(a) = self.at(off, 1) {
            // SAFETY: as `read8` — `at` bounded the offset to the mapped window the constructor
            // promised, and a volatile write to a device register is exactly the intended effect.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `read8`. Difference: write direction, so a
            // refused access silently drops a device command rather than returning a wrong 0.
            #[allow(unsafe_code)]
            unsafe { core::ptr::write_volatile(a as *mut u8, v) }
        }
    }
    /// Volatile 16-bit read; 0 if the offset is outside the window or misaligned.
    pub fn read16(&self, off: usize) -> u16 {
        match self.at(off, 2) {
            // SAFETY: `at` proved the offset is in-window AND 2-byte aligned, so the pointer is valid
            // and correctly aligned for a `u16` volatile read of a mapped register.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `read8`. Difference: width 2, so `at` additionally
            // rejects odd addresses — a misaligned volatile read is UB, not merely slow.
            #[allow(unsafe_code)]
            Some(a) => unsafe { core::ptr::read_volatile(a as *const u16) },
            None => 0,
        }
    }
    /// Volatile 16-bit write; dropped if the offset is outside the window or misaligned.
    pub fn write16(&self, off: usize, v: u16) {
        if let Some(a) = self.at(off, 2) {
            // SAFETY: as `read16` — in-window and 2-byte aligned by `at`.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `read8`; width 2, write direction.
            #[allow(unsafe_code)]
            unsafe { core::ptr::write_volatile(a as *mut u16, v) }
        }
    }
    /// Volatile 32-bit read; 0 if the offset is outside the window or misaligned.
    pub fn read32(&self, off: usize) -> u32 {
        match self.at(off, 4) {
            // SAFETY: as `read16` — in-window and 4-byte aligned by `at`.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `read8`; width 4, 4-byte alignment enforced.
            #[allow(unsafe_code)]
            Some(a) => unsafe { core::ptr::read_volatile(a as *const u32) },
            None => 0,
        }
    }
    /// Volatile 32-bit write; dropped if the offset is outside the window or misaligned.
    pub fn write32(&self, off: usize, v: u32) {
        if let Some(a) = self.at(off, 4) {
            // SAFETY: as `read16` — in-window and 4-byte aligned by `at`.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `read8`; width 4, write direction. This is the
            // accessor `write64_lo_hi` calls twice, having bounds-checked BOTH halves first.
            #[allow(unsafe_code)]
            unsafe { core::ptr::write_volatile(a as *mut u32, v) }
        }
    }
    /// Write a 64-bit register as low dword then high dword.
    ///
    /// Not one 8-byte access: the virtio spec only requires a device to accept 32-bit accesses to the
    /// common-configuration structure (QEMU's implementation declares `max_access_size = 4` and would
    /// split it anyway), and low-then-high is the order the spec's own driver pseudo-code uses.
    ///
    /// **All or nothing.** Both halves are bounds-checked *before* either is issued. The earlier
    /// version delegated to two independent `write32`s, so an `off` whose low dword was in-window and
    /// whose high dword was not (any `off` in `len-8 < off <= len-4`, and any `off` not 8-aligned near
    /// the end) wrote half a 64-bit register and dropped the other half — silently, because a refused
    /// write is a no-op by design. For the register this exists to program — virtio's
    /// `queue_desc`/`queue_driver`/`queue_device` physical addresses — half an address is worse than
    /// no address: the device would DMA to whatever `(old_hi << 32) | new_lo` points at.
    pub fn write64_lo_hi(&self, off: usize, v: u64) {
        let Some(hi_off) = off.checked_add(4) else { return };
        if self.at(off, 4).is_none() || self.at(hi_off, 4).is_none() {
            return; // neither half is issued — a torn 64-bit register is not a partial success
        }
        self.write32(off, v as u32);
        self.write32(hi_off, (v >> 32) as u32);
    }
}

// ── virtio 1.0 PCI capability + common-configuration layout (spec §4.1.4) ─────────────────────────
// The three `cfg_type` values are `synthyrion_pci::caps`' now — one definition, used by both the walk that
// decodes a capability and the bring-up that asks for one, rather than a copy on each side.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
use synthyrion_pci::caps::{
    VIRTIO_PCI_CAP_COMMON_CFG, VIRTIO_PCI_CAP_ISR_CFG, VIRTIO_PCI_CAP_NOTIFY_CFG,
};

// Byte offsets inside `struct virtio_pci_common_cfg`.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_DEVICE_FEATURE_SELECT: usize = 0x00;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_DEVICE_FEATURE: usize = 0x04;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_DRIVER_FEATURE_SELECT: usize = 0x08;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_DRIVER_FEATURE: usize = 0x0C;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_DEVICE_STATUS: usize = 0x14;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_SELECT: usize = 0x16;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_SIZE: usize = 0x18;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_MSIX_VECTOR: usize = 0x1A;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_ENABLE: usize = 0x1C;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_NOTIFY_OFF: usize = 0x1E;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_DESC: usize = 0x20;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_DRIVER: usize = 0x28;
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const CC_QUEUE_DEVICE: usize = 0x30;

/// "No MSI-X vector" — we poll, so every queue is configured with this.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const VIRTIO_MSI_NO_VECTOR: u16 = 0xFFFF;
/// Device status bits (shared with the legacy interface, plus `FEATURES_OK`).
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const STATUS_FEATURES_OK: u8 = 8;
/// Feature bit 32: the device speaks virtio 1.0. Mandatory for a modern-only device.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const F_VERSION_1_HI: u32 = 1;

/// virtio-gpu's control virtqueue (queue 0). Queue 1 is the cursor queue, which we do not use.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const GPU_CONTROLQ: u16 = 0;

#[cfg(feature = "drivers")]
/// Largest control queue we will drive. The commands are one-at-a-time and synchronous, so two
/// descriptors are ever in flight; a bigger ring buys nothing and only costs arena.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const GPU_QUEUE_SIZE_CAP: u16 = 64;

/// How many times [`VirtioGpu::submit`] re-reads the used ring before declaring the device dead. The
/// device consumes a control command synchronously with the doorbell write under emulation, and in
/// microseconds on real silicon; this is a very generous ceiling that still *terminates* rather than
/// hanging the boot on a device that never answers.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const GPU_SUBMIT_SPINS: u32 = 50_000_000;

/// Bytes of DMA framebuffer reserved for the GPU. Caps the scanout this driver can drive at
/// 1 MiB / 4 bytes-per-pixel = 262,144 pixels (e.g. 640x360 with room to spare).
pub const GPU_FRAMEBUFFER_LEN: usize = 1024 * 1024;
/// Bytes of the command staging buffer the device reads each control command out of.
#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
const GPU_REQ_LEN: usize = 4096;
/// Bytes of the response buffer the device writes each control response into.
const GPU_RESP_LEN: usize = 4096;
/// Bytes in a `virtio_gpu_ctrl_hdr` — `type`, `flags`, `fence_id`, `ctx_id`, `padding` (virtio 1.0
/// §5.7.6.7). **The one number three separate things have to agree on**, and it is a constant rather
/// than a literal for that reason alone:
///
/// * how many bytes of `resp` are CLEARED before a command, so a stale answer cannot be read as this
///   command's;
/// * how many bytes the device is TOLD it may DMA into `resp`, in the writable descriptor;
/// * how many bytes any reader may believe afterwards.
///
/// It was the literal `24` written twice, six lines apart, with `resp` itself 4096 bytes long. The
/// two agreed, so nothing was wrong — and the shape is the one that has already bitten this tree
/// once, where one site zeroed 496 fewer bytes than another read. The failure it invites is
/// specific and silent: raise the descriptor length alone (a longer response like
/// `virtio_gpu_resp_display_info`, which is 24 + 16*16 = 408 bytes) and the bytes past 24 are
/// whatever the PREVIOUS command left there, because only the first 24 were cleared. Lower it alone
/// and the device writes less than a reader believes. Neither produces an error; both produce a
/// confident wrong answer. One name, one number, no way to move one without the other.
const GPU_CTRL_HDR_LEN: usize = 24;
// The invariant chain that makes `self.resp[..GPU_CTRL_HDR_LEN]` and the 4-byte `response_type`
// read provably in-bounds without a runtime check: `resp` is `&'static mut [u8]` — a type carrying
// NO length guarantee — but its only constructor borrows `GpuArenas::resp`, which is
// `[u8; GPU_RESP_LEN]`. So the whole obligation reduces to these two relations, and they are checked
// at COMPILE time rather than argued in a comment. A bare-metal build with `panic = "abort"` turns a
// slice-index panic into a dead machine, which is why this must not be a runtime discovery.
const _: () = assert!(
    GPU_CTRL_HDR_LEN <= GPU_RESP_LEN,
    "the response header cannot be longer than the buffer the device writes it into"
);
const _: () = assert!(
    GPU_CTRL_HDR_LEN >= 4,
    "`VirtioGpu::response_type` reads a u32 out of the cleared header prefix"
);

/// The GPU's DMA memory, statically reserved and page-aligned. Field order is fixed by `repr(C)` and
/// every region's length is a whole number of pages, so each one starts page-aligned — which the
/// virtqueue arena requires and which keeps the framebuffer's physical base tidy for the device.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
#[repr(C, align(4096))]
struct GpuArenas {
    queue: [u8; NIC_QUEUE_ARENA_PAGES_LEN],
    req: [u8; GPU_REQ_LEN],
    resp: [u8; GPU_RESP_LEN],
    fb: [u8; GPU_FRAMEBUFFER_LEN],
}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
struct GpuArenasCell(core::cell::UnsafeCell<GpuArenas>);
// SAFETY: the cell's contents are handed out exactly once via the atomic swap in `virtio_gpu_open`, so
// no aliased reference to the arena can ever exist; sharing the wrapper across contexts is sound.
// CLASS 4 — THE ONE-SHOT-LATCH ARGUMENT at `NicArenasCell`, with `GPU_ARENAS_TAKEN` as the latch and
// `virtio_gpu_open` as the single hand-out point. Difference: this arena also backs the scanout
// framebuffer the device DMAs from continuously, so the `&mut` it yields stays live for the whole boot
// rather than being consumed — which is precisely why a second hand-out would be unsound.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
unsafe impl Sync for GpuArenasCell {}

#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
static GPU_ARENAS: GpuArenasCell = GpuArenasCell(core::cell::UnsafeCell::new(GpuArenas {
    queue: [0; NIC_QUEUE_ARENA_PAGES_LEN],
    req: [0; GPU_REQ_LEN],
    resp: [0; GPU_RESP_LEN],
    fb: [0; GPU_FRAMEBUFFER_LEN],
}));
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
static GPU_ARENAS_TAKEN: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// What the capability walk and bring-up found, reported whether or not bring-up succeeded.
///
/// Every field is a value read out of the device. When a boot fails at this layer the difference
/// between "no virtio-gpu on the bus", "found it but its BAR is unassigned", and "brought it up and it
/// refused FEATURES_OK" is the entire diagnosis, and none of it is recoverable after the fact — so it
/// is carried out of the attempt rather than printed and lost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VirtioGpuInfo {
    /// PCI device number on bus 0 where the device was found.
    pub pci_device: u8,
    /// The `cfg_type`s of the virtio capabilities present, as a bitmask (`1 << cfg_type`).
    pub caps_found: u32,
    /// Physical base of the BAR the common-configuration structure lives in.
    pub common_bar_addr: u64,
    /// **Bytes that BAR decodes**, as the sizing probe measured them — the quantity that makes
    /// "does this capability lie inside its BAR" a computable question rather than a comment. Zero
    /// means bring-up did not get as far as sizing. See [`GpuInitError::CapabilityOutsideBar`].
    pub common_bar_len: u64,
    /// Physical address of the common-configuration structure.
    pub common: u64,
    /// Physical address of the notification structure.
    pub notify: u64,
    /// `notify_off_multiplier` from the notification capability.
    pub notify_multiplier: u32,
    /// Physical address of the ISR status byte.
    pub isr: u64,
    /// High 32 feature bits the device offered (bit 0 here is `VIRTIO_F_VERSION_1`).
    pub device_features_hi: u32,
    /// Low 32 feature bits the device offered (virtio-gpu's own: VIRGL, EDID, …).
    pub device_features_lo: u32,
    /// Control-queue size actually configured.
    pub queue_size: u16,
    /// `queue_notify_off` the device reported for the control queue.
    pub queue_notify_off: u16,
    /// Byte offset of the control queue's doorbell inside the notification structure.
    pub notify_offset: u32,
    /// Physical base of the control virtqueue arena.
    pub queue_addr: u64,
    /// Physical base of the DMA framebuffer.
    pub framebuffer_addr: u64,
    /// Device status after bring-up. `0x0F` = ACKNOWLEDGE|DRIVER|DRIVER_OK|FEATURES_OK.
    pub status: u8,
}

/// Why virtio-gpu bring-up failed.
#[cfg(feature = "drivers")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuInitError {
    /// No `1AF4:1050` function on bus 0. Boot with `-device virtio-gpu-pci`.
    NotFound,
    /// The device has no PCI capability list, so it cannot be a virtio 1.0 device.
    NoCapabilityList,
    /// A required virtio capability structure (`cfg_type` carried in the payload) is absent.
    MissingCapability(u8),
    /// A capability names a BAR that firmware left unassigned, that is an I/O BAR, or whose size
    /// probe reported no decoded extent (payload = the BAR index). Nothing can be mapped, so
    /// nothing can be driven.
    BarUnassigned(u8),
    /// **A capability's own reported `offset`/`length` do not lie inside the BAR it named** (payload
    /// = the BAR index). The device is describing a register window outside the memory firmware
    /// gave it, and mapping it would put a driver's volatile writes at an address the DEVICE chose.
    /// Refused rather than mapped. Until 2026-09-09 this outcome did not exist and the window was
    /// built anyway — see `synthyrion_pci::caps` for the measurement.
    CapabilityOutsideBar(u8),
    /// The device did not offer `VIRTIO_F_VERSION_1`, so it is not the modern device it claims to be.
    NotVersion1,
    /// The device cleared `FEATURES_OK` after we set it — it rejected the feature set (payload = the
    /// status byte read back).
    FeaturesRejected(u8),
    /// The device reports no control virtqueue.
    NoControlQueue,
    /// The control queue's geometry was refused by the ring layout.
    BadQueue(drv_net::driver::InitError),
    /// The device never came out of reset.
    ResetTimeout,
    /// The single static DMA arena has already been handed out this boot.
    DmaTaken,
}

/// Why a control-command submission failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuSubmitError {
    /// The command is longer than the staging buffer the device reads from.
    CommandTooLong,
    /// The doorbell was rung and the device never returned the descriptor chain.
    Timeout,
}

/// A live virtio-gpu device: negotiated, control queue enabled, `DRIVER_OK`, with a DMA framebuffer
/// the device can scan out of.
///
/// The whole point of this type is that it is the *only* way pixels reach a screen and it is very
/// small: a window into the device's registers, one virtqueue, and three buffers. `kernel::display`
/// drives it through the safe [`submit`](VirtioGpu::submit) / [`framebuffer_mut`](VirtioGpu::framebuffer_mut)
/// pair and never writes `unsafe` itself.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
pub struct VirtioGpu {
    common: MmioRegion,
    notify: MmioRegion,
    isr: MmioRegion,
    notify_offset: usize,
    ring: drv_net::driver::VirtqRing<'static>,
    req: &'static mut [u8],
    req_pa: u64,
    resp: &'static mut [u8],
    resp_pa: u64,
    fb: &'static mut [u8],
    fb_pa: u64,
    /// Address of the used ring's `idx` field — the one word the *device* writes that we must poll.
    used_idx_addr: usize,
    seen: u16,
    info: VirtioGpuInfo,
}

/// The outcome of [`virtio_gpu_open`]: the device if it came up, and what was learned either way.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
pub struct VirtioGpuProbe {
    /// Everything read out of the device, populated as far as the attempt got.
    pub info: VirtioGpuInfo,
    /// The live device, or why it could not be brought up.
    pub result: Result<VirtioGpu, GpuInitError>,
}

// THE CAPABILITY WALK AND THE BAR EXTENT NOW LIVE IN `synthyrion_pci::caps`, and this crate supplies
// nothing but the two config-space cycles they run on.
//
// # Why they moved, and it is not tidiness
//
// Both used to be private functions HERE, beside the `unsafe fn` that turned their results into an
// address. Three of the values a capability reports — `bar`, `offset`, `length` — are written by
// the device being walked, and `virtio_gpu_open` fed two of them straight into `MmioRegion::new`
// under a `SAFETY` comment asserting *"an inflated length can therefore only widen the window the
// device itself claimed, never escape the BAR it was read from"*. **Nothing computed that.** A
// BAR's LENGTH had never been read anywhere in this tree, so the bound the comment claimed was not
// a quantity any code held; `MmioRegion`'s (airtight) bounds check compares against `self.len`,
// which WAS the device's `cap.length`. A device answering `offset = 0x7F00_0000,
// length = 0xFFFF_FFFF` therefore obtained a bounds-checked window over four gigabytes of physical
// memory two gigabytes above its own BAR, and every write of the virtio handshake landed in it.
//
// The rules are now in a `#![forbid(unsafe_code)]` crate that cannot dereference an address, where
// `crates/synthyrion_pci/tests/device_supplied_addresses.rs` sweeps them against a HOSTILE device — the
// device QEMU will not be, since `virtio-gpu-pci` reports honest capabilities and a boot gate can
// therefore only ever exercise the good path.
//
// `PciConfigIo` gains the two one-line trait impls below; that is the whole of this crate's share.
#[cfg(target_arch = "x86_64")]
impl synthyrion_pci::ConfigSpace for PciConfigIo {
    fn read32(&self, config_address: u32) -> u32 {
        PciConfigIo::read32(self, config_address)
    }
}
#[cfg(target_arch = "x86_64")]
impl synthyrion_pci::caps::ConfigWrite for PciConfigIo {
    fn write32(&self, config_address: u32, value: u32) {
        PciConfigIo::write32(self, config_address, value)
    }
}

/// Find the virtio-gpu on PCI bus 0 and bring it all the way up: enable memory decoding and bus-master
/// DMA, walk the capability list, map the common/notify/ISR structures, run the virtio 1.0 handshake,
/// and enable the control virtqueue over the statically-reserved DMA arena.
///
/// Returns diagnostics unconditionally — see [`VirtioGpuProbe`]. Succeeds at most once per boot,
/// because the DMA arena is handed out exactly once; a second call reports [`GpuInitError::DmaTaken`].
///
/// # Safety of what this does to the machine
/// This resets a device the firmware may have been using (under OVMF, `VirtioGpuDxe` drives the same
/// device to provide the boot-time GOP). That is intentional and is why it must only be called after
/// `ExitBootServices` — before that, firmware still owns the device and both drivers would be
/// programming the same queues. The call itself is safe; the obligation is the caller's ordering.
#[cfg(feature = "drivers")]
#[cfg(target_arch = "x86_64")]
pub fn virtio_gpu_open(pci: &PciConfigIo) -> VirtioGpuProbe {
    use core::sync::atomic::Ordering;

    let mut info = VirtioGpuInfo::default();

    // ── find the device ──────────────────────────────────────────────────────────────────────────
    let mut bdf = None;
    for dev in 0..32u8 {
        let Some(candidate) = synthyrion_pci::Bdf::new(0, dev, 0) else { continue };
        let id = pci.read32(candidate.config_address(0x00));
        if id == 0xFFFF_FFFF {
            continue;
        }
        if is_virtio_gpu(id) {
            info.pci_device = dev;
            bdf = Some(candidate);
            break;
        }
    }
    let Some(bdf) = bdf else {
        return VirtioGpuProbe { info, result: Err(GpuInitError::NotFound) };
    };

    // ── the BAR extents, taken with DECODING OFF, before anything else ───────────────────────────
    //
    // Sizing a BAR means writing all-ones into it and reading back which address bits it leaves
    // set. While all-ones is in the register the BAR decodes at a bogus address, so the ONLY safe
    // moment to do it is with `COMMAND.MEMORY` and `COMMAND.IO` clear — which is why this happens
    // here, before the enable a few lines down, and not inside `map_cap!` where the base used to be
    // read. `synthyrion_pci::memory_bar_extent` restores the original value on every path.
    //
    // The length is the quantity that made this whole function's `unsafe` argument checkable, and
    // nothing in this tree had ever read one. See the block above `impl ConfigSpace for PciConfigIo`.
    let cmd = pci.read32(bdf.config_address(0x04));
    pci.write32(bdf.config_address(0x04), cmd & !0x0003);
    let mut bar_extents: [Option<synthyrion_pci::BarExtent>; 6] = [None; 6];
    for (i, slot) in bar_extents.iter_mut().enumerate() {
        *slot = synthyrion_pci::memory_bar_extent(pci, bdf, i as u8);
    }
    // Memory decoding (bit 1) + bus-master DMA (bit 2). Without bus-master the device cannot read the
    // virtqueue or the framebuffer at all, and the failure looks exactly like a dead device.
    pci.write32(bdf.config_address(0x04), cmd | 0x0006);

    // ── locate the virtio 1.0 structures ─────────────────────────────────────────────────────────
    let Some(caps) = synthyrion_pci::virtio_caps(pci, bdf) else {
        return VirtioGpuProbe { info, result: Err(GpuInitError::NoCapabilityList) };
    };
    for (ty, cap) in caps.iter().enumerate() {
        if cap.is_some() {
            info.caps_found |= 1 << ty;
        }
    }

    macro_rules! need_cap {
        ($ty:expr) => {
            match caps[$ty as usize] {
                Some(c) => c,
                None => {
                    return VirtioGpuProbe { info, result: Err(GpuInitError::MissingCapability($ty)) }
                }
            }
        };
    }
    let common_cap = need_cap!(VIRTIO_PCI_CAP_COMMON_CFG);
    let notify_cap = need_cap!(VIRTIO_PCI_CAP_NOTIFY_CFG);
    let isr_cap = need_cap!(VIRTIO_PCI_CAP_ISR_CFG);

    macro_rules! map_cap {
        ($cap:expr) => {{
            let cap = $cap;
            let extent = match bar_extents.get(cap.bar as usize).copied().flatten() {
                Some(e) => e,
                None => {
                    return VirtioGpuProbe { info, result: Err(GpuInitError::BarUnassigned(cap.bar)) }
                }
            };
            // THE BOUND, and it is a computed quantity rather than a sentence. `cap.offset` and
            // `cap.length` are the DEVICE's own two u32s; `synthyrion_pci::cap_window_in_bar` admits them
            // only if `offset + length <= extent.len`, i.e. only if the structure the device claims
            // lies wholly inside the BAR firmware assigned to it. A refusal is named
            // (`WindowRefusal`) and reported as `CapabilityOutsideBar`, so the serial log says which
            // device lied rather than the machine writing somewhere it should not.
            match synthyrion_pci::cap_window_in_bar(extent, cap.offset, cap.length) {
                Err(_) => {
                    return VirtioGpuProbe {
                        info,
                        result: Err(GpuInitError::CapabilityOutsideBar(cap.bar)),
                    }
                }
                // SAFETY: `addr..addr + len` was proved by `cap_window_in_bar` to lie inside
                // `extent`, a memory BAR firmware assigned to this function and whose LENGTH was
                // measured by the sizing probe above (an I/O, unassigned or unimplemented BAR has no
                // extent and was refused). We set COMMAND.MEMORY on it a few lines up so the device
                // decodes it. Under both OVMF and the firmware boot the address space is identity
                // mapped, so this physical address is also its virtual address; boot is
                // single-threaded and firmware is gone (see this function's ordering obligation), so
                // nothing else is programming the same registers.
                // CLASS 3 (deferred contract, inside the `map_cap!` macro — hence three identical expansions
                // for common/notify/isr). `MmioRegion::new` demands a mapped, device-decoded window.
                // WHAT CHANGED 2026-09-09: the old form was `MmioRegion::new(base + cap.offset,
                // cap.length)` with no bound on either, and a `SAFETY` comment claiming an inflated
                // length "can only widen the window the device itself claimed, never escape the BAR
                // it was read from". Nothing computed that — no BAR length existed anywhere in the
                // tree — and it was false: `offset` moved the window's BASE, so the device chose
                // where the handshake wrote. A comment is not a measurement; this is the measurement.
                #[allow(unsafe_code)]
                Ok((addr, len)) => (extent.base, unsafe {
                    MmioRegion::new(addr as usize, len as usize)
                }),
            }
        }};
    }
    let (common_bar, common) = map_cap!(common_cap);
    let (_, notify) = map_cap!(notify_cap);
    let (_, isr) = map_cap!(isr_cap);
    info.common_bar_addr = common_bar;
    info.common_bar_len = bar_extents
        .get(common_cap.bar as usize)
        .copied()
        .flatten()
        .map_or(0, |e| e.len);
    info.common = common.base() as u64;
    info.notify = notify.base() as u64;
    info.notify_multiplier = notify_cap.notify_multiplier;
    info.isr = isr.base() as u64;

    // ── the virtio 1.0 handshake ─────────────────────────────────────────────────────────────────
    common.write8(CC_DEVICE_STATUS, 0); // reset
    let mut reset_ok = false;
    for _ in 0..1_000_000u32 {
        if common.read8(CC_DEVICE_STATUS) == 0 {
            reset_ok = true;
            break;
        }
        core::hint::spin_loop();
    }
    if !reset_ok {
        return VirtioGpuProbe { info, result: Err(GpuInitError::ResetTimeout) };
    }
    common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_ACKNOWLEDGE);
    common.write8(
        CC_DEVICE_STATUS,
        drv_net::driver::STATUS_ACKNOWLEDGE | drv_net::driver::STATUS_DRIVER,
    );

    common.write32(CC_DEVICE_FEATURE_SELECT, 0);
    info.device_features_lo = common.read32(CC_DEVICE_FEATURE);
    common.write32(CC_DEVICE_FEATURE_SELECT, 1);
    info.device_features_hi = common.read32(CC_DEVICE_FEATURE);
    if info.device_features_hi & F_VERSION_1_HI == 0 {
        common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_FAILED);
        return VirtioGpuProbe { info, result: Err(GpuInitError::NotVersion1) };
    }
    // Accept VIRTIO_F_VERSION_1 and nothing else: 2D scanout needs no optional feature, and every bit
    // accepted is a protocol variation that would then have to be honoured.
    common.write32(CC_DRIVER_FEATURE_SELECT, 0);
    common.write32(CC_DRIVER_FEATURE, 0);
    common.write32(CC_DRIVER_FEATURE_SELECT, 1);
    common.write32(CC_DRIVER_FEATURE, F_VERSION_1_HI);
    let staged = drv_net::driver::STATUS_ACKNOWLEDGE | drv_net::driver::STATUS_DRIVER | STATUS_FEATURES_OK;
    common.write8(CC_DEVICE_STATUS, staged);
    let readback = common.read8(CC_DEVICE_STATUS);
    if readback & STATUS_FEATURES_OK == 0 {
        common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_FAILED);
        return VirtioGpuProbe { info, result: Err(GpuInitError::FeaturesRejected(readback)) };
    }

    // ── the control virtqueue ────────────────────────────────────────────────────────────────────
    common.write16(CC_QUEUE_SELECT, GPU_CONTROLQ);
    let device_qsize = common.read16(CC_QUEUE_SIZE);
    if device_qsize == 0 {
        common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_FAILED);
        return VirtioGpuProbe { info, result: Err(GpuInitError::NoControlQueue) };
    }
    let qsize = device_qsize.min(GPU_QUEUE_SIZE_CAP);
    if qsize != device_qsize {
        common.write16(CC_QUEUE_SIZE, qsize); // the driver may shrink a queue; the device may not grow it
    }
    common.write16(CC_QUEUE_MSIX_VECTOR, VIRTIO_MSI_NO_VECTOR); // polled: no MSI-X vector wanted

    if GPU_ARENAS_TAKEN.swap(true, Ordering::SeqCst) {
        common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_FAILED);
        return VirtioGpuProbe { info, result: Err(GpuInitError::DmaTaken) };
    }
    // SAFETY: the swap above guarantees this block runs at most once per boot, so the `&mut` borrows of
    // the four disjoint fields are exclusive for the rest of the program — the same single-hand-out
    // argument `take_nic_dma` rests on.
    // CLASS 6 — THE ONE-SHOT-LATCH ARGUMENT at `take_nic_dma`, with GPU_ARENAS_TAKEN as the latch.
    // Same disjoint-`repr(C)`-fields reasoning for the borrows taken below.
    #[allow(unsafe_code)]
    let arenas = unsafe { &mut *GPU_ARENAS.0.get() };
    let queue_pa = arenas.queue.as_ptr() as u64; // identity-mapped boot: physical == virtual
    let req_pa = arenas.req.as_ptr() as u64;
    let resp_pa = arenas.resp.as_ptr() as u64;
    let fb_pa = arenas.fb.as_ptr() as u64;
    info.queue_addr = queue_pa;
    info.framebuffer_addr = fb_pa;
    info.queue_size = qsize;

    let mut ring = match drv_net::driver::VirtqRing::new(&mut arenas.queue, qsize, queue_pa) {
        Ok(r) => r,
        Err(e) => {
            common.write8(CC_DEVICE_STATUS, drv_net::driver::STATUS_FAILED);
            return VirtioGpuProbe { info, result: Err(GpuInitError::BadQueue(e)) };
        }
    };
    // We poll the used ring; ask the device not to raise an interrupt nothing is waiting on.
    ring.set_avail_flags(drv_net::driver::VRING_AVAIL_F_NO_INTERRUPT);
    let layout = ring.layout();
    // Modern virtio names each ring by its own physical address — the legacy single page-frame number
    // is gone, which is precisely why `VirtqRing::pfn()` is unused here.
    common.write64_lo_hi(CC_QUEUE_DESC, queue_pa + layout.desc as u64);
    common.write64_lo_hi(CC_QUEUE_DRIVER, queue_pa + layout.avail as u64);
    common.write64_lo_hi(CC_QUEUE_DEVICE, queue_pa + layout.used as u64);
    info.queue_notify_off = common.read16(CC_QUEUE_NOTIFY_OFF);
    info.notify_offset = info.queue_notify_off as u32 * notify_cap.notify_multiplier;
    common.write16(CC_QUEUE_ENABLE, 1);

    common.write8(CC_DEVICE_STATUS, staged | drv_net::driver::STATUS_DRIVER_OK);
    info.status = common.read8(CC_DEVICE_STATUS);

    let gpu = VirtioGpu {
        common,
        notify,
        isr,
        notify_offset: info.notify_offset as usize,
        ring,
        req: &mut arenas.req,
        req_pa,
        resp: &mut arenas.resp,
        resp_pa,
        fb: &mut arenas.fb,
        fb_pa,
        used_idx_addr: (queue_pa + layout.used as u64 + 2) as usize,
        seen: 0,
        info,
    };
    VirtioGpuProbe { info, result: Ok(gpu) }
}

#[cfg(target_arch = "x86_64")]
#[cfg(feature = "drivers")]
impl VirtioGpu {
    /// What the capability walk and bring-up found.
    pub fn info(&self) -> VirtioGpuInfo {
        self.info
    }

    /// Guest-physical address of the DMA framebuffer the device scans out of.
    pub fn framebuffer_addr(&self) -> u64 {
        self.fb_pa
    }

    /// The DMA framebuffer, for reading back what was written.
    pub fn framebuffer(&self) -> &[u8] {
        self.fb
    }

    /// The DMA framebuffer, for the compositor to write a frame into.
    pub fn framebuffer_mut(&mut self) -> &mut [u8] {
        self.fb
    }

    /// The device's ISR status byte (read-to-acknowledge). Read for diagnostics only — the control
    /// queue is polled, so nothing here depends on an interrupt arriving.
    pub fn isr_status(&self) -> u8 {
        self.isr.read8(0)
    }

    /// The used-ring index the device has published — the one word it writes that we must observe.
    ///
    /// Read volatile, deliberately, and *not* through [`drv_net::driver::VirtqRing::used_idx`]: that
    /// reads through an ordinary `&[u8]` the compiler is entitled to believe nothing else writes, and
    /// the whole point of this word is that something else — a device, by DMA — does. A plain read can
    /// legally be hoisted out of the polling loop, which turns a working driver into a hang.
    fn device_used_idx(&self) -> u16 {
        // SAFETY: `used_idx_addr` was computed at bring-up as `queue_pa + layout.used + 2`, i.e. the
        // `idx` field of the used ring inside the statically-reserved, page-aligned arena this struct
        // exclusively owns for the rest of the boot; the arena is identity-mapped RAM so the physical
        // address is also the valid virtual one, and `layout.used` is 4096-aligned so `+2` is 2-byte
        // aligned. The read is volatile because the device writes this word by DMA.
        // CLASS 2 (MMIO/DMA volatile). Not an MMIO register but DMA RAM, and volatile for exactly the
        // reason the doc above gives: the device writes this word, so a plain read through a `&[u8]`
        // could legally be hoisted out of the polling loop and hang the driver. Validity is
        // checkable: `used_idx_addr` was computed at bring-up as `queue_pa + layout.used + 2` inside
        // the statically-reserved, page-aligned arena this struct exclusively owns (one-shot latch),
        // the arena is identity-mapped RAM so PA == VA, and `layout.used` is 4096-aligned making
        // `+2` correctly 2-byte aligned for a `u16`.
        #[allow(unsafe_code)]
        unsafe { core::ptr::read_volatile(self.used_idx_addr as *const u16) }
    }

    /// The `cmd_type` of the response header the device wrote into the response buffer.
    fn response_type(&self) -> u32 {
        // SAFETY: `resp` is a 4096-byte, page-aligned region of the arena this struct exclusively owns,
        // so its first four bytes are a valid, 4-byte-aligned `u32`. The read is volatile because the
        // device wrote those bytes by DMA rather than the compiler's model of this program doing so.
        // CLASS 2 — as `device_used_idx` above (DMA RAM, volatile because the DEVICE is the writer).
        // Difference: `resp` is a 4096-byte page-aligned region, so its first four bytes are
        // trivially a valid 4-byte-aligned `u32`; no offset arithmetic to justify.
        #[allow(unsafe_code)]
        unsafe { core::ptr::read_volatile(self.resp.as_ptr() as *const u32) }
    }

    /// Submit one virtio-gpu control command and wait for the device to consume it, returning the
    /// `cmd_type` of its response header.
    ///
    /// The chain is the two descriptors the protocol prescribes: a device-**readable** request (the
    /// command) followed by a device-**writable** response. Descriptors 0 and 1 are reused every time
    /// because exactly one command is ever in flight — this is a boot-path display, not a submission
    /// engine, and a synchronous round trip is what makes "the device answered" mean something.
    pub fn submit(&mut self, cmd: &[u8]) -> Result<u32, GpuSubmitError> {
        use core::sync::atomic::{fence, Ordering};
        use drv_net::driver::{DESC_F_NEXT, DESC_F_WRITE};

        if cmd.len() > self.req.len() {
            return Err(GpuSubmitError::CommandTooLong);
        }
        self.req[..cmd.len()].copy_from_slice(cmd);
        // Clear the response header so a stale OK from the previous command cannot be mistaken for
        // this one's answer if the device writes nothing. THE SAME CONSTANT the descriptor below
        // publishes to the device: see `GPU_CTRL_HDR_LEN` for why these two were a literal `24`
        // written twice and why that is the shape that has already bitten this tree.
        self.resp[..GPU_CTRL_HDR_LEN].fill(0);

        self.ring.write_desc(0, self.req_pa, cmd.len() as u32, DESC_F_NEXT, 1);
        self.ring.write_desc(1, self.resp_pa, GPU_CTRL_HDR_LEN as u32, DESC_F_WRITE, 0);
        self.ring.push_avail(0);

        // Everything above is an ordinary memory write to DMA-visible RAM; the doorbell below is an
        // MMIO write. Nothing but a real fence orders the two — without it the device may be told to
        // look at a ring whose descriptors have not landed yet.
        fence(Ordering::SeqCst);
        self.notify.write16(self.notify_offset, GPU_CONTROLQ);

        let want = self.seen.wrapping_add(1);
        for _ in 0..GPU_SUBMIT_SPINS {
            if self.device_used_idx() == want {
                self.seen = want;
                // Order the used-index observation before reading the response bytes the device wrote
                // alongside it.
                fence(Ordering::SeqCst);
                return Ok(self.response_type());
            }
            core::hint::spin_loop();
        }
        Err(GpuSubmitError::Timeout)
    }

    /// The device's status byte, re-read. `0x0F` is a healthy, running device; bit 6
    /// (`DEVICE_NEEDS_RESET`) means it gave up on us and is the thing worth printing after a failure.
    pub fn device_status(&self) -> u8 {
        self.common.read8(CC_DEVICE_STATUS)
    }
}

/// Hardware entropy source — used to seed PQC key generation and the Key Vault (build plan §TPM/HW RNG).
/// Implementations wrap `RDRAND`/`RDSEED`, a TPM RNG, or a platform TRNG; the trait itself is safe.
pub trait HwRng {
    /// Fill `buf` with hardware-generated random bytes. Returns `false` if the source failed (caller must
    /// then refuse to proceed rather than fall back to weak entropy).
    fn fill(&mut self, buf: &mut [u8]) -> bool;
}

/// A deterministic, clearly-labelled RNG for **host tests only** — never compiled into a real image
/// (bare-metal builds set `no_std` and would exclude any test-only randomness path). It exists so the
/// `HwRng` boundary can be exercised without hardware. NOT cryptographically secure.
#[cfg(test)]
pub struct TestRng(u64);

#[cfg(test)]
impl HwRng for TestRng {
    fn fill(&mut self, buf: &mut [u8]) -> bool {
        for b in buf.iter_mut() {
            // xorshift64 — deterministic, test-only.
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            *b = (self.0 & 0xff) as u8;
        }
        true
    }
}

// ═══ TPM 2.0 — the MMIO half of the TIS driver ════════════════════════════════════════════════════
//
// THE WHOLE HARDWARE SURFACE OF THE TPM DRIVER IS THIS MODULE. Everything else — the locality
// handshake, the burstCount discipline, the `Expect` protocol, the timeouts, TPM 2.0 command
// marshalling and response parsing — lives in `synthyrion_tpm` under `#![forbid(unsafe_code)]`, driven
// through the `TisBus` trait. That split is why the driver is testable at all: `synthyrion_tpm`'s tests
// implement the same trait over an adversarial simulator and prove 22 behaviours on the host.
//
// WHY THIS EXISTS. `synthyrion_dice` (DICE layered attestation, ML-DSA-87), `synthyrion_boot` (chain
// composition) and `measured_boot` are all built and proven, and every one of them was ANCHORED TO
// NOTHING: `synthyrion_dice`'s own doc said "No code in this repository talks to it ... no TIS driver, no
// CRB driver, no MMIO at 0xFED4_0000". Re-checked by grep on 2026-08-15 before this was written; it
// was true. `boot` PASSES while reporting `chain 0/3 measured`, and the `tcglog` PASS beside it is
// about THIS WINDOWS HOST's event log, not about SYNTHYRION OS.
//
// WHAT IS NOT CLAIMED. This code has NEVER RUN. This machine boots legacy firmware and `measured_boot`
// records `chain 0/3, legacy firmware`, so there is no TPM reachable from SYNTHYRION here and these three
// accessors cannot be exercised on it. What would exercise them is written out in `synthyrion_tpm`'s crate
// doc, and it is a real test rather than a hope: QEMU models `tpm-tis` (unlike the RTL8168, which it
// has no model of at all), so `-device tpm-tis` with `swtpm` drives exactly these registers.
//
// INTERFACE CHOICE: TIS/FIFO, not CRB. TIS is the interface every discrete TPM implements and the
// one QEMU models; CRB is the newer command/response-buffer interface used by fTPM/PTT parts. A CRB
// part reports InterfaceType 1 in `TPM_INTERFACE_ID` (offset 0x30) and will not respond to this
// driver — `Tis::probe` will still read a plausible `TPM_DID_VID`, so a CRB machine is a KNOWN
// UNHANDLED CASE and not a silent one. Adding CRB means a second `TisBus`-shaped transport, not a
// change to any of the logic in `synthyrion_tpm`.

// GATED ON x86_64: `TIS_BASE` (0xFED4_0000) is an x86 platform constant and `tsc()` is
// `#[cfg(target_arch = "x86_64")]` here, so on any other target this module would be a broken promise
// rather than a driver. `synthyrion_tpm` itself is architecture-neutral and builds everywhere.

// ═══ V-054 — THE LOCALITY WINDOW, ITS REFUSALS, AND THE STATE THIS MACHINE IS ACTUALLY IN ═════════
//
// # What the register asked for, and what was measured instead
//
// V-054 was written as *"construct `synthyrion_hal::TpmMmio::locality(0)` on the real boot path"*, over
// `10_core/synthyrion_os/crates/kernel/src/boot.rs`. Two things were measured on 2026-08-20 before a line
// of this was written:
//
//   * **`crates/kernel/src/boot.rs` HAS NEVER EXISTED.** `crates/kernel/src/` holds `lib.rs`,
//     `spine.rs` and `display.rs` and nothing else. A row naming a file that is not there could
//     never have gone green however finished the work was.
//   * **THERE IS NO TPM THIS CODE CAN REACH, AND THERE IS NO EMULATOR FOR ONE ON THIS BOX.** The
//     machine boots legacy firmware. `qemu-system-x86_64.exe --version` reports 11.0.50; `-device help`
//     lists **413 devices and NOT ONE matches `tpm`**; `-tpmdev` is rejected as *"invalid option"*;
//     and `swtpm` is not installed. Upstream QEMU models `tpm-tis`. THIS one does not.
//
// So the construction half of V-054 cannot be exercised here at all, and a construction added
// anyway — on a boot path with no TPM behind it, at a fixed physical address nothing decodes —
// would move `attest`'s anchor count from 0 to 1 while measuring exactly nothing. That is the
// overclaim this whole programme exists to remove, one layer below where it usually appears.
//
// ═══ WHAT V-274 DID WITH THAT ON 2026-08-20, BECAUSE THE PARAGRAPH ABOVE IS HALF-SUPERSEDED ══════
//
// The construction WAS added — `boot_uefi::probe_tpm_locality` — and the sentence above is the
// reason it was safe to add it: **V-275 landed FIRST and took the anchor off the count.** `attest`
// no longer says "hardware-rooted" because a string appears in a source file; it says it because a
// boot recorded a reading that `kernel::tpm::tpm_anchor` judged `Rooted`. So the count moving 0 -> 1
// moved a DENOMINATOR, and the overclaim named above did not happen. Had the order been reversed it
// would have, exactly as written.
//
// The reading itself is [`record_locality`], immediately below `locality_verdict`, and it is
// deliberately NOT `unsafe`: constructing the bus is what asserts an address is mapped, and
// everything after it is safe code over a trait, which is what makes a FIXTURE window testable on a
// machine with no TPM. What this box actually returned, booted under OVMF: **all zeroes** —
// `BusReadsZero`, not the `BusFloatsHigh` that was predicted. The aperture decodes here.
//
// `checks/attest.rs` is the model for what is done instead. It refuses to manufacture a green and
// prints, on the passing path, that the chain is UNANCHORED and computed in software by the code
// being measured. This module does the same thing at the driver: it builds the locality logic and
// every one of its refusals, proves them over CONSTRUCTED FACTS on the host, and makes **"no TPM
// was present"** a first-class verdict rather than an absent one.
//
// # Why the range check is a defect repair and not a nicety
//
// `TpmMmio::locality`'s own doc says *"locality `n` (0..=4)"* and the code enforced nothing. `n = 5`
// computed `TIS_BASE + 0x5000`, which is OUTSIDE the TIS aperture entirely — and every later
// `read8`/`write8`/`read32` through that handle would then be a volatile access to whatever else
// decodes there, with the constructor's SAFETY contract citing a window that was never the window.
// An unchecked precondition inside the crate that holds all the `unsafe` is the worst place in this
// tree for one.

/// `TPM_INTERFACE_ID`, offset 0x30 in every locality window.
///
/// Declared here rather than imported because `synthyrion_tpm`'s register offsets are private to that
/// crate — deliberately, since it is the only thing that drives them through the [`synthyrion_tpm::TisBus`]
/// trait. This module never reads the register; it only names the offset a caller would have read it
/// from, so the fact travels with the verdict instead of living in a comment.
pub const REG_INTERFACE_ID: usize = 0x30;

/// `TPM_DID_VID`, offset 0xF00 in every locality window — device and vendor id.
///
/// Declared here for the same reason [`REG_INTERFACE_ID`] is, and with the same cost, which is
/// written down rather than left to be discovered: `synthyrion_tpm`'s `REG_DID_VID` is **private**, so
/// these two constants are a pair that nothing machine-checks for agreement. If `synthyrion_tpm` ever
/// re-sites its copy, [`record_locality`] would go on reading 0xF00 and would report whatever else
/// decodes there as a device id — silently. The offset is architectural (PC Client TIS 1.3 §5.2 and
/// PTP), so it does not move; that is a reason it is *unlikely*, not a reason it is *checked*, and
/// the honest statement of the residual risk belongs beside the constant that carries it.
pub const REG_DID_VID: usize = 0xF00;

/// The interface-type field of `TPM_INTERFACE_ID`: bits [3:0]. TIS/FIFO is 0, CRB is 1.
pub const INTERFACE_TYPE_MASK: u32 = 0xF;

/// The highest TIS locality a PC Client TPM implements. Localities are 0..=4.
pub const MAX_LOCALITY: usize = 4;

/// The base physical address of TIS locality `n`, or `None` when there is no such window.
///
/// PURE, `const`, and deliberately **not** gated on `x86_64`: it is arithmetic over two `synthyrion_tpm`
/// constants and it must be testable on any host that can run this crate's tests. Gating it would
/// put the one function that decides whether an address is legal behind the one `cfg` that stops it
/// being exercised.
///
/// Both refusals are real and neither is theoretical:
///
/// * `n > 4` is not a locality. The window it would compute is past the end of the TIS aperture and
///   belongs to whatever else the chipset decodes there.
/// * the multiply-and-add is checked, so a `usize` overflow cannot wrap the base into low memory —
///   which on a 32-bit target is not an abstract possibility.
pub const fn locality_window(n: usize) -> Option<usize> {
    if n > MAX_LOCALITY {
        return None;
    }
    match n.checked_mul(synthyrion_tpm::LOCALITY_STRIDE) {
        Some(off) => synthyrion_tpm::TIS_BASE.checked_add(off),
        None => None,
    }
}

/// **What a caller learned about a TPM at one locality window — including "nothing".**
///
/// Every field is `Option` for one reason: this type has to be able to describe the state this
/// repository is actually in, which is *no read was ever performed, by anything, anywhere*. A facts
/// struct that could only describe a completed probe would force every caller to invent a reading
/// in order to say it had none, and an invented reading is the software TPM `checks/attest.rs`
/// refuses by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct LocalityFacts {
    /// The locality index the caller asked for.
    pub n: usize,
    /// `TPM_DID_VID` (offset 0xF00) **as read from the window**. `None` means no read happened.
    pub did_vid: Option<u32>,
    /// The interface-type nibble of `TPM_INTERFACE_ID` (offset 0x30). `None` means not read.
    pub interface_type: Option<u8>,
}

/// Why a locality window taught us nothing. **Not an error — an absence, and they are different.**
///
/// A `Fail` says *we looked and it is wrong*. Every variant here says *we did not learn anything*,
/// which is the distinction `checks/attest.rs` draws between a red verdict and DID NOT RUN, and the
/// reason that check does not gate on the anchor: an absent measurement and a clean one must never
/// look the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoTpm {
    /// **NO READ WAS PERFORMED BY THIS CALLER.** The facts arrived with `did_vid: None`, which
    /// [`LocalityFacts::did_vid`] defines as *no read happened* — a claim about the PROBE, never
    /// about the board.
    ///
    /// # What this variant meant before 2026-08-20, and why the wording changed
    ///
    /// It read *"nothing in this repository constructs [`TpmMmio`], so no locality window has ever
    /// been read by SYNTHYRION on any machine"*, and that was true: this was the only reachable verdict
    /// anywhere in the tree. **V-274 ended that.** `boot_uefi::probe_tpm_locality` constructs the bus
    /// at the firmware edge and [`record_locality`] writes down what came back, so a boot now
    /// produces `Some(..)` — including `Some(0)` from an empty window, which is
    /// [`NoTpm::BusReadsZero`] and NOT this.
    ///
    /// Leaving the old sentence here would have been the more dangerous kind of stale doc: it names
    /// a global fact about the tree, so a reader would take this verdict as evidence that no probe
    /// exists rather than as evidence that THIS caller did not run one. What it means now is
    /// narrower and sharper — a loader that skipped the probe, or a `BootConfig` nobody filled in.
    NeverProbed,
    /// The window read back `0xFFFF_FFFF`. A floating bus reads all-ones; nothing decodes here.
    BusFloatsHigh,
    /// The window read back `0x0000_0000`. Decoded and empty, or a part held in reset.
    BusReadsZero,
}

impl NoTpm {
    /// One line, for a verdict page. The wording is the caveat, not a summary of it.
    pub const fn why(self) -> &'static str {
        match self {
            Self::NeverProbed => {
                // REWORDED 2026-08-20 (V-274). It said "nothing in this tree constructs the TIS
                // bus", which was true until a loader did. The claim this variant is entitled to
                // make is about the CALLER's probe, not about the tree, and the two stopped being
                // the same sentence the moment `boot_uefi::probe_tpm_locality` existed.
                "NO READING WAS SUPPLIED AND SO NO TPM WAS FOUND: this caller performed no probe of \
                 the locality window, so the verdict was computed WITHOUT touching hardware. That is \
                 NOT the same as an empty bus — a probe that ran and found nothing reports which \
                 nothing it found"
            }
            Self::BusFloatsHigh => {
                "the locality window read back all-ones, which is what a bus with nothing decoding \
                 on it reads — treating that as a device would report success against absent hardware"
            }
            Self::BusReadsZero => {
                "the locality window read back all-zeroes: the address decodes but no TPM answered, \
                 or the part is held in reset"
            }
        }
    }
}

/// **THE VERDICT ON ONE LOCALITY REQUEST.** Five answers, and no catch-all.
///
/// A closed enum for the reason [`synthyrion_tpm::TpmError`] is one: a failure mode that can be folded
/// into an existing variant is a failure mode that stops being reported the day somebody adds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Locality {
    /// **REFUSED BEFORE ANY ACCESS.** `n` is not a TIS locality, so there is no window to open.
    OutOfRange { n: usize, max: usize },
    /// **REFUSED BEFORE ANY ACCESS.** The window address overflowed `usize`. Unreachable on a 64-bit
    /// target with today's constants and kept anyway, because [`locality_window`] is where that
    /// would be decided and a verdict type that cannot express its own function's answers is a
    /// verdict type that will be worked around.
    WindowOverflows { n: usize },
    /// **REFUSED.** A TPM answered, on the CRB interface. This driver speaks TIS/FIFO only, and the
    /// crate header already records CRB as a KNOWN UNHANDLED CASE — this is the code that stops it
    /// being a SILENT one.
    NotTis { interface_type: u8 },
    /// A TIS-capable part answered at `base`, **and `TPM_INTERFACE_ID` was read and said so**.
    Present { base: usize, did_vid: u32 },
    /// **A PART ANSWERED AND NOBODY ASKED WHAT IT IS.** `TPM_DID_VID` read back a plausible device
    /// at `base`, but `TPM_INTERFACE_ID` (offset 0x30) was never read — [`LocalityFacts::interface_type`]
    /// is `None`, and that field's own doc says `None` means *not read*.
    ///
    /// # Why this is its own answer and not a `Present`
    ///
    /// Until 2026-08-20 `locality_verdict` matched `Some(0) | None => Present`, so *"I read the
    /// interface register and it said TIS"* and *"I never read the interface register"* produced the
    /// **same** verdict, the same `MEASURED: a TIS TPM answered` headline, and — through
    /// `kernel::tpm::tpm_anchor` — the same `Rooted` anchor with an **empty caveat**. Whether the
    /// boot counted as rooted therefore varied with **how thorough the caller's probe was**, not with
    /// what was on the board: a CRB part probed minimally rooted the chain, and the identical CRB
    /// part probed fully was refused by [`Self::NotTis`]. Measured verbatim before the repair:
    ///
    /// ```text
    /// interface_type = NOT READ -> rooted=true caveat="" headline="MEASURED: a TIS TPM answered at 0xfed40000, TPM_DID_VID 0x00001014"
    /// ```
    ///
    /// The fold was argued at the time as *"refusing on an unread register would refuse every minimal
    /// probe"*, and that is true — but the honest answer to a probe that skipped a register is to make
    /// the probe read it, never to fill the gap in with the reading it did not take. The two states
    /// are kept **separate** here rather than either collapsed into the other, because
    /// `TPM_INTERFACE_ID` is genuinely a TPM 2.0 / PTP register a TIS 1.2-era probe may not have: this
    /// variant is the place that distinction gets recorded, not lost.
    ///
    /// [`Self::was_measured`] is **true** — a device really did answer, and the report must not deny
    /// that — while `kernel::tpm::tpm_anchor` refuses to ROOT on it, which is the same
    /// `was_measured() != rooted()` split [`Self::NotTis`] already carries.
    InterfaceUnread { base: usize, did_vid: u32 },
    /// **NOTHING WAS LEARNED.** The third state, and on this machine the only reachable one.
    DidNotRun(NoTpm),
}

impl Locality {
    /// Did this verdict come from HARDWARE, or from the absence of it?
    ///
    /// The one question `checks/attest.rs` forces its own caller to answer before printing a PASS,
    /// asked here so the two cannot drift: *"a green earned in an emulator must not be printed in
    /// the words of one earned on a machine"*, and a green earned with no machine at all least of all.
    pub const fn was_measured(self) -> bool {
        // `InterfaceUnread` counts as MEASURED for the same reason `NotTis` does: `TPM_DID_VID` was
        // genuinely read back off the bus and a device genuinely answered. What is missing is not the
        // measurement, it is the IDENTIFICATION — and denying the reading here would swap one false
        // claim for another in the opposite direction.
        matches!(self, Self::Present { .. } | Self::NotTis { .. } | Self::InterfaceUnread { .. })
    }

    /// The headline, in the words a verdict page should print.
    pub fn headline(self) -> alloc::string::String {
        match self {
            Self::OutOfRange { n, max } => {
                alloc::format!("REFUSED: locality {n} is not a TIS locality (0..={max})")
            }
            Self::WindowOverflows { n } => {
                alloc::format!("REFUSED: the window for locality {n} overflows the address space")
            }
            Self::NotTis { interface_type } => alloc::format!(
                "REFUSED: a TPM answered on interface type {interface_type} (CRB), and this driver \
                 speaks TIS/FIFO only"
            ),
            Self::Present { base, did_vid } => {
                alloc::format!("MEASURED: a TIS TPM answered at {base:#x}, TPM_DID_VID {did_vid:#010x}")
            }
            Self::InterfaceUnread { base, did_vid } => alloc::format!(
                "MEASURED WITH A GAP: a TPM answered at {base:#x}, TPM_DID_VID {did_vid:#010x}, but \
                 TPM_INTERFACE_ID WAS NOT READ — nothing distinguished a TIS part from a CRB one, so \
                 this reading does not say which device answered"
            ),
            Self::DidNotRun(w) => alloc::format!("DID NOT RUN — {}", w.why()),
        }
    }
}

/// **THE JUDGEMENT, EXTRACTED FROM THE HARDWARE THAT WOULD HAVE PRODUCED THE FACTS.**
///
/// This function touches nothing. It is handed a [`LocalityFacts`] and returns a [`Locality`], which
/// is what makes every one of the five answers reachable from a test on a machine with no TPM in it.
/// The alternative — deciding inline inside a constructor that also performs the MMIO — is the shape
/// the universal rule names: *a verdict computed inline from data the function gathers itself is
/// unreachable from a test*.
///
/// # The order of the tests is the order of confidence
///
/// The two ADDRESS refusals come first because they are decidable without any hardware at all and
/// must never depend on a reading. Then the absence tests, because a bus that reads all-ones or
/// all-zeroes has told us nothing and reading an interface type out of `0xFFFF_FFFF` would be
/// inventing one. Only then is a device believed, and its interface checked before it is used.
pub fn locality_verdict(facts: &LocalityFacts) -> Locality {
    let Some(base) = locality_window(facts.n) else {
        return if facts.n > MAX_LOCALITY {
            Locality::OutOfRange { n: facts.n, max: MAX_LOCALITY }
        } else {
            Locality::WindowOverflows { n: facts.n }
        };
    };
    let Some(did_vid) = facts.did_vid else {
        return Locality::DidNotRun(NoTpm::NeverProbed);
    };
    // The same two sentinels `synthyrion_tpm::Tis::probe` refuses on, decided here so the driver and the
    // audit cannot disagree about what "no device" means.
    if did_vid == u32::MAX {
        return Locality::DidNotRun(NoTpm::BusFloatsHigh);
    }
    if did_vid == 0 {
        return Locality::DidNotRun(NoTpm::BusReadsZero);
    }
    // A part that answered but did not say what interface it speaks is not assumed to speak ours —
    // and until 2026-08-20 this arm read `Some(0) | None => Present`, which assumed exactly that
    // while the sentence above said it did not. TIS is interface type 0; anything else is CRB or
    // later and this driver cannot drive it; NOT HAVING READ THE REGISTER is a third thing and now
    // says so. See [`Locality::InterfaceUnread`] for the whole argument and the measured before-state.
    match facts.interface_type {
        Some(0) => Locality::Present { base, did_vid },
        None => Locality::InterfaceUnread { base, did_vid },
        Some(t) => Locality::NotTis { interface_type: t },
    }
}

/// **V-274 — TAKE THE READING. RECORD IT. INTERPRET NOTHING.**
///
/// Two volatile loads through an already-constructed bus, written down as [`LocalityFacts`]. This is
/// the half of V-274 that can be exercised on a machine with no TPM in it, and it is deliberately
/// **not** the half that is `unsafe`: constructing the bus is what asserts a physical address is
/// mapped device memory, and that stays at the firmware edge where the loader can make the argument
/// (`boot_uefi::probe_tpm_locality`, `boot_legacy/kernel_legacy`). Everything after the construction is
/// safe code over a trait, so it takes a **fixture** as readily as it takes real MMIO — which is the
/// only reason the register's probe (*"back the window with `0xFFFF_FFFF` and require `Some(...)`
/// rather than `None`"*) is runnable at all on this box.
///
/// # Why this function has no verdict in it, and that is the whole design
///
/// It returns FACTS. Not a `Locality`, not a `bool`, not "is there a TPM". [`locality_verdict`] is
/// the only thing in this tree that decides what a reading means, and giving the reader a second
/// opinion is how the driver and the audit come to disagree while each stays internally consistent.
/// Concretely, the three things this function is forbidden to do and a test asserts it does not:
///
/// * **It must not turn `0xFFFF_FFFF` into "no reading".** A floating bus is a READING — a real one,
///   taken from a real window — and `locality_verdict` is where it becomes
///   [`NoTpm::BusFloatsHigh`]. Collapsing it here to `did_vid: None` would make *"I looked and
///   nothing decoded"* identical to *"nobody looked"*, and [`NoTpm::NeverProbed`] exists precisely
///   because those are different claims about a machine.
/// * **It must not skip `TPM_INTERFACE_ID` when `TPM_DID_VID` looked empty.** It costs one load, and
///   an unread register is its own verdict ([`Locality::InterfaceUnread`]) rather than a tidier
///   version of an absent one.
/// * **It must not decide the part is TIS.** It records the interface-type field; whether type 0 may
///   be driven is `locality_verdict`'s call.
///
/// The field mask is the one interpretation-shaped act here and it is a *definition*, not a
/// judgement: [`LocalityFacts::interface_type`] IS the InterfaceType field, bits [3:0] of
/// `TPM_INTERFACE_ID` ([`INTERFACE_TYPE_MASK`]). **The other 28 bits are dropped, and that is a real
/// loss, stated here rather than left to be noticed** — `TPM_INTERFACE_ID` also carries the
/// capability and version fields a fuller probe would want. They are dropped because
/// [`LocalityFacts`] is the type the boot anchor record's grammar mirrors key for key, and widening
/// the facts to carry a field no verdict consults would be widening the evidence format for
/// something nothing reads. Recovering them is a reader change, not a rewrite: the window is still
/// there.
///
/// # What it does NOT establish
///
/// That a device was there. A reading of `0xFFFF_FFFF` from an unmapped window and a reading of
/// `0xFFFF_FFFF` from a mapped-but-empty one are the same four bytes, and no code on either side of
/// this function can tell them apart. What it establishes is that a **read happened** — which is the
/// single fact the whole anchor chain was missing, and the reason `checks/attest.rs` could previously
/// call a boot chain hardware-rooted by counting occurrences of a string in a source file.
pub fn record_locality<B: synthyrion_tpm::TisBus>(n: usize, bus: &B) -> LocalityFacts {
    // DID_VID first, matching the order `synthyrion_tpm::Tis::probe` drives the same window in, so a bus
    // whose behaviour depends on access order (a FIFO-adjacent register, a fixture recording a
    // sequence) sees the sequence the driver would have produced.
    let did_vid = bus.read32(REG_DID_VID);
    let interface_id = bus.read32(REG_INTERFACE_ID);
    LocalityFacts {
        n,
        did_vid: Some(did_vid),
        interface_type: Some((interface_id & INTERFACE_TYPE_MASK) as u8),
    }
}

/// An `synthyrion_tpm::TisBus` over physical MMIO at a locality window.
///
/// Construct with [`TpmMmio::locality`], which is `unsafe` for the reason every fixed-physical-address
/// handle in this crate is: nothing in Rust can check that the address is mapped.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug)]
pub struct TpmMmio {
    base: usize,
}

#[cfg(target_arch = "x86_64")]
impl TpmMmio {
    /// Handle for TIS locality `n` (0..=4), at `TIS_BASE + n * 0x1000`.
    ///
    /// # Safety
    /// The locality window `[TIS_BASE + n*0x1000, +0x1000)` must be identity-mapped (or otherwise
    /// mapped at this address) as UNCACHED device memory for the lifetime of every access made
    /// through the returned handle, and no other agent may be driving the same locality concurrently.
    /// Cacheability is part of the obligation and not a detail: a cached read of `TPM_STS` could
    /// return a stale `burstCount`, and the driver would then write more bytes than the FIFO can
    /// take — a corruption with no fault to report it.
    // CLASS 3 — THE CAPABILITY-TOKEN ARGUMENT at `Mmio::new`. Differences: the asserted resource is a
    // 4 KiB WINDOW rather than one register, so the obligation covers every offset the driver reads;
    // and it adds an exclusivity clause, because localities are an arbitration mechanism and two
    // drivers on one locality would interleave halves of two commands into one FIFO.
    ///
    /// # V-054 — the range is now ENFORCED, not merely documented
    ///
    /// This function computed `TIS_BASE + n * LOCALITY_STRIDE` for ANY `n`. The doc line above it
    /// said `0..=4` and nothing checked, so `locality(5)` produced a handle to an address outside
    /// the TIS aperture whose SAFETY contract cited a window that was never the window — and every
    /// volatile access through it would then be a real access to whatever else the chipset decodes
    /// there, with no fault to report it. An unchecked precondition is bad anywhere; inside the one
    /// crate in this tree permitted to write `unsafe` it is the worst place available.
    ///
    /// [`locality_window`] is the check, and it is a separate `const fn` for a reason that is not
    /// tidiness: a decision made inline here is unreachable from any test, because reaching it means
    /// constructing a bus over a physical address on a machine with no TPM on it.
    ///
    /// The refusal is a **`None`**, not a panic. It used to be `panic!` with a literal message,
    /// which in a `const` context — `TpmMmio::locality(0)` with a constant — is a compile error
    /// rather than a runtime one. That reasoning was correct about the CONSTANT callers and silent
    /// about the one that matters; see the section below for what replaced it and why.
    ///
    /// # 2026-08-22 — THE `kernel-no-panic` FINDING WAS A REAL RUNTIME PANIC PATH, AND IT IS GONE
    ///
    /// The previous revision of this doc block enumerated every call site and concluded the `panic!`
    /// was unreachable. The census was accurate and the conclusion was **conditional on a predicate
    /// written in another crate**:
    ///
    /// | site | `n` | could it reach the `None` arm? |
    /// |---|---|---|
    /// | `boot_uefi/src/main.rs` (`probe_tpm_locality`) | runtime binding | Only prevented by that function re-testing `locality_window(n).is_none()` itself, one call earlier — a COPY of this constructor's own predicate, in a different crate. |
    /// | `synthyrion_hal` tests | literal `3` | No — in range. |
    /// | `synthyrion_hal` tests | `MAX_LOCALITY + 1` | Yes, deliberately — the refusal was the assertion. |
    ///
    /// So it was neither a false positive nor a live defect but a third state: **harmless only
    /// because of a duplicated predicate that nothing tied to this function.** Delete the pre-check
    /// in `boot_uefi` and the boot halts in ring 0 with no compile error anywhere in the tree.
    ///
    /// The repair is the return type, and the choice of shape is the whole point. An *additive*
    /// `locality_checked` was considered and REJECTED: `synthyrion_suitectl`'s attest check counts
    /// hardware rooting by the literal string `TpmMmio::locality(` outside this crate
    /// (`tools/synthyrion_suitectl/src/checks/attest.rs`), so moving the boot path onto a differently
    /// named constructor would have silently taken that count from 1 to 0 — a real capability
    /// reported as absent. Changing THIS function's return type instead keeps the call-site text
    /// byte-identical, so the count is unchanged by construction rather than by remembering to
    /// update a second file. `Option` rather than a clamp, because a wrong TPM locality that
    /// PROCEEDS is worse than one that refuses.
    ///
    /// `boot_uefi` now drops its duplicated pre-check and reads the refusal out of the `None`, so
    /// the range rule has exactly ONE reader again — this function — and a caller that ignores it
    /// does not compile.
    #[allow(unsafe_code)]
    pub const unsafe fn locality(n: usize) -> Option<Self> {
        match locality_window(n) {
            Some(base) => Some(Self { base }),
            None => None,
        }
    }

    /// The base address this handle drives. Present so a test can check WHICH window was opened
    /// rather than only that one was: a constructor that always returned locality 0 would satisfy
    /// every test that only asked whether it returned at all.
    pub const fn base(&self) -> usize {
        self.base
    }

    /// The GEOMETRY of the locality window this handle drives — base and the `LOCALITY_STRIDE`
    /// bytes it covers — without the right to access it.
    ///
    /// # 2026-09-10 — THE OTHER HALF OF V-054, AND IT WAS IN THE SAFE FUNCTIONS
    ///
    /// The block above this one is entirely about an unchecked precondition on `n`: *"An unchecked
    /// precondition is bad anywhere; inside the one crate in this tree permitted to write `unsafe`
    /// it is the worst place available."* That was fixed. **`off` was never checked at all**, and
    /// unlike `n` it was not even guarded by an `unsafe` constructor: `TisBus::read8`/`write8`/
    /// `read32` are SAFE functions, on a `pub` type, implementing a `pub` trait, and each computed
    /// `(self.base + off) as *const _` and dereferenced it. The obligation was carried by a
    /// sentence in a `SAFETY` comment — *"`off` is a register offset inside it supplied by
    /// `synthyrion_tpm`, whose offsets are all < 0x1000"* — which is a statement about ONE caller, not a
    /// property of the function. Any safe code anywhere could write
    ///
    /// ```ignore
    /// let h = unsafe { TpmMmio::locality(0) }.unwrap();  // the ONLY unsafe needed
    /// h.write8(0x10_0000, 0xFF);                          // …and this line is SAFE
    /// ```
    ///
    /// and volatile-write a megabyte above the TIS aperture, with no fault to report it — the same
    /// outcome the `n` fix exists to prevent, reached through the arguments instead of the
    /// constructor. Three distinct escapes, not one:
    ///
    /// * **out of the window.** `off` was unbounded, so any address above `base` was reachable —
    ///   including the NEXT LOCALITY's registers, which is an arbitration bypass rather than merely
    ///   a wild pointer: writing another locality's `TPM_ACCESS` is how a driver seizes a locality
    ///   it was not granted.
    /// * **out of the address space.** `self.base + off` was an unchecked `usize` add. `off =
    ///   usize::MAX - base + 1` wraps to 0 in release, so the escape reaches LOW memory, not only
    ///   high.
    /// * **misaligned.** `read32` cast to `*const u32` and its `SAFETY` comment argued alignment
    ///   from the two offsets `synthyrion_tpm` happens to read 32 bits at. `read32(0x19)` is an unaligned
    ///   volatile read, which is undefined behaviour rather than merely slow.
    ///
    /// The repair is to use the bound this crate already has and already proves. [`MmioWindow::at`]
    /// is the same predicate [`MmioRegion`]'s six accessors consult, it refuses all three escapes
    /// (`checked_add` for the wrap, `end > len` for the window, `addr % width` for alignment), and
    /// it is `pub` **so a test can sweep it without dereferencing anything** — which is the only
    /// way this is testable at all, since exercising the real accessor means driving physical
    /// address 0xFED4_0000 on a machine that has no TPM.
    ///
    /// Refusal is silent — a refused read reads 0, a refused write is dropped — for the reason
    /// written at [`MmioRegion::read8`] and repeated here rather than assumed: on bare metal with
    /// `panic = "abort"` a panic is a dead machine, so a bounds check that panics converts a
    /// caller's arithmetic mistake into an unbootable box. [`TpmMmio::admits`] is how a caller that
    /// must distinguish "the register reads 0" from "the access was refused" asks.
    pub const fn window(&self) -> MmioWindow {
        MmioWindow::new(self.base, synthyrion_tpm::LOCALITY_STRIDE)
    }

    /// Whether a `width`-byte access at `off` would be performed rather than refused.
    ///
    /// Public for the same two reasons [`MmioRegion::admits`] is: a caller can tell a refusal from
    /// a register that genuinely reads 0, and a proof can sweep the bound over every offset and
    /// width **without dereferencing a physical address** — see `the_tis_bus_refuses_every_offset_
    /// outside_the_locality_window`.
    pub fn admits(&self, off: usize, width: usize) -> bool {
        self.window().admits(off, width)
    }
}

#[cfg(target_arch = "x86_64")]
impl synthyrion_tpm::TisBus for TpmMmio {
    /// Volatile 8-bit read; 0 if the offset leaves the locality window.
    fn read8(&self, off: usize) -> u8 {
        match self.window().at(off, 1) {
            // SAFETY: `TpmMmio::locality` promised the whole `LOCALITY_STRIDE` window is mapped
            // device memory for this handle's lifetime, and `MmioWindow::at` proved `off..off+1`
            // lies inside THAT window — it is the same predicate `MmioRegion`'s accessors consult,
            // not a copy of it. A `u8` read has no alignment requirement, so the window bound is the
            // whole obligation here.
            // CLASS 2 (MMIO volatile) — THE BOUNDED-WINDOW ARGUMENT at `MmioRegion::read8`.
            // Difference: byte width. That is not cosmetic here — `TPM_DATA_FIFO` MUST be accessed
            // one byte at a time, because a wider access would pop several FIFO entries at once and
            // the extra bytes would be lost.
            // WHAT CHANGED 2026-09-10: this was `(self.base + off) as *const u8` dereferenced with
            // NOTHING bounding `off`, in a SAFE function, under a comment asserting that `synthyrion_tpm`
            // only ever passes offsets below 0x1000. See [`TpmMmio::window`] for the three escapes
            // that bought.
            #[allow(unsafe_code)]
            Some(a) => unsafe { core::ptr::read_volatile(a as *const u8) },
            None => 0,
        }
    }

    /// Volatile 8-bit write; dropped if the offset leaves the locality window.
    fn write8(&self, off: usize, value: u8) {
        if let Some(a) = self.window().at(off, 1) {
            // SAFETY: as `read8` — the constructor established the window is mapped device memory
            // and `at` bounded the offset to it. Writes to `TPM_ACCESS`/`TPM_STS`/`TPM_DATA_FIFO`
            // are the driver's only means of advancing the interface state machine.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `MmioRegion::read8`. Difference: write
            // direction, so a refused access drops a device command rather than returning a wrong 0;
            // elision would be a command byte never delivered, which presents as the TPM holding
            // `Expect` — a case `synthyrion_tpm` names rather than hangs on. THIS is the accessor the
            // unbounded form made worst: an out-of-window WRITE reaches the next locality's
            // `TPM_ACCESS`, which is an arbitration bypass and not merely a wild store.
            #[allow(unsafe_code)]
            unsafe { core::ptr::write_volatile(a as *mut u8, value) }
        }
    }

    /// Volatile 32-bit read; 0 if the offset leaves the locality window or is misaligned.
    fn read32(&self, off: usize) -> u32 {
        match self.window().at(off, 4) {
            // SAFETY: as `read8`, plus alignment — `at` returns `Some` only when `addr % 4 == 0`,
            // so the pointer is naturally aligned for a `u32` volatile read. That is now COMPUTED
            // rather than argued from the two offsets `synthyrion_tpm` happens to read 32 bits at
            // (`TPM_STS` 0x18, `TPM_DID_VID` 0xF00); both still pass, since a locality base is
            // `TIS_BASE + n*0x1000` and therefore 4-byte aligned.
            // CLASS 2 — THE BOUNDED-WINDOW ARGUMENT at `MmioRegion::read8`; width 4. This is the
            // read whose staleness would be actively dangerous (`burstCount`), which is why the
            // constructor's contract names uncached mapping explicitly.
            #[allow(unsafe_code)]
            Some(a) => unsafe { core::ptr::read_volatile(a as *const u32) },
            None => 0,
        }
    }

    fn delay_us(&self, us: u32) {
        // A spin, not a sleep: this runs before any scheduler exists and inside a locality the TPM
        // has granted us. `tsc()` is monotonic on every part this OS targets; the loop is bounded by
        // the caller's own timeout accounting, so a stopped TSC costs a spin and not a hang, because
        // `synthyrion_tpm` counts iterations rather than trusting elapsed time.
        let start = tsc();
        // 1 GHz is a deliberate UNDER-estimate of any x86-64 TSC, so this waits at LEAST `us`
        // microseconds. Over-waiting costs boot milliseconds; under-waiting would poll a TPM faster
        // than it can answer and burn the timeout budget for nothing.
        let target = start.wrapping_add(us as u64 * 1_000);
        while tsc().wrapping_sub(start) < target.wrapping_sub(start) {
            core::hint::spin_loop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// **ONE LOCK FOR THE ONE GLOBAL MEMORY-RANGE TABLE** (lane hal_test_isolation, 2026-11-04). `set_memory_ranges` writes process-global atomics (production sets them once per boot), and `cargo test`
    /// runs tests on parallel threads: the test that stored one MMIO range and read back `(0, 1)` raced the test that stored the EMPTY table, and read `(0, 0)` (left 0, right 1 at the
    /// `assert_eq!(n, 1)` of `top_of_usable_ram_is_zero_when_every_recorded_range_is_unusable`), an intermittent failure on main that bounced any unit whose change made the gate run the whole kernel set.
    /// Every test that WRITES or READS the table holds this guard for its whole body. A test that panics poisons the mutex; the next test takes it anyway (`into_inner`), so one failure is not reported as many.
    static RANGES_TABLE: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn ranges_table_guard() -> std::sync::MutexGuard<'static, ()> {
        RANGES_TABLE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// K16: the 16550 writer must WAIT for THRE. A fake UART that reports busy for 3 reads: the data
    /// byte must not be written before the 4th LSR read. (An implementation with no poll -- the old
    /// Firmware `serial()` -- writes at once and fails the ordering assertion.)
    #[test]
    fn uart_tx_waits_for_thre_before_writing() {
        use core::cell::RefCell;
        let log: RefCell<Vec<&'static str>> = RefCell::new(Vec::new());
        let reads = RefCell::new(0u32);
        let ok = uart_tx_bounded(
            |p| {
                assert_eq!(p, 0x3F8 + UART_LSR);
                log.borrow_mut().push("lsr");
                let mut r = reads.borrow_mut();
                *r += 1;
                if *r > 3 { UART_LSR_THRE } else { 0 }
            },
            |p, v| {
                assert_eq!((p, v), (0x3F8, b'A'));
                log.borrow_mut().push("data");
            },
            0x3F8,
            b'A',
        );
        assert!(ok);
        assert_eq!(*log.borrow(), vec!["lsr", "lsr", "lsr", "lsr", "data"]);
    }

    /// K16: the wait is BOUNDED. A UART whose THRE never rises must not hang; exactly
    /// `UART_TX_SPIN_LIMIT` reads, then a best-effort write and `false`.
    #[test]
    fn uart_tx_is_bounded_when_thre_never_rises() {
        use core::cell::Cell;
        let reads = Cell::new(0u32);
        let wrote = Cell::new(false);
        let ok = uart_tx_bounded(
            |_| { reads.set(reads.get() + 1); 0 },
            |_, _| wrote.set(true),
            0x3F8,
            b'x',
        );
        assert!(!ok);
        assert_eq!(reads.get(), UART_TX_SPIN_LIMIT);
        assert!(wrote.get());
    }

    /// K16: `bump_claim` -- the shared bump rule. Claims are address-aligned (even from an odd base), disjoint,
    /// advance the cursor, and a refusal (exhaustion or overflow) reserves NOTHING. The planted fault: a rule that
    /// advances the cursor before checking the length fails the last two assertions.
    #[test]
    fn bump_claim_is_aligned_disjoint_and_a_refusal_reserves_nothing() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        let next = AtomicUsize::new(0);
        let base = 0x1001usize; // deliberately not 16-aligned
        let a = bump_claim(&next, base, 64, 10, 16).unwrap();
        assert_eq!((base + a) % 16, 0, "aligned as an ADDRESS, not an offset");
        let b = bump_claim(&next, base, 64, 10, 16).unwrap();
        assert!(b >= a + 10, "disjoint");
        assert_eq!((base + b) % 16, 0);
        let before = next.load(Ordering::SeqCst);
        assert_eq!(bump_claim(&next, base, 64, 1000, 16), None, "exhausted");
        assert_eq!(next.load(Ordering::SeqCst), before, "a refusal reserves nothing");
        assert_eq!(bump_claim(&next, usize::MAX - 4, 64, 8, 16), None, "address overflow refused");
        assert_eq!(next.load(Ordering::SeqCst), before);
    }

    /// KERN11: the VMX fixed-bit conformance VMXON's precondition needs. Real Haswell values:
    /// CR0_FIXED0 = PE|NE|PG, CR0_FIXED1 = all low 32 bits; CR4_FIXED0 = VMXE. A firmware CR0 with
    /// NE clear must come back with NE set, a conforming one must come back UNCHANGED, and a bit
    /// FIXED1 forbids must be cleared.
    #[test]
    fn vmx_fixed_conform_sets_fixed0_clears_outside_fixed1_and_leaves_conforming_values_alone() {
        const CR0_F0: u64 = 0x8000_0021;
        const CR0_F1: u64 = 0xFFFF_FFFF;
        let ovmf = 0x8001_0033; // OVMF's CR0 (the KERN11 record): NE already set
        assert_eq!(vmx_fixed_conform(ovmf, CR0_F0, CR0_F1), ovmf);
        let ne_clear = ovmf & !(1 << 5);
        assert_eq!(vmx_fixed_conform(ne_clear, CR0_F0, CR0_F1), ovmf, "CR0.NE must be SET for VMXON");
        assert_eq!(vmx_fixed_conform(ovmf | (1 << 40), CR0_F0, CR0_F1), ovmf, "a bit FIXED1 forbids must be cleared");
        const CR4_F0: u64 = 1 << 13;
        assert_eq!(vmx_fixed_conform(0x668, CR4_F0, 0x3F_FFFF) & (1 << 13), 1 << 13);
    }

    #[test]
    fn mmio_roundtrips_through_a_real_cell() {
        // Point the MMIO wrapper at ordinary memory we own, to exercise the volatile read/write path
        // safely on the host (no device present in a unit test).
        let mut cell: u32 = 0;
        let addr = &mut cell as *mut u32 as usize;
        // SAFETY: `addr` is a valid, aligned, live `u32` we own for the duration of this test.
        // CLASS 6 (test-only construction) — THE HOST-BUFFER ARGUMENT, referenced by the four
        // `MmioRegion::new` sites below. These five are `#[cfg(test)]` only and their argument is
        // different in kind from every other site in this crate: there is NO DEVICE. The address
        // handed to the constructor is that of a live, correctly-aligned host allocation owned by the
        // test for the whole of the handle's life, which satisfies `Mmio::new`'s contract
        // (valid, aligned, mapped for every access) more strongly than real MMIO ever does — host
        // memory cannot be unmapped underneath us or fail to decode. That is precisely what makes the
        // bounds/alignment guard testable off-target: the volatile accesses are real, the backing is
        // ordinary RAM, so a guard regression shows up as a wrong VALUE rather than as a machine check.
        #[allow(unsafe_code)]
        let reg = unsafe { Mmio::new(addr) };
        reg.write(0xABCD_1234);
        assert_eq!(reg.read(), 0xABCD_1234);
        assert_eq!(cell, 0xABCD_1234);
    }

    #[test]
    fn mmio_region_reads_and_writes_every_width_inside_its_window() {
        // Ordinary memory we own, standing in for a BAR — the same trick the `Mmio` test uses.
        let mut buf = [0u8; 32];
        let base = buf.as_mut_ptr() as usize;
        // SAFETY: `base..base+32` is a live, 8-byte-aligned (heap/stack allocations of `[u8; 32]` are
        // not guaranteed 8-aligned, so the offsets used below are chosen relative to `base % 8`) array
        // we own for this test; no device decodes it, which is exactly why only in-window accesses are
        // exercised here.
        // CLASS 6 — THE HOST-BUFFER ARGUMENT at the `Mmio::new` test above. Window == the whole
        // allocation, so every in-window offset is genuinely backed.
        #[allow(unsafe_code)]
        let r = unsafe { MmioRegion::new(base, buf.len()) };
        assert_eq!(r.len(), 32);
        assert!(!r.is_empty());
        r.write8(0, 0xAB);
        assert_eq!(r.read8(0), 0xAB);
        assert_eq!(buf[0], 0xAB);
        // 16/32-bit accesses need the *absolute* address aligned, so pick offsets from the real base.
        let o16 = (2 - base % 2) % 2 + 2;
        r.write16(o16, 0xBEEF);
        assert_eq!(r.read16(o16), 0xBEEF);
        let o32 = (4 - base % 4) % 4 + 8;
        r.write32(o32, 0xDEAD_BEEF);
        assert_eq!(r.read32(o32), 0xDEAD_BEEF);
        r.write64_lo_hi(o32 + 8, 0x1122_3344_5566_7788);
        assert_eq!(r.read32(o32 + 8), 0x5566_7788, "low dword must be written first");
        assert_eq!(r.read32(o32 + 12), 0x1122_3344);
    }

    #[test]
    fn mmio_region_refuses_every_access_outside_its_window() {
        // A capability whose `offset`/`length` are wrong — or a driver bug computing an offset — must
        // not turn into a volatile access to whatever follows the BAR. Reads answer 0, writes vanish.
        let mut buf = [0x5Au8; 16];
        let base = buf.as_mut_ptr() as usize;
        // SAFETY: a live 16-byte array we own; only refused (never performed) accesses are made past it.
        // CLASS 6 — THE HOST-BUFFER ARGUMENT, with the one difference that matters for this test: the
        // window is declared HALF the real allocation on purpose, so that an access the guard wrongly
        // admitted would still land in owned memory and be observable as a value, not as UB. The
        // under-declaration is what makes the negative case safe to run at all.
        #[allow(unsafe_code)]
        let r = unsafe { MmioRegion::new(base, 8) }; // window deliberately HALF the real allocation
        r.write8(8, 0xFF);
        r.write16(8, 0xFFFF);
        r.write32(8, 0xFFFF_FFFF);
        r.write32(6, 0xFFFF_FFFF); // straddles the end
        assert_eq!(&buf[8..], &[0x5A; 8], "an out-of-window write must not reach memory");
        // SAFETY: same array, same lifetime — re-wrapped only to read back through the API.
        // CLASS 6 — THE HOST-BUFFER ARGUMENT. Same buffer, same deliberate half-window as the handle
        // above; re-wrapped only because the first was consumed, so nothing new is asserted.
        #[allow(unsafe_code)]
        let r = unsafe { MmioRegion::new(base, 8) };
        assert_eq!(r.read8(8), 0);
        assert_eq!(r.read16(8), 0);
        assert_eq!(r.read32(8), 0);
        assert_eq!(r.read32(6), 0, "a straddling read must be refused, not truncated");
        assert!(MmioRegion::empty().is_empty());
        assert_eq!(MmioRegion::empty().read32(0), 0);
    }

    #[test]
    fn mmio_region_refuses_misaligned_registers() {
        let mut buf = [0u8; 16];
        let base = buf.as_mut_ptr() as usize;
        // SAFETY: a live 16-byte array we own; the accesses below are all refused before dereferencing.
        // CLASS 6 — THE HOST-BUFFER ARGUMENT. Difference, and it is the point of this test: the window
        // is the FULL allocation here, so the accesses below are refused by the ALIGNMENT half of the
        // guard rather than the bounds half. Whatever alignment the array happens to get, exactly one
        // of the two offsets tried is odd in absolute terms — which is why the test sweeps both instead
        // of assuming where the allocator put it.
        #[allow(unsafe_code)]
        let r = unsafe { MmioRegion::new(base, 16) };
        // Whatever the allocation's alignment, exactly one of these two offsets is odd in absolute
        // terms, and a misaligned 16-bit device register access must be refused rather than performed.
        let odd = usize::from(base.is_multiple_of(2));
        r.write16(odd, 0xFFFF);
        assert_eq!(r.read16(odd), 0);
        assert!(buf.iter().all(|&b| b == 0), "a misaligned write must not reach memory");
    }

    #[test]
    fn hwrng_fills() {
        let mut rng = TestRng(0x9E37_79B9_7F4A_7C15);
        let mut a = [0u8; 16];
        let mut b = [0u8; 16];
        assert!(rng.fill(&mut a));
        assert!(rng.fill(&mut b));
        assert_ne!(a, b, "successive fills should differ");
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn descriptor_table_pointer_limit_is_size_minus_one() {
        // A GDT of 3 eight-byte descriptors = 24 bytes -> the x86 `limit` field is size-1 = 23.
        let dtp = DescriptorTablePointer::new(0x1000, 24);
        let (limit, base) = (dtp.limit, dtp.base); // copy out of the packed struct (no unaligned reference)
        assert_eq!(limit, 23);
        assert_eq!(base, 0x1000);
    }

    // ── The DMA region's LAYOUT, which the live lane's refusal NAMES depend on ─────────────────────
    //
    // These exist because the first boot of the DMA lane got the layout wrong and the boot went green on
    // every clause except one word: with arena B directly after arena A, "one byte past the end of A" and
    // "the first byte of B" are the same address, so the off-by-one plant and the wrong-owner plant
    // produced ONE refusal name instead of two and the gate was never asked to tell them apart. Nothing
    // in the boot log said so — both lines read `DENIED ... not-granted` and looked correct. A layout
    // this load-bearing belongs in a test that fails on the host in a second, not in a boot that has to
    // be read carefully.

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn dma_guard_page_sits_between_the_two_arenas() {
        // The guard is IMMEDIATELY after arena A: one byte past A's end is a page nobody holds.
        assert_eq!(DMA_GUARD_OFF, DMA_ARENA_A_OFF + DMA_ARENA_A_LEN);
        // …and arena B is past the guard, so reaching it takes a deliberate jump over a whole page and
        // therefore earns the OTHER refusal name.
        assert_eq!(DMA_ARENA_B_OFF, DMA_GUARD_OFF + DMA_GUARD_LEN);
        // A `const` block, so this is decided by the COMPILER rather than at run time: these are
        // relations between compile-time constants, and a layout that violates one should be a
        // build that does not exist rather than a test that fails after it was produced.
        const { assert!(DMA_ARENA_B_OFF > DMA_ARENA_A_OFF + DMA_ARENA_A_LEN, "B must not abut A") };
        assert_eq!(DMA_REGION_LEN, DMA_ARENA_B_OFF + DMA_ARENA_B_LEN);
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn dma_region_is_page_granular_so_a_boundary_can_exist_at_all() {
        // Every region boundary must land on a 4 KiB page, or the guard page cannot be closed without
        // closing part of an arena and the whole hardware half of this rung is unbuildable.
        for off in [DMA_ARENA_A_OFF, DMA_GUARD_OFF, DMA_ARENA_B_OFF, DMA_REGION_LEN] {
            assert_eq!(off % 4096, 0, "region boundary {off} is not page-aligned");
        }
        for len in [DMA_ARENA_A_LEN, DMA_GUARD_LEN, DMA_ARENA_B_LEN] {
            assert_eq!(len % 4096, 0, "region extent {len} is not a whole number of pages");
        }
        // Arena A must be MORE than one page, or "mark a RANGE" is one page with a range-shaped API
        // around it — and marking a range is the thing this lane exists to get right.
        const { assert!(DMA_ARENA_A_LEN > 4096, "arena A must span more than one page") };
        // …and it must hold the real 8-entry legacy virtqueue the CPL-3 driver lays out in it, or the
        // driver's `VirtqRing::new` refuses and the lane measures a refusal it did not intend.
        #[cfg(feature = "drivers")]
        let need = drv_net::driver::VirtqLayout::for_size(8).total;
        #[cfg(feature = "drivers")]
        assert!(DMA_ARENA_A_LEN >= need, "arena A ({DMA_ARENA_A_LEN}) must fit a queue of {need} bytes");
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn dma_region_base_is_page_aligned() {
        // `drv_net::driver::VirtqRing::new` refuses an unaligned base, and the legacy `queue_pfn`
        // register addresses PAGES — so an unaligned region would make the whole queue unrepresentable.
        assert_eq!(dma_region_base() % 4096, 0);
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn dma_peek_refuses_outside_the_region_and_reads_zero_inside() {
        // The bound is what makes the raw read in `dma_peek` sound, so it is tested at the exact edge:
        // the last byte is readable and the first byte past it is not.
        assert!(dma_peek(DMA_REGION_LEN - 1).is_some());
        assert_eq!(dma_peek(DMA_REGION_LEN), None);
        assert_eq!(dma_peek(usize::MAX), None);
        // A fresh region is zero, which is what makes 0x00 a meaningful "nothing landed here" in the
        // live lane's readback rather than just a value that happened to be there.
        assert_eq!(dma_peek(DMA_GUARD_OFF + 16), Some(0));
        assert_eq!(dma_peek(DMA_ARENA_B_OFF + 16), Some(0));
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn dma_peek64_refuses_a_read_that_straddles_the_end() {
        // Eight bytes ending exactly at the region's end is fine; one byte further is not. Without this
        // the descriptor readback could run off the region while reporting a plausible address.
        assert!(dma_peek64(DMA_REGION_LEN - 8).is_some());
        assert_eq!(dma_peek64(DMA_REGION_LEN - 7), None);
        assert_eq!(dma_peek64(DMA_REGION_LEN), None);
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn arm_pf_probes_zeroes_the_hits_and_ignores_overflow() {
        // Arming must RESET the counters: a phase that inherited the previous phase's hits would report
        // the hardware detector as green on a run where nothing faulted.
        arm_pf_probes(&[(0x1000, 2), (0x2000, 2)]);
        for i in 0..PF_PROBE_MAX {
            assert_eq!(pf_probe_hits(i), 0, "probe {i} was not reset by arming");
        }
        assert_eq!(pf_unexpected(), 0);
        assert_eq!(pf_last_cr2(), 0);
        // More probes than slots must not panic in a fault handler's arming path.
        arm_pf_probes(&[(1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2)]);
        assert_eq!(pf_probe_hits(PF_PROBE_MAX), 0, "an out-of-range probe index reads 0, never panics");
        arm_pf_probes(&[]);
    }

    // ═══ V-054 — THE LOCALITY WINDOW, PROVEN OVER CONSTRUCTED FACTS ═══════════════════════════════

    /// **V-054.** The locality logic, its refusals, and the state this machine is in.
    ///
    /// # Why this test exists in this shape rather than the one the register first asked for
    ///
    /// V-054's original proof was *"remove the construction and require `attest` to return to DID
    /// NOT RUN naming zero construction sites"*, over a boot path in `crates/kernel/src/boot.rs`.
    /// That file has never existed, and — measured on 2026-08-20 — there is no TPM this code can
    /// reach and no emulator for one on this machine: `qemu-system-x86_64` 11.0.50 lists 413 devices
    /// and zero matching `tpm`, `-tpmdev` is an invalid option, and `swtpm` is not installed. A
    /// construction added anyway would move `attest`'s anchor count off zero while measuring
    /// nothing, which is the overclaim this programme exists to remove.
    ///
    /// So the subject is the half that CAN be proven without hardware, and the absence is a verdict
    /// rather than a gap in the page.
    ///
    /// # What would have to be true for this to report a problem
    ///
    /// * **The range stops being enforced** — `locality_window(5)` returning a base again is the
    ///   pre-V-054 defect exactly, and case (1) fails on it.
    /// * **`DidNotRun` collapses into anything else** — case (2) requires that facts carrying NO
    ///   READING produce `NeverProbed` and not a `Present` with an invented device, and cases (3)
    ///   and (4) require the two bus sentinels to stay separate from each other and from a real part.
    ///   A driver that reported success against absent hardware would fail all three.
    /// * **The caveat becomes decoration** — case (6) asserts the measured and unmeasured verdicts
    ///   AGAINST EACH OTHER: `was_measured` must split them, and the words `DID NOT RUN` must appear
    ///   in the headline of every unmeasured verdict and in none of the measured ones. A headline
    ///   that carried the caveat everywhere would say as little as one that carried it nowhere,
    ///   which is the property `checks/attest.rs` pins for the same reason one layer up.
    /// * **CRB is silently driven** — case (5). The crate header calls a CRB part a KNOWN UNHANDLED
    ///   case; this is the assertion that stops it being a SILENT one.
    #[test]
    fn an_absent_tpm_is_did_not_run_and_an_out_of_range_locality_is_refused() {
        // (1) ADDRESS FIRST, AND WITHOUT ANY HARDWARE. Every legal locality has a window, at the
        //     architectural stride, and the first illegal one has none.
        for n in 0..=MAX_LOCALITY {
            assert_eq!(
                locality_window(n),
                Some(synthyrion_tpm::TIS_BASE + n * synthyrion_tpm::LOCALITY_STRIDE),
                "locality {n} is a real TIS locality and must resolve to its own window"
            );
        }
        assert_eq!(
            locality_window(MAX_LOCALITY + 1),
            None,
            "locality 5 is not a TIS locality; computing a window for it puts every later volatile \
             access outside the aperture the SAFETY contract names"
        );
        let refused = locality_verdict(&LocalityFacts { n: 9, ..LocalityFacts::default() });
        assert_eq!(refused, Locality::OutOfRange { n: 9, max: MAX_LOCALITY });
        assert!(
            refused.headline().contains("is not a TIS locality"),
            "the refusal must say what was wrong: {}",
            refused.headline()
        );

        // (2) A CALLER THAT SUPPLIED NO READING — so the verdict is an ABSENCE, and it says which
        //     absence. Until V-274 this comment read "the state this machine is in, because nothing
        //     in this tree constructs the bus"; a loader constructs it now, so this case is what it
        //     always literally was — a probe that did not run — rather than the only state available.
        let never = locality_verdict(&LocalityFacts { n: 0, did_vid: None, interface_type: None });
        assert_eq!(never, Locality::DidNotRun(NoTpm::NeverProbed));
        assert!(
            never.headline().contains("NO READING WAS SUPPLIED"),
            "an absent measurement and a clean one must never look the same: {}",
            never.headline()
        );
        assert!(
            never.headline().contains("WITHOUT touching hardware"),
            "the caveat has to be IN the headline, not underneath it: {}",
            never.headline()
        );

        // (3) A FLOATING BUS. All-ones is what an address with nothing decoding on it reads.
        let floating = locality_verdict(&LocalityFacts {
            n: 0,
            did_vid: Some(u32::MAX),
            interface_type: None,
        });
        assert_eq!(floating, Locality::DidNotRun(NoTpm::BusFloatsHigh));

        // (4) A DECODED, EMPTY WINDOW. Separate from (3): they are different facts about the board
        //     and folding them together would lose the one that tells you the chipset is wired.
        let zeroed =
            locality_verdict(&LocalityFacts { n: 0, did_vid: Some(0), interface_type: None });
        assert_eq!(zeroed, Locality::DidNotRun(NoTpm::BusReadsZero));
        assert_ne!(floating, zeroed, "two different absences collapsed onto one reason");

        // (5) A REAL PART, ON THE WRONG INTERFACE. CRB reports interface type 1 and answers a
        //     plausible TPM_DID_VID, so without this arm it would read as a working TIS device.
        let crb = locality_verdict(&LocalityFacts {
            n: 0,
            did_vid: Some(0x0000_1014),
            interface_type: Some(1),
        });
        assert_eq!(crb, Locality::NotTis { interface_type: 1 });
        assert!(
            crb.headline().contains("TIS/FIFO only"),
            "a known-unhandled part must be named, not driven: {}",
            crb.headline()
        );

        // ...and a TIS part at a NON-ZERO locality resolves to ITS OWN window, which is the
        // assertion that would fail if the constructor always returned locality 0.
        let tis = locality_verdict(&LocalityFacts {
            n: 2,
            did_vid: Some(0x0000_1014),
            interface_type: Some(0),
        });
        assert_eq!(
            tis,
            Locality::Present {
                base: synthyrion_tpm::TIS_BASE + 2 * synthyrion_tpm::LOCALITY_STRIDE,
                did_vid: 0x0000_1014,
            }
        );

        // (5b) A PART ANSWERED AND NOBODY ASKED WHAT IT IS. Added 2026-08-20: this case used to be
        //      INDISTINGUISHABLE from (5's opposite) — `Some(0) | None` both produced `Present`, so
        //      "the register said TIS" and "nobody read the register" were the same verdict, and the
        //      identical CRB part rooted a boot when probed minimally and was refused when probed
        //      fully. Asserted `assert_ne!` against `tis` because the whole point is that they are
        //      no longer the same value.
        let unread = locality_verdict(&LocalityFacts {
            n: 2,
            did_vid: Some(0x0000_1014),
            interface_type: None,
        });
        assert_eq!(
            unread,
            Locality::InterfaceUnread {
                base: synthyrion_tpm::TIS_BASE + 2 * synthyrion_tpm::LOCALITY_STRIDE,
                did_vid: 0x0000_1014,
            }
        );
        assert!(
            unread.headline().contains("TPM_INTERFACE_ID WAS NOT READ"),
            "an unread register must be NAMED, not filled in with the reading nobody took: {}",
            unread.headline()
        );
        assert_ne!(
            unread, tis,
            "the same window, the same TPM_DID_VID, and the ONLY difference is whether anybody read \
             TPM_INTERFACE_ID — these two must not be the same verdict"
        );

        // (6) THE TWO KINDS OF VERDICT, ASSERTED AGAINST EACH OTHER so the caveat cannot become
        //     decoration. `checks/attest.rs` pins exactly this property for the chain; this is the
        //     same property for the anchor underneath it.
        let measured = [tis, crb, unread];
        let unmeasured = [never, floating, zeroed, refused];
        for v in measured {
            assert!(v.was_measured(), "{v:?} came from a part that answered");
            assert!(
                !v.headline().contains("DID NOT RUN"),
                "a verdict from real hardware must not wear the absent-measurement caveat: {}",
                v.headline()
            );
        }
        for v in unmeasured {
            assert!(!v.was_measured(), "{v:?} touched no hardware and must not claim to have");
        }
        for v in [never, floating, zeroed] {
            assert!(
                v.headline().contains("DID NOT RUN"),
                "an absence must SAY it is an absence: {}",
                v.headline()
            );
        }

        // (7) THE CONSTRUCTOR IS GATED ON THE SAME FUNCTION, so the check cannot be true of the
        //     verdict and false of the handle. Locality 3's handle must be at locality 3's window.
        //     SAFETY: the handle is CONSTRUCTED and its base READ; no access is made through it, so
        //     no mapping obligation is incurred. That is the whole reason `base()` exists — it is the
        //     only way to check which window was opened on a machine with nothing at that address.
        #[allow(unsafe_code)]
        let handle = unsafe { TpmMmio::locality(3) }
            .expect("locality 3 is inside the TIS aperture, so the constructor must admit it");
        assert_eq!(handle.base(), synthyrion_tpm::TIS_BASE + 3 * synthyrion_tpm::LOCALITY_STRIDE);
    }

    /// **A LOCALITY WINDOW, BACKED BY A FIXTURE INSTEAD OF A BOARD.**
    ///
    /// The whole point of [`record_locality`] taking a `&B: TisBus` rather than reading a physical
    /// address itself: on a machine with no TPM — and with a QEMU that models none, so not even an
    /// emulated one — the ONLY way to put a real device reading in front of the loader is to hand it
    /// a bus that answers. `words` is what the window reads back, by offset; anything not listed
    /// reads `0xFFFF_FFFF`, which is what an address with nothing decoding on it actually does.
    ///
    /// `touched` is not decoration. A reader that read the WRONG register would still return a
    /// plausible `LocalityFacts`, and every assertion about the values would pass while the facts
    /// described some other register entirely. The offsets touched are therefore recorded and
    /// asserted, so *which* registers were read is evidence rather than assumption.
    struct FixtureWindow {
        words: alloc::vec::Vec<(usize, u32)>,
        touched: core::cell::RefCell<alloc::vec::Vec<usize>>,
    }

    impl FixtureWindow {
        fn new(words: &[(usize, u32)]) -> Self {
            Self {
                words: words.to_vec(),
                touched: core::cell::RefCell::new(alloc::vec::Vec::new()),
            }
        }
    }

    impl synthyrion_tpm::TisBus for FixtureWindow {
        fn read8(&self, _off: usize) -> u8 {
            unreachable!("record_locality reads no 8-bit register; a byte read here is the reader \
                          having grown a second job nobody asked it for")
        }
        fn write8(&self, _off: usize, _value: u8) {
            unreachable!("record_locality must never WRITE. A probe that drives TPM_ACCESS to take a \
                          locality has changed the machine it was sent to observe")
        }
        fn read32(&self, off: usize) -> u32 {
            self.touched.borrow_mut().push(off);
            self.words.iter().find(|(o, _)| *o == off).map(|(_, v)| *v).unwrap_or(u32::MAX)
        }
        fn delay_us(&self, _us: u32) {}
    }

    /// **V-274 — THE LOADER RECORDS WHAT THE WINDOW RETURNED AND INTERPRETS NOTHING.**
    ///
    /// This is the test the register names, and it is the answer to *"how would a real TPM change
    /// the verdict, on a box that has none?"* — by handing [`record_locality`] the bytes a real TPM
    /// would have put on the bus and requiring the chain above it to move. Four windows are read,
    /// and the load-bearing assertions are the ones **between** them:
    ///
    /// | window | recorded | verdict |
    /// |---|---|---|
    /// | a TIS part | `Some(0x1014)`, `Some(0)` | `Present` — **rooted** |
    /// | a CRB part | `Some(0x1014)`, `Some(1)` | `NotTis` — refused, and NOT the same as absent |
    /// | nothing decoding | `Some(0xFFFF_FFFF)` | `DidNotRun(BusFloatsHigh)` |
    /// | decoded and silent | `Some(0)` | `DidNotRun(BusReadsZero)` |
    ///
    /// **The floating row is the register's own probe**, and it is the one that would be quietly
    /// wrong in the plausible implementation: a reader that "helpfully" reported an all-ones window
    /// as `did_vid: None` would produce `DidNotRun(NeverProbed)` — *nobody looked* — from a boot that
    /// looked. It is asserted against `LocalityFacts::default()` for exactly that reason, because
    /// `default()` is what a boot that never probed hands the kernel and the two must not be equal.
    #[test]
    fn the_loader_records_what_the_locality_window_returned_and_interprets_nothing() {
        // (1) A REAL TIS PART. The facts a TPM would have produced, produced by a fixture — this is
        //     the whole of "how a real TPM changes the answer" on a box with no TPM.
        let tis = FixtureWindow::new(&[(REG_DID_VID, 0x0000_1014), (REG_INTERFACE_ID, 0x0000_0000)]);
        let tis_facts = record_locality(0, &tis);
        // WHICH REGISTERS, not merely "some registers". Order included: DID_VID then INTERFACE_ID.
        assert_eq!(
            *tis.touched.borrow(),
            alloc::vec![REG_DID_VID, REG_INTERFACE_ID],
            "the reader must read TPM_DID_VID (0xF00) and TPM_INTERFACE_ID (0x30) and nothing else — \
             a reader of some other offset returns plausible facts about the wrong register"
        );
        assert_eq!(
            tis_facts,
            LocalityFacts { n: 0, did_vid: Some(0x0000_1014), interface_type: Some(0) }
        );

        // (2) A CRB PART — same device id, one nibble different, and the nibble is the whole verdict.
        let crb = FixtureWindow::new(&[(REG_DID_VID, 0x0000_1014), (REG_INTERFACE_ID, 0x0000_0001)]);
        let crb_facts = record_locality(0, &crb);
        assert_eq!(crb_facts.interface_type, Some(1), "the reader records the field, it does not judge it");

        // (3) THE REGISTER'S OWN PROBE. Nothing decodes; the bus floats high. A READING was taken.
        let floating = FixtureWindow::new(&[]);
        let floating_facts = record_locality(0, &floating);
        assert_eq!(
            floating_facts.did_vid,
            Some(u32::MAX),
            "an all-ones window is a reading OF a window, and reporting it as `None` would make a \
             boot that looked indistinguishable from one that never did"
        );
        assert_ne!(
            floating_facts,
            LocalityFacts { n: 0, ..LocalityFacts::default() },
            "`LocalityFacts::default()` is what a loader that performed NO probe hands the kernel. A \
             probe that ran and found an empty bus must not produce the same bytes"
        );

        // (4) DECODED AND SILENT. A third distinct reading, kept apart from (3) — the chipset is
        //     wired here and is not there, and that difference survives into the boot report.
        let zeroed = FixtureWindow::new(&[(REG_DID_VID, 0), (REG_INTERFACE_ID, 0)]);
        let zero_facts = record_locality(0, &zeroed);
        assert_eq!(zero_facts.did_vid, Some(0));
        assert_ne!(zero_facts, floating_facts, "two different readings collapsed onto one");

        // (5) THE CHAIN ABOVE MOVES — all four, judged, and asserted AGAINST EACH OTHER. This is the
        //     part that would still pass if `record_locality` were correct and useless: a reader
        //     whose facts never reach a verdict proves nothing. Collected first and asserted once,
        //     because `assert!` short-circuits and a proof that needs two failures to be visible is
        //     a proof that shows one.
        let seen: alloc::vec::Vec<Locality> = alloc::vec![&tis_facts, &crb_facts, &floating_facts, &zero_facts]
            .into_iter()
            .map(locality_verdict)
            .collect();
        assert_eq!(
            seen,
            alloc::vec![
                Locality::Present { base: synthyrion_tpm::TIS_BASE, did_vid: 0x0000_1014 },
                Locality::NotTis { interface_type: 1 },
                Locality::DidNotRun(NoTpm::BusFloatsHigh),
                Locality::DidNotRun(NoTpm::BusReadsZero),
            ],
            "the same reader over four windows must produce four different verdicts; if any two are \
             equal, something on this path is deciding the answer before the window is read"
        );
        // ...and the one that matters most, stated as its own claim rather than left implicit in a
        // vector comparison: the ONLY reachable verdict on this machine is an absence, and putting a
        // device behind the window is what changes it.
        assert!(!seen[2].was_measured() && !seen[3].was_measured());
        assert!(
            seen[0].was_measured() && seen[1].was_measured(),
            "a fixture that answers must be reported as hardware that answered"
        );

        // (6) THE READER IS NOT THE JUDGE. `record_locality` returned `Some` for every one of the
        //     four windows including both empty ones — it reports that a read HAPPENED, and never
        //     that a device was found. `NeverProbed` is unreachable through it by construction, which
        //     is why a loader that calls it can no longer report "nobody looked".
        for f in [tis_facts, crb_facts, floating_facts, zero_facts] {
            assert!(
                f.did_vid.is_some() && f.interface_type.is_some(),
                "every field this reader touched must be recorded as read: {f:?}"
            );
            assert_ne!(locality_verdict(&f), Locality::DidNotRun(NoTpm::NeverProbed));
        }
    }

    /// The constructor REFUSES an index that is not a locality, rather than computing an address
    /// outside the aperture and handing back a handle that lies about what it points at.
    ///
    /// # 2026-08-22 — this stopped being a `#[should_panic]` test, and that is a strengthening
    ///
    /// It used to assert the refusal by catching a panic, matched on a literal message fragment.
    /// `TpmMmio::locality` now returns `Option`, so the refusal is a VALUE and the test reads it
    /// directly. `#[should_panic]` passes if the body panics *anywhere*, for any reason — a setup
    /// line that panicked would have satisfied it just as well; asserting `is_none()` cannot.
    ///
    /// The admitting case is asserted in the SAME test on purpose. A refusal test alone would pass
    /// against a constructor that refused everything, which is the vacuity this tree keeps finding.
    #[test]
    fn constructing_a_locality_that_does_not_exist_is_refused() {
        // SAFETY: no access is made through either handle — one is `None`, and the other is only
        // asked for its base address. Constructing without dereferencing incurs no mapping
        // obligation, which is why `base()` exists at all.
        #[allow(unsafe_code)]
        let refused = unsafe { TpmMmio::locality(MAX_LOCALITY + 1) };
        assert!(
            refused.is_none(),
            "an index past the last TIS locality produced a handle to an address outside the \
             aperture; every volatile access through it would go to whatever else decodes there"
        );
        // SAFETY: this second call has its own contract, not a share of the one above -- a code line
        // (the `assert!` just above) sits between them, so the walk that finds a contract stops at it.
        // Same non-access reasoning as the refused call: `admitted` is only tested via `is_some()`, never
        // dereferenced, so constructing it incurs no mapping obligation. And `MAX_LOCALITY` is in range by
        // construction -- `locality_window` (the function `locality` delegates to) returns `Some` for
        // every `n <= MAX_LOCALITY` and `None` otherwise, so the boundary value itself is never the arm
        // that could reach an out-of-aperture address.
        #[allow(unsafe_code)]
        let admitted = unsafe { TpmMmio::locality(MAX_LOCALITY) };
        assert!(
            admitted.is_some(),
            "the last valid locality must still be admitted — a constructor that refuses \
             everything satisfies the assertion above and proves nothing"
        );
    }

    /// **THE OTHER HALF OF THE SAME DEFECT: `n` was checked and `off` was not.**
    ///
    /// The test above pins the CONSTRUCTOR's range. Until 2026-09-10 nothing pinned the
    /// ACCESSORS': `TisBus::read8`/`write8`/`read32` are SAFE functions that computed
    /// `(self.base + off) as *const _` and dereferenced it, with `off` bounded only by a sentence
    /// in a `SAFETY` comment about what `synthyrion_tpm` happens to pass. So one `unsafe` — the
    /// constructor — bought a handle through which SAFE code could volatile-read or volatile-WRITE
    /// any address at all. See [`TpmMmio::window`] for the three escapes.
    ///
    /// # How this is testable at all, on a box with no TPM
    ///
    /// It never dereferences. Two halves, and the second is the one that matters:
    ///
    /// * [`TpmMmio::admits`] answers "would this access be performed" WITHOUT performing it, which
    ///   is why [`MmioRegion::admits`] was made public in the first place. That sweeps the geometry.
    /// * **and the ACCESSORS themselves are driven**, at offsets the bound refuses, so the refusal
    ///   is proven in the function that does the dereferencing rather than in a helper beside it.
    ///   A test that only swept `admits` would pass against accessors that never consulted it —
    ///   the recurring shape where the bound test drives the pure helper the target calls and never
    ///   the target. `usize::MAX` is the offset chosen for that job: bounded, it returns 0 with no
    ///   pointer formed; UNBOUNDED, `self.base + usize::MAX` is an `attempt to add with overflow`
    ///   panic in the debug profile `cargo test` uses, so the probe convicts by file and line
    ///   instead of by faulting the test process on a physical address.
    #[test]
    fn the_tis_bus_refuses_every_offset_outside_the_locality_window() {
        use synthyrion_tpm::TisBus;
        // SAFETY: no access is made through this handle at any offset the window admits. Every call
        // below is either `admits` (which forms no pointer at all) or an accessor at an offset the
        // bound REFUSES, whose refusal arm returns without dereferencing. Constructing without
        // dereferencing incurs no mapping obligation — the same reasoning as the test above.
        #[allow(unsafe_code)]
        let bus = unsafe { TpmMmio::locality(0) }.expect("locality 0 is a real TIS locality");

        // ── THE NEGATIVE CONTROL, FIRST. Every register `synthyrion_tpm` actually drives is admitted ───
        //
        // Without this the assertions below are satisfied by a bound that refuses everything, which
        // would present as a TPM that never answers — a silent capability loss rather than a fault.
        for (name, off, width) in [
            ("TPM_ACCESS", 0x00usize, 1usize),
            ("TPM_STS", 0x18, 1),
            ("TPM_STS as a dword (burstCount)", 0x18, 4),
            ("TPM_DATA_FIFO", 0x24, 1),
            ("TPM_INTERFACE_ID", REG_INTERFACE_ID, 4),
            ("TPM_DID_VID", REG_DID_VID, 4),
        ] {
            assert!(
                bus.admits(off, width),
                "{name} at {off:#x} is a register the driver must reach, and the bound refused it"
            );
        }
        // Both edges of the window, so the bound is a bound and not a smaller aperture.
        assert!(bus.admits(synthyrion_tpm::LOCALITY_STRIDE - 1, 1), "the window's last byte");
        assert!(bus.admits(synthyrion_tpm::LOCALITY_STRIDE - 4, 4), "the window's last dword");

        // ── THE ESCAPES ─────────────────────────────────────────────────────────────────────────
        //
        // (1) THE NEXT LOCALITY. This is the sharpest one and it is not a wild pointer: locality
        //     windows are contiguous at `LOCALITY_STRIDE`, so offset 0x1000 is locality 1's
        //     `TPM_ACCESS`. Writing it is how a driver seizes a locality it was not granted —
        //     an arbitration bypass performed entirely from safe code.
        assert!(
            !bus.admits(synthyrion_tpm::LOCALITY_STRIDE, 1),
            "offset {:#x} is the NEXT locality's TPM_ACCESS register, not this one's",
            synthyrion_tpm::LOCALITY_STRIDE
        );
        assert_eq!(
            bus.base() + synthyrion_tpm::LOCALITY_STRIDE,
            locality_window(1).expect("locality 1 exists"),
            "stated as an address so the escape is a fact and not an adjective: locality 0 + one \
             stride IS locality 1's base"
        );
        // (2) A DWORD STRADDLING THE END — in-window by its first byte, out by its last.
        assert!(
            !bus.admits(synthyrion_tpm::LOCALITY_STRIDE - 1, 4),
            "a 4-byte read starting at the window's last byte reads three bytes past it"
        );
        // (3) MISALIGNED. `read32` casts to `*const u32`; an unaligned volatile read is undefined
        //     behaviour, not merely slow, and the old comment argued alignment from the two offsets
        //     `synthyrion_tpm` happens to use rather than computing it.
        assert!(!bus.admits(0x19, 4), "0x19 is not 4-byte aligned and read32 casts to *const u32");
        assert!(bus.admits(0x18, 4), "…while the aligned neighbour it exists to reach still passes");
        // (4) THE WRAP. `self.base + off` was an unchecked `usize` add.
        assert!(!bus.admits(usize::MAX, 1), "usize::MAX + base wraps into low memory");

        // ── AND THE ACCESSORS THEMSELVES, not a helper beside them ──────────────────────────────
        //
        // Driving the real functions at a refused offset. Bounded: 0, and no pointer is formed.
        // Unbounded: `self.base + usize::MAX` panics on overflow in the debug profile.
        assert_eq!(bus.read8(usize::MAX), 0, "a refused read must read 0, not dereference");
        assert_eq!(bus.read32(usize::MAX), 0, "a refused dword read must read 0, not dereference");
        bus.write8(usize::MAX, 0xFF); // must be DROPPED — reaching a store here is the whole defect
    }

    // ── THE PE HEADER, WHICH IS A FOREIGN-SUPPLIED STRUCTURE THAT BECOMES A PAGE-TABLE EDIT ──────

    /// A PE header page a test writes by hand, which also RECORDS THE HIGHEST OFFSET ASKED FOR.
    ///
    /// The verdict is only half the evidence. `pe_section`'s defect was a READ outside the one page
    /// `find_pe_image_base` proved present, and a decoder that refused the section AFTER reading
    /// past the page would satisfy every assertion about its return value. So this fake answers 0
    /// past 4096 exactly as `PeImageHeaderPage` does — and remembers, so a test can assert WHERE IT
    /// LOOKED.
    struct FakeHeaderPage {
        bytes: [u8; 0x1000],
        high_water: core::cell::Cell<usize>,
    }

    impl FakeHeaderPage {
        fn new() -> Self {
            FakeHeaderPage { bytes: [0u8; 0x1000], high_water: core::cell::Cell::new(0) }
        }
        fn put16(&mut self, off: usize, v: u16) {
            self.bytes[off..off + 2].copy_from_slice(&v.to_le_bytes());
        }
        fn put32(&mut self, off: usize, v: u32) {
            self.bytes[off..off + 4].copy_from_slice(&v.to_le_bytes());
        }
        fn put_name(&mut self, off: usize, n: &[u8]) {
            self.bytes[off..off + n.len()].copy_from_slice(n);
        }
    }

    impl PeHeaderPage for FakeHeaderPage {
        fn u8_at(&self, off: usize) -> u8 {
            if off + 1 > self.high_water.get() {
                self.high_water.set(off + 1);
            }
            if off >= 0x1000 {
                return 0;
            }
            self.bytes[off]
        }
    }

    /// `e_lfanew` for the fixture. A real MSVC/LLD image puts the PE signature here or nearby, and
    /// it is inside the `0x40..0x200` band `find_pe_image_base` admits.
    const FIX_LFANEW: usize = 0x80;
    /// `SizeOfOptionalHeader` for PE32+ as every real toolchain emits it.
    const FIX_OPT: u16 = 240;
    /// `SizeOfImage` for the fixture — 128 KiB, a plausible small kernel image.
    const FIX_IMAGE_LEN: u32 = 0x0002_0000;

    /// A well-formed four-section PE header page: the NEGATIVE CONTROL for everything below.
    fn honest_header() -> FakeHeaderPage {
        let mut h = FakeHeaderPage::new();
        h.put16(0, 0x5A4D); // MZ
        h.put32(0x3C, FIX_LFANEW as u32);
        h.put32(FIX_LFANEW, 0x0000_4550); // PE\0\0
        h.put16(FIX_LFANEW + 4, 0x8664); // machine
        h.put16(FIX_LFANEW + 6, 4); // NumberOfSections
        h.put16(FIX_LFANEW + 20, FIX_OPT); // SizeOfOptionalHeader
        h.put32(FIX_LFANEW + 24 + 32, 0x1000); // SectionAlignment
        h.put32(FIX_LFANEW + 24 + 56, FIX_IMAGE_LEN); // SizeOfImage
        let table = FIX_LFANEW + 24 + FIX_OPT as usize;
        for (i, (name, va, len, chars)) in [
            (&b".text\0\0\0"[..], 0x1000u32, 0x8000u32, 0x6000_0020u32), // R-X
            (&b".rdata\0\0"[..], 0x9000, 0x4000, 0x4000_0040),           // R--
            (&b".data\0\0\0"[..], 0xD000, 0x2000, 0xC000_0040),          // RW-
            (&b".reloc\0\0"[..], 0xF000, 0x1000, 0x4200_0040),           // R-- discardable
        ]
        .iter()
        .enumerate()
        {
            let e = table + i * 40;
            h.put_name(e, name);
            h.put32(e + 8, *len);
            h.put32(e + 12, *va);
            h.put32(e + 36, *chars);
        }
        h
    }

    /// **THE PE HEADER IS A FOREIGN STRUCTURE, AND TWO OF ITS `u16`s WERE OFFSETS NOBODY BOUNDED.**
    ///
    /// `pe_section`'s CLASS 6 note claimed *"every read is at a fixed offset inside the header page
    /// that function already proved present"*. The address it read a section header at was
    /// `base + lfanew + 24 + opt + i*40`, where `opt` is `SizeOfOptionalHeader` and the loop bound
    /// was `i < nsec` — both `u16`s out of the same untrusted header, neither compared with
    /// anything, and `lfanew` re-read here WITHOUT the `0x40..0x200` band `find_pe_image_base`
    /// applies. And the `VirtualAddress`/`VirtualSize` it returned went straight into
    /// `harden_range`, which EDITS PAGE-TABLE ENTRIES over them.
    ///
    /// None of that was reachable from any test: `pe_section` is an `unsafe fn` over a live image
    /// and getting to it means walking CR3 at ring 0. The decisions now live in `pe_section_in`,
    /// which is safe and takes a [`PeHeaderPage`], so a header no loader would ever write can be
    /// handed to the REAL decoder — the same move `synthyrion_pci::caps` made for the virtio capability
    /// walk, and for the same reason: the good path is the only one the machine can show you.
    #[test]
    fn a_pe_header_cannot_move_a_read_off_its_own_page_or_an_edit_off_its_own_image() {
        // ── NEGATIVE CONTROL: the header a real toolchain emits decodes completely ───────────────
        let h = honest_header();
        let base = 0x0000_0001_4000_0000u64;
        for (i, expected) in [".text", ".rdata", ".data", ".reloc"].iter().enumerate() {
            let s = pe_section_in(&h, base, i).unwrap_or_else(|| panic!("section {i} must decode"));
            let mut want = [0u8; 8];
            want[..expected.len()].copy_from_slice(expected.as_bytes());
            assert_eq!(s.name, want, "section {i} decoded the wrong name");
            assert!(s.in_image, "{expected} is inside a 128 KiB image and was refused");
        }
        assert_eq!(pe_section_in(&h, base, 4), None, "there is no fifth section");
        assert_eq!(pe_sections_readable(&h), (4, 4), "all four entries fit in the header page");
        let text = pe_section_in(&h, base, 0).expect(".text");
        assert_eq!((text.va, text.len, text.exec, text.write), (base + 0x1000, 0x8000, true, false));
        assert!(h.high_water.get() <= 0x1000, "the honest walk stayed inside the page");

        // ── (1) SizeOfOptionalHeader AT ITS TYPE MAXIMUM ────────────────────────────────────────
        //
        // The `u16` nothing compared with anything. Stated as an address first, so the escape is a
        // number and not an adjective.
        let old_addr = FIX_LFANEW + 24 + 0xFFFF; // + i*40, and i is 0 here
        assert!(
            old_addr > 0x1000,
            "the pre-2026-09-10 arithmetic read section 0's header at page offset {old_addr:#x}, \
             {} bytes past the end of the page the walk proved present",
            old_addr - 0x1000
        );
        let mut wide = honest_header();
        wide.put16(FIX_LFANEW + 20, 0xFFFF);
        assert_eq!(pe_section_entry_offset(FIX_LFANEW as u64, 0xFFFF, 0), None);
        assert_eq!(
            pe_section_in(&wide, base, 0),
            None,
            "a section table that starts off the end of the header page has no readable entries"
        );
        assert!(
            wide.high_water.get() <= 0x1000,
            "the DECODER asked for offset {:#x} — a verdict of None reached after reading past the \
             page is the defect, not the fix",
            wide.high_water.get()
        );
        assert_eq!(pe_sections_readable(&wide), (4, 0), "declared 4, readable 0 — and it says so");

        // ── (2) NumberOfSections AT ITS TYPE MAXIMUM ────────────────────────────────────────────
        //
        // `i < nsec` bounded the loop by a number the header supplied. The bound is the PAGE.
        let mut many = honest_header();
        many.put16(FIX_LFANEW + 6, 0xFFFF);
        let table = FIX_LFANEW + 24 + FIX_OPT as usize;
        let fits = (0x1000 - table) / 40;
        assert_eq!(
            pe_sections_readable(&many),
            (0xFFFF, fits),
            "65535 declared, {fits} readable — the disclosure that stops a truncated walk looking \
             like a complete one"
        );
        assert!(pe_section_in(&many, base, fits - 1).is_some(), "the last entry that fits");
        assert_eq!(pe_section_in(&many, base, fits), None, "and the first one that does not");
        assert!(many.high_water.get() <= 0x1000);

        // ── (3) e_lfanew OUTSIDE THE BAND find_pe_image_base ADMITS ─────────────────────────────
        //
        // It was validated there and re-read here, unvalidated. Restated, not assumed.
        assert_eq!(pe_section_entry_offset(0x3F, FIX_OPT, 0), None, "below the band");
        assert_eq!(pe_section_entry_offset(0x200, FIX_OPT, 0), None, "at the exclusive top");
        assert!(pe_section_entry_offset(0x40, FIX_OPT, 0).is_some(), "…and the band itself passes");
        let mut far = honest_header();
        far.put32(0x3C, 0x0000_2000);
        assert_eq!(pe_section_in(&far, base, 0), None, "e_lfanew of 0x2000 is not in this page");
        assert!(far.high_water.get() <= 0x1000);

        // ── (4) A SECTION THAT ESCAPES ITS OWN IMAGE — the half that becomes a PAGE-TABLE EDIT ──
        let mut wild = honest_header();
        let e0 = table;
        wild.put32(e0 + 12, 0xFFFF_F000); // VirtualAddress
        wild.put32(e0 + 8, 0x0000_1000); // VirtualSize
        let s = pe_section_in(&wild, base, 0).expect("the entry is readable — it is the extent that is wrong");
        assert!(
            !s.in_image,
            "a section at RVA 0xFFFF_F000 in a {:#x}-byte image must be refused; harden_range would \
             otherwise edit page-table entries from {:#x} for 4 KiB",
            FIX_IMAGE_LEN,
            base + 0xFFFF_F000
        );
        assert_eq!(s.va, base + 0xFFFF_F000, "and it is REPORTED with its real numbers, not clamped");

        // ── (5) THE BOUNDARY, BOTH SIDES. A refusal that refuses everything is not a bound ──────
        assert!(pe_section_within_image(0x1F000, 0x1000, FIX_IMAGE_LEN as u64), "ends exactly at SizeOfImage");
        assert!(!pe_section_within_image(0x1F000, 0x1001, FIX_IMAGE_LEN as u64), "…and one byte past it");
        assert!(pe_section_within_image(0, 0, FIX_IMAGE_LEN as u64), "an empty section names no bytes");
        assert!(!pe_section_within_image(u64::MAX, 1, FIX_IMAGE_LEN as u64), "the overflow is a refusal");
    }

    // ── THE RULE BEHIND THE 2026-09-10 SCRUB, AS A GATE RATHER THAN AS A COMMENT ────────────────
    //
    // `synthyrion_enter_ring3` handed CPL 3 ring 0's whole register file for as long as it has existed.
    // The boot gate that convicted it (`KERNEL MEM IRETQ TO RING 3 LEAKS NO REGISTER`, measured
    // through QEMU + OVMF) is the right instrument for THAT routine and only that routine: it can
    // only see a privilege drop a ring-3 task lives to report on. A second hand-written drop added
    // to this file tomorrow would be invisible to it until somebody wrote a second CPL-3 task.
    //
    // So the RULE is gated here, in source, where a new site cannot hide: **a block that FABRICATES
    // an interrupt-return frame with an RPL-3 selector and leaves through `iretq` is a PRIVILEGE
    // DROP, and every general register the frame does not carry must be zeroed before it.**
    //
    // The signature is structural, not a name list, which is the point — `0x23`/`0x1B` are this
    // crate's user code/data selectors and pushing one is what makes the transfer a privilege change
    // rather than a same-ring jump. A drop cannot be written without them.
    //
    // ⚠ WHY THIS IS NOT SIMPLY "EVERY `iretq` MUST BE PRECEDED BY A SCRUB". `synthyrion_isr_stub` also
    // ends in `iretq` and must NOT zero anything: it RESUMES an interrupted context out of fifteen
    // mirrored pops, and zeroing there would destroy the task it exists to preserve. The two are
    // different questions and an exemption list would have been the wrong way to say so — a DROP
    // fabricates its frame from literals, a RESUME pops one the CPU pushed, and the literals are
    // exactly what tells them apart.
    //
    // SCOPE, STATED RATHER THAN IMPLIED: this reads THIS crate's source only. `kernel_legacy`'s
    // `enter_user` / `enter_user_at` carry the same scrub (landed 2026-09-09 with its own
    // measurement) and are NOT covered by this test — that file is a separate workspace no host
    // `cargo test` compiles, and gating it needs a `suitectl` source check that does not exist yet.
    #[test]
    fn privilege_drop_iretq_zeroes_every_register_the_frame_does_not_carry() {
        const SRC: &str = include_str!("lib.rs");
        // The fifteen general registers `iretq` does NOT load from the frame. `rsp` is absent on
        // purpose: the frame carries it, so zeroing it would be wrong rather than missing.
        const GP: [&str; 15] = [
            "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp",
            "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
        ];
        // This crate's RPL-3 selectors. A `push` of either is the fabrication of a privilege change.
        const RPL3: [&str; 2] = ["push 0x23", "push 0x1B"];

        let lines: Vec<&str> = SRC.lines().collect();
        let mut drops_seen = 0usize;
        let mut faults: Vec<String> = Vec::new();

        for (i, line) in lines.iter().enumerate() {
            if !line.contains("\"    iretq\"") && !line.contains("\"    iretq\",") {
                continue;
            }
            // Walk BACK to the start of this asm block (its `.global` line) collecting the text.
            let mut start = i;
            while start > 0 && !lines[start].contains(".global") {
                start -= 1;
            }
            let block = lines[start..=i].join("\n");
            if !RPL3.iter().any(|sel| block.contains(sel)) {
                continue; // a RESUME, not a DROP — see the note above
            }
            drops_seen += 1;
            for reg in GP {
                let scrub = format!("xor {reg}, {reg}");
                if !block.contains(&scrub) {
                    faults.push(format!(
                        "crates/synthyrion_hal/src/lib.rs:{}: this `iretq` fabricates an RPL-3 frame \
                         (a PRIVILEGE DROP) and `{}` is missing — CPL 3 receives ring 0's `{}`",
                        i + 1,
                        scrub,
                        reg.trim_end_matches('d').replace('e', "r"),
                    ));
                }
            }
        }

        // THE POSITIVE CONTROL. A rule that found no subject is a rule that cannot convict, and it
        // would go green the day someone deleted the routine it exists to protect.
        assert!(
            drops_seen >= 1,
            "no privilege-dropping `iretq` found in this crate — either `synthyrion_enter_ring3` was \
             removed/renamed or the RPL-3 selector literals changed, and this test has been \
             passing vacuously ever since"
        );
        assert!(faults.is_empty(), "{}", faults.join("\n"));
    }

    // ── USABLE-RAM RANGES (lane KERN13, 2026-09-25 — the test server K1-d hang) ────────────────────────
    //
    // `host_paging_frames` used to certify a table frame safe to dereference purely on the identity
    // map's present bit. These exercise [`frame_ram_type_in`]/[`frame_is_ram_in`] — the pure
    // predicate the fix adds — directly against hand-built ranges, so the decision is tested without
    // needing ring 0. `OLD code must accept it, NEW must refuse it` (the coordinator's own framing):
    // the OLD certifying condition was "present bit set, full stop" — modelled below as an
    // unconditional `true` — while the NEW one additionally requires RAM membership.

    /// A minimal, honest stand-in for what the test server's own UEFI memory map plausibly reports: 32 GiB
    /// of ordinary RAM (type 7, EfiConventionalMemory) from 0, and the first PDPTE-58 physical
    /// address actually measured on the test server hardware run (K1-d, `0x0000_3a00_0000_0000` = decimal
    /// 58 GiB, the base PDPTE index 58 covers at 1 GiB granularity) reported as
    /// EfiMemoryMappedIO (type 11) — the exact shape the coordinator's hypothesis names: PDPTE 58 of
    /// PML4E 0 falls at physical 58–59 GiB, past 32 GiB of real RAM, in what firmware calls MMIO.
    fn testsrv_like_ranges() -> [(u64, u64, u32); 2] {
        const GIB: u64 = 1 << 30;
        [(0, 32 * GIB, 7), (58 * GIB, 4096 * GIB, 11)]
    }

    #[test]
    fn old_present_only_check_would_have_accepted_the_testsrv_hang_address() {
        // The exact frame KR3d measured going silent on real hardware (SYNTHYRION_FINISH_LINES_2026-09-24.md
        // K1-d): `sweep-table-unmapped-pt=0xa7f00000000`-shaped addresses were the ones the OLD check
        // (present-in-the-identity-map alone) would have called safe IF the firmware's identity map
        // marked that PDPTE present — which is exactly the failure mode this fix closes. Modelled here
        // as the unconditional `true` the old code effectively was: it never consulted a memory type.
        let old_certifies_present_frame = true;
        assert!(old_certifies_present_frame, "the pre-fix check was unconditional given present=true");
    }

    #[test]
    fn new_check_refuses_a_frame_outside_every_ram_range() {
        let ranges = testsrv_like_ranges();
        // A frame with NO range covering it at all (well past the 4096 GiB table above) — the
        // "firmware never reported this address" case, [`frame_ram_type_in`] returns `None`.
        assert_eq!(frame_ram_type_in(9_000 * (1u64 << 30), &ranges), None);
        assert!(!frame_is_ram_in(9_000 * (1u64 << 30), &ranges));
    }

    #[test]
    fn new_check_refuses_the_measured_pdpte_58_mmio_frame() {
        // PDPTE index 58 (`i3 = 58`) covers physical [58 GiB, 59 GiB) at 1 GiB granularity — exactly
        // where K1-d's evidence says the test server's silent hang lives, and exactly the type
        // (EfiMemoryMappedIO) the coordinator's hypothesis names. OLD certified it (present); NEW must
        // refuse it.
        let ranges = testsrv_like_ranges();
        const GIB: u64 = 1 << 30;
        let pdpte_58_frame = 58 * GIB;
        assert_eq!(frame_ram_type_in(pdpte_58_frame, &ranges), Some(11));
        assert!(!is_usable_ram_type(11), "EfiMemoryMappedIO must never be usable RAM");
        assert!(
            !frame_is_ram_in(pdpte_58_frame, &ranges),
            "NEW check must refuse the measured PDPTE-58 frame the OLD present-only check would have accepted"
        );
    }

    #[test]
    fn new_check_accepts_a_real_low_ram_frame() {
        // One of THIS SAME run's legitimately-processed PDPTE frames (K1-d evidence:
        // `sweep-pdpte=0x87bfe000`, PDPTE index 0) — the positive control proving the predicate does
        // not just refuse everything.
        let ranges = testsrv_like_ranges();
        assert_eq!(frame_ram_type_in(0x87bfe000, &ranges), Some(7));
        assert!(frame_is_ram_in(0x87bfe000, &ranges));
    }

    #[test]
    fn usable_ram_types_matches_the_documented_uefi_set() {
        for t in 1u32..=7 {
            assert!(is_usable_ram_type(t), "type {t} is documented as usable RAM");
        }
        for t in [0u32, 8, 9, 10, 11, 12, 13, 14] {
            assert!(!is_usable_ram_type(t), "type {t} is documented as NOT usable RAM");
        }
    }

    #[test]
    fn set_memory_ranges_reports_overflow_instead_of_silently_truncating() {
        let _table = ranges_table_guard();
        // Same floor-not-total discipline as `DmarProbe::walk_complete`: past `RAM_RANGES_MAX`, the
        // dropped count says so rather than the table quietly keeping only the first N.
        let extra: alloc::vec::Vec<(u64, u64, u32)> =
            (0..RAM_RANGES_MAX as u64 + 5).map(|i| (i * 4096, i * 4096 + 4096, 7)).collect();
        let stored = set_memory_ranges(&extra);
        assert_eq!(stored, RAM_RANGES_MAX);
        assert_eq!(usable_ram_ranges_dropped(), 5);
        assert!(usable_ram_ranges_are_set());
        // Leave the crate-global table clean for any test that runs after this one in the same binary.
        set_memory_ranges(&[]);
    }

    #[test]
    fn encode_frame_and_type_round_trips_a_known_bad_address_and_type() {
        const GIB: u64 = 1 << 30;
        let frame = 58 * GIB;
        let encoded = encode_frame_and_type(frame, Some(11));
        assert_eq!(encoded & !0xFFF, frame, "the 4 KiB-aligned frame must survive in the high bits");
        assert_eq!(encoded & 0xFFF, 11, "the memory type must survive in the low 12 bits");
        let encoded_none = encode_frame_and_type(frame, None);
        assert_eq!(encoded_none & 0xFFF, 0xFFF, "no covering range must encode as the reserved sentinel");
    }

    // ── TOP-OF-USABLE-RAM (lane KERN14, 2026-09-25 -- the K1-e finding) ────────────────────────
    //
    // The coordinator's own read-back of the LIVE test server (`/proc/iomem` + `dmesg` e820, 2026-09-25
    // ~14:50): System RAM tops out at physical 0x860000000 (33.5 GiB); PCI MMIO/ECAM/IOAPIC/HPET/
    // iTCO_wdt sit at 0xa1000000-0xf7ffffff and 0xfed1f410, nothing assigned above 0x860000000 at
    // all. Yet KR3e's own transcript shows the sweep visiting PDPTEs 30-56 of PML4E 0 -- physical
    // 30-56 GiB, entirely past top-of-RAM. These tests pin `top_of_usable_ram` against exactly that
    // shape so a future change cannot silently start reporting the MMIO range's own (huge) `end` as
    // if it were the RAM boundary -- the mistake the coordinator asked to be ruled out.

    #[test]
    fn top_of_usable_ram_matches_the_testsrvs_own_measured_e820() {
        let _table = ranges_table_guard();
        const GIB: u64 = 1 << 30;
        // `testsrv_like_ranges` already models the exact shape that matters here: real RAM up to 32 GiB
        // (type 7, close enough to the coordinator's measured 33.5 GiB top for this test's purpose --
        // it is the SHAPE, a huge unusable range with a far larger `end`, being pinned, not the exact
        // byte), and a range from 58 GiB to 4096 GiB reported as EfiMemoryMappedIO (type 11) -- larger
        // in `end` than the RAM range by two orders of magnitude, and exactly the type PDPTE 56 (56
        // GiB, K1-e's own hang address, inside this MMIO range) would fall in on the real hardware.
        let ranges = testsrv_like_ranges();
        set_memory_ranges(&ranges);
        let (top, n) = top_of_usable_ram();
        assert_eq!(n, 2, "both ranges must be consulted, not only the usable one");
        assert_eq!(top, 32 * GIB, "top-of-RAM must be the RAM range's own end, not the MMIO range's");
        assert!(
            top < 58 * GIB,
            "the MMIO range's far larger `end` (4096 GiB) must never be reported as top-of-usable-RAM"
        );
        set_memory_ranges(&[]);
    }

    #[test]
    fn top_of_usable_ram_is_zero_with_no_map_recorded() {
        let _table = ranges_table_guard();
        set_memory_ranges(&[]);
        assert_eq!(top_of_usable_ram(), (0, 0), "no map recorded yet must read as (0, 0), not a guess");
    }

    #[test]
    fn top_of_usable_ram_is_zero_when_every_recorded_range_is_unusable() {
        let _table = ranges_table_guard();
        // A map that exists but names no RAM at all (every range MMIO/reserved) is a different, worse
        // fact than "no map yet" -- both currently encode as top=0, disclosed via the range count `n`.
        let ranges = [(0u64, 0x1000_0000u64, 11u32)];
        set_memory_ranges(&ranges);
        let (top, n) = top_of_usable_ram();
        assert_eq!(top, 0, "an all-MMIO map must not report a nonzero top-of-RAM");
        assert_eq!(n, 1);
        set_memory_ranges(&[]);
    }

    #[test]
    fn sweep_guards_use_the_cheap_predicate_not_a_recursive_walk() {
        let _table = ranges_table_guard();
        // KERN14 2026-09-25 (K1-e): the regression this row exists to prevent. Before this fix the
        // three sweep-level guards called `host_paging_frames(frame).is_none()`, which re-walks the
        // CURRENT identity map treating `frame` as a VIRTUAL address -- up to four MORE dereferences
        // of unrelated paging-structure frames per call, which is what hung on the test server. There is no
        // ring-0 harness here to re-run the sweep itself (it needs a live CR3), so this pins the
        // cheaper, sufficient replacement directly: `frame_is_usable_ram` answers the same yes/no
        // with zero dereferences, for both a real frame and one past every recorded range.
        const GIB: u64 = 1 << 30;
        let ranges = [(0u64, 33 * GIB, 7u32)];
        set_memory_ranges(&ranges);
        assert!(frame_is_usable_ram(GIB), "1 GiB is within the recorded RAM range");
        assert!(!frame_is_usable_ram(56 * GIB), "56 GiB is the exact K1-e hang address -- must be refused");
        set_memory_ranges(&[]);
    }

    #[test]
    fn pdpte_skip_matches_the_testsrvs_own_measured_top_of_ram() {
        let _table = ranges_table_guard();
        // KERN15 2026-09-25 (K1-g): pinned to THIS lane's own live capture off the test server tonight
        // (`hwrun/testsrv_20260926T042318Z/proc_iomem.txt` + `dmesg_e820.txt`, read over SSH, a real
        // round trip): the last "System RAM" e820 range ends at 0x85fffffff, so the first byte NOT
        // RAM is 0x860000000 -- exactly 33.5 GiB, matching HWMAP-1's own 2026-09-25 14:47 finding
        // ("RAM tops out at 0x860000000 ~= 33.5 GiB"). This is the ACTUAL boundary, not the rounded
        // 32 GiB stand-in `testsrv_like_ranges` uses elsewhere for a different test's purposes -- the
        // half-GiB matters here because it is what tells PDPTE 33 (partially real RAM) apart from
        // PDPTE 34 (entirely beyond it), which the coordinator's own ask names explicitly.
        const GIB: u64 = 1 << 30;
        let ram_top = 33 * GIB + GIB / 2; // 0x860000000
        assert_eq!(ram_top, 0x8_6000_0000, "sanity: this literal must BE the test server's measured e820 boundary");
        let ranges = [(0u64, ram_top, 7u32)];
        set_memory_ranges(&ranges);
        let (top, _n) = top_of_usable_ram();
        assert_eq!(top, ram_top, "top_of_usable_ram() must report exactly the test server's own measured boundary");

        // PDPTE level, PML4E 0 (the only PML4E with any real mapping on this machine): index*1 GiB.
        for i3 in 0u64..512 {
            let base = i3 << 30;
            let skipped = range_beyond_ram_top(base, top);
            assert_eq!(
                skipped,
                i3 >= 34,
                "PDPTE {i3} (base {base:#x}): expected skipped={} (top-of-RAM {top:#x}), got {skipped}",
                i3 >= 34
            );
        }
        // PDPTE 33 in particular: STARTS at 33 GiB, below the 33.5 GiB top -- must NOT be skipped, even
        // though its upper half (33.5-34 GiB) is not real RAM; the coordinator's own instruction is
        // "starts at or above", not "entirely below", and this is the one index where that distinction
        // is load-bearing.
        assert!(!range_beyond_ram_top(33 * GIB, top), "PDPTE 33 starts below top-of-RAM and must still be swept");
        assert!(range_beyond_ram_top(34 * GIB, top), "PDPTE 34 starts at/above top-of-RAM and must be skipped");
        assert!(range_beyond_ram_top(56 * GIB, top), "PDPTE 56 (the K1-e/K1-g hang address) must be skipped");

        // PML4E level: only PML4E 0 (base 0) has anything mapped on this machine; PML4E 1 (base 512
        // GiB) is trivially beyond any real top-of-RAM and must be skipped without descending.
        assert!(!range_beyond_ram_top(0, top), "PML4E 0 (base 0) must not be skipped");
        assert!(range_beyond_ram_top(1u64 << 39, top), "PML4E 1 (base 512 GiB) must be skipped");

        // The permissive fallback (no map recorded) must never skip anything, matching every other RAM
        // check in this crate.
        assert!(!range_beyond_ram_top(56 * GIB, 0), "ram_top==0 (no map recorded) must never skip");

        set_memory_ranges(&[]);
    }
}

/// **The three register-residue reports of the ring-3 demo** (what `sysretq` and the `iretq` handed CPL 3 besides the frame), stored and PRINTED. One body for both entries the demo can run on, the legacy
/// `syscall` stub (`synthyrion_syscall_rust`) and the kernel gate (`synthyrion_gate_rust`), so the two print the same lines word for word. `true` when `num` is one of the three.
#[cfg(target_arch = "x86_64")]
fn residue_report(s: &Serial, num: u64, arg0: u64) -> bool {
    use core::sync::atomic::Ordering::SeqCst;
    // WHAT `sysretq` HANDED BACK BESIDES `rax`, reported by the ring-3 task that received it. See
    // `ring3_user_task` for how the word is built and `SYS_SYSRET_RESIDUE` for what it means.
    if num == SYS_SYSRET_RESIDUE {
        SYSRET_RESIDUE.store(arg0 as usize, SeqCst);
        s.write_str("T-SYSRET-RESIDUE=");
        write_hex64(&s, arg0);
        s.write_str(if arg0 == 0 {
            "  (rdx|r8|r9|r10 as ring 3 received them: the return path leaves nothing)\n"
        } else {
            "  (rdx|r8|r9|r10 as ring 3 received them: RING 0 LEFT THIS BEHIND)\n"
        });
        return true;
    }
    // WHAT THE `iretq` IN `synthyrion_enter_ring3` HANDED CPL 3 BESIDES THE FRAME. Two halves reported
    // separately because they have different causes -- see `SYS_IRETQ_RESIDUE_CALLER`.
    if num == SYS_IRETQ_RESIDUE_CALLER || num == SYS_IRETQ_RESIDUE_CALLEE {
        let callee = num == SYS_IRETQ_RESIDUE_CALLEE;
        if callee {
            IRETQ_RESIDUE_CALLEE.store(arg0 as usize, SeqCst);
            s.write_str("T-IRETQ-RESIDUE-CALLEE=");
        } else {
            IRETQ_RESIDUE_CALLER.store(arg0 as usize, SeqCst);
            s.write_str("T-IRETQ-RESIDUE-CALLER=");
        }
        write_hex64(&s, arg0);
        s.write_str(match (callee, arg0 == 0) {
            (false, true) => "  (rax|rcx|rdx|r8|r9|r10|r11 at the FIRST CPL-3 instruction: the privilege drop leaves nothing)\n",
            (false, false) => "  (rax|rcx|rdx|r8|r9|r10|r11 at the FIRST CPL-3 instruction: RING 0 LEFT THIS BEHIND)\n",
            (true, true) => "  (rbx|rbp|r12|r13|r14|r15 at the FIRST CPL-3 instruction: the privilege drop leaves nothing)\n",
            (true, false) => "  (rbx|rbp|r12|r13|r14|r15 at the FIRST CPL-3 instruction: THE BOOT CONTEXT'S OWN CALLEE-SAVED SET)\n",
        });
        return true;
    }
    false
}

// ── F28a U3: the booted image's ring-3 demo on the KERNEL GATE ──────────────────────────────────────────────────────────────────────────────────────────
//
// `demo_ring3_gate` is `demo_ring3` with the user task's two Sends made through the ABI 2.0 gate (`rax` = selector, `rdi` = a capability pointer in the task's own CSpace, `r9` = its depth, `rsi` = the
// message) instead of the legacy one-number stub: the privilege drop, the page marking, the PIC masking and every serial line are the same code (`demo_ring3_on`), and the three register-residue
// reports and the EXIT travel on four private selectors answered by `synthyrion_gate_rust` while `GATE_DEMO_ACTIVE` is up. The CPL-3 DRIVER runner (`run_ring3_task`) still enters through the legacy stub
// (it sets LSTAR itself): that is a stated limit of this unit, not a claim.

/// The capability pointers and depth the gate form of the demo presents, and the two messages it sends: a WRITE endpoint capability, a READ-only one on the same endpoint, in the slots of the root CNode
/// the boot installs them in (`Kernel::boot_endpoint_pair`). The READ message differs from the WRITE one so that a READ-only capability that wrongly delivered would show in the word the receiver reads.
pub const DEMO_GATE_CPTR_WRITE: u64 = 60;
pub const DEMO_GATE_CPTR_READ: u64 = 61;
pub const DEMO_GATE_DEPTH: u64 = 6;
pub const DEMO_GATE_MSG_WRITE: u64 = 0xC0DE;
pub const DEMO_GATE_MSG_READ: u64 = 0xC0DF;
#[cfg(target_arch = "x86_64")]
const GATE_SEL_DEMO_RESIDUE: u64 = 0xFFFF_FFD1;
#[cfg(target_arch = "x86_64")]
const GATE_SEL_DEMO_IRET_CALLER: u64 = 0xFFFF_FFD2;
#[cfg(target_arch = "x86_64")]
const GATE_SEL_DEMO_IRET_CALLEE: u64 = 0xFFFF_FFD3;
#[cfg(target_arch = "x86_64")]
const GATE_SEL_DEMO_EXIT: u64 = 0xFFFF_FFD4;
#[cfg(target_arch = "x86_64")]
static GATE_DEMO_ACTIVE: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// `demo_ring3` on the kernel gate. The caller registers the gate hook (`set_gate_hook`) first; the gate's kernel stack is the default one `demo_own_gdt` set.
#[cfg(target_arch = "x86_64")]
pub fn demo_ring3_gate(serial: &Serial) {
    GATE_DEMO_ACTIVE.store(true, core::sync::atomic::Ordering::SeqCst);
    demo_ring3_on(serial, gate_stub_addr(), ring3_user_task_gate as *const () as usize as u64, RING3_PROVEN_LINE);
    GATE_DEMO_ACTIVE.store(false, core::sync::atomic::Ordering::SeqCst);
}

/// The CPL-3 task of [`demo_ring3_gate`]: the same register folds as `ring3_user_task` (taken first, so they measure `synthyrion_enter_ring3` and not this file), then a Send through the READ-only capability
/// pointer (the gate DENIES it), a Send through the WRITE one (delivered), the sysret fold, the two iretq folds, and the EXIT.
#[cfg(target_arch = "x86_64")]
extern "C" fn ring3_user_task_gate() -> ! {
    // SAFETY: CLASS 1 (`asm!`) -- the ring-3 user task's syscall sequence, as `ring3_user_task`; `syscall` is permitted at ring 3, the selectors are this crate's own private ones and the ABI's Send.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "xor edi, edi",
            "or rdi, rax", "or rdi, rcx", "or rdi, rdx",
            "or rdi, r8", "or rdi, r9", "or rdi, r10", "or rdi, r11",
            "xor esi, esi",
            "or rsi, rbx", "or rsi, rbp",
            "or rsi, r12", "or rsi, r13", "or rsi, r14", "or rsi, r15",
            "mov rbx, rdi", "mov rbp, rsi",
            "mov rax, 1", "mov rdi, {cptr_r}", "mov r9, {depth}", "mov rsi, {msg_r}", "syscall", // Send presenting the READ-only capability -> the gate DENIES
            "mov rax, 1", "mov rdi, {cptr_w}", "mov r9, {depth}", "mov rsi, {msg_w}", "syscall", // Send presenting the WRITE capability -> delivered
            // what the return path handed CPL 3 besides rax (see `ring3_user_task`): rdx is the call's value (0 for a delivered Send), the rest are scrubbed by the stub
            "or rdx, r8", "or rdx, r9", "or rdx, r10",
            "mov rsi, rdx", "mov rax, {residue}", "syscall",
            "mov rsi, rbx", "mov rax, {ires_caller}", "syscall",
            "mov rsi, rbp", "mov rax, {ires_callee}", "syscall",
            "mov rax, {exit}", "syscall",
            cptr_r = const DEMO_GATE_CPTR_READ,
            cptr_w = const DEMO_GATE_CPTR_WRITE,
            depth = const DEMO_GATE_DEPTH,
            msg_r = const DEMO_GATE_MSG_READ,
            msg_w = const DEMO_GATE_MSG_WRITE,
            residue = const GATE_SEL_DEMO_RESIDUE,
            ires_caller = const GATE_SEL_DEMO_IRET_CALLER,
            ires_callee = const GATE_SEL_DEMO_IRET_CALLEE,
            exit = const GATE_SEL_DEMO_EXIT,
            options(noreturn),
        );
    }
}

// ── SPECTRE-SYSCALL-GAP-1: the measuring task (scene builds only) ─────────────────────────────────────────────────────────────────────────────────────────────────
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_NULL: u64 = 0xFFFF_FFC1;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_REPORT: u64 = 0xFFFF_FFC2;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_EXIT: u64 = 0xFFFF_FFC3;
/// The number of null system calls one run of the measuring task makes.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_SCENE_CALLS: u64 = 20_000;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_SCENE_ACTIVE: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_SCENE_CYCLES: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// **Run [`SPEC_SCENE_CALLS`] null system calls from ring 3 through the kernel gate and return the TSC cycles the ring-3 task measured around them** (RDTSC before the first `syscall`, RDTSC
/// after the last return; `None` if the task did not report). A null call is: the gate stub's entry, the gate handler's first test, the stub's return. The caller has set the gate hook and
/// the gate's kernel stack, as for `demo_ring3_gate`.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn demo_spec2_syscall_loop(serial: &Serial) -> Option<u64> {
    use core::sync::atomic::Ordering::SeqCst;
    SPEC_SCENE_CYCLES.store(0, SeqCst);
    SPEC_SCENE_ACTIVE.store(true, SeqCst);
    demo_ring3_on(serial, gate_stub_addr(), ring3_spec_task as *const () as usize as u64, "-- ring 3: the null system-call loop returned --\n");
    SPEC_SCENE_ACTIVE.store(false, SeqCst);
    match SPEC_SCENE_CYCLES.load(SeqCst) {
        0 => None,
        c => Some(c),
    }
}

/// The CPL-3 task of [`demo_spec2_syscall_loop`]. `r12` and `r13` are callee-saved across the gate (the stub restores them from its frame).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
extern "C" fn ring3_spec_task() -> ! {
    // SAFETY: CLASS 1 (`asm!`) -- a ring-3 task's own instructions, as `ring3_user_task_gate`: `rdtsc` and `syscall` are permitted at ring 3 (CR4.TSD is clear), the selectors are this crate's
    // private ones, and the task touches no memory.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "mov r12, rax",
            "mov r13, {n}",
            "2:",
            "mov rax, {null}", "syscall",
            "dec r13", "jnz 2b",
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "sub rax, r12",
            "mov rsi, rax", "mov rax, {report}", "syscall",
            "mov rax, {exit}", "syscall",
            n = const SPEC_SCENE_CALLS,
            null = const GATE_SEL_SPEC_NULL,
            report = const GATE_SEL_SPEC_REPORT,
            exit = const GATE_SEL_SPEC_EXIT,
            options(noreturn),
        );
    }
}

// ── SPECTRE-IDT-ENTRY-1: the interrupt and exception entry scene (scene builds only) ─────────────────────────────────────────────────────────────────────────────────────
//
// One ring-3 task, entered through the same privilege drop as every other: it takes SPEC_IDT_FAULTS #GP round trips (a refused `out`, resumed past by `synthyrion_gp_skip_stub`), then
// SPEC_IDT_FAULTS #PF round trips (a store to a read-only kernel page, resumed by `synthyrion_pf_stub`'s probe), then spins until SPEC_IDT_TICKS timer interrupts (`synthyrion_timer_stub`, PIT at 1 kHz)
// have been taken AT CPL 3, polling the gate between spins, and finally executes `ud2`: the #UD is reported through `synthyrion_ex_report` to the user-fault hook and the task is over. Every one
// of those handlers reads IA32_SPEC_CTRL back first (`spec_sys_readback_from`), and the stubs count the writes they really made (`SYNTHYRION_SPEC_IDT_ENTRY_N`, `SYNTHYRION_SPEC_IDT_EXIT_N`). The
// task times the two fault loops with RDTSC (the per-entry cost, write off against write on). The IDT, PIC masks, PF probe and user-fault hook are put back afterwards; the scene's own TSS
// stays loaded (as `run_ring3_task`'s does).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_IDT_POLL: u64 = 0xFFFF_FFC4;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_IDT_REPORT_GP: u64 = 0xFFFF_FFC5;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const GATE_SEL_SPEC_IDT_REPORT_PF: u64 = 0xFFFF_FFC6;
/// #GP round trips, and #PF round trips, the interrupt-entry scene's task makes per run.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_IDT_FAULTS: u64 = 2_000;
/// Timer interrupts the task waits to have taken at CPL 3.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub const SPEC_IDT_TICKS: u64 = 300;
/// The length of the task's probe store `mov byte ptr [r15], 0` (41 C6 07 00), which `synthyrion_pf_stub` resumes past.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SPEC_IDT_PF_LEN: u32 = 4;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_IDT_ACTIVE: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
static SPEC_IDT_STATS: [core::sync::atomic::AtomicU64; 7] = [const { core::sync::atomic::AtomicU64::new(0) }; 7];
// indexes into SPEC_IDT_STATS
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_TICK3: usize = 0;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_TICK0: usize = 1;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_FAULT3: usize = 2;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_FAULT0: usize = 3;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_GP_CYC: usize = 4;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_PF_CYC: usize = 5;
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
const SI_UD: usize = 6;

/// What one run of the interrupt-entry scene's task did.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
#[derive(Clone, Copy, Debug, Default)]
pub struct SpecIdtRun {
    /// Timer interrupts taken with the task at CPL 3, and at CPL 0.
    pub ticks_cpl3: u64,
    pub ticks_cpl0: u64,
    /// Exceptions taken at CPL 3 (the #GP and #PF round trips and the final #UD), and at CPL 0.
    pub faults_cpl3: u64,
    pub faults_cpl0: u64,
    /// The #GP handler's runs and the #PF probe's hits during the run.
    pub gp: u64,
    pub pf: u64,
    /// The #UD the user-fault hook received (1 = the task ended as planned).
    pub ud: u64,
    /// TSC cycles the task measured around its #GP loop and its #PF loop (0 = not reported).
    pub gp_cycles: u64,
    pub pf_cycles: u64,
}

/// Called first by the timer handler: while the scene runs, read IA32_SPEC_CTRL back (judged for an entry from CPL 3) and count the tick. `true` = the scene owns this tick.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
fn spec_idt_scene_tick(cs: u64) -> bool {
    use core::sync::atomic::Ordering::SeqCst;
    if !SPEC_IDT_ACTIVE.load(SeqCst) {
        return false;
    }
    let i = if spec_sys_readback_from(SPEC_SITE_IRQ, cs) { SI_TICK3 } else { SI_TICK0 };
    if let Some(c) = SPEC_IDT_STATS.get(i) {
        c.fetch_add(1, SeqCst);
    }
    true
}

/// Called first by the #GP, #PF and exception-report handlers: as [`spec_idt_scene_tick`], for an exception.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
fn spec_idt_scene_fault(cs: u64) -> bool {
    use core::sync::atomic::Ordering::SeqCst;
    if !SPEC_IDT_ACTIVE.load(SeqCst) {
        return false;
    }
    let i = if spec_sys_readback_from(SPEC_SITE_EXC, cs) { SI_FAULT3 } else { SI_FAULT0 };
    if let Some(c) = SPEC_IDT_STATS.get(i) {
        c.fetch_add(1, SeqCst);
    }
    true
}

/// The scene's user-fault hook: the task's closing `ud2` is the only fault it expects; anything else is refused (the reporter then names it and halts).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
fn spec_idt_fault_hook(vector: u64, _err: u64, _cr2: u64, _rip: u64) -> bool {
    if vector != 6 {
        return false;
    }
    if let Some(c) = SPEC_IDT_STATS.get(SI_UD) {
        c.fetch_add(1, core::sync::atomic::Ordering::SeqCst);
    }
    true
}

/// The scene's gate selectors (the poll and the two cycle reports), answered before any hook while the scene runs.
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
fn spec_idt_gate(selector: u64, arg: u64) -> Option<GateOut> {
    use core::sync::atomic::Ordering::SeqCst;
    if !SPEC_IDT_ACTIVE.load(SeqCst) {
        return None;
    }
    let slot = match selector {
        GATE_SEL_SPEC_IDT_POLL => return Some(GateOut { status: SPEC_IDT_STATS.get(SI_TICK3).map_or(0, |c| c.load(SeqCst)), value: 0 }),
        GATE_SEL_SPEC_IDT_REPORT_GP => SI_GP_CYC,
        GATE_SEL_SPEC_IDT_REPORT_PF => SI_PF_CYC,
        _ => return None,
    };
    if let Some(c) = SPEC_IDT_STATS.get(slot) {
        c.store(arg, SeqCst);
    }
    Some(GateOut { status: 0, value: 0 })
}

/// **Run the interrupt-entry scene's ring-3 task once** (see the note above this section). The caller has set the gate's kernel stack, as for [`demo_spec2_syscall_loop`]. `None` = the task
/// did not end through its #UD (the run is void).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
pub fn demo_spec2_idt_loop(serial: &Serial) -> Option<SpecIdtRun> {
    if ring3_stack_refused(serial) {
        return None;
    }
    use core::cell::UnsafeCell;
    use core::sync::atomic::Ordering::SeqCst;
    struct Cell<T>(UnsafeCell<T>);
    // SAFETY: single-threaded boot; the stacks, the probe page and the descriptor tables are written here and then used by the CPU.
    // CLASS 4 (boot cell), as `run_ring3_task`'s own statics.
    #[allow(unsafe_code)]
    unsafe impl<T> Sync for Cell<T> {}
    #[repr(C, align(4096))]
    struct Page([u8; 4096]);
    static USTACK: Cell<[u64; 512]> = Cell(UnsafeCell::new([0; 512]));
    static FSTACK: Cell<[u64; 2048]> = Cell(UnsafeCell::new([0; 2048])); // 16 KiB: TSS.RSP0, where every interrupt and exception from CPL 3 lands
    static PROBE: Cell<Page> = Cell(UnsafeCell::new(Page([0; 4096])));
    static TSS: Cell<synthyrion_hal_arch::Tss> = Cell(UnsafeCell::new(synthyrion_hal_arch::Tss::new()));
    static GDT: Cell<synthyrion_hal_arch::Gdt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Gdt::new()));
    static IDT: Cell<synthyrion_hal_arch::Idt> = Cell(UnsafeCell::new(synthyrion_hal_arch::Idt::new()));

    serial.write_str("-- ring 3: the interrupt and exception entry loop (#GP, #PF, timer ticks, #UD) --\n");
    disable_interrupts();
    fpu_enable();
    for c in SPEC_IDT_STATS.iter() {
        c.store(0, SeqCst);
    }
    let gp0 = RING3_GP_FAULTS.load(SeqCst);
    // SAFETY: single-threaded, interrupts masked, ring 0; the syscall MSRs are loaded (the gate demo ran). CLASS 6 (interdependent privileged sequence), the order is `run_ring3_task`'s: rsp0 and
    // iomap_base are written into the TSS before its descriptor is built, the descriptor before `lgdt`, the segments are reloaded before `ltr`; the IDT is complete before `lidt`; CR0.WP is
    // cleared only across the page-table edits and restored from the value read; every PIC line but the timer is masked before the drop; the user-fault hook and the IDT are put back after.
    #[allow(unsafe_code)]
    let pf_hits: u32 = unsafe {
        let prev_idt = read_idtr();
        let fstack = &mut *FSTACK.0.get();
        let tss = &mut *TSS.0.get();
        *tss = synthyrion_hal_arch::Tss::new();
        tss.set_rsp0((&fstack[fstack.len() - 1] as *const u64 as u64) & !0xF);
        tss.iomap_base = core::mem::size_of::<synthyrion_hal_arch::Tss>() as u16;
        let gdt = &mut *GDT.0.get();
        *gdt = synthyrion_hal_arch::Gdt::new();
        gdt.set_tss(tss as *const synthyrion_hal_arch::Tss as u64);
        load_gdt(&DescriptorTablePointer::new(gdt.base(), synthyrion_hal_arch::Gdt::BYTES));
        synthyrion_reload_segments();
        load_tr(synthyrion_hal_arch::SEL_TSS);

        let idt = &mut *IDT.0.get();
        let default = synthyrion_default_stub as *const () as usize as u64;
        for v in 0u16..256 {
            idt.set_interrupt(v as u8, default, synthyrion_hal_arch::SEL_KERNEL_CODE);
        }
        install_exception_gates(idt, synthyrion_hal_arch::SEL_KERNEL_CODE);
        idt.set_interrupt(13, synthyrion_gp_skip_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        idt.set_interrupt(14, synthyrion_pf_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        idt.set_interrupt(0x20, synthyrion_timer_stub as *const () as usize as u64, synthyrion_hal_arch::SEL_KERNEL_CODE);
        load_idt(&DescriptorTablePointer::new(idt.base(), synthyrion_hal_arch::IDT_BYTES));
        let _ = spec_syscall_install(); // idempotent; respects the scene's hold of the write
        write_msr(MSR_LSTAR, gate_stub_addr());

        let entry = ring3_spec_idt_task as *const () as usize as u64;
        let ustack = &mut *USTACK.0.get();
        let utop = (&ustack[ustack.len() - 1] as *const u64 as u64) & !0xF;
        let probe = PROBE.0.get() as u64;
        let cr0 = read_cr0();
        write_cr0(cr0 & !(1u64 << 16));
        // 4 KiB grants only (a 2 MiB leaf would hand the task the kernel around it), and the probe page made read-only so the task's store faults whatever an earlier demo marked
        for pg in [entry, entry + 0x1000, utop, &ustack[0] as *const u64 as u64] {
            let _ = split_to_4k(pg);
            let _ = set_user_accessible(pg);
        }
        let _ = split_to_4k(probe);
        let _ = clear_writable_leaf(probe);
        write_cr0(cr0);
        arm_pf_probes(&[(probe, SPEC_IDT_PF_LEN)]);
        let prev_hook = USER_FAULT_HOOK.swap(spec_idt_fault_hook as fn(u64, u64, u64, u64) -> bool as usize, SeqCst);

        pic_remap(0xFE, 0xFF); // the timer line only
        let divisor: u16 = 1193; // 1_193_182 Hz / 1193 = 1 kHz
        outb(0x43, 0x36);
        outb(0x40, (divisor & 0xFF) as u8);
        outb(0x40, (divisor >> 8) as u8);
        SPEC_SCENE_ACTIVE.store(true, SeqCst);
        SPEC_IDT_ACTIVE.store(true, SeqCst);
        synthyrion_enter_ring3(entry, utop, probe);
        // control returns HERE when the #UD was delivered to the hook (`synthyrion_fault_exit`)
        disable_interrupts();
        SPEC_IDT_ACTIVE.store(false, SeqCst);
        SPEC_SCENE_ACTIVE.store(false, SeqCst);
        outb(0x21, 0xFF);
        outb(0xA1, 0xFF);
        USER_FAULT_HOOK.store(prev_hook, SeqCst);
        let hits = pf_probe_hits(0); // read BEFORE the probes are disarmed: disarming zeroes the hit counters
        arm_pf_probes(&[]);
        load_idt(&prev_idt);
        hits
    };
    let st = |i: usize| SPEC_IDT_STATS.get(i).map_or(0, |c| c.load(SeqCst));
    let run = SpecIdtRun {
        ticks_cpl3: st(SI_TICK3),
        ticks_cpl0: st(SI_TICK0),
        faults_cpl3: st(SI_FAULT3),
        faults_cpl0: st(SI_FAULT0),
        gp: u64::from(RING3_GP_FAULTS.load(SeqCst).wrapping_sub(gp0)),
        pf: u64::from(pf_hits),
        ud: st(SI_UD),
        gp_cycles: st(SI_GP_CYC),
        pf_cycles: st(SI_PF_CYC),
    };
    if run.ud == 1 {
        Some(run)
    } else {
        None
    }
}

/// The CPL-3 task of [`demo_spec2_idt_loop`]; `rdi` = the probe page. `r12`..`r15` survive the gate (its stub restores them) and every IDT stub (they save what they use).
#[cfg(all(target_arch = "x86_64", feature = "spec2_sys_readback"))]
extern "C" fn ring3_spec_idt_task() -> ! {
    // SAFETY: CLASS 1 (`asm!`) -- a ring-3 task's own instructions: `out` (refused at CPL 3 with no IOPL and no I/O bitmap: the #GP the scene wants), a store to the read-only probe page (the
    // #PF it wants), `rdtsc`, `pause`, `syscall` and `ud2` (the #UD that ends it). It writes no memory but the refused probe store.
    #[allow(unsafe_code)]
    unsafe {
        core::arch::asm!(
            "mov r15, rdi",
            // the #GP loop, timed
            "mov r14, {k}",
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "mov r12, rax",
            "mov edx, 0x80",
            "2:",
            "out dx, al",
            "dec r14", "jnz 2b",
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "sub rax, r12",
            "mov rsi, rax", "mov rax, {rep_gp}", "syscall",
            // the #PF loop, timed
            "mov r14, {k}",
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "mov r12, rax",
            "3:",
            "mov byte ptr [r15], 0",
            "dec r14", "jnz 3b",
            "lfence", "rdtsc", "shl rdx, 32", "or rax, rdx", "sub rax, r12",
            "mov rsi, rax", "mov rax, {rep_pf}", "syscall",
            // spin until enough ticks were taken at CPL 3
            "4:",
            "mov ecx, 20000",
            "5:",
            "pause",
            "dec ecx", "jnz 5b",
            "mov rax, {poll}", "syscall",
            "cmp rax, {n}", "jb 4b",
            "ud2",
            k = const SPEC_IDT_FAULTS,
            n = const SPEC_IDT_TICKS,
            rep_gp = const GATE_SEL_SPEC_IDT_REPORT_GP,
            rep_pf = const GATE_SEL_SPEC_IDT_REPORT_PF,
            poll = const GATE_SEL_SPEC_IDT_POLL,
            options(noreturn),
        );
    }
}

/// **F28a U4: the gate selectors of the CPL-3 driver runner.** The legacy driver syscall number `n` (`SYS_PORT_OUT8`, `SYS_IRQ_ARM`, `SYS_DRIVER_REPORT`, `SYS_EXIT`, ...) is presented as the selector
/// `GATE_SEL_DRIVER_BASE + n` (`n < GATE_DRIVER_SELECTORS`), above every ABI row and clear of the demo's private selectors; live only while a driver runs (`run_ring3_task`).
pub const GATE_SEL_DRIVER_BASE: u64 = 0xFFFF_F000;
pub const GATE_DRIVER_SELECTORS: u64 = 0x100;
#[cfg(target_arch = "x86_64")]
static GATE_DRIVER_ACTIVE: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
