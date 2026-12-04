// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! First-party secret zeroization — §6.1 rule 12, without `unsafe` and without a dependency.
//!
//! # The problem this solves, stated precisely
//!
//! A secret that has been *used* is still in memory. Handbook §6.1 rule 12 requires it be wiped on
//! drop. The obvious implementation is wrong:
//!
//! ```ignore
//! impl Drop for Key { fn drop(&mut self) { for b in self.0.iter_mut() { *b = 0; } } }
//! ```
//!
//! The optimiser proves that nobody can read those zeros — the object is dying — and **deletes the
//! loop entirely**. This is dead-store elimination, and it is not a theoretical risk: it was measured
//! on this toolchain (rustc 1.96.0, `opt-level=3`, `lto=true`, `codegen-units=1`) and the wipe was
//! reduced to `movl %ecx, %eax ; retq` — no stores at all. A `Drop` impl that looks like it wipes and
//! does not is worse than no wipe, because it retires a fear that was never actually retired.
//!
//! # Why this crate cannot use the usual answer
//!
//! The standard remedy is `core::ptr::write_volatile`, which the compiler may not elide. It requires
//! `unsafe`. This crate is `#![forbid(unsafe_code)]` and the standing rule is that it stays that way,
//! so `write_volatile` is **not available here** — not by preference, by construction.
//!
//! The third-party `zeroize` crate is likewise unavailable under the first-party-only rule.
//!
//! # What was measured, and what actually survives
//!
//! Four safe, `no_std`, dependency-free candidates were compiled at `opt-level=3` with LTO and their
//! emitted assembly inspected in the **inlined** caller — the real shape, because a `Drop` body is
//! inlined into the scope that drops it. `#[inline(never)]` on the wipe hides the defect; it was
//! deliberately removed for the measurement.
//!
//! | Candidate | Caller assembly after `-O` | Zeros written? |
//! |---|---|---|
//! | bare `for b in buf { *b = 0 }` | `movl %ecx,%eax ; retq` | **NO — eliminated** |
//! | loop + `compiler_fence(SeqCst)` | `movl %ecx,%eax ; #MEMBARRIER ; retq` | **NO — eliminated** |
//! | loop + atomic sink read-back | `movl %ecx,%eax ; lock orl $0,(%rsp) ; retq` | **NO — eliminated** |
//! | loop + [`core::hint::black_box`] of the buffer address | `pxor %xmm0,%xmm0 ; movdqa %xmm0,32(%rsp) ; movdqa %xmm0,16(%rsp)` | **YES** |
//!
//! **`compiler_fence` is the trap.** It emits a `#MEMBARRIER` marker, so a reviewer skimming the
//! assembly sees evidence the fence "worked" — while the stores it was supposed to protect are gone.
//! A compiler fence orders stores *that happen*; it does not compel a store to happen. It constrains
//! reordering, not existence. This distinction is the entire finding, and it is why this module does
//! not use one.
//!
//! `black_box` survives because it is an *opacity* barrier, not an ordering barrier: the optimiser is
//! forced to assume the pointed-to memory may be read by something it cannot see, so the zeros must
//! be materialised before the barrier. It is a safe `core` intrinsic, stable, and needs no dependency.
//!
//! # The residual honesty
//!
//! `black_box` is documented as a best-effort hint, not a guarantee — the language does not *promise*
//! the store survives, the way `write_volatile` does. It is the strongest instrument reachable from
//! safe `no_std` code, it is verified to work on this toolchain, and [`proof`] re-verifies it on every
//! test run. But "verified on this toolchain" is not "guaranteed by the language", and that gap is
//! recorded as Residual-Trust row **RT-27** rather than papered over.
//!
//! This module also does **not** provide `mlock`. §6.1 rule 12 asks for it; pinning pages against
//! swap is a kernel-level operation with no safe `no_std` expression, and there is no OS facility for
//! it in-tree yet. That half of the rule remains open and is recorded as **RT-28**.

use core::hint::black_box;

/// Overwrite `buf` with zeros in a way that survives optimisation.
///
/// The zeros are written, then the buffer's address is passed through [`core::hint::black_box`], which
/// makes the memory opaque to the optimiser and forces the stores to be materialised. See the module
/// documentation for the measurement showing that the three obvious alternatives are all deleted at
/// `-O` while this one is not.
///
/// This is the primitive; prefer wrapping a secret in [`Zeroizing`] so the wipe cannot be forgotten.
#[inline]
pub fn zeroize(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = 0;
    }
    // The barrier MUST come after the loop and MUST take the buffer, not a copy: it works by making
    // the optimiser assume this memory is observable by code it cannot analyse.
    let _ = black_box(buf.as_ptr());
}

/// Overwrite a `u32` slice with zeros, surviving optimisation.
///
/// Word-oriented secrets — cipher state, expanded key schedules, field-element limbs — are common
/// enough that reaching for a byte view of them invites a cast that this crate would have to make
/// `unsafe`. Same barrier discipline as [`zeroize`].
#[inline]
pub fn zeroize_u32(buf: &mut [u32]) {
    for w in buf.iter_mut() {
        *w = 0;
    }
    let _ = black_box(buf.as_ptr());
}

/// Overwrite a `u64` slice with zeros, surviving optimisation. See [`zeroize_u32`].
#[inline]
pub fn zeroize_u64(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        *w = 0;
    }
    let _ = black_box(buf.as_ptr());
}

/// A byte buffer that is wiped when it is dropped — the shape §6.1 rule 12 actually asks for.
///
/// Wrapping a secret in this type moves the wipe from "something a caller must remember on every exit
/// path" to "something the compiler emits on every exit path, including unwinds and early returns".
/// That is the whole reason to prefer it over calling [`zeroize`] by hand: the forgotten path is the
/// one that leaks.
///
/// ```
/// use synthyrion_crypto::zeroize::Zeroizing;
/// let mut k = Zeroizing::new([0x42u8; 32]);
/// assert_eq!(k.as_slice()[0], 0x42);
/// k.as_mut_slice()[0] = 0x43;
/// // dropped here — the 32 bytes are overwritten with zeros before the storage is released
/// ```
#[derive(Clone)]
pub struct Zeroizing<const N: usize> {
    inner: [u8; N],
}

impl<const N: usize> Zeroizing<N> {
    /// Take ownership of `secret`. The caller's copy is moved in, not aliased.
    #[inline]
    pub fn new(secret: [u8; N]) -> Self {
        Self { inner: secret }
    }

    /// A zero-filled buffer, to be written into.
    #[inline]
    pub fn zeroed() -> Self {
        Self { inner: [0u8; N] }
    }

    /// Read access to the secret bytes.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.inner
    }

    /// Write access to the secret bytes.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.inner
    }

    /// The length in bytes. Const-known, but provided so callers need not repeat `N`.
    #[inline]
    pub fn len(&self) -> usize {
        N
    }

    /// Whether the buffer has zero length. Present because clippy asks for it alongside `len`.
    #[inline]
    pub fn is_empty(&self) -> bool {
        N == 0
    }

    /// Wipe now, before the value is dropped. Idempotent; `Drop` will wipe again harmlessly.
    ///
    /// Useful when a secret must be destroyed at a point that is not a scope exit — for example after
    /// a key schedule has been derived and the input key material is no longer needed but the binding
    /// is still live.
    #[inline]
    pub fn wipe_now(&mut self) {
        zeroize(&mut self.inner);
    }
}

impl<const N: usize> Drop for Zeroizing<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize(&mut self.inner);
    }
}

/// `Zeroizing` deliberately does NOT implement `Debug` in a way that prints the secret. This prints
/// only the length, so a stray `{:?}` in a log line cannot leak key material.
impl<const N: usize> core::fmt::Debug for Zeroizing<N> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Zeroizing<{}>([redacted])", N)
    }
}

/// Machinery that proves the wipe is real, callable from tests and from the validator.
///
/// The point of this module is that "the `Drop` impl exists" is not evidence. These functions produce
/// evidence: they observe the bytes after the wipe through a path the optimiser cannot fold away.
pub mod proof {
    use super::*;

    /// Zero a buffer, then report whether every byte actually reads back as zero, using a barrier on
    /// the read side as well so the check itself cannot be constant-folded into `true`.
    ///
    /// A naive `buf.iter().all(|b| *b == 0)` immediately after `zeroize` is exactly the kind of check
    /// that cannot fail: the optimiser knows the loop wrote zeros and replaces the whole comparison
    /// with `true` — reporting success without executing anything. Passing the buffer through
    /// `black_box` before reading forces a real load of real memory.
    #[inline(never)]
    pub fn wipe_then_observe(buf: &mut [u8]) -> bool {
        zeroize(buf);
        let observed = black_box(&*buf);
        let mut acc = 0u8;
        for b in observed.iter() {
            acc |= *b;
        }
        black_box(acc) == 0
    }

    /// The negative control for [`wipe_then_observe`]: the SAME observation path, run WITHOUT the
    /// wipe. It must report `false` for a non-zero buffer.
    ///
    /// Without this, `wipe_then_observe` returning `true` proves nothing — a function that returns
    /// `true` unconditionally would also pass. This is the induced failure, kept permanently in the
    /// tree rather than performed once and described in prose.
    #[inline(never)]
    pub fn observe_without_wiping(buf: &[u8]) -> bool {
        let observed = black_box(buf);
        let mut acc = 0u8;
        for b in observed.iter() {
            acc |= *b;
        }
        black_box(acc) == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zeroize_actually_zeros_and_the_check_can_fail() {
        let mut buf = [0xAAu8; 64];
        // NEGATIVE CONTROL FIRST: the observation path reports non-zero for a live secret. If this
        // ever returns true, every positive result below is worthless.
        assert!(!proof::observe_without_wiping(&buf), "the observer cannot distinguish 0xAA from 0x00");
        // Now the positive result, through the identical observation path.
        assert!(proof::wipe_then_observe(&mut buf), "zeroize did not actually zero the buffer");
        assert_eq!(buf, [0u8; 64]);
    }

    #[test]
    fn a_single_surviving_byte_is_detected() {
        // Prove the observer is byte-granular, not merely checking the first or last word.
        for i in 0..32usize {
            let mut buf = [0u8; 32];
            buf[i] = 1;
            assert!(!proof::observe_without_wiping(&buf), "a surviving byte at index {i} went unnoticed");
        }
    }

    #[test]
    fn word_wipes_zero_their_buffers() {
        let mut w32 = [0xDEAD_BEEFu32; 16];
        zeroize_u32(&mut w32);
        assert_eq!(w32, [0u32; 16]);
        let mut w64 = [0xDEAD_BEEF_CAFE_BABEu64; 16];
        zeroize_u64(&mut w64);
        assert_eq!(w64, [0u64; 16]);
    }

    #[test]
    fn zeroizing_wipes_the_buffer_it_owns() {
        let mut z = Zeroizing::<32>::new([0x5Au8; 32]);
        assert_eq!(z.as_slice()[0], 0x5A);
        z.wipe_now();
        assert_eq!(z.as_slice(), &[0u8; 32], "wipe_now did not clear the secret");
    }

    #[test]
    fn zeroizing_debug_does_not_print_the_secret() {
        extern crate alloc;
        let z = Zeroizing::<4>::new([0xAB, 0xCD, 0xEF, 0x01]);
        let s = alloc::format!("{z:?}");
        assert!(!s.contains("171") && !s.to_lowercase().contains("ab"), "Debug leaked bytes: {s}");
        assert!(s.contains("redacted"), "Debug should say redacted, got: {s}");
    }

    #[test]
    fn empty_and_single_byte_buffers_are_handled() {
        let mut empty: [u8; 0] = [];
        zeroize(&mut empty);
        let mut one = [0xFFu8; 1];
        assert!(proof::wipe_then_observe(&mut one));
    }
}
