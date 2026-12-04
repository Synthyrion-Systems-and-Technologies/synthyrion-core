// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — syscall ABI.
//!
//! The stable, C-compatible boundary between userspace and the microkernel. Every syscall names a
//! capability for the object it acts on — there are no ambient-authority calls, so the ABI itself
//! encodes the capability model. This crate is pure types (no logic, no I/O), `no_std` +
//! `#![forbid(unsafe_code)]`, so both the kernel and userspace can depend on one source of truth.
//!
//! # Two request types, and why the old one was not deleted
//!
//! [`Request`] carries a bare [`synthyrion_caps::Cap`]. Its checker, [`authorize`], compares that cap's rights
//! field against [`required_rights`] — and `Cap::new` is a public `const fn`, so **any caller can mint the
//! cap that check demands.** A userspace task calling `Send` on an endpoint it was never granted simply
//! writes `Cap::new(Endpoint, victim, WRITE)` into the request. `authorize` returns `Ok`.
//!
//! That is not a bug in `authorize`; it is `authorize` doing exactly what it says while its NAME promises
//! more. It is a **rights-containment predicate** — a pure function of `(syscall, rights)` with no secret
//! and no authority in scope. It cannot be made unforgeable in place: there is nothing for it to verify
//! against, and adding a secret parameter would change it into a different function. So it is kept,
//! exactly as it was, and **re-described** as the predicate it is; its tier-4 proof still holds, because
//! what that proof asserts (containment) is true.
//!
//! [`SealedRequest`] is the superseding shape: the same operation and args, but carrying an
//! [`synthyrion_capauth::SealedCap`] that the kernel's [`CapAuthority`](synthyrion_capauth::CapAuthority) must
//! **verify before any field is trusted**. [`authorize_sealed`] is the gate; it performs the authenticity
//! check first and the containment check second — the canonical ordering used by `synthyrion_fs::authorize`
//! and `synthyrion_socket::authorize`. It is also the only one of the two that can refuse a **revoked**
//! capability, because the revocation test lives inside `verify`.
//!
//! Both are exported. [`Request`] remains as the userspace ABI wire SHAPE — inert data that grants
//! nothing on its own — but [`authorize`] is now **`#[deprecated]`**: it is the forgeable authority check
//! the integrity audit (§25.76) named, and marking it deprecated makes every remaining call a
//! compile-time warning so the only path that GRANTS AUTHORITY is [`authorize_sealed`]. The deliberate
//! legacy exercises (the tier-4 containment proof, the pinned-forgery assertion) carry an explicit
//! `#[allow(deprecated)]` naming why. `SealedRequest`/`authorize_sealed` are what a kernel dispatcher
//! must call.
#![no_std]
#![forbid(unsafe_code)]

pub mod def;

use synthyrion_capauth::SealedCap;
use synthyrion_caps::{Cap, Rights};

/// Syscall selector numbers — stable once shipped (append-only).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Syscall {
    Yield = 0,
    Send = 1,      // IPC to an endpoint cap
    Recv = 2,      // block on an endpoint cap
    MapMemory = 3, // map a memory cap into this address space
    Unmap = 4,
    VaultOp = 5,   // request a Key-Vault operation (sign/decrypt) — never key extraction
    Exit = 6,
}

/// A decoded syscall request carrying a bare, **unauthenticated** [`Cap`].
///
/// Checked by [`authorize`], which tests rights containment only. See the crate docs: the cap in this
/// struct is caller-supplied and caller-constructible, so a `Request` that passes `authorize` proves the
/// caller asked for rights the syscall needs — not that it holds them. Use [`SealedRequest`] where the
/// answer must bind a hostile caller.
#[derive(Clone, Copy, Debug)]
pub struct Request {
    pub call: Syscall,
    pub cap: Cap,
    pub args: [u64; 4],
}

/// A decoded syscall request carrying an **unforgeable** [`SealedCap`] — the superseding shape.
///
/// Identical in operation and args to [`Request`]; the difference is the capability type, and therefore
/// what the checker can prove. Gate it with [`authorize_sealed`].
#[derive(Clone, Copy, Debug)]
pub struct SealedRequest {
    pub call: Syscall,
    pub cap: SealedCap,
    pub args: [u64; 4],
}

impl SealedRequest {
    /// The object this request names — what a dispatcher checks against the operation's target to rule
    /// out a confused deputy.
    pub fn object(&self) -> u64 {
        self.cap.object()
    }
}

/// Uniform syscall result. `Denied` is returned whenever the presented capability lacks the required
/// rights — the single, auditable failure mode for authority violations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SysResult {
    Ok(u64),
    Denied,
    Invalid,
    WouldBlock,
    /// **A MESSAGE THIS TASK SENT CAME BACK UNDELIVERED** (owner ruling RECOMMENDATIONS-ACCEPTED-1, BOUNCE;
    /// lane KERNEL-NEXT, 2026-10-09): its receiver exited (or its box was disposed) with the message still
    /// queued, so the payload is returned to the sender through the sender's own `Recv`, in queue order,
    /// instead of being discarded while the sender holds an `Ok` for it. Distinct from `Ok` on purpose: a
    /// bounced payload is never mistaken for a message someone sent this task.
    Bounced(u64),
}

/// The rights a given syscall requires — the kernel checks the presented cap against this before acting.
pub const fn required_rights(call: Syscall) -> Rights {
    match call {
        Syscall::Send => Rights::WRITE,
        Syscall::Recv => Rights::READ,
        Syscall::MapMemory => Rights::MAP,
        Syscall::Unmap => Rights::MAP,
        Syscall::VaultOp => Rights::SIGN, // decrypt path adds DECRYPT at the call site
        Syscall::Yield | Syscall::Exit => Rights::EMPTY,
    }
}

/// **Rights-containment predicate** — does the presented cap's rights field contain what this syscall
/// requires?
///
/// This is NOT an authority check, and the previous doc comment ("Reference authority check … the kernel
/// calls exactly this") overstated it. `Cap::new` is public, so the cap in a [`Request`] is whatever the
/// caller chose to put there; this function's `Ok` means "the request is well-formed for this syscall",
/// never "the caller holds this authority". Kept unchanged — its tier-4 containment proof is sound and
/// nothing that depends on it is broken — but **superseded by [`authorize_sealed`]** anywhere the answer
/// has to bind a hostile caller.
///
/// **DEPRECATED as an authority check (§25.76 integrity audit).** It cannot bind a hostile caller — a
/// task mints `Cap::new(Endpoint, victim, WRITE)` and this returns `Ok` — so it must not be the gate for
/// any authority decision. The attribute forces every remaining use to be an explicit, reviewed
/// `#[allow(deprecated)]` (the containment proof and the pinned-forgery assertion legitimately are);
/// production authority goes through [`authorize_sealed`], which verifies before it trusts.
#[deprecated(
    since = "0.0.1",
    note = "forgeable: a caller-minted Cap passes this. Use authorize_sealed for any authority decision; \
            this remains only as a rights-containment predicate behind an explicit #[allow(deprecated)]."
)]
pub fn authorize(req: &Request) -> SysResult {
    if req.cap.allows(required_rights(req.call)) {
        SysResult::Ok(0)
    } else {
        SysResult::Denied
    }
}

/// **THE AUTHORITY GATE.** Authenticity first, rights second.
///
/// Returns `Ok(0)` only if the presented [`SealedCap`]:
///   1. **verifies** under `authority` — minted by this kernel, no MAC-committed field edited, and **not
///      revoked**; and
///   2. carries at least [`required_rights`] for the operation.
///
/// The ordering is deliberate and matches `synthyrion_fs::authorize` / `synthyrion_socket::authorize`: no field of a
/// capability is believed until the capability itself is known to be genuine. Checking rights first would
/// not be *wrong* here (both must hold), but it makes the failure mode of a forged cap depend on which
/// rights the forger happened to request, and it invites the field check to be read as the gate — which is
/// precisely how [`authorize`] came to be called an authority check.
///
/// Every failure collapses to a single [`SysResult::Denied`]: a caller must not be able to distinguish
/// "forged" from "revoked" from "insufficient rights" by the return value, because that distinction is an
/// oracle over the kernel's capability state.
pub fn authorize_sealed(authority: &impl synthyrion_capauth::CapVerifier, req: &SealedRequest) -> SysResult {
    if !authority.verify_cap(&req.cap) {
        return SysResult::Denied; // forged, edited, foreign-authority, or revoked
    }
    if req.cap.allows(required_rights(req.call)) {
        SysResult::Ok(0)
    } else {
        SysResult::Denied
    }
}

#[cfg(test)]
mod tests {
    // These deliberately exercise the deprecated rights-containment predicate `authorize` to pin its
    // behaviour; they are not authority decisions. See the crate docs and `forgery_proofs.rs`.
    #![allow(deprecated)]
    use super::*;
    use synthyrion_caps::ObjKind;

    #[test]
    fn send_needs_write() {
        let read_only = Cap::new(ObjKind::Endpoint, 3, Rights::READ);
        let req = Request { call: Syscall::Send, cap: read_only, args: [0; 4] };
        assert_eq!(authorize(&req), SysResult::Denied);

        let writable = Cap::new(ObjKind::Endpoint, 3, Rights::WRITE);
        let req2 = Request { call: Syscall::Send, cap: writable, args: [0; 4] };
        assert_eq!(authorize(&req2), SysResult::Ok(0));
    }

    #[test]
    fn yield_needs_nothing() {
        let empty = Cap::new(ObjKind::Task, 0, Rights::EMPTY);
        let req = Request { call: Syscall::Yield, cap: empty, args: [0; 4] };
        assert_eq!(authorize(&req), SysResult::Ok(0));
    }
}
