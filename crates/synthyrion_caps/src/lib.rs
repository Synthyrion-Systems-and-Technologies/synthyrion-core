// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — capability tokens.
//!
//! The OS is **capability-native** (build plan): authority is a value you hold, not an ambient right the
//! kernel looks up by identity. A [`Cap`] bundles a target object id with the exact [`Rights`] the holder
//! may exercise. Capabilities can only be *narrowed* ([`Cap::attenuate`]), never widened — the core of
//! least-privilege and of "a fully compromised guest can request operations but never escalate them."
//! This is the same principle as the Key Vault enclave's API-only surface.
//!
//! # A `Cap` is NOT unforgeable, and nothing in this crate makes it so
//!
//! This doc used to call a `Cap` "an unforgeable handle". It is not one, and saying so was the more
//! dangerous half of the bug: [`Cap::new`] is a public `const fn` with no secret, no authority argument
//! and no check, so *any* code in the workspace can write `Cap::new(ObjKind::Endpoint, victim_id,
//! Rights::READ | Rights::WRITE)` and hand it to a manager that trusts the fields. Attenuation being
//! monotone is true and proven, but it only bounds what a cap can become — never what it can start as.
//!
//! Unforgeability lives one crate up, in `synthyrion_capauth`: a `CapAuthority` holds a secret and HMAC-seals
//! `(kind, object, max_rights)` into a `SealedCap`, and *that* is the value a manager may trust without
//! knowing where it came from. Anything holding a bare `Cap` is trusting its caller. Treat this type as
//! the rights *algebra* — correct, total, and unauthenticated.
//!
//! `no_std` + `#![forbid(unsafe_code)]`: a security primitive with zero unsafe and no allocator, so it is
//! usable from the microkernel, drivers, and the WASM sandbox alike.
#![no_std]
#![forbid(unsafe_code)]

bitflags_lite! {
    /// The operations a capability authorises. Attenuation can only clear bits, never set them.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Rights: u32 {
        const READ    = 1 << 0;
        const WRITE   = 1 << 1;
        const EXECUTE = 1 << 2;
        const MAP     = 1 << 3;  // map into an address space
        const GRANT   = 1 << 4;  // may pass (a subset of) this cap to another holder
        const SIGN    = 1 << 5;  // request a Key-Vault signing op (never key extraction)
        const DECRYPT = 1 << 6;  // request a Key-Vault decrypt op
    }
}

/// Object domains the kernel distinguishes (drivers, memory, the vault, IPC endpoints …).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjKind {
    Memory,
    Endpoint,
    Device,
    Vault,
    Task,
    /// A notification object (signal / wait). Distinct from `Endpoint`: a capability to send messages to a task is not a capability to signal.
    Notification,
}

/// An authority handle: *what* object, and *exactly* which rights over it.
///
/// Unauthenticated — see the crate docs. A `Cap` is only as trustworthy as the code that constructed it;
/// wrap it in an `synthyrion_capauth::SealedCap` before it crosses a trust boundary.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cap {
    kind: ObjKind,
    object: u64,
    rights: Rights,
}

impl Cap {
    /// Mint a capability.
    ///
    /// **This is not privileged and this crate cannot make it so.** It is a public `const fn`: any caller
    /// can mint any rights over any object id. The privileged minter is `synthyrion_capauth::CapAuthority`,
    /// which holds a secret; use this constructor only on the manager side of that boundary, or for a cap
    /// that never leaves the code that made it.
    pub const fn new(kind: ObjKind, object: u64, rights: Rights) -> Self {
        Self { kind, object, rights }
    }

    pub fn kind(&self) -> ObjKind {
        self.kind
    }
    pub fn object(&self) -> u64 {
        self.object
    }
    pub fn rights(&self) -> Rights {
        self.rights
    }

    /// True iff every requested right is present. All access checks funnel through this.
    pub fn allows(&self, requested: Rights) -> bool {
        self.rights.contains(requested)
    }

    /// Derive a strictly-weaker capability for the same object. The result can never hold a right the
    /// parent lacked — monotone attenuation is the whole security argument, so it is enforced here by
    /// intersection rather than trusted to the caller.
    pub fn attenuate(&self, keep: Rights) -> Self {
        Self { kind: self.kind, object: self.object, rights: self.rights.intersection(keep) }
    }
}

/// A minimal, dependency-free bitflags so this crate pulls in nothing (build plan: prefer first-party
/// over libraries where the surface is small). Generates a `struct` of `$int` with the listed flags plus
/// `contains`/`intersection`/`union` — enough for capability rights.
#[macro_export]
macro_rules! bitflags_lite {
    (
        $(#[$m:meta])*
        $vis:vis struct $Name:ident : $int:ty {
            $(const $Flag:ident = $val:expr;)*
        }
    ) => {
        $(#[$m])*
        $vis struct $Name { bits: $int }
        impl $Name {
            $( pub const $Flag: $Name = $Name { bits: $val }; )*
            pub const EMPTY: $Name = $Name { bits: 0 };
            /// Every bit any declared flag occupies. The mask that makes `from_bits_truncate` honest.
            pub const ALL: $Name = $Name { bits: 0 $(| $val)* };
            #[inline] pub const fn bits(&self) -> $int { self.bits }
            /// Build from a raw integer, **discarding every bit no flag claims**.
            ///
            /// This used to be `Self { bits: b }` — the name promised a truncation the body never
            /// performed, so a raw value carrying undeclared bits was admitted verbatim and survived
            /// `intersection`/`union` into a live [`Cap`]. That is a latent privilege escalation rather
            /// than cosmetic: the day a new right is declared on a previously-undeclared bit, every
            /// capability that had been carrying that bit silently acquires the new right, and no code
            /// path anywhere would report the widening — attenuation only ever *clears* bits, so the
            /// monotonicity argument is vacuously satisfied while authority appears out of nowhere.
            #[inline] pub const fn from_bits_truncate(b: $int) -> Self {
                Self { bits: b & Self::ALL.bits }
            }
            #[inline] pub const fn contains(&self, other: Self) -> bool {
                (self.bits & other.bits) == other.bits
            }
            #[inline] pub const fn intersection(self, other: Self) -> Self {
                Self { bits: self.bits & other.bits }
            }
            #[inline] pub const fn union(self, other: Self) -> Self {
                Self { bits: self.bits | other.bits }
            }
        }
    };
}

/// The mutations a sealed store asks permission for (P1431: the "ungated siblings" of the capability
/// filesystem -- the in-memory VFS, the CoW block store and the block request queue -- each hold one gate
/// and consult it before EVERY mutation, so a neighbour holding `&mut` to the store cannot bypass the
/// confinement the capability layer enforces).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateOp {
    VfsCreate,
    VfsUnlink,
    VfsWrite,
    CowOverwrite,
    BlockWrite,
}

/// The authority check a store consults before a mutation. The implementation decides from the principal
/// it represents (the kernel binds one per task); a store built WITHOUT a gate is explicitly the
/// unprotected in-memory variant (`new`), and a store built `with_gate` has no mutator that skips it.
pub trait WriteGate {
    fn permit(&self, op: GateOp) -> bool;
}

/// A gate that allows everything (host tests, boot-time staging before any principal exists).
pub struct AllowAll;
impl WriteGate for AllowAll {
    fn permit(&self, _op: GateOp) -> bool {
        true
    }
}

/// A gate that refuses everything (a sealed / read-only mount, and the planted-defect control).
pub struct DenyAll;
impl WriteGate for DenyAll {
    fn permit(&self, _op: GateOp) -> bool {
        false
    }
}

/// A gate that permits exactly the operations for which the held capability carries WRITE.
pub struct RightsGate(pub Rights);
impl WriteGate for RightsGate {
    fn permit(&self, _op: GateOp) -> bool {
        self.0.contains(Rights::WRITE)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn attenuation_can_only_narrow() {
        let full = Cap::new(ObjKind::Device, 7, Rights::READ.union(Rights::WRITE).union(Rights::MAP));
        // ask to "keep" a right the parent never had (EXECUTE) — it must NOT appear.
        let child = full.attenuate(Rights::READ.union(Rights::EXECUTE));
        assert!(child.allows(Rights::READ));
        assert!(!child.allows(Rights::WRITE));
        assert!(!child.allows(Rights::EXECUTE), "attenuation must never widen authority");
    }

    #[test]
    fn allows_is_exact() {
        let c = Cap::new(ObjKind::Vault, 1, Rights::SIGN);
        assert!(c.allows(Rights::SIGN));
        assert!(!c.allows(Rights::DECRYPT));
        // a vault cap grants operations, never raw read of key memory:
        assert!(!c.allows(Rights::READ));
    }
}
