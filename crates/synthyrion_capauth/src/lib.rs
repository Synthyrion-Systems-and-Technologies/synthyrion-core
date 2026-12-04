// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — authenticated (unforgeable) capabilities.
//!
//! The audit found that a plain [`synthyrion_caps::Cap`] is a value with a *public* constructor, so any code could
//! fabricate authority (`Cap::new(Endpoint, victims_socket, READ|WRITE)`) and a manager that trusted the
//! cap's fields would honor it. This crate closes that: a [`CapAuthority`] — held by the object's manager,
//! never by an AI or a guest — HMAC-seals a capability. A [`SealedCap`] carries a MAC over
//! `(kind, object, max_rights)`, so:
//!
//!   * you cannot fabricate one for an object/rights you were never granted (no secret, no valid MAC), and
//!   * you *can* still **attenuate** it downward without the secret (narrowing the live `rights` within the
//!     sealed `max_rights`), preserving the least-privilege algebra.
//!
//! Verification is constant-time. `no_std` + `alloc` (HMAC uses it), no unsafe.
//!
//! # Revocation — and why it lives here rather than in `synthyrion_caps`
//!
//! Until now nothing in this tree could *withdraw* authority. A capability, once minted, was valid for the
//! life of the authority: the only "revocation" available was [`SealedCap::attenuate`] to `Rights::EMPTY`,
//! which the **holder** performs on **its own copy**. That is not revocation — a holder who declines to
//! narrow its cap keeps every right it had, and a copy taken beforehand is untouched. The consequence was
//! concrete and was blocking work elsewhere: `synthyrion_rv`'s `SPEC_CAPABILITY_BEFORE_USE` monitor has a
//! `revoke` event that **no code in the workspace could ever emit**, so the monitor's `revoked` state was
//! unreachable and its use-after-revoke arm could not fire. A monitor whose violation state is unreachable
//! is an unfailable check — the defect class this project has found repeatedly.
//!
//! Revocation deliberately does **not** live in `synthyrion_caps`, and that is the correction to the earlier
//! reading that "`synthyrion_caps` has no revoke API" was the blocker:
//!
//!   * `synthyrion_caps::Cap` is an *unauthenticated algebra*. `Cap::new` is a public `const fn` with no secret,
//!     so anything "revoked" there is re-minted by the next line of caller code. A revocation primitive on
//!     `Cap` would be decorative — it could not bind anyone.
//!   * `Cap` is `Copy` **on purpose** (a `no_std` value passed by register through the microkernel), and
//!     copies are untrackable by construction. Any scheme relying on "the holder no longer has it" is
//!     unimplementable against a `Copy` type.
//!
//! [`CapAuthority`] has neither problem: it already holds the secret that makes a cap trustworthy, and it
//! is already consulted on **every** trusted use via [`CapAuthority::verify`]. So revocation is an
//! **epoch/generation** scheme, which keeps `Copy` intact:
//!
//!   * every mint stamps the authority's current [`CapAuthority::generation`] into the cap, and the MAC
//!     commits to it — so the generation cannot be edited by a holder;
//!   * [`CapAuthority::revoke_all`] bumps the generation;
//!   * `verify` rejects any cap whose generation is older than the current one.
//!
//! A revoked cap therefore still *exists* as a `Copy` value and still has its MAC — it simply stops
//! verifying. Authority is withdrawn without tracking a single copy. Per-object revocation
//! ([`CapAuthority::revoke_object`]) works the same way against a per-object epoch (keyed by the full object id), so
//! revoking one file's caps does not invalidate every other cap the manager ever minted.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
use alloc::collections::BTreeMap;

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_kcrypto::{ct_eq_mac, hmac_sha512};

/// The capability MAC — **HMAC-SHA-512 truncated to 32 bytes**, per the project crypto floor
/// (never weaker than SHA-512).
///
/// # This was `hmac_sha256` until 2026-08-05, and the scanner could not see it
///
/// `synthyrion_sast`'s `crypto-floor` rule matches on WORD boundaries, so the token `hmac_sha256` never
/// matched its `sha256` entry — the underscore joins them into one word. The MAC that makes a
/// `SealedCap` unforgeable, inside the trusted computing base, was therefore below the floor while
/// the check reported it clean. Found by reading this function while measuring the TCB, not by the
/// rule; the rule was widened in the same change so it can now fail here.
///
/// Truncation to 32 bytes keeps `SealedCap::mac` the same width, so no stored or transmitted layout
/// changes. It is the standard construction (what SHA-512/256 is) and leaves a 256-bit MAC tag —
/// far above any forgery concern — while the *primitive* now meets the floor. `keyvault`,
/// `measured_boot` and `synthyrion_memvault` each made this identical migration earlier and recorded why.
fn cap_mac(secret: &CapSecret, msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&hmac_sha512(secret.bytes(), msg)[..32]);
    out
}

/// The authority's HMAC key. **`Wide` is the key (CRYPTO-ROOT-CAP-512-1, 2026-11-17): 64 bytes = 512 bits, built by [`CapAuthority::new512`].** `Narrow` is the LEGACY 32-byte key of
/// [`CapAuthority::new`]: it is kept ONLY so the ~40 existing callers can move crate by crate without a flag day, and every `CapAuthority::new(` call in non-test code is counted against a frozen
/// per-file ceiling in `cryptofloor_gate.py` (`LEGACY_CAPKEY_BASELINE`) that can only shrink. A 32-byte secret is never widened here: a narrow key stays narrow until its caller supplies 64 bytes.
enum CapSecret {
    Narrow([u8; 32]),
    Wide([u8; 64]),
}

impl CapSecret {
    fn bytes(&self) -> &[u8] {
        match self {
            CapSecret::Narrow(k) => k,
            CapSecret::Wide(k) => k,
        }
    }
}

/// How many runtime-verification monitors an authority holds (one per slot, an object id maps to slot `id % 64`).
///
/// This used to size the revocation-epoch table too, and objects beyond 64 shared an epoch: revoking N also withdrew N + 64. That aliasing was
/// "safe" for confidentiality and wrong for liveness (SEL4-EQUIV, 2026-10-20), so the epochs are now keyed by the FULL object id
/// (`BTreeMap`, one entry per object `revoke_object` has been called on). The monitors stay at 64 and may still share: two objects sharing a
/// monitor merges two advisory traces and cannot withdraw anybody's authority.
pub const OBJECT_EPOCH_SLOTS: usize = 64;

/// The bytes a capability's MAC commits to: kind (1) + object (8) + max rights (4) + generation (4) + object epoch (4).
pub const SEAL_MSG_LEN: usize = 21;

/// The privileged minter for one object domain. Holds a secret; only it can seal a capability. Different
/// managers use different secrets, so a cap sealed by one is not honored by another.
///
/// Also holds the revocation epochs (see the crate docs): a global [`CapAuthority::generation`] and a
/// fixed per-object table. Both are committed to by every MAC, so a holder cannot roll either back.
pub struct CapAuthority {
    secret: CapSecret,
    /// Bumped by [`CapAuthority::revoke_all`]. Every cap minted before the bump stops verifying.
    generation: u32,
    /// Per-object epochs, bumped by [`CapAuthority::revoke_object`], KEYED BY THE FULL OBJECT ID (via `epoch_key`): revoking object N never touches
    /// object N + 64. An object that was never revoked has no entry (epoch 0), so the table grows only with the objects the PRIVILEGED `revoke_object`
    /// act is called on, never with ids a holder merely names. (It was a 64-slot array indexed by `object % 64`: revoking object N withdrew every
    /// capability of N + 64 as well, which made `revoke_object_caps(task 65)` kill task 1's capabilities.)
    object_epochs: BTreeMap<u64, u32>,
    /// One `capability_before_use` monitor per object slot. See the wiring section below for why this is
    /// per-slot rather than one per authority. Each is four integers with a `&'static` table — no alloc.
    monitors: [synthyrion_rv::embed::EmbeddedMonitor; OBJECT_EPOCH_SLOTS],
    /// Violations observed across all slots. Recorded, never raised.
    monitor_violations: u64,
}

/// Anything that can say whether a sealed capability is currently valid: this crate's [`CapAuthority`] (epochs in its own table) and a kernel's authority that keeps its epochs elsewhere.
/// `synthyrion_abi::authorize_sealed` takes this, so the one gate serves both.
pub trait CapVerifier {
    fn verify_cap(&self, cap: &SealedCap) -> bool;
}

impl CapVerifier for CapAuthority {
    fn verify_cap(&self, cap: &SealedCap) -> bool {
        self.verify(cap)
    }
}

// Redacted Debug — never print the minting secret.
impl core::fmt::Debug for CapAuthority {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("CapAuthority(<secret redacted>)")
    }
}

/// An HMAC-sealed capability: an [`synthyrion_caps`] authority you cannot forge and can only narrow.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SealedCap {
    kind: ObjKind,
    object: u64,
    /// The maximum rights the manager granted — what the MAC commits to.
    max_rights: Rights,
    /// The currently-exercised rights (within `max_rights`); attenuation lowers this without touching the MAC.
    rights: Rights,
    /// The authority's global generation at mint time. MAC-committed, so a holder cannot refresh it.
    generation: u32,
    /// The object's epoch at mint time. MAC-committed for the same reason.
    object_epoch: u32,
    mac: [u8; 32],
}

// Redacted Debug — never print the MAC.
//
// `SealedCap` used to `derive(Debug)`, which printed all thirty-two MAC bytes. The MAC *is* the
// capability: anything else in the struct is public metadata, and a holder of the MAC plus that metadata
// holds the authority. This crate is used from `synthyrion_rbac`, `synthyrion_appreg`, the kernel and eight others,
// and the tree logs liberally through `synthyrion_ktrace` and `synthyrion_auditbus` — a single `{:?}` on a cap in a
// warning path publishes an unforgeable admin token to every reader of the log, permanently, with the
// record looking like ordinary diagnostics. `CapAuthority` in this same file already redacts its secret
// for exactly this reason; the token deserved the same treatment and did not have it.
//
// The metadata is kept visible: without the MAC it authorises nothing, and it is what makes a debug line
// useful.
impl core::fmt::Debug for SealedCap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SealedCap")
            .field("kind", &self.kind)
            .field("object", &self.object)
            .field("max_rights", &self.max_rights)
            .field("rights", &self.rights)
            .field("mac", &"<redacted>")
            .finish()
    }
}

fn kind_byte(k: ObjKind) -> u8 {
    match k {
        ObjKind::Memory => 1,
        ObjKind::Endpoint => 2,
        ObjKind::Device => 3,
        ObjKind::Vault => 4,
        ObjKind::Task => 5,
        ObjKind::Notification => 6,
    }
}

/// Map an object id to its epoch slot. Objects beyond [`OBJECT_EPOCH_SLOTS`] share slots; see that
/// constant for why sharing is safe here.
fn epoch_slot(object: u64) -> usize {
    (object % OBJECT_EPOCH_SLOTS as u64) as usize
}

/// The key of an object's REVOCATION EPOCH: the object id itself, so two objects never share an epoch. (`epoch_slot` still maps ids onto the 64
/// advisory runtime-verification monitors, where sharing only merges two monitors' traces and cannot withdraw anyone's authority.)
fn epoch_key(object: u64) -> u64 {
    object
}

/// The bytes the MAC commits to.
///
/// Both epochs are included, and that inclusion is what makes revocation binding rather than advisory: a
/// holder cannot edit `generation`/`object_epoch` to a still-current value without producing a MAC it has
/// no secret to compute. They are appended **after** the original 13 bytes, so the committed encoding of
/// `(kind, object, max_rights)` is unchanged in layout.
fn seal_msg(kind: ObjKind, object: u64, max: Rights, generation: u32, object_epoch: u32) -> [u8; SEAL_MSG_LEN] {
    let mut m = [0u8; SEAL_MSG_LEN];
    m[0] = kind_byte(kind);
    m[1..9].copy_from_slice(&object.to_le_bytes());
    m[9..13].copy_from_slice(&max.bits().to_le_bytes());
    m[13..17].copy_from_slice(&generation.to_le_bytes());
    m[17..21].copy_from_slice(&object_epoch.to_le_bytes());
    m
}

impl CapAuthority {
    /// A new authority under a **512-bit** key (64 bytes). Production callers pass a key derived from the vault or a PRF over boot entropy (`keyvault`, HMAC-SHA-512), never a literal:
    /// `cryptofloor_gate.py` refuses a byte-string or repeated-byte-array key in non-test code. Tests may pass literals.
    pub fn new512(secret: [u8; 64]) -> Self {
        Self::with_secret_inner(CapSecret::Wide(secret))
    }

    /// **LEGACY 32-byte key.** Counted and ratcheted by the cryptofloor gate (shrink-only); migrate a caller by switching it to [`CapAuthority::new512`] with a 64-byte derived key.
    pub fn new(secret: [u8; 32]) -> Self {
        Self::with_secret_inner(CapSecret::Narrow(secret))
    }

    fn with_secret_inner(secret: CapSecret) -> Self {
        CapAuthority {
            secret,
            generation: 0,
            object_epochs: BTreeMap::new(),
            monitors: [synthyrion_rv::embed::EmbeddedMonitor::new(
                &synthyrion_rv::embed::SPEC_CAPABILITY_BEFORE_USE,
            ); OBJECT_EPOCH_SLOTS],
            monitor_violations: 0,
        }
    }

    /// The authority's current global revocation generation. Every cap minted from now on carries it.
    pub fn generation(&self) -> u32 {
        self.generation
    }

    /// The current epoch for one object.
    pub fn object_epoch(&self, object: u64) -> u32 {
        self.epoch_of(object)
    }

    /// **Revoke every capability this authority has ever minted.**
    ///
    /// Bumps the global generation, so every previously-minted cap — including copies already handed out,
    /// and including caps the holder never surrenders — stops verifying on its next use. Caps minted after
    /// this call carry the new generation and are unaffected.
    ///
    /// Returns the new generation. Saturates rather than wrapping: wrapping would make a very old cap
    /// become valid again after 2^32 revocations, which is the one failure direction that must not exist.
    /// At saturation the authority is permanently closed to pre-existing caps.
    ///
    /// **Emits `cap::REVOKE` to every object slot's monitor** — this is a global revocation, so every
    /// slot really does transition to `revoked`, and a later use of any pre-existing cap is a genuine
    /// use-after-revoke. `observe` is not `unwrap`ped: from `unchecked` there is no `revoke` transition
    /// (revoking authority nobody ever checked is not an ordering fault worth reporting), and this crate
    /// records rather than raises.
    pub fn revoke_all(&mut self) -> u32 {
        self.generation = self.generation.saturating_add(1);
        for slot in 0..OBJECT_EPOCH_SLOTS {
            if self.monitors[slot].state() == 1 {
                let _ = self.monitors[slot].observe(synthyrion_rv::embed::cap::REVOKE);
            }
        }
        self.generation
    }

    /// **Revoke every capability for one object**, leaving other objects' caps valid.
    ///
    /// The common case: withdrawing access to one file/socket/key without invalidating the manager's
    /// entire outstanding grant set. Saturates, for the same reason as [`CapAuthority::revoke_all`].
    ///
    /// Only the named object is revoked: epochs are keyed by the full object id, so N + 64 is untouched.
    ///
    /// **Emits `cap::REVOKE` to that object's slot monitor only**, so revoking one object cannot make a
    /// different object's later use look like a use-after-revoke.
    pub fn revoke_object(&mut self, object: u64) -> u32 {
        let slot = epoch_slot(object);
        let e = self.object_epochs.entry(epoch_key(object)).or_insert(0);
        *e = e.saturating_add(1);
        let now = *e;
        if self.monitors[slot].state() == 1 {
            let _ = self.monitors[slot].observe(synthyrion_rv::embed::cap::REVOKE);
        }
        now
    }

    /// The current epoch of one object: 0 until `revoke_object` is called on it.
    fn epoch_of(&self, object: u64) -> u32 {
        self.object_epochs.get(&epoch_key(object)).copied().unwrap_or(0)
    }

    /// Mint a sealed capability for `object` in domain `kind` with `rights` as the granted maximum.
    ///
    /// The cap is stamped with the authority's current global generation and the object's current epoch,
    /// both MAC-committed, so a later [`CapAuthority::revoke_all`] or [`CapAuthority::revoke_object`]
    /// invalidates it.
    pub fn mint(&self, kind: ObjKind, object: u64, rights: Rights) -> SealedCap {
        self.mint_at(kind, object, rights, self.epoch_of(object))
    }

    /// [`CapAuthority::mint`] with the object's epoch SUPPLIED by the caller instead of read from this authority's own table. For a kernel that keeps its revocation epochs in a table of its
    /// own (bounded, with reservation: `microkernel::epochs`), so that the mint, and the matching [`CapAuthority::verify_at`], contain no `BTreeMap` lookup and have a stated worst case.
    /// The epoch is MAC-committed exactly as before; the generation is still this authority's.
    pub fn mint_at(&self, kind: ObjKind, object: u64, rights: Rights, object_epoch: u32) -> SealedCap {
        let generation = self.generation;
        let mac = cap_mac(&self.secret, &seal_msg(kind, object, rights, generation, object_epoch));
        SealedCap { kind, object, max_rights: rights, rights, generation, object_epoch, mac }
    }

    /// Verify a sealed capability was minted by THIS authority, not tampered with, and **not revoked**.
    ///
    /// Three independent conditions, all required:
    ///   1. the MAC matches — not forged, and none of the committed fields (including both epochs) edited;
    ///   2. no rights amplification — the live `rights` must not exceed the committed `max_rights`;
    ///   3. **not revoked** — the cap's generation and object epoch must both still be current.
    ///
    /// Condition 3 is the revocation check. It is deliberately part of `verify` rather than a separate
    /// method a caller must remember to call: every existing trusted call site in the tree already calls
    /// `verify` before trusting a cap, so revocation becomes enforced at all of them at once instead of
    /// depending on 40-odd sites each adopting a new call.
    pub fn verify(&self, cap: &SealedCap) -> bool {
        self.verify_at(cap, self.epoch_of(cap.object))
    }

    /// [`CapAuthority::verify`] against an object epoch SUPPLIED by the caller (see [`CapAuthority::mint_at`]). Same three conditions; condition 3's object half compares with `current_object_epoch`.
    pub fn verify_at(&self, cap: &SealedCap, current_object_epoch: u32) -> bool {
        let expect = cap_mac(
            &self.secret,
            &seal_msg(cap.kind, cap.object, cap.max_rights, cap.generation, cap.object_epoch),
        );
        ct_eq_mac(&expect, &cap.mac)
            && cap.max_rights.contains(cap.rights)
            && cap.generation == self.generation
            && cap.object_epoch == current_object_epoch
    }

    /// Tell the object's slot monitor that a revocation of `object` happened (the monitor half of [`CapAuthority::revoke_object`], for a caller that keeps the epoch itself).
    pub fn note_revoked(&mut self, object: u64) {
        let slot = epoch_slot(object);
        if self.monitors[slot].state() == 1 {
            let _ = self.monitors[slot].observe(synthyrion_rv::embed::cap::REVOKE);
        }
    }

    // ── Runtime verification: SPEC_CAPABILITY_BEFORE_USE ─────────────────────────────────────────────
    //
    // The monitor is **per object slot**, not one per authority, for the same reason `synthyrion_driver` uses
    // one per driver: `revoked` is a TERMINAL state. A single shared monitor would be wedged by the first
    // revocation and would then report a violation for every subsequent legitimate use of every unrelated
    // object — a monitor that screams constantly is as useless as one that never fires.

    /// Observe a capability check, feeding [`SPEC_CAPABILITY_BEFORE_USE`](synthyrion_rv::embed::SPEC_CAPABILITY_BEFORE_USE).
    ///
    /// Returns the verification verdict, so this is a drop-in for [`CapAuthority::verify`] at a call site
    /// that wants the ordering monitored. `cap::CHECK` is emitted **only when the cap actually verifies** —
    /// emitting it for a failed check would move the monitor to `authorised` on the strength of a cap that
    /// was refused, which would let a subsequent `USE` look legal. A refused check emits nothing: the
    /// monitor stays where it was, so a `USE` that follows is still caught as use-without-check.
    pub fn verify_monitored(&mut self, cap: &SealedCap) -> bool {
        let ok = self.verify(cap);
        if ok {
            let slot = epoch_slot(cap.object);
            let _ = self.monitors[slot].observe(synthyrion_rv::embed::cap::CHECK);
        }
        ok
    }

    /// Observe a privileged operation performed under `cap`.
    ///
    /// Call this at the moment the operation is actually performed. If no successful check preceded it —
    /// or if the capability's object was revoked — the monitor records a violation, which is exactly the
    /// use-before-check and use-after-revoke property the spec exists to catch. The violation is
    /// **recorded, never raised**: this crate observes and reports, and halting is the caller's decision.
    pub fn note_use(&mut self, cap: &SealedCap) -> Result<u8, synthyrion_rv::Violation> {
        let slot = epoch_slot(cap.object);
        let r = self.monitors[slot].observe(synthyrion_rv::embed::cap::USE);
        if r.is_err() {
            self.monitor_violations = self.monitor_violations.saturating_add(1);
        }
        r
    }

    /// Total `capability_before_use` violations observed across all object slots.
    ///
    /// The number a supervisor reads. Non-zero means some path used authority it had not checked, or used
    /// a capability after its object was revoked.
    pub fn monitor_violations(&self) -> u64 {
        self.monitor_violations
    }

    /// The monitor state for one object slot: `0 = unchecked`, `1 = authorised`, `2 = revoked`.
    pub fn monitor_state(&self, object: u64) -> u8 {
        self.monitors[epoch_slot(object)].state()
    }

    /// Whether a cap has been revoked, *distinguished from* being forged or amplified.
    ///
    /// [`CapAuthority::verify`] deliberately collapses every failure into `false` so a caller cannot
    /// accidentally honour a bad cap. But a *monitor* needs the distinction: "this cap was revoked and
    /// then used" is a security event worth reporting, while "this cap was never valid" is a different
    /// one. Returns `true` only for a cap that is authentic under this authority's secret but stale.
    pub fn is_revoked(&self, cap: &SealedCap) -> bool {
        let expect = cap_mac(
            &self.secret,
            &seal_msg(cap.kind, cap.object, cap.max_rights, cap.generation, cap.object_epoch),
        );
        if !ct_eq_mac(&expect, &cap.mac) {
            return false; // forged or edited — not "revoked"
        }
        cap.generation != self.generation
            || cap.object_epoch != self.epoch_of(cap.object)
    }
}

impl SealedCap {
    /// **THE INERT FILLER** (F29: a fixed-size list of capabilities needs an element for the unused places). It is not a capability: it names no object and grants nothing, and it can
    /// NEVER verify, under any key, generation, epoch or MAC, because it breaks the containment rule `verify_at` requires beside the MAC (`max_rights.contains(rights)`: the maximum is
    /// EMPTY and the current rights are ALL). That conjunct does not depend on the key, so no secret and no forged MAC makes it pass. Nothing mints one: minting sets
    /// `rights = max_rights` and attenuation only narrows, so no real capability has this shape. The verify path itself is unchanged.
    #[cfg(not(feature = "plant_filler_contained"))]
    pub const FILLER: SealedCap = SealedCap { kind: ObjKind::Memory, object: 0, max_rights: Rights::EMPTY, rights: Rights::ALL, generation: 0, object_epoch: 0, mac: [0; 32] };
    /// PLANT (feature `plant_filler_contained`): the filler satisfies the containment rule, so the property that makes it inert is gone and the test that names it goes RED.
    #[cfg(feature = "plant_filler_contained")]
    pub const FILLER: SealedCap = SealedCap { kind: ObjKind::Memory, object: 0, max_rights: Rights::EMPTY, rights: Rights::EMPTY, generation: 0, object_epoch: 0, mac: [0; 32] };

    /// Whether this is a filler: its current rights are not within its maximum (the shape no real capability has, and the shape that can never verify).
    pub fn is_filler(&self) -> bool {
        !self.max_rights.contains(self.rights)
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

    /// The generation this cap was minted under. Stale relative to its authority ⇒ revoked.
    pub fn generation(&self) -> u32 {
        self.generation
    }

    /// The object epoch this cap was minted under. Stale relative to its authority ⇒ revoked.
    pub fn object_epoch(&self) -> u32 {
        self.object_epoch
    }

    /// True iff every requested right is present in the live rights.
    pub fn allows(&self, requested: Rights) -> bool {
        self.rights.contains(requested)
    }

    /// Narrow to a weaker capability for the same object — no secret needed, MAC unchanged. `attenuate`
    /// only clears bits, so the result can never exceed the sealed maximum.
    ///
    /// Both epochs carry through unchanged: attenuating a revoked cap must not launder it back into
    /// validity, and attenuating a live one must not strip its revocability.
    pub fn attenuate(&self, keep: Rights) -> SealedCap {
        SealedCap {
            kind: self.kind,
            object: self.object,
            max_rights: self.max_rights,
            rights: self.rights.intersection(keep),
            generation: self.generation,
            object_epoch: self.object_epoch,
            mac: self.mac,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn auth() -> CapAuthority {
        CapAuthority::new([0x5A; 32])
    }

    #[test]
    fn a_minted_cap_verifies_and_authorizes() {
        let a = auth();
        let cap = a.mint(ObjKind::Endpoint, 7, Rights::READ.union(Rights::WRITE));
        assert!(a.verify(&cap));
        assert!(cap.allows(Rights::WRITE));
        assert_eq!(cap.object(), 7);
    }

    #[test]
    fn a_cap_minted_under_a_foreign_secret_does_not_verify() {
        // the demonstrated forgery: an attacker fabricates a cap for a victim object. Without the manager's
        // secret it cannot produce a MAC the manager will accept.
        let manager = auth();
        let attacker = CapAuthority::new([0xEE; 32]);
        let forged = attacker.mint(ObjKind::Endpoint, 999, Rights::READ.union(Rights::WRITE));
        assert!(!manager.verify(&forged), "foreign-secret cap must be rejected");
    }

    #[test]
    fn attenuation_is_monotone_and_keeps_verifying() {
        let a = auth();
        let owner = a.mint(ObjKind::Endpoint, 7, Rights::READ.union(Rights::WRITE));
        let ro = owner.attenuate(Rights::READ);
        assert!(a.verify(&ro));
        assert!(ro.allows(Rights::READ));
        assert!(!ro.allows(Rights::WRITE)); // write dropped, cannot come back
        let still_ro = ro.attenuate(Rights::READ.union(Rights::WRITE));
        assert!(!still_ro.allows(Rights::WRITE)); // widening keep-set can't regain a lost right
    }

    // ── Revocation ───────────────────────────────────────────────────────────────────────────────────
    //
    // Each of these is written so it FAILS if the revocation check is removed from `verify`. The
    // no-fire direction is covered too: revoking one object must leave others alone, and revocation
    // must not retroactively invalidate caps minted afterwards.

    #[test]
    fn revoke_all_invalidates_an_outstanding_cap_including_a_copy_taken_earlier() {
        let mut a = auth();
        let cap = a.mint(ObjKind::Endpoint, 7, Rights::READ.union(Rights::WRITE));
        let stolen_copy = cap; // `SealedCap` is Copy — this is the case attenuation could never address
        assert!(a.verify(&cap), "precondition: valid before revocation");

        a.revoke_all();

        assert!(!a.verify(&cap), "the holder's cap must stop verifying after revoke_all");
        assert!(!a.verify(&stolen_copy), "a copy taken before revocation must ALSO stop verifying");
        assert!(a.is_revoked(&stolen_copy), "and it must be reported as revoked, not as forged");
    }

    #[test]
    fn a_cap_minted_after_revocation_is_valid() {
        // The no-fire direction: revocation must not be a permanent kill switch on the authority.
        let mut a = auth();
        let old = a.mint(ObjKind::Vault, 3, Rights::SIGN);
        a.revoke_all();
        let fresh = a.mint(ObjKind::Vault, 3, Rights::SIGN);
        assert!(!a.verify(&old), "the pre-revocation cap is dead");
        assert!(a.verify(&fresh), "a cap minted after the bump must be honoured");
    }

    #[test]
    fn revoke_object_is_scoped_to_that_object() {
        let mut a = auth();
        let file7 = a.mint(ObjKind::Memory, 7, Rights::READ);
        let file8 = a.mint(ObjKind::Memory, 8, Rights::READ);
        assert!(a.verify(&file7) && a.verify(&file8));

        a.revoke_object(7);

        assert!(!a.verify(&file7), "object 7's cap is revoked");
        assert!(a.verify(&file8), "object 8's cap must be untouched — this is what makes it per-object");
    }

    #[test]
    fn a_holder_cannot_refresh_its_own_generation() {
        // The whole point of MAC-committing the epochs. A holder who edits the generation back to the
        // current value has produced a cap whose MAC no longer matches, so it fails as a FORGERY.
        let mut a = auth();
        let cap = a.mint(ObjKind::Task, 1, Rights::WRITE);
        a.revoke_all();

        let mut forged = cap;
        forged.generation = a.generation(); // pretend to be freshly minted

        assert!(!a.verify(&forged), "hand-editing the generation must not restore validity");
        assert!(!a.is_revoked(&forged), "it is a forgery, not a stale cap — the MAC no longer matches");
    }

    #[test]
    fn attenuating_a_revoked_cap_does_not_launder_it() {
        let mut a = auth();
        let cap = a.mint(ObjKind::Endpoint, 2, Rights::READ.union(Rights::WRITE));
        a.revoke_all();
        let narrowed = cap.attenuate(Rights::READ);
        assert!(!a.verify(&narrowed), "narrowing a dead cap must not bring it back");
    }

    #[test]
    fn is_revoked_distinguishes_revoked_from_forged() {
        let mut a = auth();
        let attacker = CapAuthority::new([0xEE; 32]);
        let forged = attacker.mint(ObjKind::Endpoint, 999, Rights::WRITE);
        assert!(!a.is_revoked(&forged), "a foreign cap was never ours to revoke");

        let ours = a.mint(ObjKind::Endpoint, 999, Rights::WRITE);
        a.revoke_all();
        assert!(a.is_revoked(&ours), "ours-but-stale is precisely 'revoked'");
    }

    #[test]
    fn revocation_saturates_rather_than_wrapping() {
        // Wrapping would make an ancient cap valid again after 2^32 revocations. Saturation is the only
        // safe direction, and it is asserted rather than assumed.
        let mut a = auth();
        a.generation = u32::MAX;
        assert_eq!(a.revoke_all(), u32::MAX, "generation must saturate, never wrap to 0");

        // and the per-object epoch saturates too, for the same reason.
        let mut b = auth();
        b.object_epochs.insert(epoch_key(9), u32::MAX);
        assert_eq!(b.revoke_object(9), u32::MAX, "object epoch must saturate, never wrap to 0");
    }

    // ── The capability_before_use monitor: it must FIRE on a bad trace and stay SILENT on a good one ──

    #[test]
    fn seal_msg_len_is_what_seal_msg_returns() {
        assert_eq!(seal_msg(ObjKind::Memory, 1, Rights::READ, 0, 0).len(), SEAL_MSG_LEN);
    }

    #[test]
    fn monitor_stays_silent_on_a_clean_check_then_use_trace() {
        // The no-fire direction. This is the half that decides whether a firing test means anything.
        let mut a = auth();
        let cap = a.mint(ObjKind::Endpoint, 7, Rights::WRITE);
        for _ in 0..10 {
            assert!(a.verify_monitored(&cap), "cap is valid");
            assert!(a.note_use(&cap).is_ok(), "use after a successful check is permitted");
        }
        assert_eq!(a.monitor_violations(), 0, "a well-ordered trace must produce NO violations");
    }

    #[test]
    fn monitor_fires_on_use_without_a_check() {
        let mut a = auth();
        let cap = a.mint(ObjKind::Endpoint, 11, Rights::WRITE);
        // No verify_monitored() call: the operation is performed on unchecked authority.
        let r = a.note_use(&cap);
        assert!(r.is_err(), "use-before-check MUST be reported");
        assert_eq!(a.monitor_violations(), 1);
    }

    #[test]
    fn monitor_fires_on_use_after_revocation() {
        let mut a = auth();
        let cap = a.mint(ObjKind::Memory, 5, Rights::READ);
        assert!(a.verify_monitored(&cap));
        assert!(a.note_use(&cap).is_ok());
        assert_eq!(a.monitor_state(5), 1, "authorised");

        a.revoke_object(5);
        assert_eq!(a.monitor_state(5), 2, "revoked is terminal");

        let r = a.note_use(&cap);
        assert!(r.is_err(), "use-after-revoke MUST be reported");
        assert_eq!(a.monitor_violations(), 1);
    }

    #[test]
    fn a_refused_check_does_not_authorise_the_monitor() {
        // The subtle one. If verify_monitored emitted CHECK unconditionally, a cap that FAILED
        // verification would still drive the monitor to `authorised`, and the use that followed would
        // look legal. That would be an unfailable monitor wearing a passing test.
        let mut a = auth();
        let attacker = CapAuthority::new([0xEE; 32]);
        let forged = attacker.mint(ObjKind::Endpoint, 21, Rights::WRITE);

        assert!(!a.verify_monitored(&forged), "a foreign cap must not verify");
        assert_eq!(a.monitor_state(21), 0, "a REFUSED check must leave the monitor unchecked");
        assert!(a.note_use(&forged).is_err(), "so using it is still caught as use-without-check");
        assert_eq!(a.monitor_violations(), 1);
    }

    #[test]
    fn revoking_one_object_does_not_implicate_another() {
        // Guards the per-slot design: a shared monitor would make this fire spuriously.
        let mut a = auth();
        let seven = a.mint(ObjKind::Memory, 7, Rights::READ);
        let eight = a.mint(ObjKind::Memory, 8, Rights::READ);
        assert!(a.verify_monitored(&seven) && a.verify_monitored(&eight));

        a.revoke_object(7);

        assert!(a.verify_monitored(&eight), "object 8 is untouched");
        assert!(a.note_use(&eight).is_ok(), "and using it is NOT a violation");
        assert_eq!(a.monitor_violations(), 0, "revoking 7 must not implicate 8");
    }

    #[test]
    fn a_cap_for_one_object_cannot_be_replayed_onto_another() {
        let a = auth();
        let for7 = a.mint(ObjKind::Endpoint, 7, Rights::WRITE);
        // the MAC binds object 7; there is no public way to change `object` while keeping the MAC valid,
        // and a cap minted for a different object has a different MAC.
        let for8 = a.mint(ObjKind::Endpoint, 8, Rights::WRITE);
        assert_ne!(for7, for8);
        assert!(a.verify(&for7) && a.verify(&for8));
        assert_eq!(for7.object(), 7);
    }
}

/// **Words a [`SealedCap`] occupies when a kernel keeps it in a frame** (HEAP-1 stage 1a). Kind and maximum rights, object, current rights and generation, object epoch, then the 32-byte MAC
/// as four little-endian words.
pub const SEALED_CAP_WORDS: usize = 8;

/// The word code of an object kind (a closed set: [`kind_of_code`] is its inverse).
const fn kind_code(k: ObjKind) -> u64 {
    match k {
        ObjKind::Memory => 0,
        ObjKind::Endpoint => 1,
        ObjKind::Device => 2,
        ObjKind::Vault => 3,
        ObjKind::Task => 4,
        ObjKind::Notification => 5,
    }
}

fn kind_of_code(c: u64) -> Option<ObjKind> {
    match c {
        0 => Some(ObjKind::Memory),
        1 => Some(ObjKind::Endpoint),
        2 => Some(ObjKind::Device),
        3 => Some(ObjKind::Vault),
        4 => Some(ObjKind::Task),
        5 => Some(ObjKind::Notification),
        _ => None,
    }
}

/// A rights word that names only declared flags (an undeclared bit is a corrupt word, not a right).
fn rights_of_word(w: u64) -> Option<Rights> {
    if w > 0xFFFF_FFFF {
        return None;
    }
    let b = w as u32;
    let r = Rights::from_bits_truncate(b);
    if r.bits() == b {
        Some(r)
    } else {
        None
    }
}

/// Two word encodings are the same, word for word (a counted compare: the array `!=` is a library loop the WCET analyser cannot see).
fn same_words(a: &[u64; SEALED_CAP_WORDS], b: &[u64; SEALED_CAP_WORDS]) -> bool {
    let mut same = true;
    for i in 0usize..8 {
        let x = match a.get(i) {
            Some(v) => *v,
            None => 0,
        };
        let y = match b.get(i) {
            Some(v) => *v,
            None => 0,
        };
        if x != y {
            same = false;
        }
    }
    same
}
const _: () = assert!(SEALED_CAP_WORDS == 8, "same_words, to_words and from_words loop over the 8 words of a sealed capability (4 field words + 4 MAC words)");

impl SealedCap {
    /// **The capability as words**, for a kernel that keeps it in an object's frame. Nothing about the encoding is secret and nothing about it grants authority: the MAC travels with it, and
    /// [`SealedCap::from_words`] only rebuilds the value; [`CapAuthority::verify`] still decides, as for any capability that crossed a trust boundary.
    pub fn to_words(&self) -> [u64; SEALED_CAP_WORDS] {
        let mut out = [0u64; SEALED_CAP_WORDS];
        for i in 0usize..4 {
            let lo = i.saturating_mul(8);
            // little-endian: byte j of the word is MAC byte lo + j. Each byte enters at the top and the eight steps carry the first one down to bit 0.
            let mut v = 0u64;
            for j in 0usize..8 {
                if let Some(s) = self.mac.get(lo.saturating_add(j)) {
                    v = (v >> 8) | ((*s as u64) << 56);
                }
            }
            if let Some(slot) = out.get_mut(i.saturating_add(4)) {
                *slot = v;
            }
        }
        if let Some(s) = out.get_mut(0) {
            *s = kind_code(self.kind) | (u64::from(self.max_rights.bits()) << 8);
        }
        if let Some(s) = out.get_mut(1) {
            *s = self.object;
        }
        if let Some(s) = out.get_mut(2) {
            *s = u64::from(self.rights.bits()) | (u64::from(self.generation) << 32);
        }
        if let Some(s) = out.get_mut(3) {
            *s = u64::from(self.object_epoch);
        }
        out
    }

    /// **The capability a [`SealedCap::to_words`] encoding describes, or `None` for words that describe no capability**: an unknown kind, an undeclared rights bit, a word with bits outside
    /// its field, current rights beyond the maximum the MAC commits to (a widened right: refused HERE, not left for `verify`, which does not commit to current rights), or a MAC the
    /// encoding did not produce. The one shape with rights outside its maximum that IS accepted is the inert filler itself, word for word.
    ///
    /// Decoding never makes a capability verify: it rebuilds the fields and the MAC exactly as given, so a flipped MAC bit decodes to a capability that [`CapAuthority::verify`] refuses.
    pub fn from_words(w: &[u64; SEALED_CAP_WORDS]) -> Option<SealedCap> {
        let [w0, w1, w2, w3, _, _, _, _] = *w;
        let Some(kind) = kind_of_code(w0 & 0xFF) else { return None };
        let Some(max_rights) = rights_of_word(w0 >> 8) else { return None };
        let Some(rights) = rights_of_word(w2 & 0xFFFF_FFFF) else { return None };
        // the generation is the high half of word 2 (always a u32); the object epoch must fit a u32
        let generation = (w2 >> 32) as u32;
        if w3 > 0xFFFF_FFFF {
            return None;
        }
        let object_epoch = w3 as u32;
        let mut mac = [0u8; 32];
        for i in 0usize..4 {
            let lo = i.saturating_mul(8);
            let mut rest = match w.get(i.saturating_add(4)) {
                Some(word) => *word,
                None => 0,
            };
            // little-endian: MAC byte lo + j is byte j of the word
            for j in 0usize..8 {
                if let Some(d) = mac.get_mut(lo.saturating_add(j)) {
                    *d = (rest & 0xFF) as u8;
                }
                rest >>= 8;
            }
        }
        let cap = SealedCap { kind, object: w1, max_rights, rights, generation, object_epoch, mac };
        if cap.is_filler() && !same_words(&cap.to_words(), &SealedCap::FILLER.to_words()) {
            return None;
        }
        Some(cap)
    }
}
