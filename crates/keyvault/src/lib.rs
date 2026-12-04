// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — Key Vault enclave.
//!
//! The build plan's Key Vault Enclave is a hypervisor-isolated secret store: apps and malware get an **API
//! only** — "sign X", "decrypt Y" — *never an address*. "A fully compromised guest (root, kernel rootkit,
//! malicious driver) can request operations but can NEVER extract a key." This crate is that enclave's
//! **logic + boundary**: keys live inside [`Vault`], every operation *demands* an [`synthyrion_caps::Cap`]
//! (a demand, not a barrier — see "What is enforced" below), and —
//! crucially — **there is no API that returns key material.** The type system enforces the security property:
//! you cannot call a getter that doesn't exist. Crown-jewel keys additionally require **M-of-N** approvals
//! before an operation proceeds.
//!
//! Two key kinds live behind the boundary, deliberately separated (no cross-protocol key reuse):
//! **`Secret`** keys drive symmetric operations (HMAC-SHA-512 tags, ChaCha20+HMAC-SHA-512 AEAD), and
//! **`SigningSeed`** keys hold a FIPS 204 ξ seed from which the vault derives a first-party
//! **ML-DSA-87** (CNSA 2.0 Category 5) keypair *inside the enclave* per operation — the ~4.9 KB private
//! key is never stored and never crosses the API; only signatures and the public key come out. This is
//! the real PQC dropped in behind the enclave API, as the build plan promised. `#![forbid(unsafe_code)]`.
//!
//! # The quorum is post-quantum (2026-08-02)
//!
//! Until this change the M-of-N quorum verified **classical Ed25519** approvals while the keys it
//! guards are ML-DSA-87. That is the weakest-link shape the project crypto floor exists to forbid: an
//! adversary with a quantum computer never needs to attack ML-DSA-87, because Shor forges the
//! **approvals** and the vault then hands over the guarded operation through the front door. The lock
//! was post-quantum; the key to the lock was not — in the crate holding credit-freeze PINs and the IRS
//! IP PIN.
//!
//! Approvals are now **ML-DSA-87** ([`synthyrion_mldsa`], FIPS 204, CNSA 2.0 Cat 5) end to end. Two shape
//! changes follow and are handled explicitly rather than silently:
//!
//! * An approver **identity** is no longer a 32-byte Ed25519 public key. It is the full ML-DSA-87
//!   public key ([`synthyrion_mldsa::PK_LEN`] = 2592 bytes). Enrolment and dedup compare a 32-byte
//!   [`ApproverId`] derived from that key by **SHA-512** (truncated), so the hot path never compares
//!   2.5 KB buffers and the sealed approver set stays small; the *verification* still uses the full
//!   key, so the id is an index, never an authenticator.
//! * An [`Approval`] carries `Vec<u8>` rather than `[u8; 64]`: an ML-DSA-87 signature is
//!   [`synthyrion_mldsa::SIG_LEN`] = 4627 bytes and does not fit a fixed 64-byte field.
//!
//! Callers that previously sealed `Vec<[u8; 32]>` of Ed25519 public keys must re-enrol their approvers
//! with ML-DSA-87 public keys. **This is a deliberate migration, not a silent compatibility break** —
//! the old shape cannot be accepted alongside the new one, because accepting it would leave exactly the
//! classical path this change exists to remove.
//!
//! Approvals sign under [`APPROVAL_CONTEXT`], which is disjoint from [`SIGNING_CONTEXT`] — a signature
//! produced by [`Vault::sign_pq`] can never be replayed as an approval, and vice versa.
//!
//! # What is enforced, and what is only asserted
//!
//! Two of the three claims above hold against a hostile caller. One does not, and the difference matters
//! more than the similarity:
//!
//! * **Non-extraction — ENFORCED, by the type system.** `SealedKey::material` is private and no method
//!   returns it. There is nothing to call. This is the claim the build plan cares about and it is real.
//! * **M-of-N quorum — ENFORCED, cryptographically, and POST-QUANTUM.** `Vault::quorum_ok` counts
//!   *verified* **ML-DSA-87** signatures from distinct enrolled approvers over a request that binds the
//!   op, handle and data. A caller with no approver private key cannot manufacture or replay one, and a
//!   caller with a quantum computer cannot forge one either — which the previous Ed25519 quorum could
//!   not say.
//! * **The capability gate — NOW ENFORCED, and revocable.** This paragraph used to read "NOT ENFORCED",
//!   and it was right: `Vault::check` inspected the *fields* of an [`synthyrion_caps::Cap`], and `Cap::new` is a
//!   public `const fn` with no secret behind it. Any code that could call this vault could also write
//!   `Cap::new(ObjKind::Vault, handle, Rights::SIGN | Rights::DECRYPT)` and pass the check, so for a key
//!   with `quorum == 0` the capability was documentation, not authorisation: possession of a
//!   [`KeyHandle`] was effectively possession of the right to use that key.
//!
//!   The vault now holds its own [`synthyrion_capauth::CapAuthority`] and every operation demands an
//!   [`synthyrion_capauth::SealedCap`] that **verifies under that authority before any field is trusted** —
//!   the same ordering `synthyrion_fs`, `synthyrion_socket`, `synthyrion_rbac`, `synthyrion_policy` and `synthyrion_airouter` use. A cap
//!   the vault did not mint carries no valid MAC and is refused. `Cap::new` is still public, and still
//!   mints a `Cap` — but a `Cap` is no longer a key the vault's door accepts.
//!
//!   Revocation comes with it, for free: the revocation test lives inside `CapAuthority::verify`, so
//!   [`Vault::revoke_key`] withdraws authority over one key, and [`Vault::revoke_all_caps`] over every
//!   key, **without tracking a single outstanding copy**.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::{CapAuthority, SealedCap};
/// The 512-bit key a [`Vault`] seals as a symmetric secret. Re-exported so every caller names the one type.
pub use synthyrion_crypto::seal512::Key512;
use synthyrion_crypto::seal512::{open512, seal512, NONCE512_LEN, SEAL512_OVERHEAD};
use synthyrion_access_log::{Access, Ledger};

/// This crate's binding to the global ordering authority (`synthyrion_seqspine`) — stage 4.
pub mod spine;

/// A deterministic, NON-constant 512-bit key for self-tests and boot self-test scenes (`seed` varies it). **Never for a real key**: it is a public function of one byte.
pub fn selftest_material(seed: u8) -> Key512 {
    let mut b = [0u8; 64];
    for (i, x) in b.iter_mut().enumerate() {
        *x = (i as u8).wrapping_mul(7).wrapping_add(seed);
    }
    Key512::from_prf_output(&b)
}

/// Opaque handle to a sealed key. Holding a `KeyHandle` grants the ability to *reference* a key in requests;
/// it reveals nothing about the key itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct KeyHandle(pub u64);

/// What a handle's successful operation yields — the public half of [`KeyKind`], exposed so a caller
/// can pick the right operation and RECORD which one it performed. Carries no authority and no
/// material: knowing a handle signs with ML-DSA-87 gets an unauthorised caller no closer to using it.
///
/// The two widths are the whole reason `VaultOp`'s evidence had to be versioned rather than widened:
/// 32 bytes and 4,627 bytes cannot share a fixed-size field, and padding the small one to the large
/// one would put 4.5 KB in every task control block to carry 32 bytes of tag.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EvidenceKind {
    /// A 32-byte keyed MAC — `HMAC-SHA-512(material, msg)[..32]`, from [`Vault::sign`].
    Mac32,
    /// An ML-DSA-87 detached signature (FIPS 204, 4,627 bytes), from [`Vault::sign_pq`].
    MlDsa87,
}

/// Why an operation was refused. `Denied` is authority failure; `NeedMoreApprovals` is the M-of-N gate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VaultError {
    Denied,
    UnknownKey,
    NeedMoreApprovals { have: u8, need: u8 },
}

/// What a sealed key IS — and therefore which operations it may drive. A symmetric secret must never
/// double as a signature seed (cross-protocol key reuse); the vault enforces that separation by kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KeyKind {
    /// Symmetric material: HMAC tags + AEAD encrypt/decrypt.
    Secret,
    /// FIPS 204 ξ seed: ML-DSA-87 keypair derived inside the enclave per operation.
    SigningSeed,
}

/// What a sealed entry holds. A symmetric [`KeyKind::Secret`] is a [`Key512`] (CRYPTO-INTERNAL-PHASE1-1: the vault's HMAC tags and encryption keys are 512-bit, nothing is narrowed to 32 bytes).
/// A [`KeyKind::SigningSeed`] is the 32-byte FIPS 204 xi: a SIGNATURE seed, not a symmetric key, and ML-DSA-87 fixes it at 256 bits (CRYPTO-KEX-512-1: out of scope, stated as such).
enum Material {
    Secret(Key512),
    Xi([u8; 32]),
}

struct SealedKey {
    material: Material, // never leaves the vault — no method returns it
    /// M-of-N: operations on this key need at least `quorum` DISTINCT valid approver signatures. 0 = an
    /// ordinary key (the capability alone authorizes; no approvals needed).
    quorum: u8,
    /// The **ML-DSA-87 public keys** of the authorized approvers, indexed by [`ApproverId`]. Only
    /// signatures verifying under one of these keys count.
    ///
    /// Stored as `(id, pk)` rather than a bare list of 2592-byte keys so membership and distinctness are
    /// decided on 32 bytes. The id is a SHA-512 digest of the key and carries no authority of its own:
    /// it selects *which* public key to verify against, and the ML-DSA-87 verification is what accepts
    /// or rejects. Presenting a matching id with a wrong signature counts for nothing.
    approvers: Vec<(ApproverId, Vec<u8>)>,
    kind: KeyKind,
}

/// **The sealed material is wiped when the entry dies.** Handbook §6.1 rule 12.
///
/// `material` carries the comment *"never leaves the vault — no method returns it"* one screen up,
/// and that was true of the API and false of the memory: no method returned it, and nothing erased
/// it either, so it outlived the vault in whatever pages the `BTreeMap` released. This is the
/// highest-value secret in the crate — for [`KeyKind::SigningSeed`] it is the **FIPS 204 ξ seed**,
/// from which the entire ML-DSA-87 private key is regenerated deterministically, so recovering these
/// 32 bytes recovers the signing identity outright, not merely one session.
///
/// Placing `Drop` on `SealedKey` rather than on [`Vault`] is deliberate: entries are owned by a
/// `BTreeMap` and can be replaced or dropped individually, so the wipe has to travel with the entry.
/// A `Drop` on the vault would miss every key that left the map before the vault did.
///
/// Through [`synthyrion_crypto::zeroize::zeroize`] because a bare `for b in ... { *b = 0 }` is **deleted**
/// at `opt-level=3` — dead-store elimination on a dying object, measured on this toolchain and
/// reduced to `movl %ecx, %eax ; retq`. The `core::hint::black_box` barrier inside `zeroize` is what
/// forces the stores to exist, and it is proven load-bearing by removing it and re-reading the
/// emitted assembly (`SYNTHYRION_VALIDATOR_COMPLETION_PLAN.md`).
///
/// `approvers` holds ML-DSA-87 **public** keys and is not wiped — publishing them is their purpose.
impl Drop for SealedKey {
    fn drop(&mut self) {
        // `Key512` wipes itself through the same `zeroize` barrier; the signing seed is wiped here.
        if let Material::Xi(xi) = &mut self.material {
            synthyrion_crypto::zeroize::zeroize(xi);
        }
    }
}

impl SealedKey {
    /// The symmetric key of a `Secret` entry. `check(.., KeyKind::Secret)` has already refused the other kind, so the `Err` arm is unreachable through the API and is a refusal, not a panic.
    fn secret(&self) -> Result<&Key512, VaultError> {
        match &self.material {
            Material::Secret(k) => Ok(k),
            Material::Xi(_) => Err(VaultError::Denied),
        }
    }

    /// The xi seed of a `SigningSeed` entry (same reasoning).
    fn xi(&self) -> Result<&[u8; 32], VaultError> {
        match &self.material {
            Material::Xi(x) => Ok(x),
            Material::Secret(_) => Err(VaultError::Denied),
        }
    }
}

/// A 32-byte index for an enrolled approver, derived from their ML-DSA-87 public key by SHA-512.
///
/// **Not an authenticator.** It exists so the sealed approver set and the per-call dedup work on 32
/// bytes instead of 2592. Authority comes only from an ML-DSA-87 signature verifying under the full
/// public key this id was derived from.
pub type ApproverId = [u8; 32];

/// The [`ApproverId`] for an ML-DSA-87 public key: SHA-512 over a domain-separated encoding, truncated
/// to 32 bytes. SHA-512 (not SHA-256) per the project crypto floor; truncation to 32 bytes leaves 256
/// bits of collision resistance's worth of preimage margin, and a collision here would only let an
/// attacker *select* a public key they still cannot sign under.
pub fn approver_id(pk: &[u8]) -> ApproverId {
    let mut buf = Vec::with_capacity(APPROVER_ID_DOMAIN.len() + 8 + pk.len());
    buf.extend_from_slice(APPROVER_ID_DOMAIN);
    buf.extend_from_slice(&(pk.len() as u64).to_le_bytes());
    buf.extend_from_slice(pk);
    let full = synthyrion_crypto::sha512::sha512(&buf);
    let mut id = [0u8; 32];
    id.copy_from_slice(&full[..32]);
    id
}

/// Domain separator for [`approver_id`] — an approver id can never collide with any other 32-byte
/// identifier this crate mints (compare [`key_object_id`]).
const APPROVER_ID_DOMAIN: &[u8] = b"synt-keyvault/approver-id-v1";

/// One approver's authorization of a specific vault operation: their **ML-DSA-87** public key and an
/// ML-DSA-87 signature over the operation's request binding. A caller cannot manufacture these — each
/// must be a genuine signature by a key on the sealed approver list, over exactly this operation — and
/// unlike the Ed25519 approvals this replaces, a quantum adversary cannot forge one either.
///
/// `Clone` but not `Copy`: an ML-DSA-87 signature is [`synthyrion_mldsa::SIG_LEN`] = 4627 bytes and lives on
/// the heap.
#[derive(Clone, Debug)]
pub struct Approval {
    /// The approver's full ML-DSA-87 public key ([`synthyrion_mldsa::PK_LEN`] bytes).
    pub approver: Vec<u8>,
    /// The ML-DSA-87 signature over [`approval_message`] under [`APPROVAL_CONTEXT`].
    pub sig: Vec<u8>,
}

/// The enclave. Keys are inserted by the trusted bootstrap and thereafter only *operated on*, never read.
///
/// Holds its own [`CapAuthority`]: the vault is the only party that can mint a capability over one of its
/// keys, and [`Vault::check`](Vault) verifies that MAC before trusting any field of a presented cap.
pub struct Vault {
    keys: BTreeMap<u64, SealedKey>,
    next: u64,
    /// The minting/verifying secret. Never printed (`CapAuthority`'s `Debug` is redacted) and never
    /// returned.
    authority: CapAuthority,
}

#[cfg(feature = "compat_constant_secret")]
impl Default for Vault {
    fn default() -> Self {
        #[allow(deprecated)]
        Self::new()
    }
}

impl Vault {
    /// **The real constructor.** `secret` is the vault's capability-minting key: whoever knows it can mint
    /// a cap for any key in this vault, so it must come from the platform's entropy (DICE-derived at boot,
    /// a hardware RNG, or the sealed measurement), never from a literal.
    ///
    /// This mirrors `synthyrion_fs::Volume::new(secret)` and `synthyrion_rbac::Rbac::new(admin_secret)` — the two
    /// forgery-resistant gates this one was modelled on. Supplying the secret is the caller's job because
    /// this crate is `no_std` with no entropy source of its own; inventing one here would mean a
    /// compiled-in constant, and a capability secret an attacker can read out of the binary authorises
    /// exactly as little as no secret at all.
    pub fn with_secret(secret: [u8; 64]) -> Self {
        Self { keys: BTreeMap::new(), next: 1, authority: CapAuthority::new512(secret) }
    }

    /// Compatibility constructor — **a fixed, compiled-in capability secret**.
    ///
    /// Kept so no existing caller breaks (the standing rule is move-and-supersede, never delete), but it
    /// is `deprecated` because the secret is a literal in this source file: anyone who can read the crate
    /// can mint a cap for any key in a vault built this way. That is strictly better than the `Cap`-field
    /// check it replaces — a *hostile* caller must now at least know the crate, and revocation works —
    /// but it is not a security boundary. **Use [`Vault::with_secret`] in anything that runs for real.**
    #[cfg(feature = "compat_constant_secret")]
    #[deprecated(
        since = "0.0.1",
        note = "uses a compiled-in capability secret; call `Vault::with_secret(secret)` with platform entropy"
    )]
    pub fn new() -> Self {
        Self::with_secret(*b"synt.keyvault.compat.secret.v1\0\0synt.keyvault.compat.secret.v1\0\0")
    }

    /// Seal a key into the vault (trusted bootstrap only). Returns a handle; the material is consumed and
    /// thereafter unreachable. `quorum` = distinct approver signatures required per operation (0 = ordinary
    /// key, cap-only); `approvers` = the **ML-DSA-87 public keys** whose signatures count.
    ///
    /// A public key of the wrong length is **dropped at enrolment**, not at verification time: enrolling
    /// a key that can never verify would silently make the quorum unsatisfiable, and a crown-jewel key
    /// nobody can operate is a defect discovered at the worst possible moment. Dropping it here means the
    /// resulting approver count is visible to the bootstrap via [`Vault::approver_count`].
    pub fn seal(&mut self, material: Key512, quorum: u8, approvers: Vec<Vec<u8>>) -> KeyHandle {
        self.insert(Material::Secret(material), quorum, approvers, KeyKind::Secret)
    }

    /// Seal an ML-DSA-87 signing seed (FIPS 204 ξ) into the vault. The keypair it determines is derived
    /// inside the enclave per operation; neither the seed nor the private key is ever returned.
    pub fn seal_signing(&mut self, xi: [u8; 32], quorum: u8, approvers: Vec<Vec<u8>>) -> KeyHandle {
        self.insert(Material::Xi(xi), quorum, approvers, KeyKind::SigningSeed)
    }

    fn insert(&mut self, material: Material, quorum: u8, approvers: Vec<Vec<u8>>, kind: KeyKind) -> KeyHandle {
        let id = self.next;
        self.next += 1;
        let approvers: Vec<(ApproverId, Vec<u8>)> = approvers
            .into_iter()
            .filter(|pk| pk.len() == synthyrion_mldsa::PK_LEN)
            .map(|pk| (approver_id(&pk), pk))
            .collect();
        self.keys.insert(id, SealedKey { material, quorum, approvers, kind });
        KeyHandle(id)
    }

    /// How many approvers are actually enrolled on `h` — the count AFTER malformed public keys were
    /// dropped by [`Vault::seal`]. A bootstrap should check `approver_count(h) >= quorum`; if it is
    /// less, no set of approvals can ever satisfy the key.
    pub fn approver_count(&self, h: KeyHandle) -> usize {
        self.keys.get(&h.0).map(|k| k.approvers.len()).unwrap_or(0)
    }

    /// **Mint** a capability naming this vault key with the given rights — what a caller must present to
    /// operate on it.
    ///
    /// This is a real grant, not a convenience: the returned [`SealedCap`] carries an HMAC under this
    /// vault's authority. A caller who was never handed one cannot construct an equivalent, because
    /// `SealedCap` has no public constructor and the vault's secret is private. (This method previously
    /// returned a bare `Cap`, which `Cap::new` made anyone able to reproduce — see the crate docs.)
    ///
    /// Only the vault can mint. A holder may still **attenuate** downward via
    /// [`SealedCap::attenuate`](synthyrion_capauth::SealedCap::attenuate) without the secret, preserving the
    /// least-privilege algebra.
    pub fn cap_for(&self, h: KeyHandle, rights: Rights) -> SealedCap {
        self.authority.mint(ObjKind::Vault, h.0, rights)
    }

    /// Withdraw every capability outstanding over ONE key. Other keys are unaffected.
    ///
    /// Returns the key's new epoch. Works against `Copy` capabilities that have already been handed out:
    /// a revoked cap still exists as a value and still carries its MAC, it simply stops verifying — so no
    /// copy has to be tracked. See `synthyrion_capauth`'s crate docs.
    pub fn revoke_key(&mut self, h: KeyHandle) -> u32 {
        self.authority.revoke_object(h.0)
    }

    /// Withdraw every capability this vault has ever minted, over every key. Returns the new generation.
    pub fn revoke_all_caps(&mut self) -> u32 {
        self.authority.revoke_all()
    }

    /// The vault's capability generation — bumped by [`Vault::revoke_all_caps`].
    pub fn cap_generation(&self) -> u32 {
        self.authority.generation()
    }

    /// Authenticity check FIRST, then fields.
    ///
    /// The presented cap must **verify under this vault's authority** — proving the vault minted it, that
    /// no committed field was edited, and that it has not been revoked — before any of its fields are
    /// trusted. Only then are object, rights and key-kind checked. This ordering is the canonical one used
    /// by `synthyrion_fs::authorize` and `synthyrion_socket::authorize`; a hostile caller can no longer mint the cap
    /// the check wants, because it has no access to the vault's secret.
    fn check(&self, cap: &SealedCap, h: KeyHandle, need: Rights, kind: KeyKind) -> Result<&SealedKey, VaultError> {
        // AUTHENTICITY FIRST: forged, edited, foreign-authority, or REVOKED caps die here, before any
        // field of the cap is believed.
        if !self.authority.verify(cap) {
            return Err(VaultError::Denied);
        }
        // authority: the cap must name THIS key object and carry the required right.
        if cap.kind() != ObjKind::Vault || cap.object() != h.0 || !cap.allows(need) {
            return Err(VaultError::Denied);
        }
        let key = self.keys.get(&h.0).ok_or(VaultError::UnknownKey)?;
        // key-separation: an operation may only drive the kind of key it was designed for.
        if key.kind != kind {
            return Err(VaultError::Denied);
        }
        Ok(key)
    }

    /// Enforce M-of-N with REAL **ML-DSA-87** signatures: count distinct authorized approvers whose
    /// signature over this operation's `request` verifies, and require at least `quorum`. A caller cannot
    /// fabricate approvals (no approver private key, no valid signature) nor replay one from another
    /// operation (the request binds the op + handle + data). `request` is built by [`op_request`] at each
    /// call site.
    ///
    /// **Post-quantum.** This previously called `synthyrion_crypto::ed25519::verify`, so a Shor-capable
    /// adversary could forge approvals and drive any crown-jewel key without touching the ML-DSA-87 keys
    /// the vault holds. Verification is now [`synthyrion_mldsa::verify`] under [`APPROVAL_CONTEXT`]; there is
    /// no classical branch left to reach.
    ///
    /// The presented `a.approver` is matched to an ENROLLED public key by [`ApproverId`] and the
    /// signature is then verified against the **enrolled** copy.
    ///
    /// **What that ordering does and does not buy, stated precisely** — because the obvious claim for it
    /// is false and was written here before it was checked. Since `id` is derived from `a.approver`, a
    /// successful lookup means the enrolled key and the presented key hash identically, so for every
    /// input reachable without a SHA-512 collision the two verifications are the *same computation*. A
    /// test asserting "the enrolled key, not the presented one" therefore cannot fail, and an induced
    /// swap to `verify(&a.approver, …)` left all 22 tests green — recorded here rather than dressed up,
    /// because a comment claiming an enforced property that no test can distinguish is precisely the
    /// confident-and-wrong shape this crate keeps producing.
    ///
    /// What it genuinely buys is that a SHA-512 collision on [`approver_id`] degrades to *nothing*: an
    /// attacker who found one would still have to produce a signature verifying under the **enrolled**
    /// key, whose secret they do not hold. Verifying against `a.approver` would turn that same collision
    /// into a full bypass. It is a second line, not the first — the first is that `approvers` holds only
    /// keys the trusted bootstrap enrolled.
    fn quorum_ok(&self, key: &SealedKey, request: &[u8], approvals: &[Approval]) -> Result<(), VaultError> {
        if key.quorum == 0 {
            return Ok(()); // ordinary key — the capability alone authorizes
        }
        let mut counted: Vec<ApproverId> = Vec::new();
        for a in approvals {
            let id = approver_id(&a.approver);
            if counted.contains(&id) {
                continue; // the same approver twice is one approval, not two
            }
            // Verify against the ENROLLED key for this id — not against the caller-supplied bytes.
            let Some((_, enrolled)) = key.approvers.iter().find(|(eid, _)| *eid == id) else {
                continue; // not an authorized approver
            };
            if synthyrion_mldsa::verify(enrolled, request, APPROVAL_CONTEXT, &a.sig) {
                counted.push(id);
            }
        }
        if counted.len() as u8 >= key.quorum {
            Ok(())
        } else {
            Err(VaultError::NeedMoreApprovals { have: counted.len() as u8, need: key.quorum })
        }
    }

    /// Sign `msg` with the sealed key — requires a `SIGN` cap for this key and a quorum of approver
    /// signatures. Returns a 32-byte tag. NEVER returns key material.
    pub fn sign(&self, cap: &SealedCap, h: KeyHandle, msg: &[u8], approvals: &[Approval]) -> Result<[u8; 32], VaultError> {
        let key = self.check(cap, h, Rights::SIGN, KeyKind::Secret)?;
        self.quorum_ok(key, &op_request(OP_SIGN, h, msg), approvals)?;
        Ok(keyed_mac(key.secret()?, msg))
    }

    /// Verify a tag produced by [`Vault::sign`]. Verification needs no secret exposure — same key, inside.
    pub fn verify(&self, cap: &SealedCap, h: KeyHandle, msg: &[u8], tag: &[u8; 32]) -> Result<bool, VaultError> {
        let key = self.check(cap, h, Rights::SIGN, KeyKind::Secret)?;
        Ok(synthyrion_crypto::ct_eq(&keyed_mac(key.secret()?, msg), tag))
    }

    /// Authenticated-encrypt `plaintext` under the sealed key + `nonce` (ChaCha20 + HMAC-SHA-512 via
    /// `synthyrion_crypto`). Returns `nonce ‖ siv ‖ ciphertext ‖ tag`. Requires a `DECRYPT` cap + quorum. Keys never leave.
    ///
    /// **Nonce reuse is not a caller obligation.** This previously sealed under `key.material` directly
    /// with a caller-chosen nonce and RETURNED the blob, so two encrypts under one handle with one
    /// repeated nonce handed the caller a two-time pad — a proof recovered a sealed secret from the two
    /// returned blobs with no key. The per-call key is now derived from a synthetic IV over the plaintext
    /// (SIV), so distinct plaintexts never share a keystream however the caller chooses the nonce.
    pub fn encrypt(&self, cap: &SealedCap, h: KeyHandle, nonce: &[u8; NONCE512_LEN], plaintext: &[u8], approvals: &[Approval])
        -> Result<Vec<u8>, VaultError> {
        let key = self.check(cap, h, Rights::DECRYPT, KeyKind::Secret)?;
        let material = key.secret()?;
        let mut bind = nonce.to_vec();
        bind.extend_from_slice(plaintext);
        self.quorum_ok(key, &op_request(OP_ENC, h, &bind), approvals)?;
        let siv = synth_iv(material, nonce, plaintext);
        let mut out = nonce.to_vec();
        out.extend_from_slice(&siv);
        // SEAL512 under a per-call 512-bit key derived from the synthetic IV; the key handle is the AAD, so a blob cannot be replayed onto another handle.
        out.extend_from_slice(&seal512(&enc_key(material, &siv), nonce, &h.0.to_le_bytes(), plaintext));
        Ok(out)
    }

    /// Authenticated-decrypt a `sealed` blob (`nonce(24) ‖ siv(64) ‖ SEAL512 blob`). Integrity is verified BEFORE
    /// decryption; a tampered or truncated blob returns `Err(Denied)` and NEVER yields plaintext.
    /// Requires `DECRYPT` + quorum.
    ///
    /// The stored SIV is re-derived from the RECOVERED plaintext and compared in constant time, so a blob
    /// whose salt was grafted from another record is refused even though its own tag is intact.
    pub fn decrypt(&self, cap: &SealedCap, h: KeyHandle, sealed: &[u8], approvals: &[Approval]) -> Result<Vec<u8>, VaultError> {
        let key = self.check(cap, h, Rights::DECRYPT, KeyKind::Secret)?;
        let material = key.secret()?;
        self.quorum_ok(key, &op_request(OP_DEC, h, sealed), approvals)?;
        const HEAD: usize = NONCE512_LEN + SIV_LEN;
        if sealed.len() < HEAD + SEAL512_OVERHEAD {
            return Err(VaultError::Denied);
        }
        let mut nonce = [0u8; NONCE512_LEN];
        nonce.copy_from_slice(&sealed[..NONCE512_LEN]);
        let mut siv = [0u8; SIV_LEN];
        siv.copy_from_slice(&sealed[NONCE512_LEN..HEAD]);
        let plain = open512(&enc_key(material, &siv), &h.0.to_le_bytes(), &sealed[HEAD..]).ok_or(VaultError::Denied)?;
        if !synthyrion_crypto::ct_eq(&synth_iv(material, &nonce, &plain), &siv) {
            return Err(VaultError::Denied); // the salt does not belong to this plaintext
        }
        Ok(plain)
    }

    pub fn contains(&self, h: KeyHandle) -> bool {
        self.keys.contains_key(&h.0)
    }

    /// **Which kind of evidence this handle produces** — a MAC tag or an ML-DSA-87 signature.
    ///
    /// This is a DISCLOSURE, not a secret: it reveals which primitive a handle drives, never any key
    /// material, never whether the caller is authorised (`check` still decides that, and still returns
    /// a bare `Denied` for every failure so nothing is leaked by the error shape).
    ///
    /// # Why this had to exist before `VaultOp` could be versioned
    ///
    /// `KeyKind` is private, and a kind mismatch is reported as plain `Denied` — indistinguishable
    /// from "you have no authority". So a caller holding a handle could not tell whether to call
    /// [`Vault::sign`] (32-byte MAC) or [`Vault::sign_pq`] (4,627-byte ML-DSA-87), and could not
    /// record WHICH it had obtained. Every route around that was worse: guessing by calling one and
    /// falling back on `Denied` would treat a genuine authority refusal as a kind mismatch and retry
    /// an operation the vault had just refused; overloading a syscall argument would have collided
    /// with payload bytes callers already use (`microkernel`'s tests pass `args: [1,2,3,4]`).
    ///
    /// The evidence kind is a property of the KEY, which is where it belongs — a handle's primitive
    /// is fixed when it is sealed, so nothing at the call site has to choose, and no ABI argument has
    /// to change meaning.
    pub fn evidence_kind(&self, h: KeyHandle) -> Option<EvidenceKind> {
        self.keys.get(&h.0).map(|k| match k.kind {
            KeyKind::Secret => EvidenceKind::Mac32,
            KeyKind::SigningSeed => EvidenceKind::MlDsa87,
        })
    }

    /// Export the signing key's PUBLIC half (ML-DSA-87, [`synthyrion_mldsa::PK_LEN`] bytes). Public keys are
    /// not secret, but a caller still needs a `SIGN` cap naming this key — the vault never volunteers
    /// even public information to a principal with no authority over the key.
    pub fn public_key(&self, cap: &SealedCap, h: KeyHandle) -> Result<Vec<u8>, VaultError> {
        let key = self.check(cap, h, Rights::SIGN, KeyKind::SigningSeed)?;
        // A FIPS 204 Appendix C loop cap reached during expansion (probability about 2^-256) is a refusal, never a key (VAULT-CAP-1).
        let (pk, _sk) = synthyrion_mldsa::try_keygen_internal(key.xi()?).ok_or(VaultError::Denied)?;
        Ok(pk)
    }

    /// Sign `msg` with the sealed ML-DSA-87 key — a REAL public-key signature anyone can verify with
    /// [`verify_pq`] and the exported public key. Requires a `SIGN` cap + `approvals >= quorum`. The
    /// private key is derived from the sealed seed inside this call and dropped before it returns.
    /// `rnd` is the FIPS 204 hedging randomness (all-zero = the deterministic variant).
    pub fn sign_pq(&self, cap: &SealedCap, h: KeyHandle, msg: &[u8], approvals: &[Approval], rnd: &[u8; 32])
        -> Result<Vec<u8>, VaultError> {
        let key = self.check(cap, h, Rights::SIGN, KeyKind::SigningSeed)?;
        self.quorum_ok(key, &op_request(OP_SIGNPQ, h, msg), approvals)?;
        let (_pk, sk) = synthyrion_mldsa::try_keygen_internal(key.xi()?).ok_or(VaultError::Denied)?;
        synthyrion_mldsa::sign(&sk, msg, SIGNING_CONTEXT, rnd).ok_or(VaultError::Denied)
    }

    // ── audited operations: the same ops, but each one records to a tamper-evident ledger ──────────
    // The enclave already refuses to export keys; these wrappers make key USE accountable. The vault
    // is the chokepoint `synthyrion_access_log` was built behind — with these, "who unsealed what, when, and
    // who was turned away" is a hash-chained record rather than an honour system. The plain (unlogged)
    // methods remain for callers that keep their own audit path; logging is opt-in by calling these.
    //
    // `subject` is the invoking principal (a cap alone names the object, not its holder, so the caller
    // supplies who they are); `at` is a caller-supplied monotonic tick (the ledger reads no clock).
    // A refused operation is logged as `Denied` — the attempt itself is evidence and must not vanish.

    /// [`Vault::sign`], recording an `Unseal` on success or `Denied` on refusal.
    // Args = the underlying vault op's parameters (cap, handle, msg, approvals) PLUS the audit triple
    // (log, subject, at). Each is semantically distinct and required; bundling them would only obscure
    // what the audit records.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_logged(&self, log: &mut Ledger, subject: [u8; 32], at: u64, cap: &SealedCap, h: KeyHandle, msg: &[u8], approvals: &[Approval])
        -> Result<[u8; 32], VaultError> {
        record(log, subject, h, at, self.sign(cap, h, msg, approvals))
    }

    /// [`Vault::encrypt`], recording the key use.
    #[allow(clippy::too_many_arguments)] // vault-op params + the (log, subject, at) audit triple
    pub fn encrypt_logged(&self, log: &mut Ledger, subject: [u8; 32], at: u64, cap: &SealedCap, h: KeyHandle, nonce: &[u8; NONCE512_LEN], plaintext: &[u8], approvals: &[Approval])
        -> Result<Vec<u8>, VaultError> {
        record(log, subject, h, at, self.encrypt(cap, h, nonce, plaintext, approvals))
    }

    /// [`Vault::decrypt`] — the canonical "unseal": data is released to a caller, recorded as such.
    #[allow(clippy::too_many_arguments)] // vault-op params + the (log, subject, at) audit triple
    pub fn decrypt_logged(&self, log: &mut Ledger, subject: [u8; 32], at: u64, cap: &SealedCap, h: KeyHandle, sealed: &[u8], approvals: &[Approval])
        -> Result<Vec<u8>, VaultError> {
        record(log, subject, h, at, self.decrypt(cap, h, sealed, approvals))
    }

    /// [`Vault::sign_pq`], recording the (crown-jewel) identity-key use.
    #[allow(clippy::too_many_arguments)] // vault-op params + the (log, subject, at) audit triple
    pub fn sign_pq_logged(&self, log: &mut Ledger, subject: [u8; 32], at: u64, cap: &SealedCap, h: KeyHandle, msg: &[u8], approvals: &[Approval], rnd: &[u8; 32])
        -> Result<Vec<u8>, VaultError> {
        record(log, subject, h, at, self.sign_pq(cap, h, msg, approvals, rnd))
    }

    /// [`Vault::public_key`], recording the export request (public data, but still an access to log).
    pub fn public_key_logged(&self, log: &mut Ledger, subject: [u8; 32], at: u64, cap: &SealedCap, h: KeyHandle)
        -> Result<Vec<u8>, VaultError> {
        record(log, subject, h, at, self.public_key(cap, h))
    }

    /// [`Vault::seal`], recording that sealed material was written under this handle.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_logged(&mut self, log: &mut Ledger, subject: [u8; 32], at: u64, material: Key512, quorum: u8, approvers: Vec<Vec<u8>>) -> KeyHandle {
        let h = self.seal(material, quorum, approvers);
        log.append(subject, key_object_id(h), Access::Seal, at);
        h
    }

    /// [`Vault::seal_signing`], recording that a signing seed was sealed under this handle.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_signing_logged(&mut self, log: &mut Ledger, subject: [u8; 32], at: u64, xi: [u8; 32], quorum: u8, approvers: Vec<Vec<u8>>) -> KeyHandle {
        let h = self.seal_signing(xi, quorum, approvers);
        log.append(subject, key_object_id(h), Access::Seal, at);
        h
    }
}

/// Operation codes for the approval binding — FIXED 1-byte, disjoint values. Using a fixed-width opcode
/// (not a variable-length string tag) removes the canonicalization ambiguity a prefix pair like
/// "KV-SIGN"/"KV-SIGNPQ" would create: with op(1)‖handle(8)‖data, byte 0 alone distinguishes the operation,
/// so an approval for one op/key can never be reinterpreted as another.
const OP_SIGN: u8 = 1;
const OP_ENC: u8 = 2;
const OP_DEC: u8 = 3;
const OP_SIGNPQ: u8 = 4;

/// Domain separators for the SIV encryption path — the per-call key and the synthetic IV must never
/// collide with each other or with the vault's MAC key usage.
const ENC_KEY_DOMAIN: &[u8] = b"synt-keyvault/enc-key-v1";
const ENC_SIV_DOMAIN: &[u8] = b"synt-keyvault/enc-siv-v1";

/// The per-call encryption key. `siv` is what separates two encrypts under one handle, so a caller that
/// repeats a nonce can no longer produce a shared keystream.
fn enc_key(material: &Key512, siv: &[u8; SIV_LEN]) -> Key512 {
    let mut buf = Vec::with_capacity(SIV_LEN + ENC_KEY_DOMAIN.len());
    buf.extend_from_slice(ENC_KEY_DOMAIN);
    buf.extend_from_slice(siv);
    // CRYPTO FLOOR: HMAC-SHA-512 in FULL; ALL 64 bytes are the per-call key (CRYPTO-INTERNAL-PHASE1-1). It used to be narrowed to ChaCha20's 32.
    let mut wide = synthyrion_crypto::hmac_sha512(material.expose(), &buf);
    let k = Key512::from_prf_output(&wide);
    synthyrion_crypto::zeroize::zeroize(&mut wide);
    k
}

/// Length of the synthetic IV: a FULL HMAC-SHA-512 output.
const SIV_LEN: usize = 64;

/// Derive the synthetic IV from the PLAINTEXT under the sealed key (SIV construction). Deterministic by
/// design: this crate has no entropy source, and determinism is not the hole — two DIFFERENT plaintexts
/// sharing a keystream was.
fn synth_iv(material: &Key512, nonce: &[u8; NONCE512_LEN], plaintext: &[u8]) -> [u8; SIV_LEN] {
    let mut buf = Vec::with_capacity(NONCE512_LEN + 8 + plaintext.len() + ENC_SIV_DOMAIN.len());
    buf.extend_from_slice(ENC_SIV_DOMAIN);
    buf.extend_from_slice(nonce);
    buf.extend_from_slice(&(plaintext.len() as u64).to_le_bytes());
    buf.extend_from_slice(plaintext);
    let siv = synthyrion_crypto::hmac_sha512(material.expose(), &buf);
    // `buf` holds a copy of the plaintext (the SIV construction hashes the whole plaintext), so it is wiped.
    synthyrion_crypto::zeroize::zeroize(&mut buf);
    siv
}

/// Build the message an approver signs for one operation: `op(1) ‖ handle(8 LE) ‖ data`. The opcode and
/// handle are fixed-width, so the encoding is canonical — an approval authorizes exactly this op on this key
/// with this data and cannot be replayed onto another operation, key, or payload.
fn op_request(op: u8, h: KeyHandle, data: &[u8]) -> Vec<u8> {
    let mut r = Vec::with_capacity(1 + 8 + data.len());
    r.push(op);
    r.extend_from_slice(&h.0.to_le_bytes());
    r.extend_from_slice(data);
    r
}

/// Which vault operation an [`Approval`] authorizes — one per approvable op.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApprovedOp {
    Sign,
    Encrypt,
    Decrypt,
    SignPq,
}

impl ApprovedOp {
    fn code(self) -> u8 {
        match self {
            ApprovedOp::Sign => OP_SIGN,
            ApprovedOp::Encrypt => OP_ENC,
            ApprovedOp::Decrypt => OP_DEC,
            ApprovedOp::SignPq => OP_SIGNPQ,
        }
    }
}

/// The exact bytes an approver must **ML-DSA-87-sign** (under [`APPROVAL_CONTEXT`]) to authorize `op`
/// on key `h` over `data`. Exposed so an EXTERNAL co-signer (a person's device, another node) can
/// produce a valid [`Approval`] without the vault's private internals — closing the gap where M-of-N was
/// only usable from inside this crate.
/// `data` is: the message for [`Sign`](ApprovedOp::Sign)/[`SignPq`](ApprovedOp::SignPq); `nonce ‖ plaintext`
/// for [`Encrypt`](ApprovedOp::Encrypt); the sealed `nonce ‖ ct ‖ tag` blob for [`Decrypt`](ApprovedOp::Decrypt).
pub fn approval_message(op: ApprovedOp, h: KeyHandle, data: &[u8]) -> Vec<u8> {
    op_request(op.code(), h, data)
}

/// Derive an approver's ML-DSA-87 keypair from their 32-byte FIPS 204 ξ seed — the public half is what
/// [`Vault::seal`] enrols, the private half never leaves the approver's device.
///
/// Replaces the Ed25519 `public_key(sk)` an approver used to publish. Deriving from a seed (rather than
/// storing an expanded 4.9 KB secret key) is the same discipline the vault applies to its own signing
/// seeds.
pub fn approver_public_key(xi: &[u8; 32]) -> Vec<u8> {
    let (pk, _sk) = synthyrion_mldsa::keygen_internal(xi);
    pk
}

/// Produce a genuine [`Approval`] by approver seed `xi` for `op` on key `h` over `data` — the
/// convenience pairing of [`approval_message`] with an **ML-DSA-87** signature under
/// [`APPROVAL_CONTEXT`].
///
/// `rnd` is the FIPS 204 hedging randomness; pass `&[0u8; 32]` for the deterministic variant (this
/// crate has no entropy source of its own, exactly as [`Vault::sign_pq`] does not).
///
/// Returns `None` only if `synthyrion_mldsa::sign` refuses, which for a well-formed seed and a context under
/// 256 bytes cannot happen — but it is surfaced rather than unwrapped, because a vault helper that
/// panics is a vault helper that takes the machine down.
pub fn approve(xi: &[u8; 32], op: ApprovedOp, h: KeyHandle, data: &[u8], rnd: &[u8; 32]) -> Option<Approval> {
    let msg = approval_message(op, h, data);
    let (pk, sk) = synthyrion_mldsa::keygen_internal(xi);
    let sig = synthyrion_mldsa::sign(&sk, &msg, APPROVAL_CONTEXT, rnd)?;
    Some(Approval { approver: pk, sig })
}

/// FIPS 204 context string for APPROVALS — disjoint from [`SIGNING_CONTEXT`], so a signature the vault
/// itself produced via [`Vault::sign_pq`] can never be replayed as an approver's authorization, and an
/// approval can never be passed off as a vault identity signature. The opcode in [`op_request`] separates
/// operations *within* this context; this separates the context from every other ML-DSA use in the OS.
pub const APPROVAL_CONTEXT: &[u8] = b"synt-keyvault/approval-v1";

/// The 32-byte ledger object id for a vault key handle — domain-separated so it cannot collide with an
/// object id minted by any other subsystem that shares the same ledger.
///
/// SHA-512 truncated to 32 bytes, not SHA-256: the ledger's object-id field is 32 bytes wide, and the
/// project crypto floor is "never weaker than SHA-512" — truncating a SHA-512 satisfies both, where
/// calling SHA-256 satisfied only the width.
pub fn key_object_id(h: KeyHandle) -> [u8; 32] {
    let mut buf = Vec::with_capacity(24 + 8);
    buf.extend_from_slice(b"synt-keyvault/key-object");
    buf.extend_from_slice(&h.0.to_be_bytes());
    let full = synthyrion_crypto::sha512::sha512(&buf);
    let mut id = [0u8; 32];
    id.copy_from_slice(&full[..32]);
    id
}

/// Record the outcome of a vault operation and pass the result through unchanged: `Unseal` when the op
/// succeeded, `Denied` when it was refused. Threading the result keeps the audited wrappers a thin,
/// uniform shell over the real operations.
fn record<T>(log: &mut Ledger, subject: [u8; 32], h: KeyHandle, at: u64, r: Result<T, VaultError>) -> Result<T, VaultError> {
    let access = if r.is_ok() { Access::Unseal } else { Access::Denied };
    log.append(subject, key_object_id(h), access, at);
    r
}

/// FIPS 204 context string binding vault signatures to this domain — a vault signature can never be
/// replayed as, say, a module-signing or authentication signature (those use different contexts).
const SIGNING_CONTEXT: &[u8] = b"synt-keyvault/v1";

/// Verify an ML-DSA-87 signature produced by [`Vault::sign_pq`]. Needs ONLY the public key — no vault,
/// no capability, no secret. This is what makes vault-held keys usable as verifiable identities.
pub fn verify_pq(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    synthyrion_mldsa::verify(pk, msg, SIGNING_CONTEXT, sig)
}

// ── symmetric primitives — real HMAC-SHA-512 tags + ChaCha20+HMAC AEAD (synthyrion_crypto). Asymmetric
//    signing is real ML-DSA-87 (synthyrion_mldsa) via `sign_pq`. No placeholders remain behind the boundary. ──
/// Real HMAC-SHA-512 over the sealed key material, narrowed to the 32-byte tag slot. Forging a tag
/// without the key means breaking HMAC-SHA-512.
///
/// CRYPTO FLOOR: the digest is computed in FULL at 512 bits and then truncated — never computed at a
/// smaller width because the slot is 32 bytes. That inversion is the defect `c442bebe` cleared from 20
/// boot-path sites, and `27731fc4` fixed again in both bootloaders. Was `hmac_sha256` until WD-F13
/// measured it as the last sub-floor derivation in this crate while `measured_boot` next door was
/// already clean. Safe to change: no sealed blob exists on disk and nothing outside this crate calls it.
fn keyed_mac(key: &Key512, msg: &[u8]) -> [u8; 32] {
    let wide = synthyrion_crypto::hmac_sha512(key.expose(), msg);
    const TAG_LEN: usize = 32;
    let mut out = [0u8; TAG_LEN];
    out.copy_from_slice(&wide[..TAG_LEN]);
    out
}


#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    // An ordinary key: no approvals required (quorum 0). The capability alone authorizes.
    fn ordinary_key() -> (Vault, KeyHandle) {
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 0, vec![]);
        (v, h)
    }

    // An approver's enrolled ML-DSA-87 public key, derived from a one-byte-fill FIPS 204 seed.
    fn approver_pk(seed: u8) -> Vec<u8> {
        approver_public_key(&[seed; 32])
    }

    // A genuine ML-DSA-87 approval by approver `seed` for one specific operation.
    fn approval(seed: u8, op: u8, h: KeyHandle, data: &[u8]) -> Approval {
        let xi = [seed; 32];
        let req = op_request(op, h, data);
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&xi);
        let sig = synthyrion_mldsa::sign(&sk, &req, APPROVAL_CONTEXT, &[0u8; 32])
            .expect("well-formed seed and a context under 256 bytes always sign");
        Approval { approver: pk, sig }
    }

    #[test]
    fn sign_requires_a_sign_cap_for_this_key() {
        let (v, h) = ordinary_key();
        let ro = v.cap_for(h, Rights::READ);
        assert_eq!(v.sign(&ro, h, b"hi", &[]), Err(VaultError::Denied));
        let sc = v.cap_for(h, Rights::SIGN);
        let tag = v.sign(&sc, h, b"hi", &[]).unwrap();
        assert_eq!(v.verify(&sc, h, b"hi", &tag), Ok(true));
        assert_eq!(v.verify(&sc, h, b"HI", &tag), Ok(false));
    }

    #[test]
    fn a_cap_for_one_key_cannot_operate_another() {
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h1 = v.seal(selftest_material(1), 0, vec![]);
        let h2 = v.seal(selftest_material(2), 0, vec![]);
        let cap1 = v.cap_for(h1, Rights::SIGN);
        assert_eq!(v.sign(&cap1, h2, b"x", &[]), Err(VaultError::Denied));
    }

    #[test]
    fn aead_encrypt_decrypt_round_trips_and_detects_tampering() {
        let (v, h) = ordinary_key();
        let nonce = [9u8; 24];
        let sign_cap = v.cap_for(h, Rights::SIGN);
        assert_eq!(v.encrypt(&sign_cap, h, &nonce, b"secret", &[]), Err(VaultError::Denied));
        let dc = v.cap_for(h, Rights::DECRYPT);
        let sealed = v.encrypt(&dc, h, &nonce, b"secret message", &[]).unwrap();
        assert_eq!(v.decrypt(&dc, h, &sealed, &[]).unwrap(), b"secret message");
        let mut bad = sealed.clone();
        bad[14] ^= 1;
        assert_eq!(v.decrypt(&dc, h, &bad, &[]), Err(VaultError::Denied));
    }

    #[test]
    fn unknown_key_is_reported() {
        let (v, _h) = ordinary_key();
        let ghost = KeyHandle(999);
        let cap = v.cap_for(ghost, Rights::SIGN);
        assert_eq!(v.sign(&cap, ghost, b"x", &[]), Err(VaultError::UnknownKey));
    }

    // ---- M-of-N with REAL signatures (the audit fix) ----

    #[test]
    fn crown_jewel_needs_a_quorum_of_genuine_approver_signatures() {
        // 2-of-3: approvers 10, 11, 12
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let approvers = vec![approver_pk(10), approver_pk(11), approver_pk(12)];
        let h = v.seal(selftest_material(7), 2, approvers);
        let sc = v.cap_for(h, Rights::SIGN);

        // zero approvals -> refused
        assert_eq!(v.sign(&sc, h, b"move-funds", &[]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 2 }));
        // one genuine approval -> still short
        let a10 = approval(10, OP_SIGN, h, b"move-funds");
        assert_eq!(v.sign(&sc, h, b"move-funds", core::slice::from_ref(&a10)),
                   Err(VaultError::NeedMoreApprovals { have: 1, need: 2 }));
        // two distinct genuine approvals -> authorized
        let a11 = approval(11, OP_SIGN, h, b"move-funds");
        assert!(v.sign(&sc, h, b"move-funds", &[a10, a11]).is_ok());
    }

    #[test]
    fn the_old_u8_bypass_is_impossible_and_forged_approvals_do_not_count() {
        // Previously `approvals = 255` satisfied any quorum. Now approvals are signatures; a non-approver
        // or a bad signature contributes nothing.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 2, vec![approver_pk(10), approver_pk(11)]);
        let sc = v.cap_for(h, Rights::SIGN);

        // an OUTSIDER (seed 99) is not on the approver list — their valid signature does not count
        let outsider = approval(99, OP_SIGN, h, b"steal");
        assert_eq!(v.sign(&sc, h, b"steal", &[outsider]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 2 }));

        // a garbage signature from a real approver id does not count
        let forged = Approval { approver: approver_pk(10), sig: vec![0u8; synthyrion_mldsa::SIG_LEN] };
        assert_eq!(v.sign(&sc, h, b"steal", &[forged]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 2 }));

        // the SAME approver twice counts once, not twice
        let a10 = approval(10, OP_SIGN, h, b"steal");
        assert_eq!(v.sign(&sc, h, b"steal", &[a10.clone(), a10]),
                   Err(VaultError::NeedMoreApprovals { have: 1, need: 2 }));
    }

    #[test]
    fn an_approval_cannot_be_replayed_onto_a_different_operation() {
        // approvals for "msg-A" must not authorize signing "msg-B", nor a decrypt, nor another key.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let approvers = vec![approver_pk(10), approver_pk(11)];
        let h = v.seal(selftest_material(7), 2, approvers.clone());
        let sc = v.cap_for(h, Rights::SIGN);
        let a10 = approval(10, OP_SIGN, h, b"msg-A");
        let a11 = approval(11, OP_SIGN, h, b"msg-A");
        assert!(v.sign(&sc, h, b"msg-A", &[a10.clone(), a11.clone()]).is_ok()); // authorizes A
        // the very same approvals do NOT authorize signing a different message
        assert_eq!(v.sign(&sc, h, b"msg-B", &[a10, a11]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 2 }));
    }

    #[test]
    fn an_approval_for_a_symmetric_sign_cannot_authorize_a_pq_sign() {
        // Regression for the audit's canonicalization finding ("KV-SIGN" was a prefix of "KV-SIGNPQ").
        // With fixed 1-byte opcodes, an OP_SIGN approval can never be reinterpreted as an OP_SIGNPQ one.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let approvers = vec![approver_pk(10)];
        // same handle number space is fine; the opcode differs. Two keys, both approved by 10.
        let hs = v.seal(selftest_material(7), 1, approvers.clone()); // secret key (OP_SIGN)
        let hp = v.seal_signing([5u8; 32], 1, approvers); // signing seed (OP_SIGNPQ)
        // an approval built for the symmetric sign on hs...
        let sym = approval(10, OP_SIGN, hs, b"payload");
        // ...must NOT satisfy the PQ sign on hp (different opcode AND handle -> different signed bytes)
        let scp = v.cap_for(hp, Rights::SIGN);
        assert_eq!(v.sign_pq(&scp, hp, b"payload", &[sym], &[0u8; 32]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 1 }));
    }

    #[test]
    fn pq_signing_is_also_quorum_gated_with_real_signatures() {
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal_signing([5u8; 32], 1, vec![approver_pk(20)]);
        let sc = v.cap_for(h, Rights::SIGN);
        // without an approval -> refused
        assert_eq!(v.sign_pq(&sc, h, b"identity", &[], &[0u8; 32]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 1 }));
        // with the genuine approval -> a real ML-DSA signature comes out, verifiable with the public key
        let ap = approval(20, OP_SIGNPQ, h, b"identity");
        let sig = v.sign_pq(&sc, h, b"identity", &[ap], &[0u8; 32]).unwrap();
        let pk = v.public_key(&sc, h).unwrap();
        assert!(verify_pq(&pk, b"identity", &sig));
    }

    #[test]
    fn the_public_approve_helper_lets_an_external_caller_satisfy_a_quorum() {
        // Before this, op_request was private, so no out-of-crate caller (boot_uefi, a co-signer's
        // device) could build a valid Approval. The public `approve` closes that: an external approver
        // holding only its own secret produces an approval the vault accepts — for every op kind.
        let xi_a = [30u8; 32];
        let xi_b = [31u8; 32];
        let z = [0u8; 32];
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(9), 2, vec![approver_public_key(&xi_a), approver_public_key(&xi_b)]);
        assert_eq!(v.approver_count(h), 2, "both ML-DSA-87 keys must survive enrolment");
        let sc = v.cap_for(h, Rights::SIGN);
        let ap = |xi: &[u8; 32], msg: &[u8]| approve(xi, ApprovedOp::Sign, h, msg, &z).unwrap();
        // one approval is short of the 2-of-2 quorum...
        assert_eq!(
            v.sign(&sc, h, b"authorize", &[ap(&xi_a, b"authorize")]),
            Err(VaultError::NeedMoreApprovals { have: 1, need: 2 })
        );
        // ...both genuine approvals satisfy it.
        let ok = v.sign(&sc, h, b"authorize", &[ap(&xi_a, b"authorize"), ap(&xi_b, b"authorize")]);
        assert!(ok.is_ok());
        // an approval bound to a DIFFERENT message does not count (canonical binding holds).
        assert_eq!(
            v.sign(&sc, h, b"authorize", &[ap(&xi_a, b"authorize"), ap(&xi_b, b"OTHER")]),
            Err(VaultError::NeedMoreApprovals { have: 1, need: 2 })
        );
    }

    // ---- the post-quantum migration (2026-08-02) ----

    #[test]
    fn the_quorum_verifies_ml_dsa_87_not_a_classical_signature() {
        // The property the migration exists to establish, stated so it can FAIL: an approval whose
        // signature is the right LENGTH for ML-DSA-87 but is not a valid ML-DSA-87 signature must not
        // count. If the verifier were ever swapped back to something that accepts on identity match, or
        // to a scheme with a different signature length, this goes red.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 1, vec![approver_pk(40)]);
        let sc = v.cap_for(h, Rights::SIGN);

        let good = approval(40, OP_SIGN, h, b"payload");
        assert_eq!(good.sig.len(), synthyrion_mldsa::SIG_LEN,
                   "a genuine approval must be an ML-DSA-87 signature, not a 64-byte classical one");
        assert_eq!(good.approver.len(), synthyrion_mldsa::PK_LEN,
                   "an approver identity must be an ML-DSA-87 public key, not a 32-byte classical one");
        assert!(v.sign(&sc, h, b"payload", core::slice::from_ref(&good)).is_ok());

        // flip one bit of the signature: ML-DSA-87 verification must reject it.
        let mut bent = good;
        bent.sig[100] ^= 1;
        assert_eq!(v.sign(&sc, h, b"payload", &[bent]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 1 }));
    }

    #[test]
    fn a_genuine_signature_under_a_non_enrolled_key_counts_for_nothing() {
        // Approver 50 is enrolled; the caller presents approver 51's key with a signature that is
        // GENUINELY valid under 51. Enrolment, not signature validity, is what this rejects on.
        //
        // NOTE ON WHAT THIS DOES **NOT** PROVE. It does not distinguish verifying against the enrolled
        // key from verifying against the presented one: `approver_id` is a function of the presented
        // key, so a successful lookup implies the two are equal. Swapping `verify(enrolled, …)` for
        // `verify(&a.approver, …)` in the subject leaves this — and every other test in the crate —
        // GREEN. That ordering is collision hardening, and it is unprovable by any test that cannot
        // exhibit a SHA-512 collision. Said out loud so nobody later reads a green run as backing for
        // the stronger claim; see `Vault::quorum_ok`'s docs.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 1, vec![approver_pk(50)]);
        assert_eq!(v.approver_count(h), 1);
        let sc = v.cap_for(h, Rights::SIGN);
        let outsider = approval(51, OP_SIGN, h, b"payload");
        assert!(synthyrion_mldsa::verify(&outsider.approver, &op_request(OP_SIGN, h, b"payload"),
                                   APPROVAL_CONTEXT, &outsider.sig),
                "premise: the outsider's signature IS genuine under their own key");
        assert_eq!(v.sign(&sc, h, b"payload", &[outsider]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 1 }),
                   "a genuine signature under a NON-enrolled key must count for nothing");
    }

    #[test]
    fn a_vault_identity_signature_cannot_be_replayed_as_an_approval() {
        // APPROVAL_CONTEXT and SIGNING_CONTEXT are disjoint FIPS 204 contexts. A signature the vault
        // itself produced over some message must not satisfy a quorum over the same bytes.
        assert_ne!(APPROVAL_CONTEXT, SIGNING_CONTEXT);
        let xi = [60u8; 32];
        let (pk, sk) = synthyrion_mldsa::keygen_internal(&xi);
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 1, vec![pk]);
        let sc = v.cap_for(h, Rights::SIGN);
        let req = op_request(OP_SIGN, h, b"payload");
        // the approver signs the RIGHT bytes under the WRONG context
        let wrong_ctx = synthyrion_mldsa::sign(&sk, &req, SIGNING_CONTEXT, &[0u8; 32]).unwrap();
        assert_eq!(v.sign(&sc, h, b"payload", &[Approval { approver: approver_public_key(&xi), sig: wrong_ctx }]),
                   Err(VaultError::NeedMoreApprovals { have: 0, need: 1 }));
    }

    #[test]
    fn a_malformed_approver_key_is_dropped_at_enrolment_not_silently_carried() {
        // Enrolling a 32-byte (Ed25519-shaped) key must not produce an approver that can never verify:
        // that would make a crown-jewel key permanently unusable and only reveal it under pressure.
        let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
        let h = v.seal(selftest_material(7), 1, vec![vec![0xAAu8; 32], approver_pk(70)]);
        assert_eq!(v.approver_count(h), 1, "the 32-byte classical-shaped key must be dropped");
        let sc = v.cap_for(h, Rights::SIGN);
        assert!(v.sign(&sc, h, b"x", &[approval(70, OP_SIGN, h, b"x")]).is_ok());
    }

    #[test]
    fn the_ledger_object_id_is_sha512_derived_not_sha256() {
        // key_object_id fed the access-log object field with SHA-256, below the project floor. It is now
        // SHA-512 truncated to 32 bytes. Pinned against an INDEPENDENT recomputation, not against
        // itself, so a silent swap back to SHA-256 goes red.
        let h = KeyHandle(0x0102_0304_0506_0708);
        let mut buf = Vec::new();
        buf.extend_from_slice(b"synt-keyvault/key-object");
        buf.extend_from_slice(&h.0.to_be_bytes());
        let expect512 = synthyrion_crypto::sha512::sha512(&buf);
        assert_eq!(key_object_id(h), expect512[..32],
                   "object id must be the SHA-512 prefix");
        // Suppressed on the NEXT LINE ONLY (the marker's scope): naming sha256 is the POINT here — the
        // assertion pins its ABSENCE from the object id. Not an acceptance of SHA-256; delete the line
        // and the crate loses its only guard against a silent revert to the weak hash.
        // synthyrion-sast: allow crypto-floor -- the assertion proves the object id is NOT SHA-256; the token must appear to be negated
        assert_ne!(key_object_id(h), synthyrion_crypto::sha256(&buf),
                   "and must NOT be the SHA-256 it used to be");
    }

    #[test]
    fn approver_ids_are_distinct_and_index_the_right_key() {
        let a = approver_pk(80);
        let b = approver_pk(81);
        assert_ne!(a, b);
        assert_ne!(approver_id(&a), approver_id(&b));
        assert_eq!(approver_id(&a), approver_id(&approver_public_key(&[80u8; 32])),
                   "the id must be a function of the key alone");
    }
}
