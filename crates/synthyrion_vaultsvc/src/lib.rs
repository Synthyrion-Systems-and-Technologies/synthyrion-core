// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- the key-vault service behind the microkernel's `VaultOp` syscall (B0-3, lane SEL4-EQUIV, 2026-10-20).
//!
//! `microkernel::Kernel` used to call `keyvault::Vault` itself, which put the key vault, `synthyrion_mldsa` and `synthyrion_access_log` in the kernel's dependency
//! closure. The kernel now holds a `VaultService` trait object; this crate is the implementation over a real `keyvault::Vault`, and a trait
//! ([`KernelVault`]) that puts the old `attach_vault(vault, handle)` call back on `Kernel` for the trusted bootstrap.
//!
//! # The crypto floor at this seam, read rather than grepped (moved here from the kernel)
//!
//! * `synthyrion_capauth`'s cap MAC is `hmac_sha512(secret, msg)[..32]`: computed at 512 bits in FULL and then narrowed to the 32-byte slot. At floor.
//! * `keyvault`'s own tags (`keyed_mac`, `enc_key`, `synth_iv`) are likewise `hmac_sha512(..)[..TAG_LEN]`. At floor.
//! * Authenticity of an approval is `synthyrion_mldsa::verify` under `APPROVAL_CONTEXT`, FIPS 204 ML-DSA-87. There is no classical branch left to reach.
//!
//! # Which primitive
//!
//! Decided by the KEY's kind (`Vault::evidence_kind`), not by a syscall argument: `args` is caller payload, so overloading a word of it as a mode selector
//! would collide with bytes callers already use. A MAC key yields a 32-byte tag; an ML-DSA-87 key a detached signature in FIPS 204 deterministic mode
//! (`rnd = 0`): this service has no entropy source, and inventing one would mean a compiled-in constant pretending to be randomness.
//!
//! No approvals are presented (`&[]`): an ordinary key (`quorum == 0`) proceeds on the capability alone and a crown-jewel key (`quorum > 0`) is
//! refused. A service that could satisfy a quorum by itself would defeat the quorum.
#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use keyvault::{EvidenceKind, KeyHandle, Vault};
use microkernel::{Kernel, VaultEvidence, VaultOutcome, VaultService};

/// A `keyvault::Vault`, the one key every `VaultOp` on this kernel operates, and the per-task grants.
pub struct VaultKeyService {
    vault: Vault,
    /// The key every operation drives. One handle, chosen by the trusted bootstrap that attached the vault: a task does not choose its key, because a
    /// task choosing its own key would make the handle the authority, and possession of a handle is not authorisation.
    handle: KeyHandle,
    /// Per-task grants. A task with no entry holds no capability over the key. A revoked `SealedCap` stays in the table on purpose: it is still a value
    /// with its MAC, it simply stops verifying, so revocation works without tracking a single outstanding copy.
    grants: BTreeMap<u64, SealedCap>,
}

impl VaultKeyService {
    /// Wrap a vault and the handle of the key its operations drive.
    pub fn new(vault: Vault, handle: KeyHandle) -> Self {
        Self { vault, handle, grants: BTreeMap::new() }
    }
}

impl VaultService for VaultKeyService {
    fn grant(&mut self, id: u64, rights: Rights) -> bool {
        let cap = self.vault.cap_for(self.handle, rights);
        self.grants.insert(id, cap);
        true
    }

    fn revoke_all(&mut self) -> u32 {
        self.vault.revoke_all_caps()
    }

    fn operate(&mut self, caller: u64, request: &[u8; 40]) -> VaultOutcome {
        // NO GRANT => this task was never given authority over the key. Refused before the vault is asked, and refused again BY the vault for anyone
        // who reaches it with a cap it did not mint.
        let Some(cap) = self.grants.get(&caller) else { return VaultOutcome::NoGrant };
        // `Vault::sign` / `sign_pq` verify the SealedCap under the vault's authority BEFORE any field of it is trusted, check it names this key and carries
        // SIGN, check key-kind separation, then enforce the M-of-N ML-DSA-87 quorum. A refusal is `Refused`, not a counter that moved anyway.
        match self.vault.evidence_kind(self.handle) {
            Some(EvidenceKind::Mac32) => match self.vault.sign(cap, self.handle, request, &[]) {
                Ok(tag) => VaultOutcome::Done(VaultEvidence::Mac(tag)),
                Err(_) => VaultOutcome::Refused,
            },
            Some(EvidenceKind::MlDsa87) => match self.vault.sign_pq(cap, self.handle, request, &[], &[0u8; 32]) {
                Ok(sig) => VaultOutcome::Done(VaultEvidence::MlDsa87(sig)),
                Err(_) => VaultOutcome::Refused,
            },
            None => VaultOutcome::NoSuchKey,
        }
    }
}

/// `attach_vault(vault, handle)` on `Kernel`, as it was before the vault left the kernel. Import the trait to use it.
pub trait KernelVault {
    /// Attach the key vault `VaultOp` reaches. Trusted-bootstrap only. Until this is called, `VaultOp` returns `Invalid`.
    fn attach_vault(&mut self, vault: Vault, handle: KeyHandle);
}

impl KernelVault for Kernel {
    fn attach_vault(&mut self, vault: Vault, handle: KeyHandle) {
        self.attach_vault_service(Box::new(VaultKeyService::new(vault, handle)));
    }
}
