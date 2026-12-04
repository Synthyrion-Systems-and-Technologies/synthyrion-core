// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! WHAT A TASK IS BOUND TO — a share, a vault key, a file page, a volume.
//!
//! Split out of `lib.rs` on 2026-08-15 for the reason `regress` rule R2-file-size gates on: the
//! microkernel was 2,158 lines, over the 1,200 ceiling — and it is the last file in this tree that
//! should be at risk of a silent whole-file clobber.
//!
//! # The seam
//!
//! `lib.rs` owns TASKS AND AUTHORITY: the task table, the stride scheduler, capability minting and
//! revocation, and the syscall entry that dispatches everything. `space.rs` owns MEMORY: address
//! spaces, the frame arena, and every mapping call. This owns the BINDINGS BETWEEN a task and a
//! resource that is not memory — the four record types that say "this task may reach that thing",
//! and the two syscall seams that use them.
//!
//! The two seams here are already named as seams in the source they came from ("THE FILE SEAM",
//! "THE VAULT SEAM"), and they share a property nothing else in the kernel has: each is the point
//! where an OUTSIDE subsystem's authority becomes a task's authority. That is the boundary a
//! reviewer wants in one screen, because it is where an over-broad grant would live.
//!
//! The crypto-floor derivation on [`VaultBinding`] is the reason this is not merely bookkeeping: a
//! binding that handed back a weaker tag than the floor would be a downgrade nobody reads as one.


use crate::{Kernel, Rights, SysResult, VaultEvidence};

/// **A PUBLISHED SHARE — the claim check one task lodges for exactly one other task.**
///
/// Minted only by `MapMemory` mode [`MAP_MODE_SHARE_PUBLISH`], consumed (removed) by the single
/// successful [`MAP_MODE_SHARE_ATTACH`] — or removed unconsumed when it goes stale or its owner's
/// box is disposed. **It records WHERE the shared region is, never WHICH frames back it**: the
/// frames are read out of the owner's live page-table tree at attach time, because a recorded frame
/// list is a second copy of a fact the page tables already hold, and a teardown or remap between
/// publish and attach would leave the copy pointing at frames the owner no longer maps — the exact
/// shadow-list defect `leaf_frames` was built to avoid, arriving through a different door.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Share {
    /// The page-table tree the published region lives in — the owner's root at publish time.
    pub(crate) owner_root: u64,
    /// Base virtual address of the published region, in the owner's tree.
    pub(crate) owner_virt: u64,
    /// Length of the published region in bytes (whole pages, validated at publish).
    pub(crate) len: u64,
    /// **THE CONSENT.** The one task id the publisher named; nobody else can attach this share,
    /// and `share_attach` refuses every other caller with `Denied`.
    /// Never zero (a task id starts at 1; publish checks the peer exists), and the type SAYS so: the non-zero niche is what lets the table slot `Option<(u64, Share)>` be 40 bytes, not 48.
    pub(crate) peer: core::num::NonZeroU64,
}

/// **THE VAULT SEAM** (item 3, 2026-08-06; moved out of the kernel by B0-3, lane SEL4-EQUIV, 2026-10-20). `VaultOp` used to be
/// `t.vault_ops += 1; Ok(t.vault_ops)` -- a counter that reached nothing -- and then called `keyvault::Vault` directly, which put the key vault, its
/// ML-DSA-87 verifier and its access log (about 2,700 lines) inside the kernel's dependency closure. The kernel now holds only a SERVICE: a trait
/// object the trusted bootstrap attaches ([`Kernel::attach_vault_service`]). `synthyrion_vaultsvc` implements it over `keyvault::Vault` and keeps the
/// per-task grants, the key handle and the crypto-floor derivation that used to be written here.
///
/// What stays in the kernel is the part only the kernel can decide: whether the CALLER may reach the vault at all (a confined task awaiting placement
/// is `Denied`), the request it presents (the caller id is bound into the 40-byte message, so a tag one task obtained is not a tag another could
/// present as its own), and the audit trail (`vault_ops` counts operations the vault PERFORMED, `last_vault_evidence` keeps what it returned). With no
/// service attached `VaultOp` is `Invalid`, never `Ok`: "there was nowhere to send it" reported as success is the `_ => Ok(0)` stub's defect.
pub trait VaultService {
    /// Give task `id` the right to operate the attached key. The capability is minted BY THE VAULT, so this kernel cannot forge one and neither can a
    /// task. `false` when the service refuses.
    fn grant(&mut self, id: u64, rights: Rights) -> bool;
    /// Revoke every capability the vault ever minted, including every grant it holds. Returns the vault's new generation.
    fn revoke_all(&mut self) -> u32;
    /// Perform one operation for `caller` over the kernel-built request.
    fn operate(&mut self, caller: u64, request: &[u8; 40]) -> VaultOutcome;
}

/// What a vault service answered. The kernel maps it onto the syscall result: `NoGrant` and `Refused` are `Denied`, `NoSuchKey` is `Invalid`,
/// `Done` records the evidence and advances the counter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VaultOutcome {
    /// The caller holds no grant over the key.
    NoGrant,
    /// The handle names no key the vault holds: there was nothing to be authorised against.
    NoSuchKey,
    /// The vault refused (bad or revoked capability, missing right, quorum not met).
    Refused,
    /// The vault performed the operation and returned this evidence.
    Done(VaultEvidence),
}

/// Words of the vault request: the caller id and the four syscall arguments, 8 little-endian bytes each.
#[cfg(any(test, feature = "vault-host"))]
const VAULT_REQ_WORDS: usize = 5;
#[cfg(any(test, feature = "vault-host"))]
const _: () = assert!(VAULT_REQ_WORDS * 8 == 40, "the request is the 40-byte message `VaultService::operate` takes");

/// Write `v` as 8 little-endian bytes at byte offset `at` of the request. A COUNTED literal `0..8` loop over bytes: it replaces `copy_from_slice` (whose body the WCET registry could not bound), and a
/// byte whose place is outside the request is skipped, exactly as `msg.get_mut(..)` skipped a range outside it.
#[cfg(any(test, feature = "vault-host"))]
fn put_word(msg: &mut [u8; 40], at: usize, v: u64) {
    let b = v.to_le_bytes();
    for k in 0..8usize {
        if let (Some(d), Some(s)) = (msg.get_mut(at.saturating_add(k)), b.get(k)) {
            *d = *s;
        }
    }
}

/// The message the task asks the vault to authenticate: `caller` first, then the four `args`. Binding the CALLER id into it means a tag one task obtained is not a tag another task could present
/// as its own. Exactly 1 + 4 words, so two counted literal loops (`0..4`, and `0..8` inside [`put_word`]) and no slice copy.
#[cfg(any(test, feature = "vault-host"))]
pub(crate) fn build_vault_request(caller: u64, args: [u64; 4]) -> [u8; 40] {
    let mut msg = [0u8; 40];
    put_word(&mut msg, 0, caller);
    // a LITERAL range, so the WCET binder reads the bound from the MIR (the plant loop is the same body over one argument fewer)
    #[cfg(not(feature = "plant_vault_request_drops_last_arg"))]
    for i in 0..4usize {
        put_arg(&mut msg, &args, i);
    }
    #[cfg(feature = "plant_vault_request_drops_last_arg")]
    for i in 0..3usize {
        put_arg(&mut msg, &args, i);
    }
    msg
}

/// Argument `i` as the request's word `1 + i`.
#[cfg(any(test, feature = "vault-host"))]
fn put_arg(msg: &mut [u8; 40], args: &[u64; 4], i: usize) {
    if let Some(a) = args.get(i) {
        put_word(msg, 8usize.saturating_add(i.saturating_mul(8)), *a);
    }
}

/// **THE MARKER OF THE VAULT SEAM (VAULT-SHIPPED-NONE-1).** Exists only when the seam is compiled (`vault-host`); `#[inline(never)]` and re-exported from the crate root, so LTO can neither inline nor drop it:
/// `tests/host_emu_split.rs` looks for this symbol in the machine library (it must be ABSENT) and in the `vault-host` library (it must be PRESENT). An absence check that inlining could hide would pass with the vault code in; this one cannot.
#[cfg(any(test, feature = "vault-host"))]
#[inline(never)]
pub fn vault_seam_marker() -> u32 {
    0x5641_554C
}

impl Kernel {
    // ── THE VAULT SEAM (item 3). See `VaultBinding` for the crypto-floor derivation. ───────────────

    /// **Attach the vault service `VaultOp` reaches.** Trusted-bootstrap only, exactly like `keyvault::Vault::seal` -- the vault and the key it operates
    /// are decided before any task runs. `synthyrion_vaultsvc::KernelVault::attach_vault(vault, handle)` builds the service over a `keyvault::Vault`.
    ///
    /// Until this is called, `VaultOp` returns `Invalid`: a syscall with nowhere to send its request must report that it did nothing, not `Ok`.
    #[cfg(any(test, feature = "vault-host"))]
    pub fn attach_vault_service(&mut self, service: alloc::boxed::Box<dyn VaultService>) {
        self.vault = Some(service);
    }

    /// Whether a vault is attached — observable, so "the syscall refused because there is no vault" and
    /// "the syscall refused because the task holds no grant" are distinguishable from outside.
    #[cfg(any(test, feature = "vault-host"))]
    pub fn vault_attached(&self) -> bool {
        self.vault.is_some()
    }

    /// SHIPPED build (no `vault-host`): no vault seam is compiled, so none is attached (VAULT-SHIPPED-NONE-1).
    #[cfg(not(any(test, feature = "vault-host")))]
    pub fn vault_attached(&self) -> bool {
        false
    }

    /// **Grant `id` the right to operate the attached vault key.** Returns false if no vault is
    /// attached. The capability is minted BY THE VAULT (`Vault::cap_for`), so it carries an HMAC-SHA-512
    /// MAC under the vault's own authority — this kernel cannot forge one, and neither can a task.
    ///
    /// This is the trusted bootstrap's decision, not a task's: `VaultOp` never mints, it only presents
    /// what it was given. A task with no grant reaches `Vault::check` with nothing and is refused
    /// cryptographically.
    #[cfg(any(test, feature = "vault-host"))]
    pub fn grant_vault(&mut self, id: u64, rights: Rights) -> bool {
        match self.vault.as_mut() {
            Some(s) => s.grant(id, rights),
            None => false,
        }
    }

    /// SHIPPED build: there is no vault to grant over (VAULT-SHIPPED-NONE-1).
    #[cfg(not(any(test, feature = "vault-host")))]
    pub fn grant_vault(&mut self, _id: u64, _rights: Rights) -> bool {
        false
    }

    /// Revoke every capability the attached vault ever minted — including every grant this kernel holds.
    /// Returns the vault's new generation, or `None` with no vault attached.
    ///
    /// The grants stay in the table on purpose: a revoked `SealedCap` is still a value and still carries
    /// its MAC, it simply **stops verifying**. Deleting the row would make this kernel's bookkeeping the
    /// thing that enforces revocation, when the point of `synthyrion_capauth`'s design is that revocation
    /// works without tracking a single outstanding copy. `X-J` proves the presented cap survives and the
    /// vault refuses it anyway.
    #[cfg(any(test, feature = "vault-host"))]
    pub fn revoke_vault_caps(&mut self) -> Option<u32> {
        self.vault.as_mut().map(|s| s.revoke_all())
    }

    /// SHIPPED build: no vault, so nothing to revoke (VAULT-SHIPPED-NONE-1).
    #[cfg(not(any(test, feature = "vault-host")))]
    pub fn revoke_vault_caps(&mut self) -> Option<u32> {
        None
    }

    /// The tag produced by `id`'s most recent successful `VaultOp`, if any. **The evidence that the
    /// syscall did real cryptography** rather than incrementing a number: the tag is
    /// `HMAC-SHA-512(sealed key, request)[..32]`, and no caller can reproduce it without the key the
    /// vault will never return.
    pub fn last_vault_tag(&self, id: u64) -> Option<[u8; 32]> {
        match self.tasks.get(&id).and_then(|t| t.evidence(&self.spaces.obj_ram)) {
            Some(VaultEvidence::Mac(t)) => Some(t),
            // A post-quantum signature is NOT returned narrowed to 32 bytes here. Truncating it would
            // hand this accessor's callers something that looks like a tag, compares like a tag, and
            // verifies as nothing — ask `last_vault_evidence` instead.
            _ => None,
        }
    }

    /// The full, versioned evidence from `id`'s most recent successful `VaultOp` — the accessor that
    /// can answer for both schemes. [`Kernel::last_vault_tag`] is the v1-only view, kept because every
    /// existing caller wants exactly that and should not have to change to keep working.
    pub fn last_vault_evidence(&self, id: u64) -> Option<VaultEvidence> {
        self.tasks.get(&id).and_then(|t| t.evidence(&self.spaces.obj_ram))
    }

    /// The `VaultOp` body. Split out so the dispatch arm stays a confinement check plus one call, and so
    /// the borrow of `self.tasks` in the arm ends before the vault is touched.
    #[cfg(any(test, feature = "vault-host"))]
    pub(crate) fn vault_op_inner(&mut self, caller: u64, args: [u64; 4]) -> SysResult {
        // NO VAULT => the operation did not happen, and says so. Never `Ok`.
        let Some(service) = self.vault.as_mut() else { return SysResult::Invalid };

        // The message the task asks the vault to authenticate. `args` is the syscall payload; binding the CALLER id into it means a tag one task obtained is
        // not a tag another task could present as its own -- the same domain-separation argument `keyvault::op_request` makes one level down.
        let msg = build_vault_request(caller, args);

        let outcome = match service.operate(caller, &msg) {
            VaultOutcome::Done(evidence) => Ok(evidence),
            // The handle names no key the vault holds. Not `Ok`, and not `Denied` either: there was nothing to be authorised against.
            VaultOutcome::NoSuchKey => return SysResult::Invalid,
            // No grant, or the vault refused: both are `Denied`, and neither moves the counter.
            VaultOutcome::NoGrant | VaultOutcome::Refused => Err(()),
        };

        match outcome {
            Ok(evidence) => {
                if let Some(t) = self.tasks.get_mut(&caller) {
                    t.update_core(&mut self.spaces.obj_ram, |p| p.vault_ops = p.vault_ops.saturating_add(1));
                    // the previous heap evidence comes back and is dropped here, with `evidence` (this function already drops the evidence it is handed)
                    let _previous = t.set_evidence(&mut self.spaces.obj_ram, &evidence);
                }
                // The counter is retained as the audit trail it already was; what changed is that it
                // now counts operations the VAULT performed, not calls this arm received.
                SysResult::Ok(self.tasks.get(&caller).map(|t| t.core(&self.spaces.obj_ram).vault_ops).unwrap_or(0))
            }
            // A refusal must not advance the counter. Before this change every call advanced it, so the
            // counter could not distinguish an authorised operation from a refused one.
            Err(_) => SysResult::Denied,
        }
    }
}

/// **THE SHIPPED `VaultOp` (VAULT-SHIPPED-NONE-1, coordinator ruling): not served.** No shipped image attaches a vault, so the body is the answer it has always given in those images, `Invalid` ("there was nowhere to send it", never
/// `Ok`), and there is no trait-object call, no request builder, no evidence write: `operate()` is not in the closure of `syscall_dispatch`. The seam compiles in only with the `vault-host` feature (host tests and the gate worlds that
/// attach a double). Serving `VaultOp` on a shipped image is phase 2 (VAULT-TASK-1: a preemptible vault service task with an allocation-free ML-DSA-87 signer).
#[cfg(not(any(test, feature = "vault-host")))]
impl Kernel {
    pub(crate) fn vault_op_inner(&mut self, _caller: u64, _args: [u64; 4]) -> SysResult {
        SysResult::Invalid
    }
}

#[cfg(test)]
mod vault_request_tests {
    use super::*;

    /// The construction `vault_op_inner` used before the F29 rewrite (`copy_from_slice`), kept here as the reference the counted-loop builder must equal byte for byte.
    fn reference(caller: u64, args: [u64; 4]) -> [u8; 40] {
        let mut msg = [0u8; 40];
        msg[..8].copy_from_slice(&caller.to_le_bytes());
        for (i, a) in args.iter().enumerate() {
            if let Some(dst) = msg.get_mut(8usize.saturating_add(i.saturating_mul(8))..16usize.saturating_add(i.saturating_mul(8))) {
                dst.copy_from_slice(&a.to_le_bytes());
            }
        }
        msg
    }

    /// F29 row `vault_op_inner`: the request is `caller` then the four arguments, little-endian, 40 bytes, identical to what `copy_from_slice` built. A plant (`plant_vault_request_drops_last_arg`) that
    /// builds only three arguments turns this RED.
    #[test]
    fn the_counted_loop_request_is_the_copy_from_slice_request_byte_for_byte() {
        let samples: [(u64, [u64; 4]); 6] = [
            (0, [0; 4]),
            (1, [2, 3, 4, 5]),
            (u64::MAX, [u64::MAX; 4]),
            (0x0102_0304_0506_0708, [0x1111_1111_1111_1111, 0x2222_2222_2222_2222, 0x3333_3333_3333_3333, 0x4444_4444_4444_4444]),
            (7, [0, 0, 0, 9]),
            (42, [0xFF, 0, 0xFF00, 0xFF00_0000_0000_0000]),
        ];
        for (caller, args) in samples {
            assert_eq!(build_vault_request(caller, args), reference(caller, args), "caller {caller:#x} args {args:#x?}");
        }
        let m = build_vault_request(0x0807_0605_0403_0201, [0x1817_1615_1413_1211, 0, 0, 0x4847_4645_4443_4241]);
        assert_eq!(&m[..8], &[1, 2, 3, 4, 5, 6, 7, 8], "the caller id is the first word");
        assert_eq!(&m[8..16], &[0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18], "argument 0 follows");
        assert_eq!(&m[32..40], &[0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48], "the LAST argument is the last word");
    }

    /// Domain separation: two callers presenting the same arguments get different requests (the caller id is bound in), and the caller id sits only in the first word.
    #[test]
    fn the_caller_is_bound_into_the_first_word_only() {
        let a = build_vault_request(1, [9, 9, 9, 9]);
        let b = build_vault_request(2, [9, 9, 9, 9]);
        assert_ne!(a, b);
        assert_eq!(a[8..], b[8..], "the arguments are the same words");
    }
}
