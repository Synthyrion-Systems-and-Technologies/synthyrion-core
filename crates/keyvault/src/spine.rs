// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `keyvault` **on the ordering authority** — validator plan stage 4.
//!
//! # The highest-value log on the system, and the one whose order was least provable
//!
//! The `*_logged` family already writes every key use — and every *refused* key use — into
//! [`synthyrion_access_log::Ledger`], which hash-chains and ML-DSA-attests its head. That is a strong record
//! of **what happened inside this vault**. It says nothing whatever about where those uses sit relative
//! to a process exec, a firewall refusal or a policy waiver, because the ledger's sequence is the
//! ledger's own. `synthyrion_seqspine`'s module docs name this crate exactly: *"same shape, one subject (key
//! releases). Not shared."*
//!
//! The sequenced methods here share it. A key release now has a position in the same order as
//! everything else the machine did.
//!
//! # NO KEY MATERIAL, NO PLAINTEXT, NO SIGNATURE REACHES THIS MODULE
//!
//! [`digest`] takes the operation, the key handle, and the outcome. It does not take `msg`, the
//! plaintext, the sealed bytes, the produced tag or the produced signature — and the signature of the
//! function is what makes that checkable rather than promised. The vault's whole purpose is that
//! material inside it does not leave; a ledger entry that digested a decrypted plaintext would be a
//! side door out, and for short or low-entropy plaintexts a digest is a recoverable one.
//!
//! # A REFUSAL takes a position, and refusals are the interesting half
//!
//! `record` in `lib.rs` already states the principle — *a refused operation is logged as `Denied`; the
//! attempt itself is evidence and must not vanish.* The same holds one level up: an attacker probing a
//! vault produces a long run of [`VaultError::Denied`] and no successes, and a stream that carried only
//! successes would be empty for the entire attack.

use alloc::vec::Vec;

use synthyrion_seqspine::{ChainHash, Commitment, Entry, LogId, SeqSpine, Withheld};

use crate::{Approval, KeyHandle, SealedCap, Vault, VaultError};
use synthyrion_access_log::Ledger;

/// The log this crate's records are filed under. A key release is an identity event.
pub const LOG: LogId = LogId::AUTH;

/// Domain tag — see `synthyrion_diag::spine::CTX`.
pub const CTX: &[u8] = b"synt-keyvault/spine/v1";

/// Which vault operation was attempted. A closed enum with no wildcard: an operation this encoding
/// cannot name is a compile error at the call site rather than a ledger entry that says nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum VaultOp {
    /// [`Vault::sign`] — an HMAC-SHA-512 tag under a symmetric secret.
    Sign = 1,
    /// [`Vault::sign_pq`] — the crown-jewel ML-DSA-87 identity key.
    SignPq = 2,
    Encrypt = 3,
    /// The canonical unseal: data released to a caller.
    Decrypt = 4,
    /// An export of public material. Public, and still an access worth ordering.
    PublicKey = 5,
    /// A key was sealed into the vault.
    Seal = 6,
}

/// The on-wire tag for an outcome. `0` is success and every failure is non-zero and distinct, so a
/// refusal can never be read as a success by a truncated or zeroed record.
pub fn outcome_tag(e: Option<VaultError>) -> u8 {
    match e {
        None => 0,
        Some(VaultError::Denied) => 1,
        Some(VaultError::UnknownKey) => 2,
        Some(VaultError::NeedMoreApprovals { .. }) => 3,
    }
}

/// SHA-512 over a domain-separated encoding of one vault operation.
///
/// **There is no parameter here for key material, plaintext, ciphertext, a tag or a signature.**
pub fn digest(op: VaultOp, h: KeyHandle, outcome: Option<VaultError>) -> ChainHash {
    let mut b = Vec::with_capacity(CTX.len() + 10);
    b.extend_from_slice(CTX);
    b.push(op as u8);
    b.extend_from_slice(&h.0.to_be_bytes());
    b.push(outcome_tag(outcome));
    synthyrion_seqspine::chain_hash(&b)
}

/// The outcome tag for a `Result` whose success arm carries material this module must not see.
fn outcome_of<T>(r: &Result<T, VaultError>) -> Option<VaultError> {
    match r {
        Ok(_) => None,
        Err(e) => Some(*e),
    }
}

impl Vault {
    /// [`Vault::sign_pq_logged`] — the identity key — **with its position in the global order**.
    ///
    /// The existing access-ledger write is unchanged and still happens: this adds a second, *shared*
    /// ordering, it does not replace the vault's own record.
    #[allow(clippy::too_many_arguments)] // the vault op's params, the audit triple, and the spine pair
    pub fn sign_pq_logged_sequenced(
        &self,
        spine: &mut SeqSpine,
        withhold: Option<Withheld>,
        log: &mut Ledger,
        subject: [u8; 32],
        at: u64,
        cap: &SealedCap,
        h: KeyHandle,
        msg: &[u8],
        approvals: &[Approval],
        rnd: &[u8; 32],
    ) -> (Result<Vec<u8>, VaultError>, Option<Entry>) {
        let r = self.sign_pq_logged(log, subject, at, cap, h, msg, approvals, rnd);
        let c = Commitment::for_record(digest(VaultOp::SignPq, h, outcome_of(&r)), withhold);
        (r, spine.issue(LOG, c))
    }

    /// [`Vault::decrypt_logged`] — the canonical unseal — **with its position in the global order**.
    #[allow(clippy::too_many_arguments)] // the vault op's params, the audit triple, and the spine pair
    pub fn decrypt_logged_sequenced(
        &self,
        spine: &mut SeqSpine,
        withhold: Option<Withheld>,
        log: &mut Ledger,
        subject: [u8; 32],
        at: u64,
        cap: &SealedCap,
        h: KeyHandle,
        sealed: &[u8],
        approvals: &[Approval],
    ) -> (Result<Vec<u8>, VaultError>, Option<Entry>) {
        let r = self.decrypt_logged(log, subject, at, cap, h, sealed, approvals);
        let c = Commitment::for_record(digest(VaultOp::Decrypt, h, outcome_of(&r)), withhold);
        (r, spine.issue(LOG, c))
    }

    /// [`Vault::sign_logged`] — a symmetric MAC — **with its position in the global order**.
    #[allow(clippy::too_many_arguments)] // the vault op's params, the audit triple, and the spine pair
    pub fn sign_logged_sequenced(
        &self,
        spine: &mut SeqSpine,
        withhold: Option<Withheld>,
        log: &mut Ledger,
        subject: [u8; 32],
        at: u64,
        cap: &SealedCap,
        h: KeyHandle,
        msg: &[u8],
        approvals: &[Approval],
    ) -> (Result<[u8; 32], VaultError>, Option<Entry>) {
        let r = self.sign_logged(log, subject, at, cap, h, msg, approvals);
        let c = Commitment::for_record(digest(VaultOp::Sign, h, outcome_of(&r)), withhold);
        (r, spine.issue(LOG, c))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_seqspine::{verify_order, Origin};

    #[test]
    fn a_refused_release_takes_a_position_and_a_success_is_a_different_record() {
        let h = KeyHandle(3);
        assert_ne!(
            digest(VaultOp::Decrypt, h, None),
            digest(VaultOp::Decrypt, h, Some(VaultError::Denied))
        );
        // And the three refusal reasons are three records, not one.
        assert_ne!(
            digest(VaultOp::Decrypt, h, Some(VaultError::Denied)),
            digest(VaultOp::Decrypt, h, Some(VaultError::UnknownKey))
        );
    }

    #[test]
    fn a_zeroed_outcome_byte_reads_as_success_only_for_success() {
        // 0 is success; every failure is non-zero. A record truncated or zeroed in transit therefore
        // cannot turn a refusal into a success without also breaking the chain link.
        assert_eq!(outcome_tag(None), 0);
        for e in [VaultError::Denied, VaultError::UnknownKey, VaultError::NeedMoreApprovals { have: 0, need: 2 }] {
            assert_ne!(outcome_tag(Some(e)), 0);
        }
    }

    #[test]
    fn a_real_release_and_a_real_refusal_land_in_one_order() {
        let mut spine = SeqSpine::new(1);
        let mut ledger = Ledger::new();
        let mut v = Vault::with_secret([5u8; 64]);
        let h = v.seal(crate::selftest_material(7), 0, Vec::new());
        let cap = v.cap_for(h, synthyrion_caps::Rights::SIGN);

        let (ok, e1) = v.sign_logged_sequenced(
            &mut spine, None, &mut ledger, [1u8; 32], 0, &cap, h, b"message", &[],
        );
        // A handle the vault does not hold — the refusal path.
        let (bad, e2) = v.sign_logged_sequenced(
            &mut spine, None, &mut ledger, [1u8; 32], 1, &cap, KeyHandle(9999), b"message", &[],
        );
        assert!(ok.is_ok());
        assert!(bad.is_err(), "an unknown handle is refused — unchanged");
        let (e1, e2) = (e1.expect("sequence space"), e2.expect("sequence space"));
        assert!(e1.seq < e2.seq, "the release precedes the refusal in the GLOBAL order");
        assert_eq!(e1.log, LOG);
        let r = verify_order(Origin::Genesis { spine: 1 }, &[e1, e2]);
        assert!(r.ok(), "{:?}", r.faults);
    }

    #[test]
    fn the_content_free_lane_still_orders() {
        let mut spine = SeqSpine::new(2);
        let mut ledger = Ledger::new();
        let mut v = Vault::with_secret([6u8; 64]);
        let h = v.seal(crate::selftest_material(8), 0, Vec::new());
        let cap = v.cap_for(h, synthyrion_caps::Rights::SIGN);
        let mut out = Vec::new();
        for i in 0..6u64 {
            let (_, e) = v.sign_logged_sequenced(
                &mut spine,
                Some(Withheld::SealedToOther),
                &mut ledger,
                [1u8; 32],
                i,
                &cap,
                h,
                b"m",
                &[],
            );
            out.push(e.expect("sequence space"));
        }
        let r = verify_order(Origin::Genesis { spine: 2 }, &out);
        assert!(r.ok(), "{:?}", r.faults);
        assert_eq!(r.retained, 0, "the access ledger keeps the record; the spine keeps the order");
        assert_eq!(r.withheld_permille(), 1000);
    }
}
