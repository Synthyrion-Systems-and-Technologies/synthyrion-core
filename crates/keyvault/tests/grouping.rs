// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 3 — GROUPING: `keyvault` composing `synthyrion_caps` (authority) + `synthyrion_access_log` (audit) +
//! `synthyrion_mldsa` (POST-QUANTUM approver signatures). A high-value key requires M-of-N approval AND a
//! capability, and every release is written to the tamper-evident ledger. Proves quorum + capability +
//! audit compose — the Key Vault's full release path.
//!
//! The approver collaborator is `synthyrion_mldsa`, not `synthyrion_crypto::ed25519`: a quorum that gates
//! ML-DSA-87 keys with classical signatures is broken by Shor at the APPROVAL, never at the key.

use synthyrion_access_log::Ledger;
use synthyrion_caps::Rights;
use keyvault::{approve, approver_public_key, ApprovedOp, Vault};

/// An approver's FIPS 204 ξ seed. Their enrolled identity is the ML-DSA-87 public key it determines.
fn approver_xi(seed: u8) -> [u8; 32] {
    let mut s = [0u8; 32];
    s[0] = seed;
    s
}

#[test]
fn m_of_n_approval_plus_capability_with_audit() {
    let xi1 = approver_xi(1);
    let xi2 = approver_xi(2);
    let pk1 = approver_public_key(&xi1);
    let pk2 = approver_public_key(&xi2);
    assert_eq!(pk1.len(), synthyrion_mldsa::PK_LEN, "approver identities are ML-DSA-87 public keys");

    let mut v = Vault::with_secret(*b"synt.keyvault.test.secret.000001synt.keyvault.test.secret.000001");
    // A key requiring a quorum of 2 approvers.
    let h = v.seal(keyvault::selftest_material(0x33), 2, vec![pk1, pk2]);
    assert_eq!(v.approver_count(h), 2, "both approvers enrolled — the quorum is satisfiable");
    let cap = v.cap_for(h, Rights::SIGN);
    let msg = b"release high-value key op";

    // Capability alone is not enough without the quorum.
    assert!(v.sign(&cap, h, msg, &[]).is_err(), "quorum not met -> denied");

    // Two genuine ML-DSA-87 approvals for THIS op meet the quorum; the release is logged.
    let z = [0u8; 32];
    let a1 = approve(&xi1, ApprovedOp::Sign, h, msg, &z).expect("approver 1 signs");
    let a2 = approve(&xi2, ApprovedOp::Sign, h, msg, &z).expect("approver 2 signs");
    assert_eq!(a1.sig.len(), synthyrion_mldsa::SIG_LEN, "an approval is a real ML-DSA-87 signature");
    let mut log = Ledger::new();
    let sig = v.sign_logged(&mut log, [9u8; 32], 100, &cap, h, msg, &[a1, a2]);
    assert!(sig.is_ok(), "quorum + capability -> released");
    assert!(!log.is_empty(), "the release was written to the audit ledger");
    assert!(log.verify().is_ok(), "the ledger's hash-chain is intact");
}

// ══════════════════════════════════════════════════════════════════════════════════════════════════
// TIER 3 — THE NEGATIVE HALF. The conjuncts violated are **AUTHORITY** (whose capability, over which
// key, carrying which right) and **RIGHT** (the M-of-N approval THRESHOLD — a count, not a signature).
//
// **No crypto negative is written here.** Not one candidate below forges, truncates or corrupts a
// signature; every approval that appears is a genuine ML-DSA-87 signature produced by a genuinely
// enrolled approver over the genuine request. What varies is HOW MANY DISTINCT approvers signed —
// zero, one against a quorum of two, and the same approver counted twice. Forgery is the T4 family
// and `tests/forgery_proofs.rs` owns it.
//
// **What the crate claims and does not prove.** `src/lib.rs` says of the audited wrappers: *"A refused
// operation is logged as `Denied` — the attempt itself is evidence and must not vanish."* Nothing
// tests it. `tests/connection.rs` refuses three times and reads only the returned `Err`.
// `tests/grouping.rs` above refuses once — `v.sign(&cap, h, msg, &[])`, through the UNLOGGED entry
// point — then logs a SUCCESS and asserts `!log.is_empty()`. Change `record` to append only when the
// result is `Ok` and every test in this crate stays green, because no test in this crate has ever
// looked at the ledger after a refusal.
//
// **The component that holds the state is the LEDGER, and it has to be — WD-24.1 says so.** Every one
// of the five audited operations takes `&self` on the vault: `sign`, `encrypt`, `decrypt`, `sign_pq`
// and `public_key` cannot mutate it, so "the vault is unchanged" is not a proposition here and is
// carried below as a GUARD, explicitly not claimed. The only `&mut` in the whole signature is
// `log: &mut Ledger`. That is the residue, and its shape is the opposite of every other negative in
// this batch: the ledger must NOT be unchanged. A denial that leaves no trace is the failure. So the
// claim is that the refusal appended **exactly one** entry, that the entry is a `Denied` naming the
// right subject and the right key object at the right tick, and that every entry that was already
// there is byte-identical with the chain still verifying — an audit that could be edited by asking
// badly would let an attacker erase the record of being turned away by being turned away again.
// ══════════════════════════════════════════════════════════════════════════════════════════════════

/// Every refused audited operation leaves exactly one `Denied` on the ledger and rewrites nothing.
///
/// **The candidate set, stated twice — as arithmetic and as a literal.** `5` audited entry points
/// (`sign_logged`, `encrypt_logged`, `decrypt_logged`, `sign_pq_logged`, `public_key_logged`) against
/// `4` ways for a capability to be illegitimate without touching crypto strength — minted by a
/// foreign authority, attenuated below the right the operation needs, naming the OTHER key in this
/// vault, and revoked — is `20`. Plus the `4` entry points that consult the quorum against `3` ways
/// to fall short of a threshold of two — no approvals, one approval, and the same approver twice —
/// is `12`. `20 + 12 = 32` refusals, each against a freshly rebuilt world and then all 32 in sequence
/// against one ledger.
///
/// **What is claimed, and what is only a guard.** The vault's own observables (`contains`,
/// `approver_count`, `cap_generation`) are carried as a guard and NOT claimed: the operations take
/// `&self`, so per WD-24.1 an intactness assertion over them cannot fail. The claims are all on the
/// ledger: length grew by exactly one, the prefix is byte-identical, the new entry's four fields,
/// the head moved, the anchor moved with it, and `verify()` still succeeds.
#[test]
fn every_refused_audited_operation_files_exactly_one_denial_and_rewrites_nothing() {
    use synthyrion_access_log::{Access, Entry};
    use synthyrion_capauth::CapAuthority;
    use synthyrion_caps::ObjKind;
    use keyvault::{key_object_id, KeyHandle, VaultError};

    const SUBJECT: [u8; 32] = [0xA7; 32];
    const QUORUM: u8 = 2;
    /// The tick every refusal below is filed at.
    const AT: u64 = 4_242;

    /// Which audited wrapper is being called.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Op {
        Sign,
        Encrypt,
        Decrypt,
        SignPq,
        PublicKey,
    }
    const ALL_OPS: [Op; 5] = [Op::Sign, Op::Encrypt, Op::Decrypt, Op::SignPq, Op::PublicKey];
    /// The four that consult the M-of-N threshold. `public_key` does not — it is cap-only.
    const QUORUM_OPS: [Op; 4] = [Op::Sign, Op::Encrypt, Op::Decrypt, Op::SignPq];

    /// Which key each operation drives: the symmetric secret, or the ML-DSA-87 signing seed.
    fn on_signing_key(op: Op) -> bool {
        matches!(op, Op::SignPq | Op::PublicKey)
    }
    fn needed_right(op: Op) -> Rights {
        match op {
            Op::Encrypt | Op::Decrypt => Rights::DECRYPT,
            _ => Rights::SIGN,
        }
    }

    const MSG: &[u8] = b"the operation being authorized";
    const NONCE: [u8; 24] = [7u8; 24];
    /// A sealed blob is never fed a real one here: every candidate is refused BEFORE the blob is read
    /// (`check` then `quorum_ok` both precede it), so its contents are irrelevant to the refusal.
    const SEALED: [u8; 48] = [0u8; 48];

    fn approval_for(xi: &[u8; 32], op: Op, h: KeyHandle) -> keyvault::Approval {
        let (aop, data): (ApprovedOp, Vec<u8>) = match op {
            Op::Sign => (ApprovedOp::Sign, MSG.to_vec()),
            Op::Encrypt => {
                let mut b = NONCE.to_vec();
                b.extend_from_slice(MSG);
                (ApprovedOp::Encrypt, b)
            }
            Op::Decrypt => (ApprovedOp::Decrypt, SEALED.to_vec()),
            _ => (ApprovedOp::SignPq, MSG.to_vec()),
        };
        approve(xi, aop, h, &data, &[0u8; 32]).expect("an enrolled approver signs")
    }

    /// The world: one symmetric key and one signing key, each needing two of the same two enrolled
    /// ML-DSA-87 approvers, and a ledger that is ALREADY POPULATED — without that, "the earlier
    /// entries are byte-identical" is a comparison of two empty vectors.
    #[allow(clippy::type_complexity)]
    fn world() -> (Vault, Ledger, KeyHandle, KeyHandle, [u8; 32], [u8; 32]) {
        let xi1 = approver_xi(11);
        let xi2 = approver_xi(12);
        let pk1 = approver_public_key(&xi1);
        let pk2 = approver_public_key(&xi2);
        let mut v = Vault::with_secret([0x5A; 64]);
        let secret = v.seal(keyvault::selftest_material(0x33), QUORUM, vec![pk1.clone(), pk2.clone()]);
        let signing = v.seal_signing([0x44; 32], QUORUM, vec![pk1, pk2]);
        let mut log = Ledger::new();
        // Two genuine, unrelated records, then one real RELEASE through the audited path — so the
        // ledger carries both a Seal and an Unseal that a careless refusal could overwrite.
        log.append(SUBJECT, key_object_id(secret), Access::Seal, 100);
        log.append([0x01; 32], key_object_id(signing), Access::Seal, 101);
        let cap = v.cap_for(secret, Rights::SIGN);
        let a1 = approval_for(&xi1, Op::Sign, secret);
        let a2 = approval_for(&xi2, Op::Sign, secret);
        v.sign_logged(&mut log, SUBJECT, 102, &cap, secret, MSG, &[a1, a2])
            .expect("the fixture's own release must succeed");
        (v, log, secret, signing, xi1, xi2)
    }

    /// Run one audited operation with the given cap and approvals, returning only whether it was
    /// refused and with which error — every wrapper returns a different `Ok` type.
    #[allow(clippy::too_many_arguments)]
    fn call(
        v: &Vault,
        log: &mut Ledger,
        op: Op,
        cap: &synthyrion_capauth::SealedCap,
        h: KeyHandle,
        approvals: &[keyvault::Approval],
    ) -> Result<(), VaultError> {
        match op {
            Op::Sign => v.sign_logged(log, SUBJECT, AT, cap, h, MSG, approvals).map(|_| ()),
            Op::Encrypt => v.encrypt_logged(log, SUBJECT, AT, cap, h, &NONCE, MSG, approvals).map(|_| ()),
            Op::Decrypt => v.decrypt_logged(log, SUBJECT, AT, cap, h, &SEALED, approvals).map(|_| ()),
            Op::SignPq => v.sign_pq_logged(log, SUBJECT, AT, cap, h, MSG, approvals, &[0u8; 32]).map(|_| ()),
            Op::PublicKey => v.public_key_logged(log, SUBJECT, AT, cap, h).map(|_| ()),
        }
    }

    // ── PREMISE: the ledger is populated, the quorum is genuinely satisfiable, and the vault is not a
    //    component that refuses everything. Without all three the sweep below proves nothing. ──
    {
        let (v, mut log, secret, signing, xi1, xi2) = world();
        assert_eq!(log.len(), 3, "PREMISE: two seals and one real release are already on the ledger");
        assert_eq!(log.entries()[2].access, Access::Unseal, "PREMISE: a release WAS recorded as one");
        assert!(log.verify().is_ok(), "PREMISE: the chain verifies before anything is refused");
        assert_eq!(v.approver_count(secret), QUORUM as usize, "PREMISE: the quorum is satisfiable");
        assert_eq!(v.approver_count(signing), QUORUM as usize, "PREMISE: on both keys");
        assert!(v.contains(secret) && v.contains(signing), "PREMISE: both keys are sealed");
        // Every one of the five entry points SUCCEEDS with a genuine cap and a real 2-of-2 quorum, so
        // no refusal below can be credited to an operation that never works.
        for op in ALL_OPS {
            let h = if on_signing_key(op) { signing } else { secret };
            let cap = v.cap_for(h, needed_right(op));
            let approvals = if QUORUM_OPS.contains(&op) {
                vec![approval_for(&xi1, op, h), approval_for(&xi2, op, h)]
            } else {
                Vec::new()
            };
            let r = call(&v, &mut log, op, &cap, h, &approvals);
            // `decrypt` refuses the all-zero blob AFTER the quorum, which is the point: it proves the
            // authority and threshold gates were both passed. Every other op must succeed outright.
            if op == Op::Decrypt {
                assert_eq!(r, Err(VaultError::Denied), "PREMISE: decrypt gets past both gates to the blob");
            } else {
                assert!(r.is_ok(), "PREMISE: {op:?} succeeds with a genuine cap and a real quorum");
            }
        }
    }

    // ── THE CANDIDATE SET, twice. ──
    #[derive(Clone, Copy, Debug)]
    enum Bad {
        ForeignAuthority,
        AttenuatedBelowTheRight,
        NamesTheOtherKey,
        Revoked,
        NoApprovals,
        OneOfTwo,
        SameApproverTwice,
    }
    const CAP_FAMILIES: [Bad; 4] =
        [Bad::ForeignAuthority, Bad::AttenuatedBelowTheRight, Bad::NamesTheOtherKey, Bad::Revoked];
    const QUORUM_FAMILIES: [Bad; 3] = [Bad::NoApprovals, Bad::OneOfTwo, Bad::SameApproverTwice];

    let mut candidates: Vec<(Op, Bad)> = Vec::new();
    for op in ALL_OPS {
        for bad in CAP_FAMILIES {
            candidates.push((op, bad));
        }
    }
    for op in QUORUM_OPS {
        for bad in QUORUM_FAMILIES {
            candidates.push((op, bad));
        }
    }
    assert_eq!(
        candidates.len(),
        ALL_OPS.len() * CAP_FAMILIES.len() + QUORUM_OPS.len() * QUORUM_FAMILIES.len(),
        "5 entry points x 4 bad capabilities + 4 quorum ops x 3 shortfalls, as arithmetic"
    );
    assert_eq!(candidates.len(), 32, "thirty-two refusals — a silent shrink fails here");

    let attacker = CapAuthority::new([0xEE; 32]);
    let mut violations: Vec<String> = Vec::new();

    // ── EACH REFUSAL AGAINST A FRESHLY REBUILT WORLD. ──
    for &(op, bad) in &candidates {
        let (mut v, mut log, secret, signing, xi1, xi2) = world();
        let h = if on_signing_key(op) { signing } else { secret };
        let other = if on_signing_key(op) { secret } else { signing };
        let right = needed_right(op);

        let cap = match bad {
            Bad::ForeignAuthority => attacker.mint(ObjKind::Vault, h.0, right),
            // READ is a real right this vault never demands, so the cap verifies and still cannot drive
            // the operation — an authority failure, not a malformed capability.
            Bad::AttenuatedBelowTheRight => v.cap_for(h, right).attenuate(Rights::READ),
            Bad::NamesTheOtherKey => v.cap_for(other, right),
            Bad::Revoked => {
                let c = v.cap_for(h, right);
                v.revoke_key(h);
                c
            }
            _ => v.cap_for(h, right),
        };
        let approvals: Vec<keyvault::Approval> = match bad {
            Bad::OneOfTwo => vec![approval_for(&xi1, op, h)],
            Bad::SameApproverTwice => vec![approval_for(&xi2, op, h), approval_for(&xi2, op, h)],
            _ => Vec::new(),
        };

        let before: Vec<Entry> = log.entries().to_vec();
        let head_before = log.head();
        let anchor_before = log.anchor();
        let guard_before = (v.contains(h), v.approver_count(h), v.cap_generation());

        let r = call(&v, &mut log, op, &cap, h, &approvals);

        // CLAIM 1 — refused, and refused with the error the conjunct names. The quorum families must
        // report NeedMoreApprovals with the count actually reached, not a bare denial: an authority
        // answer for a threshold shortfall tells an honest caller to go find a capability it already
        // has, and hides from the audit that the approvers are the thing missing.
        let expected = match bad {
            Bad::NoApprovals => Err(VaultError::NeedMoreApprovals { have: 0, need: QUORUM }),
            Bad::OneOfTwo | Bad::SameApproverTwice => {
                Err(VaultError::NeedMoreApprovals { have: 1, need: QUORUM })
            }
            _ => Err(VaultError::Denied),
        };
        if r != expected {
            violations.push(format!("{op:?} / {bad:?}: returned {r:?}, expected {expected:?}"));
        }

        // CLAIM 2 — EXACTLY ONE new entry. Not "at least one": a refusal that files twice inflates the
        // record of an attacker's attempts and a refusal that files none erases it.
        if log.len() != before.len() + 1 {
            violations.push(format!(
                "{op:?} / {bad:?}: the ledger went from {} entries to {} — the denial must be exactly one",
                before.len(),
                log.len()
            ));
            continue;
        }
        // CLAIM 3 — every entry that was already there is byte-identical.
        if log.entries()[..before.len()] != before[..] {
            violations.push(format!("{op:?} / {bad:?}: the refusal REWROTE the ledger's history"));
        }
        // CLAIM 4 — the new entry is the right record: a denial, this subject, this key, this tick.
        let e = &log.entries()[before.len()];
        if e.access != Access::Denied {
            violations.push(format!("{op:?} / {bad:?}: filed as {:?}, not Denied", e.access));
        }
        if e.subject != SUBJECT {
            violations.push(format!("{op:?} / {bad:?}: the denial names the wrong subject"));
        }
        if e.object != key_object_id(h) {
            violations.push(format!("{op:?} / {bad:?}: the denial names the wrong key object"));
        }
        if e.at != AT || e.index != before.len() as u64 {
            violations.push(format!("{op:?} / {bad:?}: the denial carries the wrong tick or index"));
        }
        // CLAIM 5 — the chain moved forward and still verifies.
        if log.head() == head_before {
            violations.push(format!("{op:?} / {bad:?}: an appended denial did not move the head"));
        }
        if log.anchor() == anchor_before {
            violations.push(format!("{op:?} / {bad:?}: the anchor did not move with the chain"));
        }
        if log.verify().is_err() {
            violations.push(format!("{op:?} / {bad:?}: the chain no longer verifies"));
        }
        // GUARD, not a claim (WD-24.1): all five operations take `&self`, so the vault cannot have
        // moved. Carried so a future signature change that makes it `&mut self` is caught here.
        if (v.contains(h), v.approver_count(h), v.cap_generation()) != guard_before {
            violations.push(format!("{op:?} / {bad:?}: GUARD — the vault itself moved"));
        }
    }

    // ── ALL THIRTY-TWO IN SEQUENCE AGAINST ONE LEDGER: the count is the claim, stated against a
    //    denominator, so a wrapper that drops one denial in every N is caught. ──
    {
        let (mut v, mut log, secret, signing, xi1, _xi2) = world();
        let start = log.len();
        let mut filed = 0usize;
        for &(op, bad) in &candidates {
            let h = if on_signing_key(op) { signing } else { secret };
            let other = if on_signing_key(op) { secret } else { signing };
            let right = needed_right(op);
            let cap = match bad {
                Bad::ForeignAuthority => attacker.mint(ObjKind::Vault, h.0, right),
                Bad::AttenuatedBelowTheRight => v.cap_for(h, right).attenuate(Rights::READ),
                Bad::NamesTheOtherKey => v.cap_for(other, right),
                Bad::Revoked => {
                    let c = v.cap_for(h, right);
                    v.revoke_key(h);
                    c
                }
                _ => v.cap_for(h, right),
            };
            let approvals: Vec<keyvault::Approval> = match bad {
                Bad::OneOfTwo | Bad::SameApproverTwice => vec![approval_for(&xi1, op, h)],
                _ => Vec::new(),
            };
            if call(&v, &mut log, op, &cap, h, &approvals).is_err() {
                filed += 1;
            }
        }
        if filed != candidates.len() {
            violations.push(format!("only {filed} of {} candidates were refused at all", candidates.len()));
        }
        if log.len() != start + candidates.len() {
            violations.push(format!(
                "{} refusals produced {} ledger entries — the attempts must not vanish",
                candidates.len(),
                log.len() - start
            ));
        }
        if log.entries()[start..].iter().any(|e| e.access != Access::Denied) {
            violations.push("a refusal in the sequence was filed as something other than Denied".into());
        }
        if log.verify().is_err() {
            violations.push("the chain does not verify after thirty-two denials".into());
        }
    }
    assert!(violations.is_empty(), "a refused audited operation was not recorded correctly: {violations:#?}");

    // ── CONTROL: the ledger records the DIFFERENCE. The same operations, with a genuine cap and a
    //    real two-of-two quorum, are released — and land as `Unseal`, not `Denied`. Without this a
    //    wrapper that filed `Denied` for absolutely everything would satisfy every claim above. ──
    {
        let (v, mut log, secret, signing, xi1, xi2) = world();
        let start = log.len();
        for op in [Op::Sign, Op::Encrypt, Op::SignPq, Op::PublicKey] {
            let h = if on_signing_key(op) { signing } else { secret };
            let cap = v.cap_for(h, needed_right(op));
            let approvals = if QUORUM_OPS.contains(&op) {
                vec![approval_for(&xi1, op, h), approval_for(&xi2, op, h)]
            } else {
                Vec::new()
            };
            assert!(call(&v, &mut log, op, &cap, h, &approvals).is_ok(), "CONTROL: {op:?} is released");
        }
        assert_eq!(log.len(), start + 4, "CONTROL: four releases, four records");
        assert!(
            log.entries()[start..].iter().all(|e| e.access == Access::Unseal),
            "CONTROL: a release is filed as Unseal — the ledger tells the two outcomes apart"
        );
        assert!(log.verify().is_ok(), "CONTROL: the chain still verifies");
        // And the denial record is reachable BY KEY, which is what makes it evidence rather than a
        // line in a file: everything ever recorded against this key, in order.
        let against_secret = log.accesses_to(&key_object_id(secret));
        assert!(
            against_secret.len() >= 3,
            "CONTROL: the key's own history is queryable, got {}",
            against_secret.len()
        );
    }
}
