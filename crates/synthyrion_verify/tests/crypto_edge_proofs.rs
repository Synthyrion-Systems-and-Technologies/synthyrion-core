// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — proofs at the EDGES of the crypto surface: the inputs a caller or an attacker supplies
//! that the happy path never produces.
//!
//! `tier5_proofs.rs` S8–S11 prove the crypto works: SHA-512 against FIPS 180-4, every single-byte
//! ledger tamper caught, every altered message rejected by WOTS, every signature bound to its Merkle
//! root. Those are the right properties and they are all about **well-formed** inputs.
//!
//! This file is about the other kind. A verifier is the one function in a system that is guaranteed
//! to be handed hostile input, and the failure that matters there is not "rejects a good signature"
//! — it is **panics**, because a panic in a verifier is a crash triggered by whatever the sender
//! chose to send.
//!
//!   C1 `mss::verify` IS TOTAL — no `height`, however absurd, can panic it, and no honest signature
//!      is lost to the range check that makes it so.
//!   C2 `capacity` IS TOTAL AND EXACT — `2^height` where that is representable, saturating rather
//!      than shifting out of range beyond it.
//!   C3 A SIGNATURE OF THE WRONG LENGTH IS REFUSED — at every truncation point and every extension,
//!      by `pk_from_sig` and by `verify` alike.
//!   C4 THE LEDGER REFUSES A REORDERED, DUPLICATED OR RELINKED CHAIN — the tampers S9's byte flips
//!      do not reach, each named at the entry where it starts.
//!   W1 THE SIGNER'S OWN DIGIT VECTOR MATCHES THE DOCUMENTED SCHEME — recovered from the signatures
//!      themselves by counting hash steps, so the claim is about `pqsig` and not about a
//!      reimplementation of it sitting in the test file.
//!   W2 NO FORWARD FORGERY — **the security argument of the whole signature scheme**, and nothing in
//!      this tree had checked it. The attack is built from the OBSERVED chain positions and handed
//!      to `verify`, which refuses it.
//!   W3 THE CHECKSUM SPANS ITS RANGE AT THE EXTREMES — the all-zero and all-`0xFF` messages are the
//!      two ends of the forward-forgery order, where only the checksum stands between them.
//!   W4 A CHECKSUM DROP OF **ANY** SIZE IS VISIBLE — over every drop the sum can take, 1 to 1920. A
//!      checksum one digit too narrow is invisible to any sample whose drops are small, and every
//!      other property here moves it by at most 15.
//!
//! # What this found
//!
//! `MerkleKey::capacity` was `1u32 << self.height` and `mss::verify` guarded on
//! `sig.index >= (1u32 << height)`. Both **panic under `debug-assertions` for `height >= 32`** and
//! both **silently mask the shift in a release build** — `1u32 << 32` becomes `1`, so an absurd
//! height produced a plausible-looking one-leaf answer instead of an error. Two different wrong
//! behaviours from one expression, selected by the optimisation level.
//!
//! `verify` only escaped notice because `||` short-circuits: the path-length check runs first and is
//! almost always false. Reaching the shift needs a signature whose path length equals the declared
//! height, which `MerkleSig`'s public fields make constructible in one line.

use synthyrion_verify::ledger::{Entry, Ledger};
use synthyrion_verify::mss::{self, MerkleSig, MAX_HEIGHT};
use synthyrion_verify::{for_all_in, for_all_in_deciding, pqsig};
use synthyrion_verify::ledger::sha512;
use synthyrion_verify::sha3::sha3_512;

/// A tree small enough to generate instantly and tall enough to have a real authentication path.
const H: u32 = 3;

// ── C1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_c1_verify_is_total_over_every_declared_height() {
    let mut key = mss::MerkleKey::keygen(&[0x51u8; 64], H);
    let root = key.root;
    let msg = sha512(b"a proof ledger head");
    let good = key.sign(&msg).expect("a leaf must be available");
    assert!(mss::verify(&root, H, &msg, &good), "the honest signature must verify");

    // Every height from 0 to 64 and beyond, against a signature whose path length is made to MATCH
    // the declared height — which is what it takes to get past the short-circuiting length check and
    // reach the `1u32 << height` that used to panic. `MerkleSig`'s fields are public, so this is a
    // shape any caller can hand the verifier.
    let v = for_all_in(0, 200, |h| {
        let h = h as u32;
        let forged = MerkleSig {
            index: 0,
            wots: good.wots.clone(),
            path: vec![[0u8; 64]; h as usize],
        };
        // Must not panic, and must not verify: the path is fabricated.
        !mss::verify(&root, h, &msg, &forged)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "C1 FAILED — a declared height either panicked the verifier or verified a forged path: {v:?}"
    );

    // The specific values that used to panic, named so a regression names itself.
    for h in [32u32, 33, 63, 64, 65, 1000, u32::MAX] {
        let forged = MerkleSig {
            index: 0,
            wots: good.wots.clone(),
            path: vec![[0u8; 64]; (h as usize).min(64)],
        };
        assert!(!mss::verify(&root, h, &msg, &forged), "height {h} must be refused, not shifted");
    }

    // And the range check costs nothing real: every height a key can actually be built at still
    // verifies its own signatures. A guard that rejected honest signatures would be a worse defect
    // than the panic it removed.
    let v = for_all_in(0, 6, |h| {
        let h = h as u32;
        let mut k = mss::MerkleKey::keygen(&[0x52u8; 64], h);
        let m = sha512(&h.to_be_bytes());
        let s = k.sign(&m).expect("a fresh key has a leaf");
        mss::verify(&k.root, h, &m, &s)
            // ...and only at its own height.
            && (0u32..8).filter(|&o| o != h).all(|o| !mss::verify(&k.root, o, &m, &s))
    });
    assert!(v.is_proven_nonvacuous(), "C1 FAILED — an honest signature was refused: {v:?}");
}

// ── C2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_c2_capacity_is_two_to_the_height_and_saturates_rather_than_shifting_out_of_range() {
    // `capacity` is what `sign` compares against to decide whether a leaf is left, so a wrong answer
    // is not a cosmetic one: too large and the key signs past its leaves, too small and it refuses
    // while leaves remain. The reference is computed by repeated doubling — a different route to
    // `2^height` than a shift.
    // Bounded at 6: keygen is 2^height WOTS keygens and each of those is 131 chains of 15 SHA-512
    // rounds, so height 12 alone is ~8M hashes and the property took 80 seconds. A proof that is too
    // slow to run is a proof that gets commented out.
    let v = for_all_in(0, 6, |h| {
        let h = h as u32;
        let k = mss::MerkleKey::keygen(&[0x53u8; 64], h);
        let mut reference = 1u32;
        for _ in 0..h {
            reference *= 2;
        }
        k.capacity() == reference && k.capacity() as usize == (1usize << h)
    });
    assert!(v.is_proven_nonvacuous(), "C2 FAILED — capacity is not 2^height: {v:?}");

    assert_eq!(MAX_HEIGHT, 31, "the documented ceiling is the u32 index width");
    let k = mss::MerkleKey::keygen(&[0x54u8; 64], 4);
    assert_eq!(k.capacity(), 16);
    assert_eq!(k.used(), 0, "a fresh key has used no leaves");

    // Beyond the representable range the answer SATURATES rather than shifting out of range.
    //
    // The first draft of this property could not reach that branch and reported success anyway —
    // `keygen` panics before it can build a tall key, so every `capacity()` call here was in range,
    // and re-inducing the original `1u32 << self.height` left the property green. A check that
    // cannot fail, found in the middle of writing the checks that catch checks that cannot fail.
    //
    // The branch IS reachable, because `MerkleKey::height` is a **public field**: a caller who holds
    // a key can set it to anything, and `capacity` then shifts by whatever they chose. That is the
    // real exposure and it is what the property now exercises.
    let v = for_all_in(0, 200, |h| {
        let mut k = mss::MerkleKey::keygen(&[0x56u8; 64], 2);
        k.height = h as u32; // the public field, set out of range
        let c = k.capacity(); // must not panic, in either build profile
        if h <= MAX_HEIGHT as u64 {
            c as u64 == 1u64 << h
        } else {
            c == u32::MAX
        }
    });
    assert!(
        v.is_proven_nonvacuous(),
        "C2 FAILED — capacity shifted out of range instead of saturating: {v:?}"
    );
    // Both sides of the boundary occur in that sweep, or it is one branch with a dead partner.
    // Both sides of the boundary occur in that sweep, or it is one branch with a dead partner. A
    // `const` assertion cannot fail at run time, so it is stated as a `const` block: the compiler
    // refuses the build rather than a test reporting a check it could not have performed.
    const _: () = assert!(
        MAX_HEIGHT < 200,
        "the sweep must cross MAX_HEIGHT, or the saturating branch is never reached"
    );

    // The leaf counter advances exactly once per signature and stops at capacity — the property that
    // makes WOTS's one-time rule enforceable rather than advisory.
    // The combinators take `Fn`, not `FnMut` — a proof predicate is required to be pure — and
    // signing advances state, so the key goes behind a `RefCell`. Stated rather than worked around
    // silently: the purity requirement is the reason `for_all` cannot be handed a stateful predicate
    // by accident, and it is doing its job here.
    let key = core::cell::RefCell::new(mss::MerkleKey::keygen(&[0x55u8; 64], H));
    let v = for_all_in(0, (1u64 << H) - 1, |i| {
        let mut k = key.borrow_mut();
        let before = k.used();
        let sig = k.sign(&sha512(&i.to_be_bytes()));
        sig.is_some() && k.used() == before + 1 && before == i as u32
    });
    assert!(v.is_proven_nonvacuous(), "C2 FAILED — the leaf index did not advance once per signature: {v:?}");
    assert_eq!(key.borrow().used(), key.borrow().capacity());
    let v = for_all_in(0, 20, |_| key.borrow_mut().sign(&sha512(b"one too many")).is_none());
    assert!(v.is_proven_nonvacuous(), "C2 FAILED — an exhausted key signed again: {v:?}");
}

// ── C3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_c3_a_signature_of_the_wrong_length_is_refused_at_every_length() {
    // `pk_from_sig` indexes `sig.0[i]` for `i` in `0..LEN`, so the length check is the only thing
    // between a short signature and an out-of-bounds panic in a verifier. Checked at EVERY length
    // rather than at one, because a check written as `< LEN` instead of `!= LEN` passes a
    // single-truncation test and lets every longer signature through.
    let seed = [0x61u8; 64];
    let pk = pqsig::keygen(&seed);
    let msg = sha512(b"the head");
    let good = pqsig::sign(&seed, &msg);
    assert!(pqsig::verify(&pk, &msg, &good), "the honest signature must verify");
    let len = good.0.len();

    // Every truncation, from empty to one short.
    let v = for_all_in(0, len as u64 - 1, |n| {
        let mut short = good.clone();
        short.0.truncate(n as usize);
        pqsig::pk_from_sig(&msg, &short).is_none() && !pqsig::verify(&pk, &msg, &short)
    });
    assert!(v.is_proven_nonvacuous(), "C3 FAILED — a truncated signature was accepted: {v:?}");

    // Every extension, up to double length.
    let v = for_all_in(1, len as u64, |extra| {
        let mut long = good.clone();
        for _ in 0..extra {
            long.0.push([0u8; 64]);
        }
        pqsig::pk_from_sig(&msg, &long).is_none() && !pqsig::verify(&pk, &msg, &long)
    });
    assert!(v.is_proven_nonvacuous(), "C3 FAILED — an over-long signature was accepted: {v:?}");

    // The exact length is the only one accepted — the control, without which "refuses everything"
    // would satisfy both properties above.
    assert_eq!(good.0.len(), len);
    assert!(pqsig::pk_from_sig(&msg, &good).is_some());
    assert!(pqsig::verify(&pk, &msg, &good));
}

// ── C4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_c4_the_ledger_refuses_a_reordered_duplicated_or_relinked_chain() {
    // S9 flips bytes inside payloads. These are the tampers that leave every payload and every stored
    // hash untouched and rearrange the RECORDS — which is what an attacker with write access to a log
    // file actually does, and which the hash of an individual entry cannot see. Only the sequence
    // number and the back-link catch them.
    let mut led = Ledger::new();
    for k in 0u8..8 {
        led.append(&[k, k.wrapping_mul(31), 0x5A]);
    }
    assert_eq!(led.verify(), Ok(()), "an untampered chain must verify");
    let original: Vec<Entry> = led.entries().to_vec();
    let n = original.len();

    // Swapping any two entries must be caught, and caught at the EARLIER of the two — an auditor
    // sent to the wrong record is an auditor who finds nothing.
    let v = for_all_in_deciding(0, (n * n) as u64 - 1, |i| {
        let (a, b) = ((i / n as u64) as usize, (i % n as u64) as usize);
        if a == b {
            return None; // not a swap — DECLARED, because `t.swap(a, a)` is the untampered chain
        }
        let mut t = original.clone();
        t.swap(a, b);
        Some(Ledger::from_entries(t).verify() == Err(a.min(b) as u64))
    });
    assert!(v.is_proven_nonvacuous(), "C4 FAILED — a reordered chain verified: {v:?}");
    // The diagonal is `n` of the `n²` pairs and it is the only part of the product that is NOT a
    // tamper. Counted as passes it inflated this property by exactly the amount that would let a
    // shrinking chain hide: at `n = 1` every pair is diagonal, and the old form would have reported
    // `Proven { cases: 1 }` for a proof that swapped nothing.
    assert_eq!(
        (v.decided(), v.skipped(), v.enumerated()),
        ((n * n - n) as u64, n as u64, (n * n) as u64),
        "C4: exactly the diagonal must be declined, and every other ordered pair must be a real swap"
    );

    // Duplicating any entry at the end must be caught at the duplicate's position.
    let v = for_all_in(0, n as u64 - 1, |i| {
        let mut t = original.clone();
        t.push(original[i as usize].clone());
        Ledger::from_entries(t).verify() == Err(n as u64)
    });
    assert!(v.is_proven_nonvacuous(), "C4 FAILED — a duplicated entry verified: {v:?}");

    // Deleting any entry BUT THE LAST must be caught at that entry's index.
    let v = for_all_in(0, n as u64 - 2, |i| {
        let mut t = original.clone();
        t.remove(i as usize);
        Ledger::from_entries(t).verify() == Err(i)
    });
    assert!(v.is_proven_nonvacuous(), "C4 FAILED — a deleted interior entry verified: {v:?}");

    // TRUNCATION OF THE TAIL IS NOT DETECTABLE BY `verify`, and this property found that by
    // asserting the opposite first. Dropping the last entry leaves a chain that is internally
    // perfect — every sequence number, every back-link and every hash is consistent, because they
    // always were. The module documents exactly this and says what to do about it ("anchor
    // `Ledger::head` somewhere out of the writer's control"), so the fix is not to the code; the
    // finding is that the limit had never been asserted, and an unasserted limit is one somebody
    // eventually forgets is there.
    //
    // Pinned at EVERY truncation length, so "the chain still verifies" is a stated fact and the
    // anchored head is shown to be the only thing that catches it.
    let anchored = led.head();
    let v = for_all_in(1, n as u64 - 1, |cut| {
        let mut t = original.clone();
        t.truncate(n - cut as usize);
        let l = Ledger::from_entries(t);
        // Internally consistent...
        l.verify() == Ok(())
            // ...and caught ONLY by comparing the head to the anchor.
            && l.head() != anchored
            && l.len() == n - cut as usize
    });
    assert!(
        v.is_proven_nonvacuous(),
        "C4 FAILED — the documented truncation limit does not behave as documented: {v:?}"
    );

    // Breaking any back-link must be caught at that entry — this is the check that makes the chain a
    // chain rather than a list of independently hashed records.
    let v = for_all_in(1, n as u64 - 1, |i| {
        let mut t = original.clone();
        t[i as usize].prev = [0u8; 64];
        Ledger::from_entries(t).verify() == Err(i)
    });
    assert!(v.is_proven_nonvacuous(), "C4 FAILED — a broken back-link verified: {v:?}");

    // `record` is injective in both of its arguments — the label and the flag. A ledger in which
    // "proven" and "refuted" hash the same is a ledger that records nothing.
    let v = for_all_in(0, 200, |i| {
        let mut a = Ledger::new();
        let mut b = Ledger::new();
        let ha = a.record(&format!("check-{i}"), true);
        let hb = b.record(&format!("check-{i}"), false);
        let mut c = Ledger::new();
        let hc = c.record(&format!("check-{}", i + 1), true);
        ha != hb && ha != hc && a.verify() == Ok(()) && a.len() == 1 && !a.is_empty()
    });
    assert!(v.is_proven_nonvacuous(), "C4 FAILED — record is not injective: {v:?}");

    // An empty ledger is consistent, and its head is the all-zero anchor every chain starts from.
    let empty = Ledger::new();
    assert_eq!(empty.verify(), Ok(()));
    assert_eq!(empty.head(), [0u8; 64]);
    // `len` and `is_empty` must agree with the entry list they report on — a `len` that drifted from
    // `entries` would make every "the chain has N records" reading wrong without any hash noticing.
    assert!(empty.is_empty() && empty.entries().is_empty());
    assert_eq!(empty.len(), empty.entries().len());
    assert_eq!(led.len(), led.entries().len());
    assert_eq!(led.len(), n);
    assert!(!led.is_empty());
}


// ══ the WOTS security argument ═══════════════════════════════════════════════════════════════════
//
// `pqsig` is a Winternitz one-time signature: the signature for chain `i` is the secret start hashed
// `d[i]` times, and the public key element is that start hashed `W - 1` times. So ANYONE holding a
// signature can hash a chain FORWARD — that is the operation the scheme is built on — and could
// therefore sign any message whose digits are all greater than or equal to the signed message's.
//
// The checksum is what stops that, and the module says so in one line: "Checksum prevents forging a
// message by only *increasing* digits (which is easy — hash forward)." It is the entire security
// argument, and nothing in this tree had checked it. S10 quantifies over every altered message and
// finds them all rejected, which is the right property for a RANDOM alteration — but a forward
// forgery is not a random alteration, and S10 never constructs one.
//
// # How the subject is observed, and why the first draft of this section was worthless
//
// The obvious way to write these is to reimplement the digit scheme in the test and reason about the
// numbers. **That is a check with no subject.** The first draft did exactly that, and the
// falsifiability campaign caught it: inverting the checksum inside `pqsig::digits` — a defect that
// hands an attacker the whole scheme — left W1 and W3 GREEN, because they were arithmetic statements
// about the test's own copy and never called anything.
//
// So the digit vector is instead **recovered from the signer's own output**. For a fixed seed every
// chain has the same secret start, so two signatures put chain `k` at two points on one chain, and
// the number of SHA-512 steps from one to the other is observable by taking them:
//
//     forward_steps(sig_m.0[k], sig_m2.0[k])  ==  Some(n)   <=>  d2[k] == d[k] + n
//                                             ==  None      <=>  d2[k] <  d[k]
//
// Everything below is built on that. It needs no private function, it is exactly the capability the
// attacker has, and a defect anywhere in `digits`, `chain` or `sign` changes it.

/// The documented digit vector: the 64-byte message as 128 base-16 digits, high nibble first, then
/// `sum(W - 1 - d[i])` in three more base-16 digits, most significant first. `W` is 16, so the sum
/// runs `0 ..= 128 * 15`.
///
/// This is a statement of the SCHEME, taken from the module's prose. W1 is what ties it to the code:
/// on its own it is a second implementation with no authority over the first.
fn scheme_digits(msg: &[u8; 64]) -> [usize; 131] {
    let mut d = [0usize; 131];
    for (i, &b) in msg.iter().enumerate() {
        d[i * 2] = (b >> 4) as usize;
        d[i * 2 + 1] = (b & 0x0F) as usize;
    }
    let cksum: usize = d[..128].iter().map(|&di| 15 - di).sum();
    d[128] = (cksum >> 8) & 0x0F;
    d[129] = (cksum >> 4) & 0x0F;
    d[130] = cksum & 0x0F;
    d
}

/// SHA3-512 applied `n` times — the chain operation, and the only thing an attacker holding a
/// signature can do for free.
///
/// Migrated 2026-08-22 alongside `pqsig::chain` (work-queue D5, lane FX): this is an INDEPENDENT
/// reimplementation of the chain step used to observe `pqsig`'s internal behaviour from outside the
/// module, and it has no authority of its own — see the doc on `scheme_digits`. Left on `sha512` after
/// `pqsig::chain` moved, W1/W3 below would fail LOUDLY (they did, on the first run of this migration):
/// a chain re-hashed with the old function from a signature produced by the new one never lands on the
/// signature's actual forward positions. That is the §9f positive control working as intended — this
/// helper computing the wrong function is not silent, it fails the very proofs it exists to drive.
fn chain_forward(mut x: [u8; 64], n: usize) -> [u8; 64] {
    for _ in 0..n {
        x = sha3_512(&x);
    }
    x
}

/// How many forward hash steps take `from` to `to`, or `None` if no number up to `W - 1` does.
///
/// This is the observation the whole section rests on, and it is exactly the attacker's move.
fn forward_steps(from: [u8; 64], to: [u8; 64]) -> Option<usize> {
    let mut x = from;
    for n in 0..=15usize {
        if x == to {
            return Some(n);
        }
        x = sha3_512(&x);
    }
    None
}

/// A message, and a variant of it in which one nibble has been INCREASED — the attacker's target.
/// `None` when the chosen nibble is already maximal and cannot be raised.
fn raised_pair(i: u64) -> Option<([u8; 64], [u8; 64])> {
    let base = sha512(&i.to_be_bytes());
    let pos = (i % 64) as usize;
    // `% 2 == 0` rather than `is_multiple_of(2)`: that method is stable only since Rust 1.87 and the
    // PUBLISHED manifest promises `rust-version = "1.81"`, so the method made the shipped test suite
    // uncompilable on 1.81-1.86. `%` is also what the rest of this file already uses (see `nib % 2`).
    //
    // The `allow` is load-bearing, not cosmetic: `clippy::manual_is_multiple_of` now fires on this
    // line under `-D warnings`, and taking its suggestion would trade a clean lint for a broken
    // MSRV — the exact swap the comment above exists to prevent. Revisit only when the published
    // `rust-version` moves to 1.87 or later, at which point the suggestion becomes correct.
    #[allow(clippy::manual_is_multiple_of)]
    let high = (i / 64) % 2 == 0;
    let nibble = if high { base[pos] >> 4 } else { base[pos] & 0x0F } as u64;
    if nibble == 0x0F {
        return None; // already maximal; there is no forward step to take here
    }
    let bump = (i / 128) % (0x0F - nibble) + 1;
    let mut raised = base;
    raised[pos] = if high {
        (base[pos] & 0x0F) | (((nibble + bump) as u8) << 4)
    } else {
        (base[pos] & 0xF0) | ((nibble + bump) as u8)
    };
    Some((base, raised))
}

/// A pair whose checksum falls by EXACTLY `step`, built by raising message nibbles from all-zero.
///
/// `raised_pair` moves one nibble, so the checksum falls by at most 15 and only the bottom digit ever
/// changes. **A checksum encoded one digit too narrow is completely invisible to that sample**: the
/// falsifiability campaign induced exactly that (`(cksum >> 8)` becoming `(cksum >> 12)`, which pins
/// the top digit at zero and throws away bits 8-11) and every property here stayed green. That is
/// vacuity by domain, in the shape the standing note warns about: the sample could not reach the
/// failure and reported that as success.
///
/// Every message digit rises here and none falls, so these are the attacker's pairs too — and the
/// checksum has to fall by `step` for that to be true, which is the whole point.
///
/// The message is all-zero, so every one of its 128 digits is 0 and can be raised by up to 15.
/// `step` therefore reaches 128 * 15 = 1920, which is the entire range the checksum can take.
fn checksum_step_pair(step: usize) -> ([u8; 64], [u8; 64]) {
    assert!(step <= 128 * 15, "the checksum cannot fall further than its own maximum");
    let zero = [0u8; 64];
    let mut raised = [0u8; 64];
    let (full, rest) = (step / 15, step % 15);
    for nib in 0..full {
        // Nibble `n` is the high half of byte n/2 when n is even, the low half when odd.
        raised[nib / 2] |= if nib % 2 == 0 { 0xF0 } else { 0x0F };
    }
    if rest > 0 {
        raised[full / 2] |= if full % 2 == 0 { (rest as u8) << 4 } else { rest as u8 };
    }
    (zero, raised)
}

/// The one seed every property here signs with. WOTS is one-time and these are not real signatures —
/// the same seed signs many messages on purpose, because that is what lets two signatures be compared
/// on the same chain, which is the observation the section is built on. It is also, precisely, the
/// key disclosure the scheme warns about: reuse is what makes the digit vector readable at all.
const SEED: [u8; 64] = [0x71u8; 64];

/// The sample W1 and W2 walk: half single-nibble raises, half whole-range checksum drops.
///
/// Index `i` below 100 takes a raised nibble; at or above it takes a checksum drop stepping across
/// `1..=1920`, so the sweep crosses every digit boundary of the three-digit encoding — including 256,
/// which is where a top digit that was never written stops being visible.
fn pair_of(i: u64) -> Option<([u8; 64], [u8; 64])> {
    if i < 100 {
        raised_pair(i)
    } else {
        let step = 1 + ((i - 100) * 19) as usize % (128 * 15);
        Some(checksum_step_pair(step))
    }
}

// ── W1 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_w1_the_signers_digit_vector_is_the_documented_one() {
    // The tie between the scheme and the code. Every property after this one reasons about digits,
    // and every one of them would be a statement about the test file rather than about `pqsig` if
    // this did not hold.
    //
    // For each pair and each of the 131 chains, the number of hash steps from one signature to the
    // other is TAKEN from the signatures and compared against what the documented scheme says it
    // should be. A wrong checksum, a wrong nibble order, a chain of the wrong length or an off-by-one
    // in `chain` all change this and nothing else has to notice.
    // The sample is BOTH shapes, and the second is not optional. `raised_pair` moves one nibble, so
    // the checksum falls by at most 15 and only its bottom digit ever moves — a checksum encoded one
    // digit too narrow agrees with the documented one on every pair of that kind. `checksum_step_pair`
    // sweeps the drop across the whole 1..=1920 range the sum can take, which is what reaches the
    // upper digits.
    let mut compared = 0usize;
    let v = for_all_in(0, 199, |i| {
        let Some((m, m2)) = pair_of(i) else { return true };
        let (s1, s2) = (pqsig::sign(&SEED, &m), pqsig::sign(&SEED, &m2));
        let (d, d2) = (scheme_digits(&m), scheme_digits(&m2));
        (0..131).all(|k| {
            let observed = forward_steps(s1.0[k], s2.0[k]);
            let documented = if d2[k] >= d[k] { Some(d2[k] - d[k]) } else { None };
            observed == documented
        })
    });
    assert!(
        v.is_proven_nonvacuous(),
        "W1 FAILED — the signer's chain positions are not the documented digit vector, so every \
         digit statement below is about the test file and not about `pqsig`: {v:?}"
    );

    // Both answers must occur across the sample, or the comparison is one-sided: a run in which
    // every chain was `None` would be satisfied by a `sign` that ignored the message entirely.
    let (mut advanced, mut unreachable) = (0usize, 0usize);
    for i in 0..200u64 {
        let Some((m, m2)) = pair_of(i) else { continue };
        let (s1, s2) = (pqsig::sign(&SEED, &m), pqsig::sign(&SEED, &m2));
        for k in 0..131 {
            compared += 1;
            match forward_steps(s1.0[k], s2.0[k]) {
                Some(n) if n > 0 => advanced += 1,
                Some(_) => {}
                None => unreachable += 1,
            }
        }
    }
    assert!(compared > 20_000, "only {compared} chains were compared");
    assert!(
        advanced > 0 && unreachable > 0,
        "W1 is one-sided: {advanced} chains advanced, {unreachable} unreachable — both must occur or \
         the comparison is between two constants"
    );
}

// ── W2 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_w2_no_forgery_can_be_reached_by_hashing_chains_forward() {
    // THE SECURITY ARGUMENT. An attacker holding a signature on `m` can hash any chain forward, so a
    // signature on `m2` is free to them whenever every chain of `m2` is forward-reachable from `m`'s.
    // The scheme survives only because that can never happen for `m2 != m`: raising a message digit
    // LOWERS the checksum, a lower checksum has a strictly smaller digit somewhere, and reaching it
    // would mean hashing BACKWARDS through SHA-512.
    //
    // Both halves are here, and the second is what makes it a statement about the code:
    //  1. at least one chain is NOT forward-reachable — observed by taking hash steps, not computed;
    //  2. the attack is built anyway, from those same observations, and `verify` refuses it.
    //
    // The pairs are ones where a nibble really was raised. A sample of unrelated messages would
    // satisfy (1) trivially — almost any two messages differ downward somewhere — and would never be
    // a pair the attacker would choose.
    let pk = pqsig::keygen(&SEED);
    let mut mounted = 0usize;

    let v = for_all_in(0, 199, |i| {
        let Some((m, target)) = pair_of(i) else { return true };
        let sig = pqsig::sign(&SEED, &m);
        if !pqsig::verify(&pk, &m, &sig) {
            return false; // the honest signature must verify, or nothing below means anything
        }
        let target_sig = pqsig::sign(&SEED, &target);

        // What the attacker can see: for each chain, how far forward the target sits, or that it is
        // behind them and therefore out of reach.
        let steps: Vec<Option<usize>> =
            (0..131).map(|k| forward_steps(sig.0[k], target_sig.0[k])).collect();

        // (1) The forgery is blocked: some chain cannot be reached by hashing forward.
        let blocked = steps.iter().any(Option::is_none);

        // (2) Mount it regardless — advance every chain that can be advanced and leave the rest,
        // which is the best position the attacker can reach.
        let mut forged = sig.clone();
        for (k, st) in steps.iter().enumerate() {
            if let Some(n) = st {
                forged.0[k] = chain_forward(sig.0[k], *n);
            }
        }
        blocked && !pqsig::verify(&pk, &target, &forged) && pqsig::verify(&pk, &m, &sig)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "W2 FAILED — a forgery built by hashing chains forward VERIFIED, or every chain of a raised \
         message was forward-reachable. Anyone holding one signature can sign a message of their \
         choosing: {v:?}"
    );

    for i in 0..200u64 {
        if pair_of(i).is_some() {
            mounted += 1;
        }
    }
    assert!(mounted > 150, "only {mounted} forgeries were actually mounted — W2 is mostly skips");

    // The control, without which a `verify` that refused everything would satisfy the above: the SAME
    // construction with the target equal to the message advances every chain by zero, reproduces the
    // honest signature exactly, and verifies.
    let m = sha512(b"a message that is its own target");
    let sig = pqsig::sign(&SEED, &m);
    let steps: Vec<Option<usize>> = (0..131).map(|k| forward_steps(sig.0[k], sig.0[k])).collect();
    assert!(steps.iter().all(|s| *s == Some(0)), "a signature is zero steps from itself");
    let mut identical = sig.clone();
    for (k, st) in steps.iter().enumerate() {
        identical.0[k] = chain_forward(sig.0[k], st.unwrap());
    }
    assert_eq!(identical, sig, "advancing every chain by zero must be the identity");
    assert!(pqsig::verify(&pk, &m, &identical), "and the result must still verify");
}

// ── W3 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_w3_the_two_extremes_are_blocked_only_by_the_checksum() {
    // The sharpest case the scheme has. The all-zero message puts every message digit at its minimum
    // and the checksum at its maximum; the all-`0xFF` message does the reverse. So EVERY message
    // chain of `0xFF` is forward-reachable from `0x00` — the attacker is one step from a signature on
    // a message of their choosing — and only the checksum chains can stop them.
    //
    // Observed rather than computed: the reachability of each chain is taken from the signatures, so
    // a `digits` whose checksum ran the wrong way, or whose top nibble came from the wrong bits,
    // shows up here as chains that ARE reachable.
    let pk = pqsig::keygen(&SEED);
    let (zero, ones) = ([0x00u8; 64], [0xFFu8; 64]);
    let s0 = pqsig::sign(&SEED, &zero);
    let s1 = pqsig::sign(&SEED, &ones);
    assert!(pqsig::verify(&pk, &zero, &s0) && pqsig::verify(&pk, &ones, &s1));

    let steps: Vec<Option<usize>> = (0..131).map(|k| forward_steps(s0.0[k], s1.0[k])).collect();

    // Every MESSAGE chain advances by the full 15 — the attacker's dream position.
    let v = for_all_in(0, 127, |k| steps[k as usize] == Some(15));
    assert!(
        v.is_proven_nonvacuous(),
        "W3 FAILED — the message chains do not run the full width between the two extremes, so this \
         is not the case it claims to be: {v:?}"
    );

    // And ONLY a checksum chain blocks it. If none did, the forgery below would succeed.
    assert!(
        (128..131).any(|k| steps[k].is_none()),
        "W3 FAILED — with every message digit at its maximum, the checksum is the only thing that \
         can block the forgery, and none of its chains did"
    );

    // Mounted, because the extreme case is the one worth seeing refused.
    let mut forged = s0.clone();
    for (k, st) in steps.iter().enumerate() {
        if let Some(n) = st {
            forged.0[k] = chain_forward(s0.0[k], *n);
        }
    }
    assert!(
        !pqsig::verify(&pk, &ones, &forged),
        "W3 FAILED — the all-maximal message was forged from a signature on the all-zero one"
    );

    // The reverse direction is blocked by the message digits themselves rather than by the checksum —
    // stated so the two mechanisms are not confused for one another.
    let back: Vec<Option<usize>> = (0..131).map(|k| forward_steps(s1.0[k], s0.0[k])).collect();
    assert!(
        (0..128).all(|k| back[k].is_none()),
        "W3: going the other way, every message chain must be out of reach"
    );

    // The documented scheme agrees about both extremes — which, given W1, is a statement about the
    // code. 128 * 15 = 1920 is the largest checksum the sum can produce, and three base-16 digits
    // must represent it exactly; an encoding that truncated would map two different checksums onto
    // one digit vector, and two messages with one digit vector share a signature.
    let (d0, d1) = (scheme_digits(&zero), scheme_digits(&ones));
    assert!(d0[..128].iter().all(|&x| x == 0) && d1[..128].iter().all(|&x| x == 15));
    assert_eq!(d1[128] * 256 + d1[129] * 16 + d1[130], 0, "0xFF gives a checksum of zero");
    assert_eq!(
        d0[128] * 256 + d0[129] * 16 + d0[130],
        128 * 15,
        "0x00 gives the maximum checksum, 1920, which the three digits must represent exactly"
    );
    let v = for_all_in(0, 128 * 15, |cksum| {
        ((cksum >> 8) & 0x0F) * 256 + ((cksum >> 4) & 0x0F) * 16 + (cksum & 0x0F) == cksum
    });
    assert!(
        v.is_proven_nonvacuous(),
        "W3 FAILED — three base-16 digits do not represent every reachable checksum: {v:?}"
    );
}

// ── W4 ───────────────────────────────────────────────────────────────────────────────────────────

#[test]
fn proof_w4_a_checksum_drop_of_any_size_is_visible() {
    // The width of the checksum, not merely its direction.
    //
    // Every other property here moves the checksum by at most 15, so only its bottom digit is ever
    // exercised, and a checksum encoded one digit too narrow agrees with a correct one on all of
    // them. That is not hypothetical: the falsifiability campaign induced it — `(cksum >> 8)` written
    // as `(cksum >> 12)`, which pins the top digit at zero and discards bits 8-11 — and **every W
    // property stayed green**. Two messages whose checksums differ by exactly 256 would then have
    // identical digit vectors, and identical digit vectors mean one signature signs both.
    //
    // So the drop is swept across the whole range the sum can take. Each pair raises message digits
    // only, which is exactly the attacker's position, and the forgery must be blocked at every size.
    let pk = pqsig::keygen(&SEED);
    let (zero, s0) = ([0u8; 64], pqsig::sign(&SEED, &[0u8; 64]));
    assert!(pqsig::verify(&pk, &zero, &s0), "the honest signature must verify");

    // The full sweep, at the digit level. W1 is what makes this a statement about `pqsig`: it
    // established that the signer's chain positions ARE this digit vector, over a sample that
    // includes these same drops.
    let v = for_all_in(1, 128 * 15, |step| {
        let (m, m2) = checksum_step_pair(step as usize);
        let (d, d2) = (scheme_digits(&m), scheme_digits(&m2));
        // Every message digit rises or holds — the attacker's position...
        let attacker_position = (0..128).all(|k| d2[k] >= d[k]);
        // ...the drop really is the one asked for...
        let drop = (d[128] * 256 + d[129] * 16 + d[130]) as i64
            - (d2[128] * 256 + d2[129] * 16 + d2[130]) as i64;
        // ...and a checksum digit is strictly smaller, which is the only thing that can block it.
        let blocked_by_checksum = (128..131).any(|k| d2[k] < d[k]);
        attacker_position && drop == step as i64 && blocked_by_checksum
    });
    assert!(
        v.is_proven_nonvacuous(),
        "W4 FAILED — a checksum drop was invisible in the digit vector, so a forgery of that size is \
         unopposed: {v:?}"
    );

    // Mounted at the sizes where a too-narrow encoding hides the drop: exact multiples of 16 and of
    // 256 are the values a dropped bottom or top digit respectively cannot see.
    let v = for_all_in(0, 40, |j| {
        let raw = match j % 4 {
            0 => 16 * (1 + j as usize / 4),
            1 => 256 * (1 + j as usize / 4).min(7),
            2 => 256 * (1 + j as usize / 4).min(7) + 1,
            _ => 16 * (1 + j as usize / 4) + 15,
        };
        let step = raw.clamp(1, 128 * 15);
        let (_, target) = checksum_step_pair(step);
        let target_sig = pqsig::sign(&SEED, &target);
        let steps: Vec<Option<usize>> =
            (0..131).map(|k| forward_steps(s0.0[k], target_sig.0[k])).collect();
        let mut forged = s0.clone();
        for (k, st) in steps.iter().enumerate() {
            if let Some(n) = st {
                forged.0[k] = chain_forward(s0.0[k], *n);
            }
        }
        steps.iter().any(Option::is_none) && !pqsig::verify(&pk, &target, &forged)
    });
    assert!(
        v.is_proven_nonvacuous(),
        "W4 FAILED — a forgery at a checksum-digit boundary was reachable by hashing forward: {v:?}"
    );

    // The 256 boundary, spelled out, because it is the one the induced defect hides and the one an
    // encoding that keeps only two digits gets wrong. 1920 and 1664 differ by exactly 256: their
    // bottom two digits are identical and ONLY the top digit tells them apart.
    let (_, at_256) = checksum_step_pair(256);
    let (d, d2) = (scheme_digits(&[0u8; 64]), scheme_digits(&at_256));
    assert_eq!(d[128] * 256 + d[129] * 16 + d[130], 1920);
    assert_eq!(d2[128] * 256 + d2[129] * 16 + d2[130], 1664);
    assert_eq!((d[129], d[130]), (d2[129], d2[130]), "the bottom two digits are the same...");
    assert!(d2[128] < d[128], "...and only the TOP digit distinguishes them");
}

// ── C4b — THE BACK-LINK GUARD, ACTUALLY REACHED ─────────────────────────────────────────────────
//
// # Why this exists: a measurement, not a hunch
//
// `synthyrion_guardmut replant synthyrion_verify ledger.rs:271` reported **SURVIVED** — `verify`'s
// `if e.prev != prev` can be neutralised and this crate's entire suite stays green. C4 above sweeps
// every broken back-link and asserts the exact sequence number, which looks like the strongest form
// of coverage available. It is not, and the reason is worth stating precisely, because it is a
// sharper version of "an `Err(_)` sweep measures the last guard in a chain":
//
// > `verify` returns `Result<(), u64>`. The back-link guard returns `Err(e.seq)` and the hash guard
// > one line below returns `Err(e.seq)` **as well** — the same variant AND the same value. So even
// > asserting the exact `Err(i)` cannot name which guard refused.
//
// C4 zeroes `t[i].prev` and leaves `t[i].hash` alone, so the entry's stored hash no longer matches
// `entry_hash(seq, &e.prev, &e.data)` and the HASH guard fires. Remove the back-link guard and C4
// still sees `Err(i)`, from the guard underneath. The back-link check was doing no work that any
// test could observe.
//
// The input it exists to refuse is a record whose back-link is wrong and whose **own hash is
// consistent anyway** — i.e. an adversary who did not just flip bytes but supplied a genuine record.
// `synthyrion_inbound`'s `rechain` is the same move: promote the attacker from "someone with an editor" to
// "someone who read the source". Here it needs no re-derivation of production code at all, because a
// second ledger manufactures such records for free: **splice an authentic entry out of chain B into
// chain A at the same index.** Its `seq` is right, its `hash` is genuinely its own — and its `prev`
// points into B's history, which is the one thing left to catch it.
//
// With the guard present that is `Err(i)`. With the guard neutralised the spliced ledger verifies
// **clean**, which makes this a wrong ACCEPT and not merely a wrong error message: a ledger holding a
// record transplanted from a foreign chain reports itself authentic and complete.
#[test]
fn c4b_a_record_spliced_from_a_foreign_chain_is_caught_by_the_back_link_alone() {
    const N: usize = 6;
    let mut a = Ledger::new();
    let mut b = Ledger::new();
    for i in 0..N {
        a.record(&format!("chain-a-{i}"), i % 2 == 0);
        b.record(&format!("chain-b-{i}"), i % 3 == 0);
    }
    // Both chains are authentic on their own — otherwise "the splice was caught" proves nothing.
    assert_eq!(a.verify(), Ok(()), "chain A must be authentic before anything is spliced into it");
    assert_eq!(b.verify(), Ok(()), "chain B must be authentic, or its records are not genuine");

    // Index 0 is excluded on purpose: both chains start from the zero back-link, so entry 0 of B has
    // the SAME `prev` as entry 0 of A and the back-link guard has nothing to object to. The domain is
    // every index where the histories have actually diverged.
    let mut checked = 0usize;
    for i in 1..N {
        let a_e = &a.entries()[i];
        let b_e = &b.entries()[i];
        // The three premises that make this a test of the back-link and of nothing else.
        assert_eq!(b_e.seq, i as u64, "the spliced record's seq must be right, or guard 1 fires");
        assert_ne!(b_e.prev, a_e.prev, "the histories must differ at {i}, or there is nothing to catch");
        assert_ne!(b_e.data, a_e.data, "the spliced record must not be identical to the one it replaces");

        let mut t = a.entries().to_vec();
        t[i] = b_e.clone();
        assert_eq!(
            Ledger::from_entries(t).verify(),
            Err(i as u64),
            "a record spliced from a foreign chain at index {i} verified, or was blamed on the wrong \
             entry. Its seq is correct and its hash is genuinely its own, so the back-link is the \
             only guard that can refuse it."
        );
        checked += 1;
    }
    assert_eq!(checked, N - 1, "the domain must cover every index where the two chains have diverged");
}
