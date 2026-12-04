// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEAL512: the project's ONE internal authenticated cipher. First-party, pure Rust, no third-party crate, no hybrid, nothing classical.
//! Symmetric keys are 512 bits end to end; hash and MAC are SHA-512 / HMAC-SHA-512; the keystream is SHAKE256 (FIPS 202).
//!
//! # NOT A STANDARDISED AEAD
//! A Synthyrion-built construction from standard primitives, the same one the store uses at rest
//! (`synthyrion_serve/src/atrest.rs`, STORE-ATREST-1), generalised to be callable from every crate. It is not a NIST-approved mode and has had
//! no independent certification or review; no FIPS claim is made. Its independent evidence is `tests/data/seal512_vectors.txt`, produced by
//! a separate implementation (Python `hashlib`/`hmac`, `tests/data/gen_seal512_vectors.py`) and compared byte for byte by `tests/seal512.rs`,
//! plus the tamper, nonce, binding and wrong-key tests.
//!
//! # EXACT SPECIFICATION (format version 1)
//! ```text
//! MAGIC    = "SYN-SEAL512" 0x01                                   (12 bytes: ASCII, then the FORMAT VERSION byte)
//! enc_key  = SHA-512( "syn-seal512/enc/v1" || master )            (64 bytes)
//! mac_key  = HMAC-SHA-512( key = master, msg = "syn-seal512/mac/v1" )   (64 bytes)
//! ks       = SHAKE256( enc_key || nonce || "syn-seal512/stream/v1" ), squeezed to len(plaintext) bytes
//! ct       = plaintext XOR ks
//! tag      = HMAC-SHA-512( key = mac_key, msg = MAGIC || be64(len(aad)) || aad || nonce || ct )          (64 bytes)
//! sealed   = MAGIC || nonce(24) || ct || tag(64)                  (overhead = 100 bytes)
//! open     = reject unless len >= 100, MAGIC (including the version byte) matches and the tag matches IN CONSTANT TIME;
//!            only then is the keystream computed; the keystream and both derived keys are wiped afterwards.
//! ```
//! `master` is a [`Key512`]: exactly 64 bytes. There is no constructor from 32 bytes and none that stretches a short secret: a 256-bit
//! secret padded, repeated or hashed up to 64 bytes still has 256 bits of entropy and must not be presented as a 512-bit key (CRYPTO-INTERNAL-PHASE1-1).
//! Derive further 512-bit keys from a 512-bit parent with [`Key512::derive`].
//!
//! # NONCE STRATEGY (the caller supplies the 192-bit nonce; this crate has no RNG, it is `no_std`)
//! A nonce MUST NOT repeat under one key: a repeat reveals the XOR of the two plaintexts, which is already fatal.
//! Either (a) draw 24 random bytes from the hardware CSPRNG for every sealing (the collision bound is about 2^-96 after 2^48 sealings), or
//! (b) use a strictly increasing counter packed into the nonce, domain-separated by a direction/purpose byte, when the caller owns the only
//! writer of that key (a ledger, a session direction). The nonce is stored inside the sealed blob, so `open512` needs no nonce argument.
//!
//! # LIMITS
//! Confidentiality and integrity of ONE blob. Not freshness (an older valid blob can be put back; ledgers sign their head for that), and the
//! AAD must be chosen by the caller: the purpose label, record kind or peer id that must not be movable goes in `aad`, and is inside the tag.
//! Keys live in memory for as long as the holder lives; [`Key512`] wipes itself on drop.
use crate::keccak::shake256;
use crate::zeroize::{zeroize, Zeroizing};
use synthyrion_kcrypto::sha512::sha512;
use synthyrion_kcrypto::{ct_eq, hmac_sha512};
use alloc::vec::Vec;

/// Key length in bytes: 512 bits.
pub const KEY512_LEN: usize = 64;
/// Nonce length in bytes: 192 bits.
pub const NONCE512_LEN: usize = 24;
/// Tag length in bytes: HMAC-SHA-512.
pub const TAG512_LEN: usize = 64;
/// The format header: ASCII `SYN-SEAL512` then the version byte.
pub const SEAL512_MAGIC: [u8; 12] = *b"SYN-SEAL512\x01";
/// Bytes a seal adds to its plaintext: header + nonce + tag.
pub const SEAL512_OVERHEAD: usize = 12 + NONCE512_LEN + TAG512_LEN;

/// Why a [`Key512`] was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Key512Error {
    /// Fewer than 64 bytes: below the 512-bit floor. Carries the length offered.
    TooShort(usize),
    /// More than 64 bytes: refused rather than truncated (a truncation hides which 64 bytes are the key).
    TooLong(usize),
    /// Every byte equal (including all zero): not a key.
    Constant,
}

/// A 512-bit symmetric key. Constructible only from exactly 64 bytes; wiped on drop; its `Debug` prints no bytes.
pub struct Key512(Zeroizing<KEY512_LEN>);

impl Key512 {
    /// The only way in: exactly 64 non-constant bytes.
    pub fn from_bytes(b: &[u8]) -> Result<Key512, Key512Error> {
        if b.len() < KEY512_LEN {
            return Err(Key512Error::TooShort(b.len()));
        }
        if b.len() > KEY512_LEN {
            return Err(Key512Error::TooLong(b.len()));
        }
        if b.iter().all(|x| *x == b[0]) {
            return Err(Key512Error::Constant);
        }
        let mut a = [0u8; KEY512_LEN];
        a.copy_from_slice(b);
        let k = Key512(Zeroizing::new(a));
        zeroize(&mut a);
        Ok(k)
    }

    /// Wrap a 64-byte PRF / KDF / MAC OUTPUT (HMAC-SHA-512, KMAC256, SHA-512 under a 512-bit key) as a key. **Infallible on purpose**, for kernel paths that may not panic or branch on a refusal:
    /// such an output is uniformly distributed, and the all-bytes-equal case `from_bytes` refuses has probability 2^-504, not worth a code path. It is NOT for bytes a caller supplies or a
    /// person typed: those go through [`Key512::from_bytes`], which refuses a short, long or constant key.
    pub fn from_prf_output(out: &[u8; KEY512_LEN]) -> Key512 {
        let mut a = *out;
        let k = Key512(Zeroizing::new(a));
        zeroize(&mut a);
        k
    }

    /// A fresh independent 512-bit key for `label` from this one: HMAC-SHA-512(self, label). `label` names the purpose and must be unique per purpose.
    pub fn derive(&self, label: &[u8]) -> Key512 {
        let mut d = hmac_sha512(self.0.as_slice(), label);
        let k = Key512(Zeroizing::new(d));
        zeroize(&mut d);
        k
    }

    /// The raw bytes, for a caller that must persist or hand the key on (an enrolment record). Handle as a secret.
    pub fn expose(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl core::fmt::Debug for Key512 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Key512(..)")
    }
}

impl Clone for Key512 {
    fn clone(&self) -> Key512 {
        let mut a = [0u8; KEY512_LEN];
        a.copy_from_slice(self.0.as_slice());
        let k = Key512(Zeroizing::new(a));
        zeroize(&mut a);
        k
    }
}

struct Derived {
    enc: Zeroizing<64>,
    mac: Zeroizing<64>,
}

fn derive(key: &Key512) -> Derived {
    let mut dom = Vec::with_capacity(18 + KEY512_LEN);
    dom.extend_from_slice(b"syn-seal512/enc/v1");
    dom.extend_from_slice(key.0.as_slice());
    let enc = sha512(&dom);
    zeroize(&mut dom);
    Derived { enc: Zeroizing::new(enc), mac: Zeroizing::new(hmac_sha512(key.0.as_slice(), b"syn-seal512/mac/v1")) }
}

fn keystream(d: &Derived, nonce: &[u8; NONCE512_LEN], len: usize) -> Vec<u8> {
    let mut input = Vec::with_capacity(64 + NONCE512_LEN + 21);
    input.extend_from_slice(d.enc.as_slice());
    input.extend_from_slice(nonce);
    input.extend_from_slice(b"syn-seal512/stream/v1");
    let mut ks = alloc::vec![0u8; len];
    shake256(&input, &mut ks);
    zeroize(&mut input);
    ks
}

fn tag(d: &Derived, aad: &[u8], nonce: &[u8; NONCE512_LEN], ct: &[u8]) -> [u8; TAG512_LEN] {
    let mut m = Vec::with_capacity(12 + 8 + aad.len() + NONCE512_LEN + ct.len());
    m.extend_from_slice(&SEAL512_MAGIC);
    m.extend_from_slice(&(aad.len() as u64).to_be_bytes());
    m.extend_from_slice(aad);
    m.extend_from_slice(nonce);
    m.extend_from_slice(ct);
    hmac_sha512(d.mac.as_slice(), &m)
}

/// Seal `plaintext` under `key` with the caller's `nonce` (see the NONCE STRATEGY) and `aad` (bound, not encrypted).
/// Output: `MAGIC ‖ nonce ‖ ciphertext ‖ tag`, `plaintext.len() + SEAL512_OVERHEAD` bytes.
pub fn seal512(key: &Key512, nonce: &[u8; NONCE512_LEN], aad: &[u8], plaintext: &[u8]) -> Vec<u8> {
    let d = derive(key);
    let mut ks = keystream(&d, nonce, plaintext.len());
    let mut out = Vec::with_capacity(plaintext.len() + SEAL512_OVERHEAD);
    out.extend_from_slice(&SEAL512_MAGIC);
    out.extend_from_slice(nonce);
    out.extend(plaintext.iter().zip(ks.iter()).map(|(a, b)| a ^ b));
    zeroize(&mut ks);
    let t = tag(&d, aad, nonce, &out[SEAL512_MAGIC.len() + NONCE512_LEN..]);
    out.extend_from_slice(&t);
    out
}

/// Open a [`seal512`] blob. `None` for a wrong key, a wrong `aad`, a flipped bit anywhere, a truncated blob or a foreign / other-version header.
/// The tag is compared in constant time and verified BEFORE any decryption.
pub fn open512(key: &Key512, aad: &[u8], sealed: &[u8]) -> Option<Vec<u8>> {
    if sealed.len() < SEAL512_OVERHEAD || sealed[..SEAL512_MAGIC.len()] != SEAL512_MAGIC {
        return None;
    }
    let mut nonce = [0u8; NONCE512_LEN];
    nonce.copy_from_slice(&sealed[SEAL512_MAGIC.len()..SEAL512_MAGIC.len() + NONCE512_LEN]);
    let ct = &sealed[SEAL512_MAGIC.len() + NONCE512_LEN..sealed.len() - TAG512_LEN];
    let d = derive(key);
    let want = tag(&d, aad, &nonce, ct);
    if !ct_eq(&want, &sealed[sealed.len() - TAG512_LEN..]) {
        return None;
    }
    let mut ks = keystream(&d, &nonce, ct.len());
    let pt = ct.iter().zip(ks.iter()).map(|(a, b)| a ^ b).collect();
    zeroize(&mut ks);
    Some(pt)
}

/// The format version byte of a sealed blob, answered WITHOUT the key; `None` when it is not a SEAL512 blob at all.
pub fn seal512_version(sealed: &[u8]) -> Option<u8> {
    if sealed.len() >= SEAL512_OVERHEAD && sealed[..11] == SEAL512_MAGIC[..11] {
        Some(sealed[11])
    } else {
        None
    }
}
