// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SPDX-License-Identifier: MIT OR Apache-2.0
#![no_std]
#![forbid(unsafe_code)]
//! `synthyrion_unicode` — first-party Unicode canonical normalization (NFC / NFD).
//!
//! # What this is
//!
//! Phase 1 of the estate's Unicode capability (coordinator standing orders §25.59):
//! canonical decomposition (NFD) and canonical composition (NFC), implemented from the
//! UAX #15 algorithm against tables **derived from the Unicode Character Database**
//! (`UnicodeData.txt`, `CompositionExclusions.txt`) by `src/bin/ucdgen.rs`. UCD data
//! files are FACTS, not expression (rule 6a); deriving tables from them is first-party.
//! No normalizer source from any other implementation was read or ported.
//!
//! Unicode version: [`tables::UNICODE_VERSION`] (17.0.0).
//!
//! # Scope and honesty
//!
//! This crate implements all four normalization forms: the CANONICAL forms [`nfc`] /
//! [`nfd`] (Phase 1) and the COMPATIBILITY forms [`nfkc`] / [`nfkd`] (Phase 2), the latter
//! driven by the `<tag>` decomposition mappings the generator now emits as `COMPAT_DECOMP`.
//! Punycode (RFC 3492) and UTS-46/IDNA live in sibling modules/crates (`punycode`,
//! `synthyrion_idna`); this crate remains the pure normalization foundation.
//!
//! # Proof
//!
//! Correctness is not asserted; it is MEASURED. `tests/conformance.rs` drives the
//! Unicode `NormalizationTest.txt` conformance file (20,034 data rows across `@Part0`
//! ..`@Part5`) and checks all four identity families — toNFC / toNFD (canonical) and
//! toNFKC / toNFKD (compatibility) — for every row, failing by line number on any
//! mismatch and refusing to narrow its own denominator. The Part-1 global-closure clause
//! (every assigned code point NOT listed in Part1 is invariant under all four forms) is
//! separately verified over the whole assigned set from `UnicodeData.txt`. Positive
//! controls prove deliberately-broken composition, reordering, and compatibility-
//! decomposition are each caught by that corpus.
//!
//! # Algorithm (UAX #15)
//!
//! * **NFD** — recursively replace each character by its canonical decomposition
//!   (Hangul syllables decomposed algorithmically), then apply the Canonical Ordering
//!   Algorithm (a stable sort of each combining run by Canonical_Combining_Class).
//! * **NFC** — first NFD, then the Canonical Composition Algorithm: for each starter,
//!   greedily combine following non-blocked characters via the primary-composite table
//!   (Hangul composed algorithmically), honoring the full composition exclusions baked
//!   into the table.

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

pub mod tables;
pub mod punycode;

pub use tables::UNICODE_VERSION;

// ---- Hangul constants (UAX #15) ----
const S_BASE: u32 = 0xAC00;
const L_BASE: u32 = 0x1100;
const V_BASE: u32 = 0x1161;
const T_BASE: u32 = 0x11A7;
const L_COUNT: u32 = 19;
const V_COUNT: u32 = 21;
const T_COUNT: u32 = 28;
const N_COUNT: u32 = V_COUNT * T_COUNT; // 588
const S_COUNT: u32 = L_COUNT * N_COUNT; // 11172

#[inline]
fn is_hangul_syllable(cp: u32) -> bool {
    (S_BASE..S_BASE + S_COUNT).contains(&cp)
}

/// Canonical_Combining_Class of a scalar value (0 for the vast majority).
#[inline]
pub fn combining_class(c: char) -> u8 {
    let cp = c as u32;
    match tables::CCC.binary_search_by_key(&cp, |&(k, _)| k) {
        Ok(i) => tables::CCC[i].1,
        Err(_) => 0,
    }
}

/// Full canonical decomposition of a single scalar value, or `None` if it has none.
/// Hangul syllables are handled by the caller (algorithmically), not this table.
#[inline]
fn canon_decomp(cp: u32) -> Option<&'static [u32]> {
    match tables::CANON_DECOMP.binary_search_by_key(&cp, |&(k, _)| k) {
        Ok(i) => Some(tables::CANON_DECOMP[i].1),
        Err(_) => None,
    }
}

/// Full compatibility decomposition of a single scalar value (NFKD), or `None` if it has
/// none. Recursive expansion across canonical AND compatibility mappings is already baked
/// into the table; Hangul is handled by the caller (algorithmically, canonically — Hangul
/// has no compatibility decomposition).
#[inline]
fn compat_decomp(cp: u32) -> Option<&'static [u32]> {
    match tables::COMPAT_DECOMP.binary_search_by_key(&cp, |&(k, _)| k) {
        Ok(i) => Some(tables::COMPAT_DECOMP[i].1),
        Err(_) => None,
    }
}

/// Primary composite of a starter and a following character, if one exists and is not
/// a full composition exclusion. Hangul handled algorithmically first.
#[inline]
fn primary_composite(a: u32, b: u32) -> Option<u32> {
    // Hangul: L + V -> LV
    if (L_BASE..L_BASE + L_COUNT).contains(&a) && (V_BASE..V_BASE + V_COUNT).contains(&b) {
        let l = a - L_BASE;
        let v = b - V_BASE;
        return Some(S_BASE + (l * N_COUNT) + (v * T_COUNT));
    }
    // Hangul: LV + T -> LVT
    if is_hangul_syllable(a) {
        let si = a - S_BASE;
        if si.is_multiple_of(T_COUNT) && (T_BASE + 1..T_BASE + T_COUNT).contains(&b) {
            return Some(a + (b - T_BASE));
        }
        // An LVT syllable never composes further; fall through (table has no Hangul).
    }
    let key = ((a as u64) << 32) | (b as u64);
    match tables::COMPOSE.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(i) => Some(tables::COMPOSE[i].1),
        Err(_) => None,
    }
}

/// **Every code point of `seq` as a scalar, appended to `out` — or nothing appended at all.**
///
/// The generated tables hold `u32`, so their TYPE cannot state what `ucdgen` guarantees: every
/// entry came out of `UnicodeData.txt` as a Unicode scalar value. This is the one place that
/// guarantee is CHECKED rather than asserted.
///
/// `false` and an untouched `out` — never a partial write — because a HALF-applied decomposition
/// is a wrong normal form, while an unapplied one is merely a conservative one. The caller's
/// fallback is the same branch it already takes for a character with no mapping at all.
///
/// This function is why this crate carries no `expect` on a decomposition. `synthyrion_unicode` is in
/// the kernel's boot closure, and `char::from_u32(d).expect("valid decomposition scalar")` turns
/// a table defect into a halted machine — the exact trade `kernel-no-panic` exists to refuse.
fn push_scalars(seq: &[u32], out: &mut Vec<char>) -> bool {
    let start = out.len();
    for &d in seq {
        match char::from_u32(d) {
            Some(ch) => out.push(ch),
            None => {
                out.truncate(start);
                return false;
            }
        }
    }
    true
}

/// **The algorithmic Hangul decomposition, appended whole or not at all.**
///
/// `si` is the syllable index (`cp - S_BASE`) of a code point [`is_hangul_syllable`] has already
/// accepted. Every jamo derived from it IS a scalar — L, V and T all sit in the BMP well clear of
/// the surrogate range — which is exactly why none of them may be written as a panic: a conversion
/// that cannot fail costs one `match` here and a dead machine if it ever does.
///
/// Returns `false` with `out` untouched if any jamo is somehow not a scalar, so the caller emits
/// the syllable unchanged rather than a fragment of it. Shared by the canonical and compatibility
/// decompositions because Hangul carries no compatibility mapping — the expansion is identical,
/// and two copies of it were two places for this to be got wrong.
fn push_hangul_jamo(si: u32, out: &mut Vec<char>) -> bool {
    let tc = si % T_COUNT;
    let trailing = if tc == 0 { None } else { Some(T_BASE + tc) };
    let mut seq = Vec::with_capacity(3);
    seq.push(L_BASE + si / N_COUNT);
    seq.push(V_BASE + (si % N_COUNT) / T_COUNT);
    if let Some(t) = trailing {
        seq.push(t);
    }
    push_scalars(&seq, out)
}

/// Push the full canonical decomposition of `c` onto `out` (recursive expansion is
/// already baked into the table; Hangul is expanded here).
fn decompose_char(c: char, out: &mut Vec<char>) {
    let cp = c as u32;
    if is_hangul_syllable(cp) {
        if !push_hangul_jamo(cp - S_BASE, out) {
            out.push(c);
        }
        return;
    }
    match canon_decomp(cp) {
        Some(seq) => {
            if !push_scalars(seq, out) {
                out.push(c);
            }
        }
        None => out.push(c),
    }
}

/// Apply the Canonical Ordering Algorithm in place: within each maximal run of
/// characters with nonzero combining class, sort stably by combining class. Only
/// adjacent characters that are BOTH nonzero and out of order are swapped (a stable
/// insertion/bubble pass), exactly as UAX #15 D109 specifies.
fn canonical_order(buf: &mut [char]) {
    if buf.len() < 2 {
        return;
    }
    loop {
        let mut swapped = false;
        let mut i = 1;
        while i < buf.len() {
            let cc_prev = combining_class(buf[i - 1]);
            let cc_cur = combining_class(buf[i]);
            if cc_prev != 0 && cc_cur != 0 && cc_prev > cc_cur {
                buf.swap(i - 1, i);
                swapped = true;
            }
            i += 1;
        }
        if !swapped {
            break;
        }
    }
}

/// Push the full compatibility decomposition of `c` onto `out` (recursive expansion of
/// both canonical and compatibility mappings is baked into the table; Hangul is expanded
/// here, identically to the canonical case — Hangul carries no compatibility mapping).
fn decompose_char_compat(c: char, out: &mut Vec<char>) {
    let cp = c as u32;
    if is_hangul_syllable(cp) {
        if !push_hangul_jamo(cp - S_BASE, out) {
            out.push(c);
        }
        return;
    }
    match compat_decomp(cp) {
        Some(seq) => {
            if !push_scalars(seq, out) {
                out.push(c);
            }
        }
        None => out.push(c),
    }
}

/// Canonical decomposition (NFD) of `s`.
pub fn nfd(s: &str) -> String {
    let mut buf: Vec<char> = Vec::with_capacity(s.len());
    for c in s.chars() {
        decompose_char(c, &mut buf);
    }
    canonical_order(&mut buf);
    buf.into_iter().collect()
}

/// Canonical composition (NFC) of `s`.
pub fn nfc(s: &str) -> String {
    compose(nfd(s))
}

/// Compatibility decomposition (NFKD) of `s`. Identical in shape to [`nfd`] but using the
/// compatibility-decomposition table, so compatibility characters (ligatures, super/sub
/// scripts, width variants, …) are broken down as well. UAX #15.
pub fn nfkd(s: &str) -> String {
    let mut buf: Vec<char> = Vec::with_capacity(s.len());
    for c in s.chars() {
        decompose_char_compat(c, &mut buf);
    }
    canonical_order(&mut buf);
    buf.into_iter().collect()
}

/// Compatibility composition (NFKC) of `s`: NFKD followed by the *canonical* composition
/// algorithm. Composition never uses compatibility mappings (there is no such thing as a
/// compatibility composite), so the primary-composite table is exactly the one NFC uses.
pub fn nfkc(s: &str) -> String {
    compose(nfkd(s))
}

/// **The first `n` CHARACTERS of `s`, on a character boundary — never a byte index.**
///
/// `str` is indexed by BYTE, and `&s[..n]` panics whenever `n` does not land on a character
/// boundary. A LENGTH bound (`&s[..s.len().min(n)]`, `if s.len() > n { &s[..n] }`) closes the
/// obvious hazard — running off the end — and says nothing about the BOUNDARY, so it still panics
/// on any string whose Nth byte falls inside a multi-byte character. This is that second bound,
/// named once.
///
/// Promoted here 2026-09-10 from `forge_store::node::clip` (id `33176a26`), which closed a real,
/// remotely-triggerable denial of service: a TCP server clipped an unknown verb with a byte slice
/// of the request, one hostile 65-byte packet panicked the handler while it held the served
/// index's mutex, and the poisoned lock took the node out of service until a human restarted it.
/// The estate-wide sweep that followed (`49221683`, `1e0f01a2`, `eb376d01`) found the SAME shape —
/// bound the length, forget the boundary — five more times, and the sweep's own fixes, plus
/// pre-existing code, had gone on to open-code this exact primitive again under fifteen different
/// names (`clip`, `clip_label`, `truncate`, `truncate_chars`, `trunc`, `take_chars`,
/// `char_prefix`, `window`…) in as many files, because `forge_store` sits in its own workspace
/// outside `synthyrion_os` and nothing reachable from both existed. `synthyrion_unicode` is the leaf
/// foundation crate already reachable from anywhere in the estate that cares about a character
/// boundary — no_std, zero third-party AND zero first-party deps — so it is now that shared name.
///
/// Returns a borrowed slice, never allocates, and never panics: `s` itself if it has `n`
/// characters or fewer, otherwise the longest prefix of `s` that is both a valid `&str` and at
/// most `n` characters long.
#[inline]
pub fn clip(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

/// The Canonical Composition Algorithm, run over an already-decomposed,
/// canonically-ordered sequence.
fn compose(decomposed: String) -> String {
    let buf: Vec<char> = decomposed.chars().collect();
    compose_chars(&buf)
}

fn compose_chars(buf: &[char]) -> String {
    let mut result: Vec<char> = Vec::with_capacity(buf.len());
    // Index into `result` of the last starter that may still accrete composites.
    let mut last_starter: Option<usize> = None;
    // Combining class of the last character appended AFTER that starter (0 = the
    // current character immediately follows the starter with nothing between).
    let mut last_cc: u8 = 0;

    for &c in buf {
        let cc = combining_class(c);

        if let Some(si) = last_starter {
            // `c` is not blocked from the starter iff the character immediately before
            // it in the run has a strictly smaller combining class, or `c` sits right
            // after the starter (last_cc == 0).
            let not_blocked = last_cc == 0 || last_cc < cc;
            if not_blocked {
                // `if let … if let` and not `.expect("valid composite scalar")`: every entry of
                // `COMPOSE` is a scalar by construction, so the inner `None` is unreachable — and
                // an unreachable arm on a kernel path is written as a BRANCH, never as a halt. A
                // composite that cannot be made simply is not made, and `c` falls through to the
                // ordinary un-composed path below, which is what NFC already does for any pair
                // with no primary composite.
                if let Some(composite) = primary_composite(result[si] as u32, c as u32) {
                    if let Some(composed) = char::from_u32(composite) {
                        // Compose in place; the starter position is unchanged, the composite
                        // is still a starter, and `c` is consumed so last_cc is unchanged.
                        result[si] = composed;
                        continue;
                    }
                }
            }
        }

        if cc == 0 {
            last_starter = Some(result.len());
            last_cc = 0;
        } else {
            last_cc = cc;
        }
        result.push(c);
    }

    result.into_iter().collect()
}

// ---- Test-only sabotage variants: the positive control's teeth ----
//
// These deliberately-wrong normalizers exist ONLY so `tests/conformance.rs` can prove
// the corpus catches a broken implementation (a negative control needs a positive one:
// a corpus that convicts nothing proves nothing). They are `#[doc(hidden)]` and gated so
// they never enter a release surface.
#[doc(hidden)]
#[cfg(any(test, feature = "sabotage"))]
pub mod sabotage {
    use super::*;

    /// NFC with the composition step disabled: returns the NFD form. Must DISAGREE with
    /// the corpus's NFC column on rows that actually compose.
    pub fn nfc_no_compose(s: &str) -> String {
        nfd(s)
    }

    /// NFD with the canonical ordering step removed. Must DISAGREE with the corpus's NFD
    /// column on rows whose combining marks arrive out of canonical order.
    pub fn nfd_no_reorder(s: &str) -> String {
        let mut buf: Vec<char> = Vec::with_capacity(s.len());
        for c in s.chars() {
            decompose_char(c, &mut buf);
        }
        // NO canonical_order() call — this is the sabotage.
        buf.into_iter().collect()
    }

    /// NFKD that only applies CANONICAL decomposition (ignores the compatibility table).
    /// Must DISAGREE with the corpus's NFKD column (c5) on rows that carry a compatibility
    /// decomposition — proving `COMPAT_DECOMP` is actually load-bearing and the corpus has
    /// teeth for the compatibility step, not just the canonical one.
    pub fn nfkd_canonical_only(s: &str) -> String {
        // This is exactly `nfd` — the sabotage is using it *as if* it were NFKD.
        nfd(s)
    }
}

#[cfg(test)]
mod unit {
    use super::*;
    use alloc::string::ToString;

    #[test]
    fn version_is_17() {
        assert_eq!(UNICODE_VERSION, "17.0.0");
    }

    #[test]
    fn latin_precomposed() {
        // À (U+00C0) <-> A + combining grave (U+0300)
        assert_eq!(nfd("\u{00C0}"), "A\u{0300}");
        assert_eq!(nfc("A\u{0300}"), "\u{00C0}");
        // Idempotence
        assert_eq!(nfc("\u{00C0}"), "\u{00C0}");
        assert_eq!(nfd("A\u{0300}"), "A\u{0300}");
    }

    #[test]
    fn canonical_ordering_reorders_marks() {
        // Dot-below (ccc 220) then dot-above (ccc 230): NFD must order 220 before 230.
        // Input: D + dot-above(0307,230) + dot-below(0323,220) -> D + 0323 + 0307
        let input = "D\u{0307}\u{0323}";
        assert_eq!(nfd(input), "D\u{0323}\u{0307}");
        // And NFC composes D+dot-below -> U+1E0C, then leaves dot-above trailing.
        assert_eq!(nfc(input), "\u{1E0C}\u{0307}");
    }

    #[test]
    fn hangul_roundtrip() {
        // 가 U+AC00 = L(1100) + V(1161)
        assert_eq!(nfd("\u{AC00}"), "\u{1100}\u{1161}");
        assert_eq!(nfc("\u{1100}\u{1161}"), "\u{AC00}");
        // 한 U+D55C = L(1112) V(1161) T(11AB)
        assert_eq!(nfc("\u{1112}\u{1161}\u{11AB}"), "\u{D55C}");
        assert_eq!(nfd("\u{D55C}"), "\u{1112}\u{1161}\u{11AB}");
    }

    #[test]
    fn composition_exclusion_not_recomposed() {
        // U+0958 (DEVANAGARI QA) is an explicit composition exclusion. Its NFD is
        // 0915 093C, and NFC must NOT put it back together.
        assert_eq!(nfd("\u{0958}"), "\u{0915}\u{093C}");
        assert_eq!(nfc("\u{0915}\u{093C}"), "\u{0915}\u{093C}");
        assert_eq!(nfc("\u{0958}"), "\u{0915}\u{093C}");
    }

    #[test]
    fn ascii_is_identity() {
        let s = "hello, world!";
        assert_eq!(nfc(s), s.to_string());
        assert_eq!(nfd(s), s.to_string());
    }

    #[test]
    fn compat_ligature_and_superscript() {
        // U+FB01 LATIN SMALL LIGATURE FI -> "fi" under NFKC/NFKD; unchanged under NFC/NFD.
        assert_eq!(nfkd("\u{FB01}"), "fi");
        assert_eq!(nfkc("\u{FB01}"), "fi");
        assert_eq!(nfd("\u{FB01}"), "\u{FB01}");
        assert_eq!(nfc("\u{FB01}"), "\u{FB01}");
        // U+00B2 SUPERSCRIPT TWO -> "2" under compatibility forms only.
        assert_eq!(nfkc("\u{00B2}"), "2");
        assert_eq!(nfkd("\u{00B2}"), "2");
        assert_eq!(nfc("\u{00B2}"), "\u{00B2}");
    }

    #[test]
    fn compat_recomposes_canonical_after_compat_decomp() {
        // U+2126 OHM SIGN is a singleton canonical -> U+03A9 (Greek capital omega).
        // Under NFKC it becomes U+03A9. U+FDFA ARABIC LIGATURE has a long compat expansion.
        assert_eq!(nfkc("\u{2126}"), "\u{03A9}");
        // Angstrom U+212B: NFKC composes to Å (U+00C5), same as NFC.
        assert_eq!(nfkc("\u{212B}"), "\u{00C5}");
        assert_eq!(nfkd("\u{212B}"), "A\u{030A}");
        // Full-width digit U+FF11 -> "1".
        assert_eq!(nfkc("\u{FF11}"), "1");
    }

    #[test]
    fn singleton_decomposes_but_does_not_recompose() {
        // U+212B ANGSTROM SIGN is a singleton -> U+00C5, which further decomposes.
        // NFD(212B) = A + ring(030A); NFC = U+00C5 (Å), NOT the angstrom sign.
        assert_eq!(nfd("\u{212B}"), "A\u{030A}");
        assert_eq!(nfc("\u{212B}"), "\u{00C5}");
    }

    #[test]
    fn clip_never_splits_a_character() {
        // 63 ASCII bytes + one two-byte character: `&s[..64]` panics ("not a char boundary"),
        // and that panic — while a mutex was held — was the whole finding in 33176a26.
        let hostile: String = "a".repeat(63) + "\u{e9}"; // 63 * 'a' + 'é'
        assert_eq!(hostile.len(), 65); // 63 ASCII bytes + a 2-byte scalar
        assert_eq!(clip(&hostile, 64), hostile.as_str()); // 64 CHARACTERS = the whole string
        assert_eq!(clip(&hostile, 63), &hostile[..63]); // the 'é' is character 64, so drop it whole
    }

    #[test]
    fn clip_is_a_no_op_under_the_limit() {
        assert_eq!(clip("short", 100), "short");
        assert_eq!(clip("", 5), "");
    }

    #[test]
    fn clip_at_exactly_n_returns_the_whole_string() {
        assert_eq!(clip("abcde", 5), "abcde");
    }

    #[test]
    fn clip_over_multibyte_never_panics_at_any_offset() {
        // A run of two-byte characters followed by one four-byte character: the property is "no
        // byte index into a stranger's string", not "not 512" — a two-byte-only fixture cannot
        // reach the four-byte case, per the class this promotion closed
        // (a-length-bound-is-not-a-boundary-bound).
        let s: String = "\u{e9}".repeat(50) + "\u{1F600}"; // 50 * 'é' + one 4-byte emoji
        for n in 0..=(s.chars().count() + 2) {
            let out = clip(&s, n); // must not panic for any n
            assert!(out.chars().count() <= n.min(s.chars().count()));
            assert!(s.starts_with(out));
        }
    }
}
