// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! MASKING — comments and literals become spaces, so the scanner never reads prose as code.
//!
//! Split out of `derive.rs` on 2026-08-15 for the reason `regress` rule R2-file-size gates on: the
//! module was 1,369 lines, over the 1,200 ceiling.
//!
//! # The seam
//!
//! This is the LEXICAL layer, and it is the only part of the module that looks at raw bytes with
//! no idea what a function is. Its one contract — **length and every newline are preserved**, so
//! an offset into the masked text is an offset into the original — is what lets everything above
//! it report a real `file:line`. Break that contract and every line number in every finding is
//! silently wrong, which is why it lives behind its own door with its own proofs.
//!
//! It changes when a Rust LITERAL FORM changes (a raw string's hash count, a nested block comment,
//! a lifetime tick that is not a char literal). `derive_scan.rs` changes when a SYNTACTIC SHAPE
//! changes. Neither edit has needed the other.

use alloc::string::String;
use alloc::vec::Vec;

// ---------------------------------------------------------------------------------------------
// MASKING — comments and literals become spaces, so the scanner never reads prose as code
// ---------------------------------------------------------------------------------------------

pub(super) fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}
pub(super) fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Replace comments, string literals, and char literals with spaces, PRESERVING length and every
/// newline — offsets and line numbers in the masked text are valid in the original.
///
/// Handles: `//`, nested `/* */`, `"…"` with escapes, `b"…"`, `r"…"`/`r#"…"#`/`br#"…"#`, char
/// literals `'x'` / `'\n'`, and leaves lifetimes (`'a`) alone. Doc comments are comments.
pub fn mask_source(src: &str) -> String {
    let b = src.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let blank = |out: &mut Vec<u8>, byte: u8| out.push(if byte == b'\n' { b'\n' } else { b' ' });
    let mut i = 0usize;
    while i < b.len() {
        let c = b[i];
        // line comment
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }
        // block comment — Rust block comments NEST
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let mut depth = 1usize;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
                    depth += 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    depth -= 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else {
                    blank(&mut out, b[i]);
                    i += 1;
                }
            }
            continue;
        }
        // raw / byte-string prefixes: r"…", r#"…"#, br"…", b"…" — only when not inside an ident
        let prev_ident = i > 0 && is_ident_char(b[i - 1]);
        if !prev_ident && (c == b'r' || c == b'b') {
            let mut j = i;
            if c == b'b' && j + 1 < b.len() && b[j + 1] == b'r' {
                j += 1; // br…
            }
            if b[j] == b'r' || (c == b'b' && j == i) {
                // Whether `j` points at the `r` of `r"…"`/`br"…"` or (b[j] != 'r') at the `b` of a
                // plain `b"…"` with no `r`, the byte just past the prefix character is the same
                // `j + 1` either way -- confirmed by reading both call paths above, not merged
                // blindly: a plain byte string has no hash syntax to skip, so `k` must land right
                // on the opening quote regardless of which arm matched.
                let mut k = j + 1;
                let mut hashes = 0usize;
                while k < b.len() && b[k] == b'#' {
                    hashes += 1;
                    k += 1;
                }
                if k < b.len() && b[k] == b'"' && (b[j] == b'r' || (hashes == 0 && c == b'b')) {
                    // mask prefix + opening quote
                    out.extend(core::iter::repeat_n(b' ', k - i + 1));
                    i = k + 1;
                    // raw strings have no escapes; plain b"…" does
                    let raw = b[j] == b'r';
                    while i < b.len() {
                        if !raw && b[i] == b'\\' && i + 1 < b.len() {
                            out.push(b' ');
                            blank(&mut out, b[i + 1]);
                            i += 2;
                            continue;
                        }
                        if b[i] == b'"' {
                            let mut h = 0usize;
                            while raw && i + 1 + h < b.len() && b[i + 1 + h] == b'#' {
                                h += 1;
                            }
                            if !raw || h >= hashes {
                                let close = if raw { 1 + hashes } else { 1 };
                                out.extend(core::iter::repeat_n(b' ', close));
                                i += close;
                                break;
                            }
                        }
                        blank(&mut out, b[i]);
                        i += 1;
                    }
                    continue;
                }
            }
        }
        // plain string
        if c == b'"' {
            out.push(b' ');
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out.push(b' ');
                    blank(&mut out, b[i + 1]);
                    i += 2;
                    continue;
                }
                if b[i] == b'"' {
                    out.push(b' ');
                    i += 1;
                    break;
                }
                blank(&mut out, b[i]);
                i += 1;
            }
            continue;
        }
        // char literal vs lifetime: 'x' and '\n' are literals; 'a (no closing quote) is a lifetime
        if c == b'\'' {
            if i + 1 < b.len() && b[i + 1] == b'\\' {
                out.push(b' ');
                i += 1;
                // The escape must be honoured INSIDE this loop too, or `'\''` terminates on its own
                // ESCAPED quote: only `'\` is consumed, the real closing tick is left behind as an
                // unmatched apostrophe, and everything after it is mis-lexed. `'\n'` and `'\\'`
                // happen to come out right, which is why this survived — the one form that breaks
                // is the one no first-party source currently contains.
                while i < b.len() && b[i] != b'\'' {
                    if b[i] == b'\\' && i + 1 < b.len() {
                        out.push(b' ');
                        blank(&mut out, b[i + 1]);
                        i += 2;
                        continue;
                    }
                    blank(&mut out, b[i]);
                    i += 1;
                }
                if i < b.len() {
                    out.push(b' ');
                    i += 1;
                }
                continue;
            }
            if i + 2 < b.len() && b[i + 2] == b'\'' && b[i + 1] != b'\'' {
                out.push(b' ');
                out.push(b' ');
                out.push(b' ');
                i += 3;
                continue;
            }
            // lifetime — keep the tick, the ident after it is harmless to the scanner
            out.push(c);
            i += 1;
            continue;
        }
        out.push(c);
        i += 1;
    }
    // Only ASCII bytes were substituted (multi-byte chars are either copied verbatim or replaced
    // byte-for-byte with spaces), so the result is valid UTF-8 of identical length.
    String::from_utf8(out).unwrap_or_default()
}

pub(super) fn line_starts(src: &str) -> Vec<usize> {
    let mut v = Vec::new();
    v.push(0usize);
    for (i, b) in src.bytes().enumerate() {
        if b == b'\n' {
            v.push(i + 1);
        }
    }
    v
}
pub(super) fn line_of(starts: &[usize], off: usize) -> u32 {
    starts.partition_point(|s| *s <= off) as u32 // 1-based
}

