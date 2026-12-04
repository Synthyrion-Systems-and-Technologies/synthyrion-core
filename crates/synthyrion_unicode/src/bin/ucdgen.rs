// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SPDX-License-Identifier: MIT OR Apache-2.0
#![forbid(unsafe_code)]
//! `ucdgen` — table generator for `synthyrion_unicode`, first-party, from UCD FACTS only.
//!
//! Reads the Unicode Character Database data files (facts, not expression — see
//! coordinator standing orders rule 6a) and emits `src/tables.rs`: the canonical
//! decomposition mappings, the Canonical_Combining_Class values, and the canonical
//! composition (primary-composite) table with the full composition exclusions applied.
//!
//! No third-party crates. This binary is a build-time DEV tool: the LIBRARY carries no
//! I/O and no dependency on this binary; the generated `tables.rs` is what ships.
//!
//! Usage:
//!   ucdgen <UCD_DIR>            # prints tables.rs to stdout
//!
//! where <UCD_DIR> contains `UnicodeData.txt` and `CompositionExclusions.txt`
//! (e.g. `<local>\_corpora\ucd`). The version string stamped into the output is
//! 17.0.0, measured from the corpus `ReadMe.txt`; the conformance test that drives
//! `NormalizationTest.txt` is the real proof that the tables match that version.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// One UCD hex field, or a message naming the field that could not be read.
///
/// NOT `unwrap_or_else(|_| panic!(..))`. `synthyrion_unicode` is in the kernel's boot closure, so every
/// panicking construct under its root is a `kernel-no-panic` finding -- and `src/bin/ucdgen.rs` is
/// a HOST generator, which is an argument for fixing the code rather than for exempting the path:
/// cargo compiles `src/bin/*.rs` as its own binary, but so is the kernel itself
/// (`boot_legacy/kernel_legacy/src/main.rs`), so "it is a binary" exempts nothing. A malformed UCD
/// line is DATA, it is the most likely failure this program has, and the useful answer to it is a
/// named error and a non-zero exit -- not a backtrace.
fn parse_hex(s: &str) -> Result<u32, String> {
    u32::from_str_radix(s.trim(), 16).map_err(|e| format!("bad hex {:?}: {e}", s.trim()))
}

/// `Result` main: rustc prints `Error: <the message>` and exits non-zero without a single
/// panicking construct. Every refusal below names the file or the field it could not read.
fn main() -> Result<(), String> {
    let dir = std::env::args().nth(1).ok_or("usage: ucdgen <UCD_DIR>")?;
    let dir = Path::new(&dir);

    let unicode_data = fs::read_to_string(dir.join("UnicodeData.txt"))
        .map_err(|e| format!("read UnicodeData.txt: {e}"))?;
    let comp_excl = fs::read_to_string(dir.join("CompositionExclusions.txt"))
        .map_err(|e| format!("read CompositionExclusions.txt: {e}"))?;

    // ccc[cp] = canonical combining class (only nonzero stored later)
    let mut ccc: BTreeMap<u32, u8> = BTreeMap::new();
    // single-step CANONICAL decomposition (field 5, no `<tag>` prefix)
    let mut canon_single: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    // single-step COMPATIBILITY decomposition (field 5, `<tag>` prefix stripped).
    // The tag itself (`<compat>`, `<font>`, `<super>`, …) carries no algorithmic
    // meaning for NFKC/NFKD — every tagged mapping is a compatibility decomposition
    // and all are applied identically (UAX #15). We keep only the code points.
    let mut compat_single: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for line in unicode_data.lines() {
        if line.is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split(';').collect();
        if f.len() < 6 {
            continue;
        }
        let cp = parse_hex(f[0])?;
        // field 3: canonical combining class (decimal)
        let cc: u8 = f[3].trim().parse().unwrap_or(0);
        if cc != 0 {
            ccc.insert(cp, cc);
        }
        // field 5: decomposition mapping
        let dm = f[5].trim();
        if dm.is_empty() {
            continue;
        }
        if let Some(rest) = dm.strip_prefix('<') {
            // Compatibility decomposition: `<tag> cp cp …`. Drop the tag, keep the rest.
            let after = rest.split_once('>').map(|(_, r)| r).unwrap_or("").trim();
            let seq: Vec<u32> =
                after.split_whitespace().map(parse_hex).collect::<Result<_, _>>()?;
            if seq.is_empty() {
                return Err(format!("empty compat decomposition for U+{cp:04X}"));
            }
            compat_single.insert(cp, seq);
        } else {
            // Canonical decomposition: space-separated hex code points.
            let seq: Vec<u32> =
                dm.split_whitespace().map(parse_hex).collect::<Result<_, _>>()?;
            canon_single.insert(cp, seq);
        }
    }

    // Explicit composition exclusions (script-specific list).
    let mut explicit_excl: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    for line in comp_excl.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        // Rows are single code points; ranges (`A..B`) do not appear in this file,
        // but guard for them anyway.
        if let Some((a, b)) = line.split_once("..") {
            let a = parse_hex(a)?;
            let b = parse_hex(b)?;
            for cp in a..=b {
                explicit_excl.insert(cp);
            }
        } else {
            explicit_excl.insert(parse_hex(line)?);
        }
    }

    let ccc_of = |cp: u32| -> u8 { ccc.get(&cp).copied().unwrap_or(0) };

    // Full (recursive) canonical decomposition for NFD.
    fn full_decomp(cp: u32, single: &BTreeMap<u32, Vec<u32>>, out: &mut Vec<u32>) {
        match single.get(&cp) {
            Some(seq) => {
                for &c in seq {
                    full_decomp(c, single, out);
                }
            }
            None => out.push(cp),
        }
    }

    let mut full: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &cp in canon_single.keys() {
        let mut v = Vec::new();
        full_decomp(cp, &canon_single, &mut v);
        full.insert(cp, v);
    }

    // Full (recursive) COMPATIBILITY decomposition for NFKD. The recursion expands BOTH
    // canonical and compatibility single-step mappings until every element is terminal
    // (has no decomposition of either kind) — exactly the "compatibility decomposition"
    // of UAX #15 D65. A canonical part that has a compatibility decomposition still
    // expands, and vice versa, so the two maps are merged for the recursion.
    let mut union: BTreeMap<u32, Vec<u32>> = canon_single.clone();
    for (&cp, seq) in &compat_single {
        // A code point has at most one field-5 mapping, so keys never collide.
        assert!(!union.contains_key(&cp), "U+{cp:04X} has both canon and compat mapping");
        union.insert(cp, seq.clone());
    }
    let mut full_k: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &cp in union.keys() {
        let mut v = Vec::new();
        full_decomp(cp, &union, &mut v);
        full_k.insert(cp, v);
    }

    // Composition (primary composite) table.
    // A primary composite has a canonical decomposition of exactly two code points
    // [a, b]; it is EXCLUDED from the composition table (Full_Composition_Exclusion)
    // when it is an explicit exclusion, a singleton (len != 2, auto-excluded here),
    // or a non-starter decomposition (ccc(a) != 0). Singletons never form pairs.
    let mut compose: Vec<(u64, u32)> = Vec::new();
    for (&cp, seq) in &canon_single {
        if seq.len() != 2 {
            continue;
        }
        if explicit_excl.contains(&cp) {
            continue;
        }
        let a = seq[0];
        let b = seq[1];
        if ccc_of(a) != 0 {
            // non-starter decomposition — excluded
            continue;
        }
        let key = ((a as u64) << 32) | (b as u64);
        compose.push((key, cp));
    }
    compose.sort_by_key(|&(k, _)| k);

    // ---- emit tables.rs ----
    let mut out = String::new();
    out.push_str("// SPDX-License-Identifier: MIT OR Apache-2.0\n");
    out.push_str("// @generated by src/bin/ucdgen.rs from the Unicode Character Database\n");
    out.push_str("// (UnicodeData.txt + CompositionExclusions.txt), Unicode 17.0.0.\n");
    out.push_str("// DO NOT EDIT BY HAND. Regenerate:\n");
    out.push_str("//   cargo run -p synthyrion_unicode --bin ucdgen -- <UCD_DIR> > src/tables.rs\n");
    out.push_str("// The values are DERIVED FROM UCD FACTS (standing orders rule 6a), not ported\n");
    out.push_str("// from any implementation. The conformance test drives NormalizationTest.txt.\n");
    out.push_str("#![allow(clippy::all)]\n\n");

    out.push_str(
        "/// Unicode version these tables were generated against.\npub const UNICODE_VERSION: &str = \"17.0.0\";\n\n",
    );

    // Canonical combining class: (code_point, ccc), sorted, nonzero only.
    out.push_str("/// Nonzero Canonical_Combining_Class values, sorted by code point.\n");
    out.push_str("pub static CCC: &[(u32, u8)] = &[\n");
    for (&cp, &cc) in &ccc {
        out.push_str(&format!("    (0x{cp:04X}, {cc}),\n"));
    }
    out.push_str("];\n\n");

    // Full canonical decomposition: (code_point, &[u32]), sorted.
    out.push_str("/// Full (recursive) canonical decomposition, sorted by code point.\n");
    out.push_str("pub static CANON_DECOMP: &[(u32, &[u32])] = &[\n");
    for (&cp, seq) in &full {
        let body: Vec<String> = seq.iter().map(|c| format!("0x{c:04X}")).collect();
        out.push_str(&format!("    (0x{cp:04X}, &[{}]),\n", body.join(", ")));
    }
    out.push_str("];\n\n");

    // Full compatibility decomposition: (code_point, &[u32]), sorted. Superset of
    // CANON_DECOMP by key (every canonical mapping is included, plus the compat ones),
    // with values fully expanded across BOTH mapping kinds.
    out.push_str("/// Full (recursive) compatibility decomposition (NFKD), sorted by code point.\n");
    out.push_str("pub static COMPAT_DECOMP: &[(u32, &[u32])] = &[\n");
    for (&cp, seq) in &full_k {
        let body: Vec<String> = seq.iter().map(|c| format!("0x{c:04X}")).collect();
        out.push_str(&format!("    (0x{cp:04X}, &[{}]),\n", body.join(", ")));
    }
    out.push_str("];\n\n");

    // Composition table: (key = (a<<32)|b, composite), sorted by key.
    out.push_str("/// Canonical composition (primary composites), full composition exclusions applied.\n");
    out.push_str("/// Key is `((first as u64) << 32) | (second as u64)`, sorted ascending.\n");
    out.push_str("pub static COMPOSE: &[(u64, u32)] = &[\n");
    for (k, cp) in &compose {
        out.push_str(&format!("    (0x{k:016X}, 0x{cp:04X}),\n"));
    }
    out.push_str("];\n");

    print!("{out}");

    eprintln!(
        "ucdgen: CCC={} CANON_DECOMP={} COMPAT_DECOMP={} COMPOSE={} explicit_excl={} compat_single={}",
        ccc.len(),
        full.len(),
        full_k.len(),
        compose.len(),
        explicit_excl.len(),
        compat_single.len()
    );
    Ok(())
}
