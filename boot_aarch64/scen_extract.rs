// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// SCEN-EXTRACT-1: the ONE copy of the code that turns one of the microkernel's own scenario files (`crates/microkernel/tests/*.rs`) into the module the bare-metal images run.
//
// It is `include!`d by `build.rs` (shared by boot_aarch64, boot_aarch32 and boot_riscv64) and by `crates/microkernel/tests/scen_embed_std_free.rs`, so the guard test reads exactly what
// the images are built from. It uses only `core`/`alloc` types and `std` for nothing: both includers are host code.
//
// What it does to a file (the B17 rules, unchanged): the leading inner attributes / inner doc lines stay at the top, every `#[test]` attribute is dropped and its function becomes
// `pub fn` and a scenario name, and `std::collections::` becomes `alloc::collections::`. Two things are new (BOOT-SCENARIO-NOSTD-1, TEST-OPT2-1 step 3):
//   * an item behind a column-0 `#[cfg(not(target_os = "none"))]` is DROPPED: it is host code (the threaded `sharded`, `all_cores`), compiled out of the image by cfg anyway, and
//     dropping it here means the embedded text is std-free by construction, which `scen_embed_std_free.rs` then checks literally;
//   * a line `// SYNTHYRION-HOST-ONLY: <reason>` drops the item that follows it (its doc comments, attributes and body) and does NOT make it a scenario. The marker is ONLY for a test that
//     needs host threads or `std` by nature; a marker without a reason is a problem the guard fails on, and the guard pins the exact set of marked tests, so a marker cannot quietly
//     drop a scenario from the images.

/// What one file extracts to. (`allow(dead_code)`: build.rs reads `names`, `module` and `problems`; the guard test reads all of it.)
#[allow(dead_code)]
pub struct Extracted {
    /// `pub mod <name> { ... }`, ready to concatenate into `scen_gen.rs`.
    pub module: String,
    /// The scenario functions, in file order (`#[test]` functions that were not host-only).
    pub names: Vec<String>,
    /// Every `// SYNTHYRION-HOST-ONLY` use: `(function name or "?", reason)`.
    pub host_only: Vec<(String, String)>,
    /// Malformed uses (a marker with no reason, a marker with no function after it).
    pub problems: Vec<String>,
}

const HOST_ONLY: &str = "// SYNTHYRION-HOST-ONLY";
const CFG_NOT_NONE: &str = "#[cfg(not(target_os = \"none\"))]";

/// The last line index of the item that starts at `lines[i]` (an item is closed by its `;` on the first line that ends in one, or by the first column-0 `}` after its body opened).
fn item_end(lines: &[&str], i: usize) -> usize {
    let mut j = i;
    while j < lines.len() {
        let t = lines[j].trim_end();
        if t.ends_with(';') {
            return j;
        }
        if t.ends_with('{') {
            let mut k = j + 1;
            while k < lines.len() && lines[k].trim_end() != "}" {
                k += 1;
            }
            return k.min(lines.len() - 1);
        }
        j += 1;
    }
    lines.len() - 1
}

/// The first line index at or after `i` that is not an attribute, a doc comment or a plain comment: where the item itself starts.
fn item_start(lines: &[&str], mut i: usize) -> usize {
    while i < lines.len() {
        let t = lines[i].trim_start();
        if t.starts_with("#[") || t.starts_with("///") || t.starts_with("//") {
            i += 1;
        } else {
            break;
        }
    }
    i
}

/// Remove the comment lines immediately above the position `body` ends at (they documented the item that was just dropped).
fn pop_trailing_comments(body: &mut String) {
    loop {
        let trimmed = body.trim_end_matches('\n');
        let start = trimmed.rfind('\n').map_or(0, |p| p + 1);
        let last = &trimmed[start..];
        if last.trim_start().starts_with("//") && !last.trim_start().starts_with("//!") {
            body.truncate(start);
        } else {
            break;
        }
    }
}

pub fn extract(modname: &str, text: &str) -> Extracted {
    let lines: Vec<&str> = text.lines().collect();
    let mut head = String::new();
    let mut body = String::new();
    let mut in_head = true;
    let mut names: Vec<String> = Vec::new();
    let mut host_only: Vec<(String, String)> = Vec::new();
    let mut problems: Vec<String> = Vec::new();
    let mut pending_test = false;
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        let t = line.trim_start();
        if in_head && (t.starts_with("//!") || t.starts_with("#![") || t.starts_with("// SPDX-License-Identifier:") || t.starts_with("// Copyright 20") || t.is_empty()) {
            head.push_str(line);
            head.push('\n');
            i += 1;
            continue;
        }
        in_head = false;
        if t.starts_with(HOST_ONLY) {
            let reason = t[HOST_ONLY.len()..].strip_prefix(':').map(|r| r.trim().to_string()).unwrap_or_default();
            let start = item_start(&lines, i + 1);
            let name = lines.get(start).and_then(|l| l.trim_start().strip_prefix("fn ").map(|r| r.split(['(', '<']).next().unwrap_or("?").trim().to_string()));
            match &name {
                Some(n) if !reason.is_empty() => host_only.push((n.clone(), reason)),
                Some(n) => problems.push(format!("line {}: `{HOST_ONLY}` on `{n}` has no reason (write `{HOST_ONLY}: <why this test needs host threads or std>`)", i + 1)),
                None => problems.push(format!("line {}: `{HOST_ONLY}` is not followed by a `fn`", i + 1)),
            }
            i = if name.is_some() { item_end(&lines, start) + 1 } else { i + 1 };
            continue;
        }
        if t == CFG_NOT_NONE {
            pop_trailing_comments(&mut body);
            let start = item_start(&lines, i + 1);
            i = item_end(&lines, start) + 1;
            continue;
        }
        if t == "#[test]" {
            pending_test = true;
            i += 1;
            continue; // the attribute is dropped: the function is called by the runner
        }
        if pending_test {
            if let Some(rest) = t.strip_prefix("fn ") {
                if let Some(name) = rest.split('(').next() {
                    names.push(name.trim().to_string());
                    pending_test = false;
                }
            }
        }
        body.push_str(line);
        body.push('\n');
        i += 1;
    }
    // the tests' functions become `pub fn` so the runner can name them
    for n in &names {
        body = body.replacen(&format!("\nfn {n}("), &format!("\npub fn {n}("), 1);
    }
    // a scenario may name a std collection; the image has `alloc`, which holds the same types under another path
    let body = body.replace("std::collections::", "alloc::collections::");
    let module = format!("pub mod {modname} {{\n{head}\n#[allow(unused_imports)]\nuse alloc::{{format, string::{{String, ToString}}, vec, vec::Vec, boxed::Box}};\n{body}\n}}\n");
    Extracted { module, names, host_only, problems }
}

/// The `std::` paths in `text` that are CODE: comments and the inside of string literals are ignored. `(line number, trimmed line)`.
#[allow(dead_code)]
pub fn std_paths(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let mut code = String::new();
        let (mut in_str, mut prev) = (false, '\0');
        let chars: Vec<char> = line.chars().collect();
        let mut k = 0;
        while k < chars.len() {
            let c = chars[k];
            if in_str {
                if c == '"' && prev != '\\' {
                    in_str = false;
                }
            } else if c == '"' {
                in_str = true;
            } else if c == '/' && chars.get(k + 1) == Some(&'/') {
                break;
            } else {
                code.push(c);
            }
            prev = if c == '\\' && prev == '\\' { '\0' } else { c };
            k += 1;
        }
        let b = code.as_bytes();
        let mut from = 0;
        while let Some(p) = code[from..].find("std::") {
            let at = from + p;
            let boundary = at == 0 || !(b[at - 1].is_ascii_alphanumeric() || b[at - 1] == b'_' || b[at - 1] == b':');
            if boundary {
                out.push((n + 1, line.trim().to_string()));
                break;
            }
            from = at + 5;
        }
    }
    out
}
