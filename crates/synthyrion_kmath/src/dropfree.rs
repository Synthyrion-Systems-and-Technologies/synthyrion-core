// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A DROP THAT CANNOT UNWIND** (KERNEL-MATH-6, 2026-10-15).
//!
//! The checker named every `drop(..)` terminator a panic site ("a destructor may panic"), because a destructor is arbitrary code.
//! For a value whose drop glue is made ONLY of freeing memory that is not true: dropping a `Vec<u64>`, a `BTreeMap<u64, Task>` or an
//! `Option<Share>` runs no user code, and `dealloc` does not unwind. This module decides, from the source, when that holds -- and
//! rewrites such a `Drop` into a plain `Goto` (its unwind edge removed) as a COUNTED premise, exactly as the enum-validity premise is.
//!
//! A type is *plain* when it is
//!  * an integer, `bool`, `char`, a float, `()`, `!`, a reference, a raw pointer or a `fn` pointer (nothing to drop);
//!  * an array, tuple, `Option`, `Result`, `Box`, `Vec`, `VecDeque`, `BTreeMap`, `BTreeSet`, `BinaryHeap`, `String`, `Cell`, `RefCell`,
//!    or a `vec`/`core::iter` adapter of plain types (their drop glue is "drop every element, free the buffer");
//!  * a struct or enum whose EVERY declaration in the workspace has plain fields, and for which NO `impl Drop for` exists anywhere in
//!    the workspace's library sources.
//!
//! Everything else -- a `dyn Trait`, a closure, an `impl Trait`, a generic parameter, a type alias, a name the workspace does not declare
//! exactly as above -- is NOT plain and its `drop` stays a reported site. The analysis is a lower bound on what is droppable-safely: a
//! miss costs a BLOCKED row, never a manufactured proof.

use synthyrion_vmir::{Cfg, Terminator};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

/// Every struct / enum declaration in the workspace's library sources: `name -> [field-type lists, one per declaration]`, and the set
/// of type names with a `Drop` impl.
struct Decl {
    krate: String,
    stem: String,
    fields: Vec<String>,
    /// The `use` items of the file the declaration is in: its field types are spelled in THAT file's scope (P3).
    imports: Arc<Imports>,
    /// Its generic parameters, in declaration order (lifetimes, types, consts).
    params: Vec<Param>,
    /// The trait names bounding each parameter in the generic list (`T: Rec + Clone` -> `["Rec", "Clone"]`), aligned with `params`; empty for a lifetime or a const.
    bounds: Vec<Vec<String>>,
}

/// One generic parameter of a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Param {
    Lifetime,
    Type(String),
    /// `const N: usize` (true: it declares a default, `const MASK: u64 = ..`, so a use may omit it)
    Const(bool),
}

/// The generic parameters of the list that starts right after an item's name (`<'a, T: Rec, const N: usize>`), in order, each with the trait bounds written in the list. Empty if there is none.
fn parse_generics_full(after: &str) -> Vec<(Param, Vec<String>)> {
    let t = after.trim_start();
    if !t.starts_with('<') {
        return Vec::new();
    }
    let b = t.as_bytes();
    let mut depth = 0i32;
    let mut end = None;
    for (k, ch) in b.iter().enumerate() {
        match ch {
            b'<' => depth += 1,
            b'>' if k > 0 && b[k - 1] == b'-' => {}
            b'>' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(k);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(end) = end else { return Vec::new() };
    split_top(&t[1..end])
        .iter()
        .map(|p| p.trim())
        .filter(|p| !p.is_empty())
        .map(|p| {
            if p.starts_with('\'') {
                (Param::Lifetime, Vec::new())
            } else if p.starts_with("const ") {
                // a default is an `=` outside any bracket in the parameter text
                let mut depth = 0i32;
                let has_default = p.char_indices().any(|(i, c)| {
                    match c {
                        '<' | '(' | '[' | '{' => depth += 1,
                        '>' if i > 0 && p.as_bytes()[i - 1] == b'-' => {}
                        '>' | ')' | ']' | '}' => depth -= 1,
                        _ => {}
                    }
                    c == '=' && depth == 0
                });
                (Param::Const(has_default), Vec::new())
            } else {
                let name = ident_at(p);
                let bounds: Vec<String> = match p[name.len()..].trim_start().strip_prefix(':') {
                    Some(b) => b
                        .split('+')
                        .map(|x| x.trim())
                        .filter(|x| !x.is_empty() && !x.starts_with('\'') && !x.starts_with('?'))
                        .map(|x| {
                            let head = x.split('<').next().unwrap_or(x);
                            head.rsplit("::").next().unwrap_or(head).trim().to_string()
                        })
                        .collect(),
                    None => Vec::new(),
                };
                (Param::Type(name), bounds)
            }
        })
        .collect()
}

/// The `use` items of one source file: `alias -> full path`, and the paths it glob-imports.
#[derive(Default, Debug)]
struct Imports {
    names: BTreeMap<String, Vec<String>>,
    globs: Vec<Vec<String>>,
}

struct Universe {
    /// `name -> declarations`, each with the crate directory name and the file stem (`lib` for a crate root) it was declared in.
    decls: BTreeMap<String, Vec<Decl>>,
    has_drop_impl: BTreeSet<String>,
    /// `type name -> the crates that hold an `impl Drop for` it` (P2 accepts a type only when there is exactly one, in the crate that declares it).
    drop_impl_crates: BTreeMap<String, Vec<String>>,
    /// Every identifier the workspace uses as a generic TYPE parameter anywhere. MIR prints a generic function's `T` bare, exactly as it
    /// prints a type declared at the crate root, so a declared type that shares a name with a generic parameter is never trusted.
    generic_names: BTreeSet<String>,
    /// `crate directory -> the use items of its root file` (`lib.rs` / `main.rs`): what a module's `use super::*;` / `use crate::*;` brings in.
    roots: BTreeMap<String, Arc<Imports>>,
    /// Every `trait` / `type` / `union` / `mod` name declared anywhere (structs and enums are in `decls`): rustc prints a type by its bare name only when that name is
    /// unique, so a bare `Ref` is `core::cell::Ref` only if nothing else of that name is visible to the unit.
    item_names: BTreeSet<String>,
    /// `crate directory -> the workspace crates its manifest depends on` (`[dependencies]` and `[build-dependencies]`).
    deps: BTreeMap<String, Vec<String>>,
    /// P5: every `trait NAME` declaration: `name -> [(crate, visible outside its crate)]`.
    traits: BTreeMap<String, Vec<(String, bool)>>,
    /// P5: every `impl .. Trait for Type`: `trait name -> [(crate, the Type text, the impl is generic)]`.
    trait_impls: BTreeMap<String, Vec<(String, String, bool)>>,
    /// P5: crates that define a `macro_rules!` whose body mentions each identifier (an impl made by a macro is invisible to the impl scan, so such a trait is never closed).
    macro_mentions: BTreeSet<(String, String)>,
}

fn empty_universe() -> Universe {
    Universe {
        decls: BTreeMap::new(),
        has_drop_impl: BTreeSet::new(),
        drop_impl_crates: BTreeMap::new(),
        generic_names: BTreeSet::new(),
        roots: BTreeMap::new(),
        item_names: BTreeSet::new(),
        deps: BTreeMap::new(),
        traits: BTreeMap::new(),
        trait_impls: BTreeMap::new(),
        macro_mentions: BTreeSet::new(),
    }
}

/// Add one source file (`krate` = its crate directory name, `stem` = its module file stem, `is_root` = it is the crate's `lib.rs` / `main.rs`).
fn add_source(u: &mut Universe, krate: &str, stem: &str, text: &str, is_root: bool) {
    if stem == "Cargo.toml" {
        u.deps.insert(krate.to_string(), parse_manifest_deps(text));
        return;
    }
    let blanked = blank(text);
    for kw in ["trait ", "type ", "union ", "mod "] {
        let mut at = 0usize;
        while let Some(p) = blanked[at..].find(kw) {
            let abs = at + p;
            at = abs + kw.len();
            if abs > 0 && blanked[..abs].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let n = ident_at(&blanked[at..]);
            if !n.is_empty() {
                u.item_names.insert(n);
            }
        }
    }
    // P5: trait declarations (with their visibility) and macro_rules bodies
    {
        let mut at = 0usize;
        while let Some(p) = blanked[at..].find("trait ") {
            let abs = at + p;
            at = abs + 6;
            if abs > 0 && blanked[..abs].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let n = ident_at(&blanked[at..]);
            if n.is_empty() {
                continue;
            }
            let ls = blanked[..abs].rfind('\n').map_or(0, |x| x + 1);
            let prefix = blanked[ls..abs].trim();
            // visible outside its crate only when declared plain `pub` (`pub(crate)`, `pub(super)`, `pub(in ..)` and no modifier are crate-internal)
            let generic_trait = blanked[at + n.len()..].trim_start().starts_with('<');
            let public = prefix.split_whitespace().any(|w| w == "pub") || generic_trait;
            u.traits.entry(n).or_default().push((krate.to_string(), public));
        }
        let mut at = 0usize;
        while let Some(p) = blanked[at..].find("macro_rules!") {
            let abs = at + p;
            at = abs + 12;
            let rest = &blanked[at..];
            if let Some(open) = rest.find(['{', '(']) {
                let body = matched(rest, open).unwrap_or("");
                let mut w = 0usize;
                while w < body.len() {
                    let id = ident_at(&body[w..]);
                    if id.is_empty() {
                        w += body[w..].chars().next().map_or(1, |c| c.len_utf8());
                    } else {
                        u.macro_mentions.insert((krate.to_string(), id.clone()));
                        w += id.len();
                    }
                }
            }
        }
    }
    let imports = Arc::new(parse_uses(&blanked));
    if is_root {
        u.roots.insert(krate.to_string(), imports.clone());
    }
    scan(text, u, krate, stem, imports);
    collect_generics(&blanked, &mut u.generic_names);
}

thread_local! {
    /// TEST FIXTURE: a universe built from the given sources replaces the workspace's own (see [`with_fixture_universe`]).
    static UNIVERSE_OVERRIDE: std::cell::RefCell<Option<Arc<Universe>>> = const { std::cell::RefCell::new(None) };
}

/// Run `f` against a universe made only of `sources` (`(crate, module stem, text)`; a stem of `lib` is the crate root). The plants of P1 and P2 use this to
/// put a look-alike `Ref` or a panicking `Drop` in front of the classifier without adding a crate to the workspace.
pub fn with_fixture_universe<R>(sources: &[(&str, &str, &str)], f: impl FnOnce() -> R) -> R {
    let mut u = empty_universe();
    for (k, stem, text) in sources {
        add_source(&mut u, k, stem, text, *stem == "lib");
    }
    let prev = UNIVERSE_OVERRIDE.with(|c| c.replace(Some(Arc::new(u))));
    let r = f();
    UNIVERSE_OVERRIDE.with(|c| *c.borrow_mut() = prev);
    r
}

fn universe() -> Arc<Universe> {
    if let Some(u) = UNIVERSE_OVERRIDE.with(|c| c.borrow().clone()) {
        return u;
    }
    static U: OnceLock<Arc<Universe>> = OnceLock::new();
    U.get_or_init(|| {
        let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut files = Vec::new();
        if let Ok(rd) = std::fs::read_dir(&crates) {
            for e in rd.filter_map(|e| e.ok()) {
                collect_rs(&e.path().join("src"), &mut files);
            }
        }
        // the boot crates keep their own sources outside `crates/`
        let boot = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join("boot_legacy").join("kernel_legacy").join("src");
        collect_rs(&boot, &mut files);
        let mut u = empty_universe();
        if let Ok(rd) = std::fs::read_dir(&crates) {
            for e in rd.filter_map(|e| e.ok()) {
                if let Ok(t) = std::fs::read_to_string(e.path().join("Cargo.toml")) {
                    add_source(&mut u, &e.file_name().to_string_lossy(), "Cargo.toml", &t, false);
                }
            }
        }
        for f in files {
            let Ok(text) = std::fs::read_to_string(&f) else { continue };
            let comps: Vec<String> = f.components().map(|c| c.as_os_str().to_string_lossy().to_string()).collect();
            let src_at = comps.iter().rposition(|c| c == "src").unwrap_or(0);
            let krate = if src_at > 0 { comps[src_at - 1].clone() } else { String::new() };
            let stem = f.file_stem().map(|x| x.to_string_lossy().to_string()).unwrap_or_default();
            let stem = if stem == "mod" && src_at + 2 < comps.len() { comps[comps.len() - 2].clone() } else { stem };
            let is_root = src_at > 0 && src_at + 2 == comps.len() && (stem == "lib" || stem == "main");
            add_source(&mut u, &krate, &stem, &text, is_root);
        }
        Arc::new(u)
    })
    .clone()
}

/// The dependency names of a manifest's `[dependencies]` / `[build-dependencies]` tables (`-` read as `_`, as a crate directory is named).
fn parse_manifest_deps(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_deps = false;
    for line in text.lines() {
        let l = line.split('#').next().unwrap_or("").trim();
        if let Some(h) = l.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
            let h = h.trim();
            // `[dependencies]`, `[build-dependencies]`, `[target.'cfg(..)'.dependencies]`; not dev-dependencies
            in_deps = (h == "dependencies" || h == "build-dependencies" || (h.starts_with("target.") && h.ends_with(".dependencies")))
                && !h.contains("dev-dependencies");
            for pre in ["dependencies.", "build-dependencies."] {
                if let Some(n) = h.strip_prefix(pre) {
                    out.push(n.trim().replace('-', "_"));
                }
            }
            continue;
        }
        if in_deps {
            if let Some((k, _)) = l.split_once('=') {
                let k = k.trim();
                if !k.is_empty() {
                    out.push(k.replace('-', "_"));
                }
            }
        }
    }
    out
}

/// `krate` and every workspace crate it depends on, transitively.
fn dep_closure(u: &Universe, krate: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![krate.to_string()];
    while let Some(k) = todo.pop() {
        if !seen.insert(k.clone()) {
            continue;
        }
        if let Some(ds) = u.deps.get(&k) {
            todo.extend(ds.iter().cloned());
        }
    }
    seen
}

fn collect_rs(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.filter_map(|e| e.ok()) {
        let p = e.path();
        if p.is_dir() {
            collect_rs(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// Source with `//` comments and string / char literal contents blanked, so braces and commas inside them do not count.
fn blank(text: &str) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == '/' && b.get(i + 1) == Some(&'/') {
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
        } else if b[i] == '/' && b.get(i + 1) == Some(&'*') {
            i += 2;
            while i + 1 < b.len() && !(b[i] == '*' && b[i + 1] == '/') {
                i += 1;
            }
            i += 2;
        } else if b[i] == '"' {
            out.push('"');
            i += 1;
            while i < b.len() && b[i] != '"' {
                if b[i] == '\\' {
                    i += 1;
                }
                i += 1;
            }
            out.push('"');
            i += 1;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    out
}

fn ident_at(s: &str) -> String {
    s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect()
}

/// Split `s` at top-level commas (not inside `<>`, `()`, `[]`, `{}`).
fn split_top(s: &str) -> Vec<String> {
    let mut depth = 0i32;
    let mut cur = String::new();
    let mut out = Vec::new();
    let mut prev = ' ';
    for c in s.chars() {
        match c {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' if prev == '-' => {}
            '>' | ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut cur));
                prev = c;
                continue;
            }
            _ => {}
        }
        cur.push(c);
        prev = c;
    }
    if !cur.trim().is_empty() {
        out.push(cur);
    }
    out
}

/// The text between the bracket that opens at `s[open]` and its match (exclusive), if it closes.
fn matched(s: &str, open: usize) -> Option<&str> {
    let b = s.as_bytes();
    let (o, c) = match b[open] {
        b'{' => (b'{', b'}'),
        b'(' => (b'(', b')'),
        _ => return None,
    };
    let mut depth = 0i32;
    for (k, ch) in b.iter().enumerate().skip(open) {
        if *ch == o {
            depth += 1;
        } else if *ch == c {
            depth -= 1;
            if depth == 0 {
                return s.get(open + 1..k);
            }
        }
    }
    None
}

/// Field types of the items inside one body: `name: Ty` -> `Ty`; a tuple body -> each element.
fn body_types(body: &str, braces: bool) -> Vec<String> {
    let mut out = Vec::new();
    for part in split_top(body) {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let p = strip_attrs(p);
        let p = p.trim_start_matches("pub(crate) ").trim_start_matches("pub(super) ").trim_start_matches("pub ");
        if braces {
            if let Some((_, ty)) = p.split_once(':') {
                out.push(ty.trim().to_string());
            }
        } else {
            out.push(p.trim().to_string());
        }
    }
    out
}

fn strip_attrs(mut p: &str) -> &str {
    loop {
        p = p.trim_start();
        if p.starts_with("#[") {
            match p.find(']') {
                Some(e) => p = &p[e + 1..],
                None => return p,
            }
        } else {
            return p;
        }
    }
}

fn scan(text: &str, u: &mut Universe, krate: &str, stem: &str, imports: Arc<Imports>) {
    let src = blank(text);
    let mut at = 0usize;
    while at < src.len() {
        let rest = &src[at..];
        let Some(rel) = ["struct ", "enum ", "impl"].iter().filter_map(|k| rest.find(k).map(|p| (p, *k))).min_by_key(|(p, _)| *p) else { break };
        let (p, kw) = rel;
        let abs = at + p;
        let boundary = abs == 0 || !src[..abs].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_');
        at = abs + kw.len();
        if !boundary {
            continue;
        }
        let tail = &src[abs + kw.len()..];
        match kw {
            "impl" => {
                // `impl Drop for NAME` / `impl<..> Drop for NAME<..>` / `impl ::core::ops::Drop for NAME`
                let head: String = tail.chars().take_while(|c| *c != '{' && *c != ';').collect();
                if let Some(i) = head.find(" for ") {
                    let (tr, ty) = head.split_at(i);
                    let tr = tr.trim();
                    let tr_full = tr;
                    let tr = tr.rsplit(' ').next().unwrap_or(tr);
                    {
                        // P5: `impl<..> Trait<..> for Type`; generic when the impl has its own parameter list
                        let generic_impl = tr_full.trim_start().starts_with('<') || head.trim_start().starts_with('<');
                        let tname = tr.split('<').next().unwrap_or(tr).rsplit("::").next().unwrap_or(tr).trim().to_string();
                        if !tname.is_empty() {
                            u.trait_impls.entry(tname).or_default().push((krate.to_string(), ty[5..].trim().to_string(), generic_impl));
                        }
                    }
                    if tr == "Drop" || tr.ends_with("::Drop") {
                        let name = ident_at(ty[5..].trim_start().trim_start_matches('&'));
                        let name = if name.is_empty() { ty[5..].trim().to_string() } else { name };
                        u.drop_impl_crates.entry(name.clone()).or_default().push(krate.to_string());
                        u.has_drop_impl.insert(name);
                    }
                }
            }
            _ => {
                let name = ident_at(tail);
                if name.is_empty() {
                    continue;
                }
                let after = &tail[name.len()..];
                // skip generics / where-clauses to the opening bracket or `;`
                let mut i = 0usize;
                let mut depth = 0i32;
                let ab = after.as_bytes();
                let mut open = None;
                while i < ab.len() {
                    match ab[i] {
                        b'<' => depth += 1,
                        b'>' if i > 0 && ab[i - 1] == b'-' => {}
                        b'>' => depth -= 1,
                        b'{' | b'(' if depth == 0 => {
                            open = Some(i);
                            break;
                        }
                        b';' if depth == 0 => break,
                        _ => {}
                    }
                    i += 1;
                }
                let generic = after[..open.unwrap_or(i).min(after.len())].contains('<');
                let full = parse_generics_full(after);
                let params: Vec<Param> = full.iter().map(|(p, _)| p.clone()).collect();
                let bounds: Vec<Vec<String>> = full.into_iter().map(|(_, b)| b).collect();
                let mut fields: Vec<String> = Vec::new();
                let mut ok = true;
                if let Some(o) = open {
                    match matched(after, o) {
                        Some(body) => {
                            if kw == "struct " {
                                fields = body_types(body, ab[o] == b'{');
                            } else {
                                // an enum: variants split at top-level commas; each is `Name`, `Name(T, ..)` or `Name { f: T, .. }`
                                for v in split_top(body) {
                                    let v = strip_attrs(v.trim());
                                    let vn = ident_at(v);
                                    let rest = v[vn.len()..].trim_start();
                                    if rest.starts_with('(') {
                                        match matched(rest, 0) {
                                            Some(b) => fields.extend(body_types(b, false)),
                                            None => ok = false,
                                        }
                                    } else if rest.starts_with('{') {
                                        match matched(rest, 0) {
                                            Some(b) => fields.extend(body_types(b, true)),
                                            None => ok = false,
                                        }
                                    }
                                }
                            }
                        }
                        None => ok = false,
                    }
                }
                // a generic declaration is never plain: its fields mention parameters
                if generic {
                    fields.push("<generic>".to_string());
                }
                if !ok {
                    fields.push("<unparsed>".to_string());
                }
                u.decls.entry(name).or_default().push(Decl { krate: krate.to_string(), stem: stem.to_string(), fields, imports: imports.clone(), params, bounds });
            }
        }
    }
}

/// Every `use` item of a (comment- and string-blanked) source file. `use a::{b::C, d as E, f::*};` yields `C -> [a,b,C]`, `E -> [a,d]` and the glob `[a,f]`.
fn parse_uses(src: &str) -> Imports {
    let mut out = Imports::default();
    let mut at = 0usize;
    while let Some(p) = src[at..].find("use ") {
        let abs = at + p;
        at = abs + 4;
        if abs > 0 && src[..abs].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_') {
            continue;
        }
        let Some(end) = src[at..].find(';') else { break };
        expand_use(&[], src[at..at + end].trim(), &mut out);
        at += end;
    }
    out
}

fn expand_use(prefix: &[String], item: &str, out: &mut Imports) {
    let item = item.trim();
    if let Some(b) = item.find('{') {
        let mut pre = prefix.to_vec();
        pre.extend(item[..b].split("::").map(|x| x.trim().to_string()).filter(|x| !x.is_empty()));
        if let Some(inner) = matched(item, b) {
            for part in split_top(inner) {
                expand_use(&pre, &part, out);
            }
        }
        return;
    }
    let (path, alias) = match item.split_once(" as ") {
        Some((p, a)) => (p.trim(), Some(a.trim().to_string())),
        None => (item, None),
    };
    let mut full = prefix.to_vec();
    full.extend(path.split("::").map(|x| x.trim().to_string()).filter(|x| !x.is_empty()));
    match full.last().map(|x| x.as_str()) {
        Some("*") => {
            full.pop();
            out.globs.push(full);
        }
        Some("self") => {
            full.pop();
            if let Some(n) = alias.or_else(|| full.last().cloned()) {
                out.names.insert(n, full);
            }
        }
        Some(last) => {
            let n = alias.unwrap_or_else(|| last.to_string());
            if n != "_" {
                out.names.insert(n, full);
            }
        }
        None => {}
    }
}

/// Every identifier that appears as a generic type parameter after `fn`, `impl`, `struct`, `enum`, `trait` or `type`.
fn collect_generics(src: &str, out: &mut BTreeSet<String>) {
    for kw in ["fn ", "impl", "struct ", "enum ", "trait ", "type "] {
        let mut at = 0usize;
        while let Some(p) = src[at..].find(kw) {
            let abs = at + p;
            at = abs + kw.len();
            if abs > 0 && src[..abs].chars().next_back().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let mut rest = src[abs + kw.len()..].trim_start();
            if kw != "impl" {
                rest = rest[ident_at(rest).len()..].trim_start();
            }
            if !rest.starts_with('<') {
                continue;
            }
            let b = rest.as_bytes();
            let mut depth = 0i32;
            let mut end = None;
            for (k, ch) in b.iter().enumerate() {
                match ch {
                    b'<' => depth += 1,
                    b'>' if k > 0 && b[k - 1] == b'-' => {}
                    b'>' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(k);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let Some(end) = end else { continue };
            for item in split_top(&rest[1..end]) {
                let item = item.trim();
                if item.starts_with('\'') {
                    continue;
                }
                let item = item.strip_prefix("const ").unwrap_or(item);
                let name = ident_at(item);
                if !name.is_empty() {
                    out.insert(name);
                }
            }
        }
    }
}

const WRAPPERS: &[&str] = &[
    "Option", "Result", "Box", "Vec", "VecDeque", "BTreeMap", "BTreeSet", "BinaryHeap", "String", "Cell", "RefCell", "IntoIter", "Enumerate",
    "Rev", "Iter", "IterMut", "Peekable", "Range", "RangeInclusive", "Rc", "Arc",
];
const PRIMS: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char", "f32", "f64", "str", "()", "!", "PhantomData",
    // the non-zero integers (`core::num`): a `Copy` integer with a niche, no drop glue (the microkernel's `Share::peer` is a `NonZeroU64` since the btab lane)
    "NonZeroU8", "NonZeroU16", "NonZeroU32", "NonZeroU64", "NonZeroU128", "NonZeroUsize", "NonZeroI8", "NonZeroI16", "NonZeroI32", "NonZeroI64", "NonZeroI128", "NonZeroIsize",
];

// ── THE PREMISES IN FORCE ────────────────────────────────────────────────────────────────────────────────────────────────────────
//
// KERNEL-MATH-6 accepted a drop of plain data. Three further things are accepted, each independently switchable so a census can be
// measured with any subset and a plant can turn one off:
//   * `scoped`    P3: a declaration's field types resolve in the declaring crate and file (a classifier bug fix, always on in the census);
//   * `cell_ref`  P1: `core::cell::Ref` / `RefMut` drop (exact paths) -- only where the premise is TRUE, see [`cell_ref_premise_holds`];
//   * `impl_drop` P2: a type with `impl Drop` whose `drop` fn is measured PROVEN, see [`p2_accepts`].
// `SYNTHYRION_CENSUS_PREMISES` (`legacy`, or a comma list of `p3,p1,p2`; unset = all) can only TURN OFF what is configured; it exists so the
// census's own flips can be measured per premise on one tree.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Premises {
    pub scoped: bool,
    pub cell_ref: bool,
    pub impl_drop: bool,
}

impl Premises {
    /// KERNEL-MATH-6 as it stood before the census-premise lane.
    pub const LEGACY: Premises = Premises { scoped: false, cell_ref: false, impl_drop: false };
}

/// Pure. The premises a configuration string asks for, BOUNDED by what is true here: the string can only turn premises OFF. `cell_ref_holds` is the measured
/// condition of P1 ([`cell_ref_premise_holds`]); a request for `p1` with it false yields `cell_ref: false`. Nothing here can reach `ALLOCATOR_DEALLOC_PROVEN` or
/// the allocator premise (`allocator_dealloc_proven`), which only the measurement can set.
pub fn premises_from(want: &str, cell_ref_holds: bool) -> Premises {
    let want = want.trim().to_ascii_lowercase();
    let on = |k: &str| want.is_empty() || want == "all" || want.split(',').any(|t| t.trim() == k);
    Premises { scoped: on("p3"), cell_ref: on("p1") && cell_ref_holds, impl_drop: on("p2") }
}

/// [`premises_from`] with P1's condition computed from `facts` and a verified toolchain source flag (what a test plants).
pub fn premises_from_facts(want: &str, facts: &BuildFacts, toolchain_source_ok: bool) -> Premises {
    premises_from(want, cell_ref_premise(facts) && toolchain_source_ok)
}

fn configured() -> Premises {
    static C: OnceLock<Premises> = OnceLock::new();
    *C.get_or_init(|| premises_from(switch_string(), cell_ref_premise_holds()))
}

/// The premises in force on this thread.
pub fn current_premises() -> Premises {
    premises()
}

fn premises() -> Premises {
    PREMISES.with(|p| p.get()).unwrap_or_else(configured)
}

/// Run `f` with exactly these premises (tests, and the per-premise attribution of a flipped row).
pub fn with_premises<R>(p: Premises, f: impl FnOnce() -> R) -> R {
    let prev = PREMISES.with(|c| c.replace(Some(p)));
    let r = f();
    PREMISES.with(|c| c.set(prev));
    r
}

thread_local! {
    static PREMISES: std::cell::Cell<Option<Premises>> = const { std::cell::Cell::new(None) };
    /// While > 0 a type that owns heap memory (`Vec`, `Box`, ...) is not plain: its drop calls the allocator's `dealloc`, which the census
    /// has not measured (P2 ruling 2). Raised while the fields of a P2 `impl Drop` type are walked and while its `drop` fn is re-judged.
    static ALLOC_FORBIDDEN: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// P2: `krate::Type` for every type whose `drop` fn is measured PROVEN (the census's fixpoint installs it, see [`with_proven_drops`]).
    /// Test / attribution override of the allocator premise (see [`with_heap_premise`]); `None` = the measured one.
    static HEAP_PREMISE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static PROVEN_DROPS: std::cell::RefCell<BTreeSet<String>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    static CURRENT_CRATE: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    /// The `use` items of the file whose field types are being walked (P3); `None` at the top level, where a MIR type is printed by full path.
    static SCOPE: std::cell::RefCell<Option<Arc<Imports>>> = const { std::cell::RefCell::new(None) };
}

/// Run `f` with the pre-P3 name resolution (the bug), so a test can show that the fix is what makes the real types resolve.
pub fn with_legacy_resolution<R>(f: impl FnOnce() -> R) -> R {
    with_premises(Premises { scoped: false, ..premises() }, f)
}

/// Whether P2 is configured on (the fixpoint is only run then).
pub fn p2_enabled() -> bool {
    premises().impl_drop
}

/// Run `f` with heap-owning types refused (see `ALLOC_FORBIDDEN`).
pub fn with_alloc_forbidden<R>(f: impl FnOnce() -> R) -> R {
    ALLOC_FORBIDDEN.with(|c| c.set(c.get() + 1));
    let r = f();
    ALLOC_FORBIDDEN.with(|c| c.set(c.get() - 1));
    r
}

/// Run `f` with `types` (`krate::Type`) as the types whose `drop` fn is measured PROVEN.
pub fn with_proven_drops<R>(types: &BTreeSet<String>, f: impl FnOnce() -> R) -> R {
    let prev = PROVEN_DROPS.with(|c| std::mem::replace(&mut *c.borrow_mut(), types.clone()));
    let r = f();
    PROVEN_DROPS.with(|c| *c.borrow_mut() = prev);
    r
}

/// Run `f` with `krate` (a crate directory name) as the unit whose types a bare or module-relative name refers to.
pub fn within_crate<R>(krate: &str, f: impl FnOnce() -> R) -> R {
    let prev = CURRENT_CRATE.with(|c| std::mem::replace(&mut *c.borrow_mut(), krate.to_string()));
    let r = f();
    CURRENT_CRATE.with(|c| *c.borrow_mut() = prev);
    r
}

/// The crate directory name of a path inside `.../<crate>/src/..` or of the crate directory itself.
pub fn crate_name_of(path: &Path) -> String {
    let comps: Vec<String> = path.components().map(|c| c.as_os_str().to_string_lossy().to_string()).collect();
    match comps.iter().rposition(|c| c == "src") {
        Some(i) if i > 0 => comps[i - 1].clone(),
        _ => path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default(),
    }
}

/// Whether dropping a value of the type spelled `ty` runs only buffer frees.
pub fn plain_type(ty: &str) -> bool {
    plain(ty.trim(), &mut Vec::new(), 0)
}

fn plain(ty: &str, stack: &mut Vec<String>, depth: usize) -> bool {
    let ty = ty.trim();
    if depth > 12 || ty.is_empty() {
        return false;
    }
    if ty.starts_with('&') || ty.starts_with("*const") || ty.starts_with("*mut") || ty.starts_with("fn(") || ty.starts_with("extern ") {
        return true;
    }
    if let Some(inner) = ty.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        let elem = inner.rsplit_once(';').map(|(e, _)| e).unwrap_or(inner);
        return plain(elem, stack, depth + 1);
    }
    if let Some(inner) = ty.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        return split_top(inner).iter().all(|t| plain(t, stack, depth + 1));
    }
    if ty.starts_with("dyn ") || ty.starts_with("impl ") || ty.starts_with('{') || ty.starts_with("for<") {
        return false;
    }
    // a path with optional generics
    let (head, args) = match ty.find('<') {
        Some(i) if ty.ends_with('>') => (&ty[..i], Some(&ty[i + 1..ty.len() - 1])),
        _ => (ty, None),
    };
    let name = head.rsplit("::").next().unwrap_or(head).trim();
    // P2 ruling 2: while heap-owning glue is forbidden, `Vec` / `Box` / .. are not plain (their drop calls the allocator).
    if ALLOC_FORBIDDEN.with(|c| c.get()) > 0 && ALLOC_OWNING.contains(&name) {
        return false;
    }
    // P1: `core::cell::Ref` / `RefMut`, EXACT paths only. The `T` behind it is not examined: a `Ref` holds a `NonNull<T>` and a borrow flag, so its drop
    // never drops the `T` (`verify_core_cell_source` reads that from the toolchain's own source).
    if premises().cell_ref && is_core_cell_ref(head) {
        return true;
    }
    // A user type with generic arguments: judged by its declaration with the arguments substituted into its fields (P2, for a type with an `impl Drop`), or as a
    // non-generic type when it is generic only over lifetimes and consts (P4, off). Anything else generic stays refused, as before.
    if let Some(a) = args {
        if !WRAPPERS.contains(&name) && (premises().impl_drop || p4_on()) && !PRIMS.contains(&name) {
            let segs: Vec<&str> = head.split("::").map(|x| x.trim()).collect();
            return adt_plain_with(&segs, Some(a), stack, depth);
        }
    }
    if let Some(a) = args {
        let all_args_plain = split_top(a).iter().all(|t| {
            let t = t.trim();
            // lifetimes and const generics carry no drop glue
            t.starts_with('\'') || t.chars().all(|c| c.is_ascii_digit()) || plain(t, stack, depth + 1)
        });
        if !all_args_plain {
            return false;
        }
        if WRAPPERS.contains(&name) {
            return true;
        }
        // a generic user type: its declaration is "<generic>" and fails below unless it is one of the wrappers
        return false;
    }
    if PRIMS.contains(&name) || WRAPPERS.contains(&name) {
        return true;
    }
    let segs: Vec<&str> = head.split("::").map(|x| x.trim()).collect();
    adt_plain(&segs, stack, depth)
}

/// **P3: THE NAME AS THE DECLARING FILE MEANS IT.** A struct's field types are written in the scope of the file that declares it (its crate,
/// its `use` items), not in the scope of the function that happens to drop a value of it. `Made { rights: Rights, kind: ObjKind }` names
/// `synthyrion_caps` types through `use synthyrion_caps::{ObjKind, Rights}`; resolving `Rights` against the microkernel found nothing and the whole
/// struct (and every `Vec` of it) was refused. Returns the path with its first segment replaced by the import it names and any leading
/// `crate` / `self` / `super` dropped (the crate context is already the declaring crate).
fn resolve_segs(segs: &[&str]) -> Vec<String> {
    let mut v: Vec<String> = segs.iter().map(|s| s.to_string()).collect();
    if !premises().scoped {
        return v;
    }
    if let Some(imp) = SCOPE.with(|s| s.borrow().clone()) {
        let from_root = |name: &String| -> Option<Vec<String>> {
            // `use super::*;` / `use crate::*;` / `use self::*;`: the names the crate root imports
            if !imp.globs.iter().any(|g| g.len() == 1 && matches!(g[0].as_str(), "super" | "crate" | "self")) {
                return None;
            }
            let cur = CURRENT_CRATE.with(|c| c.borrow().clone());
            universe().roots.get(&cur).and_then(|r| r.names.get(name).cloned())
        };
        if let Some(full) = v.first().and_then(|f| imp.names.get(f).cloned().or_else(|| from_root(f))) {
            let mut n = full;
            n.extend(v.drain(1..));
            v = n;
        }
    }
    while v.len() > 1 && matches!(v[0].as_str(), "crate" | "self" | "super") {
        v.remove(0);
    }
    v
}

/// Run `f` in the scope of one declaration: its crate and its file's `use` items.
fn in_decl_scope<R>(d: &Decl, f: impl FnOnce() -> R) -> R {
    if !premises().scoped {
        return f();
    }
    let prev_scope = SCOPE.with(|s| s.replace(Some(d.imports.clone())));
    let r = within_crate(&d.krate, f);
    SCOPE.with(|s| *s.borrow_mut() = prev_scope);
    r
}

fn adt_plain(segs: &[&str], stack: &mut Vec<String>, depth: usize) -> bool {
    adt_plain_with(segs, None, stack, depth)
}

/// [`adt_plain`] for a path that may carry generic arguments (`args`, the text between the angle brackets).
fn adt_plain_with(segs: &[&str], args: Option<&str>, stack: &mut Vec<String>, depth: usize) -> bool {
    let resolved = resolve_segs(segs);
    let segs: Vec<&str> = resolved.iter().map(|s| s.as_str()).collect();
    let segs = &segs[..];
    let Some(&name) = segs.last() else { return false };
    // a one-letter name in a function's own signature is a generic PARAMETER (`T`, `K`), never a declared type, whatever the workspace
    // happens to declare under that name
    if name.chars().count() < 2 {
        return false;
    }
    let u = universe();
    let u = &*u;
    if u.generic_names.contains(name) {
        return false;
    }
    let has_drop = u.has_drop_impl.contains(name);
    if has_drop && !premises().impl_drop {
        return false;
    }
    let Some(all) = u.decls.get(name) else { return false };
    // WHICH declarations this name means: `krate::[module::]Name` -> that crate (and module file); `module::Name` -> a module of the
    // unit being classified; a bare `Name` -> the unit's own crate. Anything that matches no declaration is not plain.
    let cur = CURRENT_CRATE.with(|c| c.borrow().clone());
    let owners = &segs[..segs.len() - 1];
    let is_crate = |x: &str| all.iter().any(|d| d.krate == x);
    let decls: Vec<&Decl> = match owners {
        [] => {
            // a name the declaring file glob-imports (`use synthyrion_caps::*;`) is that crate's
            let globs = SCOPE.with(|s| s.borrow().clone()).map(|i| i.globs.clone()).unwrap_or_default();
            all.iter()
                .filter(|d| d.krate == cur || globs.iter().any(|g| g.first() == Some(&d.krate) && (g.len() == 1 || g.last() == Some(&d.stem))))
                .collect()
        }
        [m] if is_crate(m) => all.iter().filter(|d| d.krate == *m).collect(),
        [m] => all.iter().filter(|d| d.krate == cur && d.stem == *m).collect(),
        [c, .., m] if is_crate(c) => all.iter().filter(|d| d.krate == *c && d.stem == *m).collect(),
        [.., m] => all.iter().filter(|d| d.krate == cur && d.stem == *m).collect(),
    };
    // P3 (trimmed paths): rustc prints a MIR type by its bare name when that name is unique among the crates of the build, so a bare `SealedCap` in the microkernel's MIR
    // names a type of a DEPENDENCY. At the top level (no declaring-file scope) a bare name the unit's own crate does not declare is looked up in the unit's workspace
    // dependency closure, and accepted only if exactly one declaration of that name exists there (uniqueness is why rustc trimmed it; two would make it ambiguous).
    let decls: Vec<&Decl> = if decls.is_empty() && owners.is_empty() && premises().scoped && SCOPE.with(|s| s.borrow().is_none()) && !cur.is_empty() {
        let closure = dep_closure(u, &cur);
        let in_closure: Vec<&Decl> = all.iter().filter(|d| closure.contains(&d.krate)).collect();
        if in_closure.len() == 1 {
            in_closure
        } else {
            Vec::new()
        }
    } else {
        decls
    };
    if decls.is_empty() {
        return false;
    }
    // P2: a type with an `impl Drop` is accepted only through `p2_accepts`; its fields are then walked with heap-owning glue refused
    // (unless the allocator's `dealloc` is measured PROVEN).
    if has_drop && !p2_accepts(name, &decls, all.len(), u) {
        return false;
    }
    // generic arguments: each TYPE parameter is replaced in the fields by `()` (the argument is plain) or `dyn __Opaque` (it is not), the argument judged HERE, in the caller's
    // scope, before the fields are walked in the declaring scope. A type with an `impl Drop` takes this path through P2; one without it only when P4 is on and the declaration
    // has no type parameter. The argument count must match the declaration, or it is refused.
    let mut subst: Vec<(String, &'static str)> = Vec::new();
    if let Some(a) = args {
        let items: Vec<String> = split_top(a).iter().map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect();
        if decls.len() != 1 {
            return false;
        }
        let d = decls[0];
        // any user type with type parameters is judged by substitution (a type without an `impl Drop` has no destructor of its own: its glue is its fields');
        // one generic only over lifetimes and consts needs P4
        if !has_drop && !has_type_params(d) && !p4_on() {
            return false;
        }
        // more arguments than parameters is a mismatch; FEWER is fine only when every missing parameter is a const WITH A DEFAULT (`Guarded<GUARD_WORDS>` for
        // `Guarded<const N, const MASK = ..>`; a const carries no drop glue); a missing lifetime, type, or default-less const is refused
        if items.len() > d.params.len() || d.params[items.len()..].iter().any(|p| !matches!(p, Param::Const(true))) {
            return false;
        }
        // the arguments are judged under the same heap rule as the fields (a `Gen<Vec<u64>>` frees a Vec when it drops)
        let forbid_args = has_drop && !allocator_dealloc_proven();
        if forbid_args {
            ALLOC_FORBIDDEN.with(|c| c.set(c.get() + 1));
        }
        for (pi, (p, item)) in d.params.iter().zip(items.iter()).enumerate() {
            if let Param::Type(n) = p {
                // P5: an argument that is not plain by its own text (the enclosing fn's `T`, or a type we cannot see) is still plain if the parameter's declared bound is a closed
                // trait whose implementors all are: whatever the argument is, it is one of them
                let ok = plain(item, stack, depth + 1)
                    || (p5_on() && d.bounds.get(pi).is_some_and(|bs| bs.iter().any(|b| closed_trait_plain(u, b, &d.krate, stack, depth))));
                subst.push((n.clone(), if ok { "()" } else { "dyn __Opaque" }));
            }
        }
        if forbid_args {
            ALLOC_FORBIDDEN.with(|c| c.set(c.get() - 1));
        }
    }
    let forbid_alloc = has_drop && !allocator_dealloc_proven();
    let key = format!("{}::{}", decls[0].krate, name);
    if stack.contains(&key) {
        // a recursive type: its own drop glue is the glue of its parts, which the outer call is already examining
        return true;
    }
    stack.push(key);
    if forbid_alloc {
        ALLOC_FORBIDDEN.with(|c| c.set(c.get() + 1));
    }
    let ok = decls.iter().all(|d| {
        in_decl_scope(d, || {
            // a declaration with the `<generic>` marker is refused unless its arguments were substituted or P4 lifts it
            let substituted = args.is_some();
            decl_fields(d).all(|f| {
                if f == "<generic>" && substituted {
                    return true;
                }
                if substituted {
                    plain(&substitute(f, &subst), stack, depth + 1)
                } else {
                    plain(f, stack, depth + 1)
                }
            })
        })
    });
    if forbid_alloc {
        ALLOC_FORBIDDEN.with(|c| c.set(c.get() - 1));
    }
    stack.pop();
    ok
}

/// **P4 -- a type generic only over lifetimes and consts is not "generic"** (`Guarded<const N: usize, const MASK: u64>`): it can hold no droppable parameter, so its drop glue is the
/// glue of its fields. ON since the owner's ruling CENSUS-P4 (2026-10-25 ~09:05), which this constant cites. Nothing in the environment can turn it on (or off). (`with_p4` exists for the measurement of what it WOULD flip, and for tests.)
pub const P4_OWNER_RULING: Option<&str> = Some("CENSUS-P4 (owner 2026-10-25)");

thread_local! {
    static P4_OVERRIDE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Run `f` with P4 forced on or off (the measurement of its flips; tests). Not reachable from the environment.
pub fn with_p4<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let prev = P4_OVERRIDE.with(|c| c.replace(Some(on)));
    let r = f();
    P4_OVERRIDE.with(|c| c.set(prev));
    r
}

fn p4_on() -> bool {
    P4_OVERRIDE.with(|c| c.get()).unwrap_or(P4_OWNER_RULING.is_some())
}

/// **P5 -- a type parameter bounded by a CLOSED trait is as plain as the trait's implementors.** `Entry<T: Rec>` can only be formed at a `T` that implements `Rec`; if `Rec` is a
/// crate-private trait with no generic impl and no macro-made impl, its implementors are exactly the `impl Rec for X` the workspace scan lists, re-enumerated on EVERY run, and the
/// parameter is plain iff every one of them is. ON since the owner ruling CENSUS-P5 (ANSWERED YES, 2026-10-29), which this constant records;
/// nothing in the environment can turn it on. `with_p5` forces it for a measurement and for tests.
pub const P5_OWNER_RULING: Option<&str> = Some("CENSUS-P5 ANSWERED YES, owner 2026-10-29 (SYNTHYRION_OWNER_QUESTIONS_AND_DECISIONS.md)");

thread_local! {
    static P5_OVERRIDE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Run `f` with P5 forced on or off (measurement; tests). Not reachable from the environment.
pub fn with_p5<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let prev = P5_OVERRIDE.with(|c| c.replace(Some(on)));
    let r = f();
    P5_OVERRIDE.with(|c| c.set(prev));
    r
}

fn p5_on() -> bool {
    P5_OVERRIDE.with(|c| c.get()).unwrap_or(P5_OWNER_RULING.is_some())
}

/// Whether P5 is in force on this thread.
pub fn p5_active() -> bool {
    p5_on()
}

/// Is `trait_name`, as bounded on a declaration of crate `decl_crate`, a CLOSED trait whose every implementor is plain? ALL of: the name is declared exactly once in the workspace, in
/// `decl_crate`, not `pub`; no `macro_rules!` of that crate mentions it; at least one `impl .. for ..` exists, every one in `decl_crate`, none generic (a blanket or conditional impl
/// has unboundedly many implementors); and the implementing type of each is plain (judged in the trait's crate, under the same premises, heap rule included).
fn closed_trait_plain(u: &Universe, trait_name: &str, decl_crate: &str, stack: &mut Vec<String>, depth: usize) -> bool {
    let Some(decls) = u.traits.get(trait_name) else { return false };
    if decls.len() != 1 || decls[0].0 != decl_crate || decls[0].1 {
        return false;
    }
    if u.macro_mentions.contains(&(decl_crate.to_string(), trait_name.to_string())) {
        return false;
    }
    let Some(impls) = u.trait_impls.get(trait_name) else { return false };
    if impls.is_empty() || impls.iter().any(|(k, _, generic)| k != decl_crate || *generic) {
        return false;
    }
    within_crate(decl_crate, || impls.iter().all(|(_, ty, _)| plain(ty, stack, depth + 1)))
}

fn has_type_params(d: &Decl) -> bool {
    d.params.iter().any(|p| matches!(p, Param::Type(_)))
}

/// A declaration's field types as the walk sees them: the `<generic>` marker is dropped when the declaration is generic only over lifetimes and consts and P4 is on.
fn decl_fields(d: &Decl) -> impl Iterator<Item = &String> {
    let skip_marker = p4_on() && !has_type_params(d);
    d.fields.iter().filter(move |f| !(skip_marker && f.as_str() == "<generic>"))
}

/// Replace every whole-identifier occurrence of a type parameter in `field` by its replacement (not after `::` or `'`).
fn substitute(field: &str, subst: &[(String, &'static str)]) -> String {
    let chars: Vec<char> = field.chars().collect();
    let mut out = String::with_capacity(field.len());
    let mut i = 0;
    while i < chars.len() {
        if chars[i].is_alphabetic() || chars[i] == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            let prev: String = chars[..start].iter().rev().take(2).collect();
            let qualified = prev.starts_with(':') || prev.starts_with('\'');
            match subst.iter().find(|(n, _)| *n == word) {
                Some((_, r)) if !qualified => out.push_str(r),
                _ => out.push_str(&word),
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

/// Types whose drop frees heap memory (through the global allocator's `dealloc`).
const ALLOC_OWNING: &[&str] = &["Box", "Vec", "VecDeque", "BTreeMap", "BTreeSet", "BinaryHeap", "String", "Rc", "Arc", "IntoIter"];

/// P2 ruling 2 + HEAP-POINTER-HALF-1 (owner 2026-10-25): `Box` / `Vec` / `BTreeMap` .. deallocation is accepted inside a `Drop` type only when
/// [`census::allocator_premise`](crate::census::allocator_premise) holds on THIS run's measurement: `synthyrion_heap` is a census unit and every one of its rows measures PROVEN, AND the
/// pointer half's tests (the `synthyrion_hal` kalloc both-arena-ends mapping test and the no-allocation-in-ISR scan) are present in the tree. Nothing here is a typed constant:
/// the answer is computed once per process from the measurement, `SYNTHYRION_CENSUS_PREMISES` can only turn it OFF (`legacy`, a list without `p2`, or `noheap`), and rows that rest
/// on it say "P2 (pointer half argued, not proven)".
pub fn allocator_dealloc_proven() -> bool {
    if let Some(o) = HEAP_PREMISE.with(|c| c.get()) {
        return o;
    }
    heap_clause(premises().impl_drop, switch_string(), crate::census::allocator_premise_measured())
}

/// Pure. The heap clause is on only if P2 is on, the configuration does not say `noheap`, AND the measured premise holds: a request can only subtract.
pub fn heap_clause(p2_on: bool, want: &str, measured: bool) -> bool {
    p2_on && heap_switch_allows(want) && measured
}

/// Make sure the allocator premise is decided BEFORE any crate is classified (a unit classified while it was undecided would be cached under the wrong answer).
pub fn prepare_allocator_premise() {
    if HEAP_PREMISE.with(|c| c.get()).is_none() && premises().impl_drop {
        let _ = allocator_dealloc_proven();
    }
}

/// Run `f` with the allocator premise forced to `v` (tests; and the attribution level that asks "proven WITHOUT the heap clause?"). Forcing it `true` is test-only
/// in effect: the census never calls this with `true`.
pub fn with_heap_premise<R>(v: bool, f: impl FnOnce() -> R) -> R {
    let prev = HEAP_PREMISE.with(|c| c.replace(Some(v)));
    let r = f();
    HEAP_PREMISE.with(|c| c.set(prev));
    r
}

/// Run `f` judging a `drop` fn strictly: heap-owning drops refused unless the allocator premise holds.
pub fn with_strict_alloc<R>(f: impl FnOnce() -> R) -> R {
    if allocator_dealloc_proven() {
        f()
    } else {
        with_alloc_forbidden(f)
    }
}

/// Pure: the configuration string leaves the heap clause allowed (`noheap` is the only token that turns it off by itself; the clause also needs `p2`).
pub fn heap_switch_allows(want: &str) -> bool {
    !want.to_ascii_lowercase().split(',').any(|t| t.trim() == "noheap")
}

/// The one place `SYNTHYRION_CENSUS_PREMISES` is read.
fn switch_string() -> &'static str {
    static W: OnceLock<String> = OnceLock::new();
    W.get_or_init(|| std::env::var("SYNTHYRION_CENSUS_PREMISES").unwrap_or_default())
}

/// `head` (a type path without generics) is exactly `core::cell::Ref` / `core::cell::RefMut` (or the `std::cell` re-export of the same items).
/// A look-alike `Ref` from any other path -- a bare `Ref` that nothing imports from `core::cell`, `mycrate::Ref`, `other::cell::Ref` -- is not.
fn is_core_cell_ref(head: &str) -> bool {
    let segs: Vec<&str> = head.split("::").map(|x| x.trim()).collect();
    let r = resolve_segs(&segs);
    if matches!(r.iter().map(|x| x.as_str()).collect::<Vec<_>>().as_slice(), ["core" | "std", "cell", "Ref" | "RefMut"]) {
        return true;
    }
    // rustc prints a type by its BARE name when that name is unique among the crates of the build ("trimmed paths"), which is how a MIR `core::cell::Ref` reads
    // `Ref<'_, EpochTable>`. So at the top level (a MIR type: no declaring-file scope, hence not a name the author wrote) a bare `Ref` / `RefMut` is `core::cell::Ref` exactly
    // when NO declaration of that name exists in the unit's crate or any workspace crate it depends on (a look-alike in an unrelated crate, e.g. `synthyrion_migq`, is not
    // part of this build, and rustc would print the path if it were). A look-alike in the unit or its dependencies keeps it BLOCKED.
    let bare = r.len() == 1 && matches!(r[0].as_str(), "Ref" | "RefMut");
    if bare && SCOPE.with(|s| s.borrow().is_none()) {
        let u = universe();
        let cur = CURRENT_CRATE.with(|c| c.borrow().clone());
        let closure = dep_closure(&u, &cur);
        let declared = u.decls.get(&r[0]).is_some_and(|ds| ds.iter().any(|d| closure.contains(&d.krate)));
        // an item of another kind (trait / type / mod) cannot be attributed to a crate by name alone, so any one anywhere refuses
        return !declared && !u.item_names.contains(&r[0]) && !cur.is_empty();
    }
    false
}

// ── P1: THE PREMISE, CHECKED AGAINST THE TOOLCHAIN AND THE BUILD PROFILES ────────────────────────────────────────────────────────
//
// `Ref<'b, T>` = `{ value: NonNull<T>, borrow: BorrowRef<'b> }` (`RefMut` adds a `PhantomData`); `BorrowRef` / `BorrowRefMut` = `{ borrow: &'b Cell<isize> }`.
// Their `Drop` is `let b = self.borrow.get(); debug_assert!(is_reading(b)); self.borrow.replace(b - 1);` (`is_writing` / `+ 1` for the mutable one).
// No user code, no allocation, no call but `Cell::get` / `Cell::replace`; the `T` is never touched. The ONE thing that can panic is the `debug_assert!`,
// and it is expanded when `core` is COMPILED: with the prebuilt `core` of every target the kernel builds for, it is compiled out whatever the kernel's own
// profile says. It would be live only if `core` itself were built with debug assertions (`-Zbuild-std` plus debug-assertions). So, CONSERVATIVELY (owner:
// "truly complete"), P1 is OFF if EITHER appears anywhere: a `build-std` in any cargo config / script / manifest under `10_core/synthyrion_os`, or debug assertions
// enabled in any profile / RUSTFLAGS / `CARGO_PROFILE_*` environment variable there. It is also OFF when the toolchain's `cell.rs` cannot be read or its
// `BorrowRef::drop` bodies are not exactly the shape above.

/// What the build configuration says.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BuildFacts {
    /// `build-std` appears (the standard library, `core` included, would be compiled with the kernel's profile).
    pub build_std: bool,
    /// Debug assertions are enabled in some profile or in RUSTFLAGS.
    pub debug_assertions: bool,
}

/// **THE CONDITION, written exactly as ruled:** P1 applies only when NEITHER half appears.
pub fn cell_ref_premise(f: &BuildFacts) -> bool {
    !f.build_std && !f.debug_assertions
}

/// The facts one file's text states (`#` comments stripped).
pub fn build_facts_of_text(text: &str) -> BuildFacts {
    let mut f = BuildFacts::default();
    for line in text.lines() {
        let code = line.split('#').next().unwrap_or("");
        let lower = code.to_ascii_lowercase();
        if lower.contains("build-std") || lower.contains("build_std") {
            f.build_std = true;
        }
        for key in ["debug-assertions", "debug_assertions"] {
            let mut at = 0usize;
            while let Some(p) = lower[at..].find(key) {
                let after = lower[at + p + key.len()..].trim_start();
                at += p + key.len();
                match after.strip_prefix('=') {
                    // `debug-assertions = false` / `-Cdebug-assertions=no` is the only spelling that is not "on"
                    Some(v) => {
                        let v: String = v.trim_start().trim_start_matches(['"', '\'']).chars().take_while(|c| c.is_ascii_alphanumeric()).collect();
                        if !matches!(v.as_str(), "false" | "n" | "no" | "off" | "0") {
                            f.debug_assertions = true;
                        }
                    }
                    // a bare `-C debug-assertions`, a `--cfg debug_assertions`, or a name in an array: on (conservative)
                    None => f.debug_assertions = true,
                }
            }
        }
    }
    f
}

fn merge_facts(a: BuildFacts, b: BuildFacts) -> BuildFacts {
    BuildFacts { build_std: a.build_std || b.build_std, debug_assertions: a.debug_assertions || b.debug_assertions }
}

/// Does this manifest state `debug-assertions = false` in its `[profile.dev]` table? (`#` comments stripped; any other spelling, or no statement, is "not stated".)
pub fn dev_profile_debug_assertions_off(manifest: &str) -> bool {
    let mut in_dev = false;
    for line in manifest.lines() {
        let l = line.split('#').next().unwrap_or("").trim();
        if let Some(h) = l.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
            in_dev = h.trim() == "profile.dev";
            continue;
        }
        if in_dev {
            if let Some((k, v)) = l.split_once('=') {
                if k.trim() == "debug-assertions" {
                    return v.trim().trim_matches(['"', '\'']) == "false";
                }
            }
        }
    }
    false
}

/// Does this manifest have a `[workspace]` table (a workspace root, or a standalone package that declares its own)?
fn manifest_has_workspace(manifest: &str) -> bool {
    manifest.lines().any(|l| l.split('#').next().unwrap_or("").trim() == "[workspace]")
}

/// The paths listed in a manifest's `[workspace] exclude = [..]` (quoted strings, `\\` read as `/`).
fn manifest_workspace_excludes(manifest: &str) -> Vec<String> {
    let mut in_ws = false;
    let mut in_excl = false;
    let mut out = Vec::new();
    for line in manifest.lines() {
        let l = line.split('#').next().unwrap_or("").trim();
        if let Some(h) = l.strip_prefix('[').and_then(|x| x.strip_suffix(']')) {
            in_ws = h.trim() == "workspace";
            in_excl = false;
            continue;
        }
        if !in_ws {
            continue;
        }
        let mut rest = l;
        if let Some(r) = l.strip_prefix("exclude") {
            if let Some(r) = r.trim_start().strip_prefix('=') {
                in_excl = true;
                rest = r;
            }
        }
        if in_excl {
            let mut q = rest.split('"');
            q.next();
            while let Some(item) = q.next() {
                out.push(item.replace('\\', "/").trim_matches('/').to_string());
                q.next();
            }
            if rest.contains(']') {
                in_excl = false;
            }
        }
    }
    out
}

/// The manifest whose `[profile.*]` tables apply to a build run in `dir` (Cargo reads profiles from the WORKSPACE ROOT only; a member's own tables are ignored). `dir`'s own manifest
/// when it declares `[workspace]`; otherwise the nearest ancestor manifest that does, unless that one excludes `dir` (then `dir` stands alone and is its own root); otherwise `dir`'s own.
pub fn profile_root_manifest(dir: &Path) -> Option<String> {
    let root = profile_root_dir(dir)?;
    std::fs::read_to_string(root.join("Cargo.toml")).ok()
}

/// The DIRECTORY of [`profile_root_manifest`]'s manifest (CENSUS-P1-PREMISE-1: the scan needs to know which `Cargo.toml` is a build-std build's profile root).
pub fn profile_root_dir(dir: &Path) -> Option<std::path::PathBuf> {
    let own = std::fs::read_to_string(dir.join("Cargo.toml")).ok()?;
    if manifest_has_workspace(&own) {
        return Some(dir.to_path_buf());
    }
    for a in dir.ancestors().skip(1) {
        let Ok(m) = std::fs::read_to_string(a.join("Cargo.toml")) else { continue };
        if !manifest_has_workspace(&m) {
            continue;
        }
        let rel = dir.strip_prefix(a).ok()?.to_string_lossy().replace('\\', "/");
        let excluded = manifest_workspace_excludes(&m).iter().any(|e| !e.is_empty() && (rel == *e || rel.starts_with(&format!("{e}/"))));
        return Some(if excluded { dir.to_path_buf() } else { a.to_path_buf() });
    }
    Some(dir.to_path_buf())
}

/// Every cargo config, manifest and build script under `root`, plus the environment, merged: THE TEXT RULE (kept, superseded by [`scan_build_facts`], CENSUS-P1-PREMISE-1).
/// It counts a `debug-assertions` statement in ANY file, including the `[profile.*]` table of a plain HOST crate that is never built with build-std. That gave a false positive: the opt-2 profile unit's line
/// `[profile.dev] debug-assertions = true` (which only restated the default) turned P1 off and refused two PROVEN rows, though no build of `core` was affected.
pub fn scan_build_facts_text_rule(root: &Path) -> BuildFacts {
    fn walk(dir: &Path, acc: &mut BuildFacts) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.filter_map(|e| e.ok()) {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if name != "target" && name != ".git" && !name.starts_with("target_") {
                    walk(&p, acc);
                }
                continue;
            }
            let ext = p.extension().map(|x| x.to_string_lossy().to_ascii_lowercase()).unwrap_or_default();
            if matches!(ext.as_str(), "toml" | "sh" | "ps1" | "bat" | "cmd") || name == "config" {
                if let Ok(t) = std::fs::read_to_string(&p) {
                    let f = build_facts_of_text(&t);
                    acc.debug_assertions |= f.debug_assertions;
                    // `build-std` compiles `core` with the build's own profile. It matters only where a profile that can apply to it leaves debug assertions ON: `release` leaves
                    // them off by default, `dev` leaves them ON by default. So a directory that uses build-std must state `[profile.dev] debug-assertions = false` in its own manifest
                    // (the aarch32 images do `cargo build --release`; their `dev` is not stated, so it counts as exposed until it is).
                    if f.build_std {
                        let dir = match p.parent() {
                            Some(d) if d.file_name().is_some_and(|n| n == ".cargo") => d.parent(),
                            other => other,
                        };
                        let safe = dir.is_some_and(|d| profile_root_manifest(d).is_some_and(|m| dev_profile_debug_assertions_off(&m)));
                        if !safe {
                            acc.build_std = true;
                        }
                    }
                }
            }
        }
    }
    let mut acc = BuildFacts::default();
    walk(root, &mut acc);
    for (k, v) in std::env::vars() {
        if k == "RUSTFLAGS" || k == "CARGO_ENCODED_RUSTFLAGS" || k.starts_with("CARGO_PROFILE_") || k.starts_with("CARGO_BUILD_RUSTFLAGS") {
            acc = merge_facts(acc, build_facts_of_text(&format!("{k}={v}")));
        }
        if k.starts_with("CARGO_UNSTABLE_BUILD_STD") {
            acc.build_std = true;
        }
    }
    acc
}

/// **THE EFFECTIVE SCAN** (CENSUS-P1-PREMISE-1, coordinator 2026-11-20). P1 (core's `BorrowRef::drop` `debug_assert!`, expanded when `core` is compiled) can be live only in a build-std build of
/// `core` whose profile has debug assertions effectively on. So a `debug-assertions` statement counts when it can reach such a build:
///   * in the environment (`RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_BUILD_RUSTFLAGS*`, `CARGO_PROFILE_*`), or in a cargo config, script or any non-manifest file (as the text rule counts them);
///   * in a `Cargo.toml` that is the profile root of a build-std build: the manifest of a directory that mentions build-std, or the workspace root whose `[profile.*]` tables apply to it.
/// A `Cargo.toml` of a plain host crate (no build-std in its directory, not the profile root of one) is NOT counted: its profile never reaches a compilation of `core`. `build-std` itself, and the rule that a
/// build-std directory must state `[profile.dev] debug-assertions = false`, are exactly as in the text rule. The text rule stays beside this (`scan_build_facts_text_rule`); the plants in dropfree_tests.rs
/// show where they differ (a host manifest stating it) and where they agree (a build-std crate stating it, in its own manifest or its workspace root's).
pub fn scan_build_facts(root: &Path) -> BuildFacts {
    use std::path::PathBuf;
    struct Seen {
        dir: PathBuf,
        is_manifest: bool,
        debug_assertions: bool,
    }
    fn walk(dir: &Path, acc: &mut BuildFacts, seen: &mut Vec<Seen>, bs_dirs: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.filter_map(|e| e.ok()) {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if name != "target" && name != ".git" && !name.starts_with("target_") {
                    walk(&p, acc, seen, bs_dirs);
                }
                continue;
            }
            let ext = p.extension().map(|x| x.to_string_lossy().to_ascii_lowercase()).unwrap_or_default();
            if matches!(ext.as_str(), "toml" | "sh" | "ps1" | "bat" | "cmd") || name == "config" {
                if let Ok(t) = std::fs::read_to_string(&p) {
                    let f = build_facts_of_text(&t);
                    if f.debug_assertions {
                        seen.push(Seen { dir: p.parent().map(Path::to_path_buf).unwrap_or_default(), is_manifest: name == "Cargo.toml", debug_assertions: true });
                    }
                    if f.build_std {
                        let dir = match p.parent() {
                            Some(d) if d.file_name().is_some_and(|n| n == ".cargo") => d.parent(),
                            other => other,
                        };
                        if let Some(d) = dir {
                            bs_dirs.push(d.to_path_buf());
                        }
                        let safe = dir.is_some_and(|d| profile_root_manifest(d).is_some_and(|m| dev_profile_debug_assertions_off(&m)));
                        if !safe {
                            acc.build_std = true;
                        }
                    }
                }
            }
        }
    }
    let mut acc = BuildFacts::default();
    let (mut seen, mut bs_dirs) = (Vec::new(), Vec::new());
    walk(root, &mut acc, &mut seen, &mut bs_dirs);
    // the directories whose `Cargo.toml` profile tables can reach a build-std compilation: each build-std directory and the profile root of each
    let mut reach: Vec<PathBuf> = bs_dirs.clone();
    reach.extend(bs_dirs.iter().filter_map(|d| profile_root_dir(d)));
    for f in &seen {
        if f.debug_assertions && (!f.is_manifest || reach.iter().any(|r| *r == f.dir)) {
            acc.debug_assertions = true;
        }
    }
    for (k, v) in std::env::vars() {
        if k == "RUSTFLAGS" || k == "CARGO_ENCODED_RUSTFLAGS" || k.starts_with("CARGO_PROFILE_") || k.starts_with("CARGO_BUILD_RUSTFLAGS") {
            acc = merge_facts(acc, build_facts_of_text(&format!("{k}={v}")));
        }
        if k.starts_with("CARGO_UNSTABLE_BUILD_STD") {
            acc.build_std = true;
        }
    }
    acc
}

/// The text of the toolchain's `core/src/cell.rs` (`rustc --print sysroot`), if its source is installed.
pub fn toolchain_cell_source() -> Option<String> {
    // synthyrion-sast: allow runtime-process-spawn -- the ONE spawn of P1's premise check: `rustc --print sysroot`, fixed literal arguments, no input from the tree, to find the toolchain's own `core/src/cell.rs` that the premise is read from; synthyrion_kmath is a host analysis crate (the census), never linked into a kernel image, and a failed spawn makes P1 OFF
    let out = std::process::Command::new("rustc").args(["--print", "sysroot"]).output().ok()?;
    let sysroot = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let p = Path::new(&sysroot).join("lib").join("rustlib").join("src").join("rust").join("library").join("core").join("src").join("cell.rs");
    std::fs::read_to_string(p).ok()
}

/// **THE SOURCE CHECK.** `Ok` when, in `cell`, (1) `Ref` / `RefMut` have exactly the fields named above (no field of type `T`, so the `T` is not dropped by them), (2) `BorrowRef` and
/// `BorrowRefMut` hold only a `&Cell<..>`, and (3) each of their `Drop::drop` bodies is only `let borrow = self.borrow.get();`, one `debug_assert!(..)`, and
/// `self.borrow.replace(borrow +/- 1)` / `.set(..)`, with no `rustc_inherit_overflow_checks` on it.
pub fn verify_core_cell_source(cell: &str) -> Result<(), String> {
    let src = blank(cell);
    let body_after = |needle: &str| -> Option<String> {
        let i = src.find(needle)?;
        let rest = &src[i..];
        let open = rest.find('{')?;
        matched(rest, open).map(|b| b.to_string())
    };
    let fields = |needle: &str| -> Option<Vec<String>> {
        body_after(needle).map(|b| body_types(&b, true).into_iter().map(|t| t.split_whitespace().collect::<Vec<_>>().join(" ")).collect())
    };
    let want_ref = vec!["NonNull<T>".to_string(), "BorrowRef<'b>".to_string()];
    let got = fields("pub struct Ref<'b, T: ?Sized + 'b>").ok_or("`pub struct Ref` not found in cell.rs")?;
    if got != want_ref {
        return Err(format!("Ref's fields are {got:?}, not {want_ref:?}"));
    }
    let want_mut = vec!["NonNull<T>".to_string(), "BorrowRefMut<'b>".to_string(), "PhantomData<&'b mut T>".to_string()];
    let got = fields("pub struct RefMut<'b, T: ?Sized + 'b>").ok_or("`pub struct RefMut` not found in cell.rs")?;
    if got != want_mut {
        return Err(format!("RefMut's fields are {got:?}, not {want_mut:?}"));
    }
    for (name, drop_head, assert_name, delta) in
        [("BorrowRef", "Drop for BorrowRef<'_>", "is_reading", "- 1"), ("BorrowRefMut", "Drop for BorrowRefMut<'_>", "is_writing", "+ 1")]
    {
        let got = fields(&format!("struct {name}<'b>")).ok_or(format!("`struct {name}` not found"))?;
        if got != vec!["&'b Cell<BorrowCounter>".to_string()] {
            return Err(format!("{name}'s fields are {got:?}, not a single `&'b Cell<BorrowCounter>`"));
        }
        let at = src.find(drop_head).ok_or(format!("`impl Drop for {name}` not found"))?;
        if src[at.saturating_sub(200)..at].contains("rustc_inherit_overflow_checks") {
            return Err(format!("{name}::drop inherits the caller's overflow checks"));
        }
        let body = body_after(drop_head).ok_or(format!("{name}::drop has no body"))?;
        // the impl body holds one `fn drop`; its statements are split at `;`
        let stmts: Vec<String> = body.split(';').map(|x| x.split_whitespace().collect::<Vec<_>>().join(" ")).filter(|x| !x.is_empty()).collect();
        let want0 = "#[inline] fn drop(&mut self) { let borrow = self.borrow.get()";
        let want1 = format!("debug_assert!({assert_name}(borrow))");
        let ok = stmts.len() == 4
            && (stmts[0] == want0 || stmts[0] == want0.trim_start_matches("#[inline] "))
            && stmts[1] == want1
            && (stmts[2] == format!("self.borrow.replace(borrow {delta})") || stmts[2] == format!("self.borrow.set(borrow {delta})"))
            && stmts[3] == "}";
        if !ok {
            return Err(format!("{name}::drop is not the audited shape: {stmts:?}"));
        }
    }
    Ok(())
}

/// Whether P1 applies HERE: the toolchain source verifies AND neither build-std nor debug assertions appear in the kernel's build configuration.
pub fn cell_ref_premise_holds() -> bool {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
    cell_ref_premise(&scan_build_facts(&root)) && toolchain_cell_source().is_some_and(|c| verify_core_cell_source(&c).is_ok())
}

// ── P2: A `Drop` TYPE WHOSE `drop` FN IS MEASURED PROVEN ─────────────────────────────────────────────────────────────────────────

/// Whether a type with an `impl Drop` is accepted. ALL of: the premise is on; the name is declared exactly once in the workspace (so the path certainly names it)
/// and is not generic (a generic drop would need its arguments substituted into its fields, which is not done, so it is not accepted); it has exactly one `impl Drop`, in the
/// crate that declares it; and its `drop` fn is in `PROVEN_DROPS` (measured PROVEN with heap-owning drops refused, and no curated panicking callee). The caller then walks its
/// fields with the same rule, recursively, with heap-owning glue refused unless [`ALLOCATOR_DEALLOC_PROVEN`].
fn p2_accepts(name: &str, decls: &[&Decl], declared_total: usize, u: &Universe) -> bool {
    if !premises().impl_drop || decls.len() != 1 || declared_total != 1 {
        return false;
    }
    let d = decls[0];
    if d.fields.iter().any(|f| f == "<unparsed>") {
        return false;
    }
    if u.drop_impl_crates.get(name).map(|v| v.as_slice()) != Some(std::slice::from_ref(&d.krate)) {
        return false;
    }
    PROVEN_DROPS.with(|c| c.borrow().contains(&format!("{}::{name}", d.krate)))
}

/// The smallest premise that makes a drop of `ty` droppable-safely, in the order KM6 (the pre-existing rule), P3, P1, P2; `None` when it is not plain at all.
/// Used to say WHICH premise flipped a row.
pub fn drop_level(ty: &str) -> Option<&'static str> {
    let cur = premises();
    let (p4, p5) = (p4_on(), p5_on());
    let at = |p: Premises, p4v: bool, p5v: bool| with_premises(p, || with_p4(p4v, || with_p5(p5v, || plain_type(ty))));
    if !at(cur, p4, p5) {
        return None;
    }
    if at(Premises::LEGACY, false, false) {
        return Some("KM6");
    }
    if at(Premises { scoped: cur.scoped, cell_ref: false, impl_drop: false }, false, false) {
        return Some("P3");
    }
    if at(Premises { scoped: cur.scoped, cell_ref: cur.cell_ref, impl_drop: false }, false, false) {
        return Some("P1");
    }
    if at(cur, false, false) {
        return Some("P2");
    }
    if at(cur, p4, false) {
        return Some("P4");
    }
    Some("P5")
}

/// Whether P4 is in force on this thread (the owner ruling, or the measurement override).
pub fn p4_active() -> bool {
    p4_on()
}

/// The premises (`P3`, `P1`, `P2`) the drops of `cfg` rest on beyond KERNEL-MATH-6 (empty = none).
pub fn drop_premises_used(cfg: &Cfg) -> BTreeSet<&'static str> {
    let mut out = BTreeSet::new();
    for blk in &cfg.blocks {
        if let Terminator::Drop { place: Some(l), .. } = &blk.terminator {
            let ty = cfg.decls.iter().find(|d| d.local == *l).and_then(|d| d.ty.clone());
            if let Some(lv) = ty.as_deref().and_then(drop_level) {
                if lv != "KM6" {
                    out.insert(lv);
                }
            }
        }
    }
    out
}

/// **THE PREMISE.** Every `Drop` of a local whose declared type is plain becomes a `Goto` to its normal successor (its unwind edge gone).
/// Returns the rewritten graph and the number of drops rewritten.
pub fn discharge_total_drops(cfg: &Cfg) -> (Cfg, usize) {
    let mut out = cfg.clone();
    let mut n = 0;
    for blk in out.blocks.iter_mut() {
        if let Terminator::Drop { place: Some(l), target, .. } = &blk.terminator {
            let ty = cfg.decls.iter().find(|d| d.local == *l).and_then(|d| d.ty.clone());
            if ty.as_deref().is_some_and(plain_type) {
                blk.terminator = Terminator::Goto(*target);
                n += 1;
            }
        }
    }
    (out, n)
}

#[cfg(test)]
#[path = "dropfree_tests.rs"]
mod dropfree_tests;
