// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE FIRST-PARTY STATIC WCET ANALYSER** (F29 / SEL4-SUPERSET-2 / A8). It produces what `synthyrion_wcet` asks its caller to supply: a control-flow graph, a cost per block, a bound per loop,
//! a cost per callee. It does that from the REAL rustc MIR of the crate under analysis (`synthyrion_vmir`), costs it in **MIR units** (one per statement, one per terminator -- this crate never
//! converts a unit to cycles), resolves every call that lands in the same crate bottom-up, and hands the result to `synthyrion_wcet::analyse`, which answers with a bound or refuses.
//!
//! # What it refuses, and why each refusal is a feature
//!
//! `synthyrion_wcet` already refuses on four things (a loop with no declared bound, an edge to a block outside the graph, no entry, a call with no declared cost). This layer adds the ways a
//! graph built from MIR could look complete and not be:
//!
//! * **A terminator the MIR parser does not model.** It has no successors, so the graph is TRUNCATED, and a truncated graph has fewer paths and so a SMALLER bound -- the one direction
//!   that must never be rewarded. Such a block is given an edge to a block that does not exist, so `synthyrion_wcet` refuses with `MissingBlock`.
//! * **Recursion** (a function that reaches itself through the in-crate call graph): refused, reported as an uncosted call to `<recursive> name`.
//! * **A callee outside the crate with no declared cost** (`core`, `alloc`, another crate): refused, naming it. Costs of external callees are DECLARED in a table that cites its evidence.
//! * **A callee in the crate that is itself Unbounded:** the caller is Unbounded, and says which callee.
//!
//! # Declared, never inferred
//!
//! Loop bounds and external callee costs come from tables (`wcet_loop_bounds.tsv`, `wcet_callee_costs.tsv`) whose every row carries its evidence (the proof or the constant that makes the
//! number true). **A row that no longer matches the code FAILS** (a loop row for a function or block that is no longer a loop; a callee row nothing calls), so the tables cannot rot into
//! claims about code that moved. Entry points are registered in `wcet_entries.tsv`; a `BOUNDED` entry that is not bounded, or a `PENDING` entry that now is, is a problem.
//!
//! # Disclosed limits
//!
//! The unit is MIR statements, a count of the checker's own IR, not time on a CPU: `synthyrion_wcet::admits_in` refuses to compare it with cycles. Nested loops share one strongly connected
//! component, so ONE declared bound covers the whole nest (the product, stated in the row's evidence). Costs are an over-approximation over the longest path of the condensation, exactly as
//! `synthyrion_wcet` documents. Callees are resolved by name: two functions of one name in one crate share the larger bound.

#![forbid(unsafe_code)]

pub mod binder;
pub mod core_twins;
pub mod expr;
pub mod x86;

use std::collections::{BTreeMap, BTreeSet};

pub use expr::Consts;

use synthyrion_vmir::{Cfg, Terminator};
use synthyrion_wcet::{analyse, Block as WBlock, Bound, Graph, Reason};

/// The unit every number of this crate is in.
pub const UNIT: &str = "MIR statements";

/// What one MIR block costs: its statements plus its terminator.
pub fn block_cost(b: &synthyrion_vmir::Block) -> u64 {
    b.statements.len() as u64 + 1
}

/// `synthyrion_<crate>::Type::..` -> (`synthyrion_<crate>`, `Type::..`): a workspace-crate segment directly before a TYPE (an upper-case segment). Modules (`epochs::`) and anything else are not split.
fn split_crate_prefix(s: &str) -> Option<(&str, &str)> {
    let rest = s.strip_prefix("synthyrion_")?;
    let (krate, tail) = rest.split_once("::")?;
    let ok = !krate.is_empty() && krate.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_') && tail.chars().next().is_some_and(|c| c.is_ascii_uppercase());
    ok.then(|| (&s[.. "synthyrion_".len() + krate.len()], tail))
}

/// A callee name without generic arguments (`foo::<T>` -> `foo`) and without surrounding space; the crate prefix is kept.
fn normalise_callee_keep(f: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut chars = f.trim().chars().peekable();
    while let Some(c) = chars.next() {
        if c == ':' && chars.peek() == Some(&':') {
            // `::<` starts a generic argument list: skip it (nested), keep the `::` otherwise
            let mut look = chars.clone();
            look.next();
            if look.peek() == Some(&'<') && depth == 0 {
                chars.next(); // second ':'
                chars.next(); // '<'
                depth = 1;
                while let Some(d) = chars.next() {
                    match d {
                        '<' => depth += 1,
                        '>' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                continue;
            }
        }
        out.push(c);
    }
    out
}

/// The text of one `<...>` group starting after its opening `<` (`rest` begins right after it): (the inside, the number of chars consumed including the closing `>`). Nested groups are balanced.
fn angle_group(rest: &str) -> Option<(String, usize)> {
    let mut depth = 1usize;
    let mut inner = String::new();
    for (n, d) in rest.chars().enumerate() {
        match d {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some((inner, n + 1));
                }
            }
            _ => {}
        }
        inner.push(d);
    }
    None
}

/// `Type<A, B>` -> `Type`, `a::b::Trait<X>` -> `Trait`: the generic arguments and the path before the last segment go; anything that is not a plain path (`[u8; 40]`, `&T`, a tuple) keeps its text without generics.
fn canon_path(s: &str) -> String {
    let mut depth = 0i32;
    let stripped: String = s
        .chars()
        .filter(|ch| match ch {
            '<' => {
                depth += 1;
                false
            }
            '>' => {
                depth -= 1;
                false
            }
            _ => depth == 0,
        })
        .collect();
    let t = stripped.trim();
    if t.chars().all(|c| c.is_alphanumeric() || c == '_' || c == ':') {
        t.rsplit("::").next().unwrap_or(t).to_string()
    } else {
        t.to_string()
    }
}

/// DERIVED-ROW-KEY-1: the inside of a QUALIFIED PATH `<Type as Trait>` (a top-level ` as `), canonicalised to `Type as Trait` with generics and path prefixes dropped; `None` when the group is a turbofish argument list.
fn qualified_path(inner: &str) -> Option<String> {
    let mut depth = 0i32;
    let b = inner.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'<' => depth += 1,
            b'>' => depth -= 1,
            b' ' if depth == 0 && inner[i..].starts_with(" as ") => {
                return Some(format!("{} as {}", canon_path(&inner[..i]), canon_path(&inner[i + 4..])));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// A callee name without generic arguments (`foo::<T>` -> `foo`) and without surrounding space; the crate prefix is kept. A QUALIFIED PATH after a module (`ring::<MemRef as RingMem>::write`) is NOT a generic
/// argument list: it used to be skipped as one (`ring::write`), so every implementor of a method in one module shared one key and a nonexistent type bound like a real one. It is kept, as `ring::<MemRef as RingMem>::write`,
/// with the generics and path prefixes of the type and the trait dropped, so a row and a function name spell it the same way (DERIVED-ROW-KEY-1).
fn normalise_typed_keep(f: &str) -> String {
    let t = f.trim();
    let mut out = String::new();
    let mut i = 0;
    let bytes: Vec<char> = t.chars().collect();
    while i < bytes.len() {
        if bytes[i] == ':' && bytes.get(i + 1) == Some(&':') && bytes.get(i + 2) == Some(&'<') {
            let rest: String = bytes[i + 3..].iter().collect();
            if let Some((inner, used)) = angle_group(&rest) {
                if let Some(q) = qualified_path(&inner) {
                    out.push_str("::<");
                    out.push_str(&q);
                    out.push('>');
                }
                i += 3 + used;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    out
}

/// DERIVED-ROW-KEY-1: the TYPE-QUALIFIED key of a function name or a derived-row path: `ring::<MemRef as RingMem>::write` stays `ring::<MemRef as RingMem>::write` (type and trait canonical), where
/// [`normalise_callee`] makes it `ring::write` and so cannot tell the implementors of one method in a module apart. Used ONLY to bind a derived row to ONE body; calls resolve as before.
pub fn normalise_typed(f: &str) -> String {
    let out = normalise_typed_keep(f);
    if let Some((_, tail)) = split_crate_prefix(&out) {
        return tail.to_string();
    }
    out
}

/// The marker a typed name carries inside the analysis map (a name no call can suffix-match).
const TYPED_MARK: &str = "\u{1}typed";

/// A callee name as MIR prints it, without generic arguments and without a leading workspace-crate segment before a type.
pub fn normalise_callee(f: &str) -> String {
    // rustc prints a type's path in full (`synthyrion_capauth::SealedCap::object_epoch`) or trimmed (`SealedCap::object_epoch`) depending on whether the type name is unique among the items it can see, and a
    // change in another file of the crate can flip that (b24_guestio2, 2026-10-30: the merged tree printed the qualified form and 7 rows went stale and unbounded). The two spellings name the same
    // function, so a leading workspace-crate segment before a TYPE is dropped, on the call side AND the row side (both pass through here): a row matches whichever way rustc spells it.
    let out = normalise_callee_keep(f);
    if let Some((_, tail)) = split_crate_prefix(&out) {
        return tail.to_string();
    }
    out
}

/// The loops of a function: one header (the lowest block id) per strongly connected component of the blocks REACHABLE from the entry that is cyclic.
pub fn loop_headers(cfg: &Cfg) -> Vec<u32> {
    let ids: Vec<u32> = cfg.blocks.iter().map(|b| b.id).collect();
    let succs: Vec<Vec<u32>> = cfg.blocks.iter().map(|b| b.terminator.successors()).collect();
    loop_headers_graph(&ids, &succs, 0)
}

/// The same on any graph: `ids[i]` is block i's id, `succs[i]` the ids it jumps to, `entry` the entry id. One header (the lowest id) per cyclic strongly connected component
/// reachable from the entry.
pub fn loop_headers_graph(ids: &[u32], succs: &[Vec<u32>], entry: u32) -> Vec<u32> {
    let n = ids.len();
    let idx: BTreeMap<u32, usize> = ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
    let succ: Vec<Vec<usize>> = succs.iter().map(|ss| ss.iter().filter_map(|s| idx.get(s).copied()).collect()).collect();
    // reachable from the entry
    let mut live = vec![false; n];
    if let Some(&e) = idx.get(&entry) {
        let mut stack = vec![e];
        live[e] = true;
        while let Some(i) = stack.pop() {
            for &s in &succ[i] {
                if !live[s] {
                    live[s] = true;
                    stack.push(s);
                }
            }
        }
    }
    // Tarjan
    struct T<'a> {
        succ: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comps: Vec<Vec<usize>>,
    }
    fn go(t: &mut T, v: usize) {
        t.index[v] = Some(t.next);
        t.low[v] = t.next;
        t.next += 1;
        t.stack.push(v);
        t.on[v] = true;
        for k in 0..t.succ[v].len() {
            let w = t.succ[v][k];
            match t.index[w] {
                None => {
                    go(t, w);
                    t.low[v] = t.low[v].min(t.low[w]);
                }
                Some(iw) if t.on[w] => t.low[v] = t.low[v].min(iw),
                _ => {}
            }
        }
        if Some(t.low[v]) == t.index[v] {
            let mut c = Vec::new();
            loop {
                let w = t.stack.pop().unwrap_or(v);
                t.on[w] = false;
                c.push(w);
                if w == v {
                    break;
                }
            }
            t.comps.push(c);
        }
    }
    let mut t = T { succ: &succ, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, comps: Vec::new() };
    for v in 0..n {
        if live[v] && t.index[v].is_none() {
            go(&mut t, v);
        }
    }
    let mut out: Vec<u32> = Vec::new();
    for c in &t.comps {
        let cyclic = c.len() > 1 || succ[c[0]].contains(&c[0]);
        if cyclic {
            if let Some(h) = c.iter().map(|&i| ids[i]).min() {
                out.push(h);
            }
        }
    }
    out.sort_unstable();
    out
}

// ----------------------------------------------------------------------------------------------------------------------------------------------------- the tables

/// `crate TAB function TAB header-block TAB max-iterations TAB evidence`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopRow {
    pub krate: String,
    pub func: String,
    pub header: u32,
    pub max_iters: u64,
    /// The bound as written in the table (a formula over named capacities); `max_iters` is its value.
    pub expr: String,
    pub evidence: String,
}

/// `callee TAB cost-in-MIR-units TAB evidence`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeRow {
    /// `Some(crate)` when the row is written `[crate] callee`: it applies only while analysing that crate (a `BTreeMap::get` costs what ITS crate's capacity makes it cost).
    pub scope: Option<String>,
    pub callee: String,
    pub cost: u64,
    /// The cost as written (a formula over named capacities, or `@crate::function` for a cost DERIVED from analysing that function).
    pub expr: String,
    pub evidence: String,
}

/// `entry TAB crate TAB function TAB BOUNDED|PENDING TAB reason-or-evidence`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryRow {
    pub name: String,
    pub krate: String,
    pub func: String,
    pub bounded: bool,
    /// `REFERENCE`: a REFERENCE IMPLEMENTATION that is not in the kernel's closure (a host-side twin of kernel code, kept for tests and other crates). It is not analysed for a bound; instead
    /// [`reference_problems`] checks, on the MIR, that nothing the kernel entries reach calls it.
    pub reference: bool,
    pub note: String,
}

#[derive(Clone, Debug, Default)]
pub struct Tables {
    pub loops: Vec<LoopRow>,
    pub callees: Vec<CalleeRow>,
    pub collections: Vec<CollRow>,
}

/// `fingerprints (separated by |) TAB capacity formula TAB evidence`. A kernel collection (`BTreeMap<u64, Task>`) with a capacity the kernel ENFORCES. Every call on a type whose text
/// contains a fingerprint is costed by the CLASS of its method: a lookup (`get`, `get_mut`, `contains_key`, `index`) is `btree(capacity)`, a length is a counter read, building an
/// iterator is constant, and one iterator step is a tree-height walk. Anything that allocates or frees (`insert`, `remove`, `entry`, `retain`, `clear`, `clone`, ...) is NOT costed:
/// the cost of a heap allocation belongs to the allocator of the image, and the analyser refuses it by name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollRow {
    pub prints: Vec<String>,
    pub cap: u64,
    pub expr: String,
    pub evidence: String,
}

/// Collapse every run of whitespace to one space.
pub fn squeeze(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The method a raw call text names: the last path segment once the trailing generic arguments are dropped.
fn coll_method(raw: &str) -> String {
    let mut t = raw.trim().to_string();
    // drop a trailing `::<...>` group (balanced)
    if t.ends_with('>') {
        let b: Vec<char> = t.chars().collect();
        let mut depth = 0i32;
        let mut i = b.len();
        while i > 0 {
            i -= 1;
            match b[i] {
                '>' => depth += 1,
                '<' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
        }
        if i >= 2 && b[i - 1] == ':' && b[i - 2] == ':' {
            t = b[..i - 2].iter().collect();
        }
    }
    t.rsplit("::").next().unwrap_or("").to_string()
}

/// The cost of a call on a collection with a declared capacity, or `None` (not a collection call this table covers, or a method that allocates).
pub fn coll_cost(tables: &Tables, raw: &str, cur: &str) -> Option<(usize, u64)> {
    let norm = raw.replace("::<", "<");
    // A fingerprint `fn=NAME;TEXT` applies only inside function NAME (and its closures): for a map whose TYPE is shared with maps that have no capacity, the one function whose map
    // is known is named.
    let in_scope = |p: &str| match p.strip_prefix("fn=").and_then(|r| r.split_once(';')) {
        Some((f, pat)) => (cur == f.trim() || cur.starts_with(&format!("{}::{{closure#", f.trim()))) && norm.contains(pat.trim()),
        None => norm.contains(p),
    };
    let (i, row) = tables.collections.iter().enumerate().find(|(_, r)| r.prints.iter().any(|p| in_scope(p.as_str())))?;
    let h = expr::btree_height(row.cap);
    let c = match coll_method(raw).as_str() {
        // A ring `contains` is a LINEAR scan of at most `cap` entries (not a tree lookup): 12 statements per entry plus the call, with margin.
        "contains" if norm.contains("VecDeque") => row.cap * 12 + 24,
        "get" | "get_mut" | "contains_key" | "contains" | "index" | "index_mut" | "first_key_value" | "last_key_value" | "first" | "last" => expr::btree_cost(row.cap),
        // `BTreeMap::range(lo..hi)` (F29B, PREEMPTIBLE-LONG-OPS-1). DERIVATION: creating the range searches the tree for the LOWER bound and for the UPPER bound, one root-to-leaf descent each
        // (`btree_cost(cap)` is one such descent: height x KEY_STEP over at most 11 keys a node). A half-open `lo..` or unbounded side needs no search for that side, so TWO descents is the CEILING,
        // not the typical cost. It does not walk any entries and allocates nothing. Each later `next()` on the returned `Range` is NOT amortised into this cost: it is its own call, costed by the
        // `"next"` class below as one tree-height walk (`height x KEY_STEP + 16`) per step, so a caller that takes k entries pays 2 descents + k steps. The multiplier is the line below; the plant
        // `plant_wcet_range_one_lookup` makes it 1 and `a_range_is_two_descents_and_each_next_is_one_step` convicts it.
        "range" | "range_mut" => expr::btree_cost(row.cap).saturating_mul(if cfg!(feature = "plant_wcet_range_one_lookup") { 1 } else { 2 }),
        // `BTreeMap::remove` / `remove_entry` (RULING FRAMEWORDS-REMOVE-1, coordinator 2026-11-21). DERIVATION: a removal searches the tree for the key (ONE root-to-leaf descent, `btree_cost(cap)`) and
        // then takes the entry out of its leaf; when the leaf drops below its minimum the tree steals from or merges with ONE sibling per level on the way back up, which touches at most one node
        // of the same height again: a second descent's worth of node work. TWO descents is the CEILING, as for `range`. It allocates nothing (a removal frees nodes; the allocator's own time is not
        // modelled by this table, exactly as for every other call here). The capacity is the row's stated capacity, so it is an entry count the kernel ENFORCES (frame_words: at most one entry per
        // arena frame, MEM_MAX_FRAMES). The plant `plant_wcet_remove_one_lookup` costs it as ONE descent and `a_remove_is_two_descents_of_the_stated_capacity` convicts it.
        "remove" | "remove_entry" if norm.contains("BTreeMap") => expr::btree_cost(row.cap).saturating_mul(if cfg!(feature = "plant_wcet_remove_one_lookup") { 1 } else { 2 }),
        "len" | "is_empty" | "new" | "default" => 8,
        "iter" | "iter_mut" | "values" | "values_mut" | "keys" | "into_iter" => 24,
        "next" | "next_back" => h * expr::KEY_STEP + 16,
        // A VecDeque ring operation (push or pop at an end) allocates only when the ring is full. It is costed ONLY for a row whose every fingerprint is function-scoped (`fn=NAME;TEXT`): the row's evidence states that the ring is built at its capacity and the function refuses a push past it. A blanket type row never covers it.
        "push_back" | "push_front" | "pop_front" | "pop_back" if row.prints.iter().all(|p| p.starts_with("fn=")) => 24,
        _ => return None,
    };
    Some((i, c))
}

/// `Option`/`Result`/`bool` combinators that run their closure AT MOST ONCE: the call costs a constant plus the closure's own bound. (Iterator adaptors run it per element and
/// are not in this list: their cost is a loop.)
const ONCE_COMBINATORS: [&str; 14] = ["map", "and_then", "is_some_and", "is_none_or", "map_or", "map_or_else", "unwrap_or_else", "ok_or_else", "filter", "or_else", "map_err", "then", "inspect", "is_ok_and"];

/// Fixed cost of the combinator itself (a match and the call), with margin.
const COMBINATOR_COST: u64 = 16;

fn is_once_combinator_with_closure(raw: &str) -> bool {
    raw.contains("{closure@") && !raw.contains("Iterator") && !raw.contains("Iter<") && ONCE_COMBINATORS.contains(&coll_method(raw).as_str())
}

/// A call of a closure VALUE the function holds: `<{closure@path:L:C: L:C} as FnOnce<(..)>>::call_once` (also `Fn::call`, `FnMut::call_mut`). The callee is a closure body of this very function, so
/// the call costs that body's own bound (plus the combinator constant, as margin for the call itself), once per execution of the call block: a loop around the call multiplies it through the graph.
fn is_direct_closure_call(raw: &str) -> bool {
    raw.starts_with("<{closure@") && matches!(coll_method(raw).as_str(), "call" | "call_mut" | "call_once")
}

/// A call of an `FnOnce` PARAMETER inside a generic function (**the caller's closure**): `<impl FnOnce(..) -> R as FnOnce<(..)>>::call_once`, or `<F as FnOnce<(..)>>::call_once` with `F` one capital
/// letter. The body it runs belongs to the CALLER, so its cost is charged at every call of the function ([`param_closure_sites`], [`caller_closure_bound`]); here it costs [`PARAM_CALL_COST`].
/// `FnMut` and `Fn` parameters are NOT in this class (they may be run any number of times): a call of one stays uncosted, and its function Unbounded.
pub fn is_param_fnonce_call(name: &str) -> bool {
    let n = name.trim();
    if !n.ends_with(">::call_once") {
        return false;
    }
    let b = n.as_bytes();
    n.starts_with("<impl FnOnce(") || (b.len() > 2 && b[0] == b'<' && b[1].is_ascii_uppercase() && n[2..].starts_with(" as FnOnce<"))
}

/// What the call of a closure parameter costs in the function that makes it (the call itself; the closure's body is charged at the caller), with margin.
const PARAM_CALL_COST: u64 = 16;

/// `(line, column)` of a `{closure@path:L:C: L:C}` argument.
fn closure_pos(raw: &str) -> Option<(String, u32, u32)> {
    let i = raw.find("{closure@")? + "{closure@".len();
    let j = raw[i..].find('}')? + i;
    let body = &raw[i..j];
    let parts: Vec<&str> = body.split(':').collect();
    if parts.len() < 5 {
        return None;
    }
    let n = parts.len();
    let line = parts[n - 4].trim().parse().ok()?;
    let col = parts[n - 3].trim().parse().ok()?;
    Some((parts[..n - 4].join(":"), line, col))
}

/// The key a call is costed under: its raw text when a collection row covers it (the TYPE decides the cost), else the normalised callee name.
fn call_key(func: &str, tables: &Tables, cur: &str) -> String {
    let raw = squeeze(func);
    if coll_cost(tables, &raw, cur).is_some() || is_once_combinator_with_closure(&raw) || is_direct_closure_call(&raw) {
        raw
    } else {
        normalise_callee(func)
    }
}

fn rows(text: &str, cols: usize, what: &str) -> Result<Vec<Vec<String>>, String> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let l = line.trim_end_matches('\r');
        if l.trim().is_empty() || l.trim_start().starts_with('#') {
            continue;
        }
        let parts: Vec<String> = l.split('\t').map(|s| s.trim().to_string()).collect();
        if parts.len() != cols {
            return Err(format!("{what}:{}: expected {cols} tab-separated columns, found {}", n + 1, parts.len()));
        }
        out.push(parts);
    }
    Ok(out)
}

/// **ONE ROW PER KEY.** The key is the first `key_cols` tab-separated cells (a callee row: the callee text including its `[crate]` scope; a loop row: crate, function, header block).
/// A second row for one key is a problem naming BOTH line numbers: the analyser silently used one of the two (F29, 2026-11-04: two rows for one callee at costs 8 and 16 while
/// `check` said 0 problems).
pub fn duplicate_keys(file: &str, text: &str, key_cols: usize) -> Vec<String> {
    let mut seen: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let l = line.trim_end_matches('\r');
        if l.trim().is_empty() || l.trim_start().starts_with('#') {
            continue;
        }
        let key: Vec<String> = l.split('\t').take(key_cols).map(|s| s.trim().to_string()).collect();
        match seen.get(&key) {
            Some(first) => out.push(format!("{file}: duplicate key {:?} at line {} and line {}: one row per key", key.join(" | "), first, n + 1)),
            None => {
                seen.insert(key, n + 1);
            }
        }
    }
    out
}

/// `name TAB value TAB source-file (repo-relative) TAB evidence`. A capacity is a number the KERNEL enforces; the table names it so a bound can be a formula over it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstRow {
    pub name: String,
    pub value: u64,
    pub source: String,
    pub evidence: String,
}

pub fn parse_consts(text: &str) -> Result<Vec<ConstRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 4, "wcet_constants")? {
        let value = r[1].parse::<u64>().map_err(|_| format!("wcet_constants: bad value {:?}", r[1]))?;
        if value == 0 || r[3].len() < 20 {
            return Err(format!("wcet_constants: {}: a capacity needs a value >= 1 and an evidence of at least 20 characters", r[0]));
        }
        v.push(ConstRow { name: r[0].clone(), value, source: r[2].clone(), evidence: r[3].clone() });
    }
    Ok(v)
}

pub fn consts_of(rows: &[ConstRow]) -> Consts {
    rows.iter().map(|r| (r.name.clone(), r.value)).collect()
}

/// The value of the right-hand side of a `const NAME: T = RHS;` line, when it is a plain integer (`4096`) or a single left shift of two integers (`1 << 20`, how `MEM_MAX_FRAMES` is written): the
/// only two spellings a capacity has in the kernel source. Anything else (a product, another constant, a call) is `None`: the table then names a constant the checker cannot read, and says so.
/// `plant_wcet_shift_literal_unread` forgets the shift form (the checker's old behaviour), which `a_shifted_literal_is_read_and_anything_else_is_not` convicts.
pub fn source_literal(rhs: &str) -> Option<u64> {
    let t: String = rhs.split_whitespace().collect::<Vec<_>>().join("").replace('_', "");
    if let Some((a, b)) = t.split_once("<<") {
        if cfg!(feature = "plant_wcet_shift_literal_unread") {
            return None;
        }
        let (a, b): (u64, u32) = (a.parse().ok()?, b.parse().ok()?);
        return a.checked_shl(b).filter(|v| v >> b == a);
    }
    t.parse::<u64>().ok()
}

/// Every capacity must be a real `const NAME: <type> = VALUE;` in the file the table names (`root` is the repo root): a table value that the kernel does not enforce is a claim about nothing.
pub fn check_consts(root: &std::path::Path, rows: &[ConstRow]) -> Vec<String> {
    let mut p = Vec::new();
    for r in rows {
        let Ok(text) = std::fs::read_to_string(root.join(&r.source)) else {
            p.push(format!("capacity {}: source file {} cannot be read", r.name, r.source));
            continue;
        };
        let ok = text.lines().any(|l| {
            let l = l.trim();
            match l.find(&format!("const {}:", r.name)) {
                Some(i) if l[..i].split_whitespace().all(|w| w.starts_with("pub")) => {
                    let rhs = l[i..].split('=').nth(1).unwrap_or("").trim().trim_end_matches(';').trim().replace('_', "");
                    source_literal(&rhs) == Some(r.value)
                }
                _ => false,
            }
        });
        if !ok {
            p.push(format!("capacity {}: {} has no `const {}: _ = {};` -- the table and the kernel disagree", r.name, r.source, r.name, r.value));
        }
    }
    p
}

pub fn parse_loops(text: &str, consts: &Consts) -> Result<Vec<LoopRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 5, "wcet_loop_bounds")? {
        let header = r[2].parse::<u32>().map_err(|_| format!("wcet_loop_bounds: bad header block {:?}", r[2]))?;
        let max_iters = expr::eval(&r[3], consts).map_err(|e| format!("wcet_loop_bounds: {}::{} block {}: {e}", r[0], r[1], r[2]))?;
        if max_iters == 0 || r[4].len() < 20 {
            return Err(format!("wcet_loop_bounds: {}::{} block {}: a bound needs max_iters >= 1 and an evidence of at least 20 characters", r[0], r[1], r[2]));
        }
        v.push(LoopRow { krate: r[0].clone(), func: r[1].clone(), header, max_iters, expr: r[3].clone(), evidence: r[4].clone() });
    }
    Ok(v)
}

/// Rows whose cost mentions `@crate::function` are left with cost 0 and DERIVED by the caller; the row applies only once it has resolved.
pub fn parse_callees(text: &str, consts: &Consts) -> Result<Vec<CalleeRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 3, "wcet_callee_costs")? {
        let (scope, name) = match r[0].strip_prefix('[').and_then(|x| x.split_once(']')) {
            Some((sc, rest)) => (Some(sc.trim().to_string()), rest.trim().to_string()),
            None => (None, r[0].clone()),
        };
        let cost = if r[1].contains('@') { 0 } else { expr::eval(&r[1], consts).map_err(|e| format!("wcet_callee_costs: {}: {e}", r[0]))? };
        if r[2].len() < 20 {
            return Err(format!("wcet_callee_costs: {}: a cost needs an evidence of at least 20 characters", r[0]));
        }
        v.push(CalleeRow { scope, callee: normalise_callee(&name), cost, expr: r[1].clone(), evidence: r[2].clone() });
    }
    Ok(v)
}

pub fn parse_collections(text: &str, consts: &Consts) -> Result<Vec<CollRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 3, "wcet_collections")? {
        let cap = expr::eval(&r[1], consts).map_err(|e| format!("wcet_collections: {}: {e}", r[0]))?;
        if cap == 0 || r[2].len() < 20 {
            return Err(format!("wcet_collections: {}: a capacity needs a value >= 1 and an evidence of at least 20 characters", r[0]));
        }
        let prints: Vec<String> = r[0].split('|').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect();
        if prints.is_empty() {
            return Err("wcet_collections: a row needs at least one fingerprint".into());
        }
        v.push(CollRow { prints, cap, expr: r[1].clone(), evidence: r[2].clone() });
    }
    Ok(v)
}

/// Collection rows no analysed crate uses: a capacity for a type that moved is a stale claim.
pub fn stale_collections(all: &[Analysis], rows: &[CollRow]) -> Vec<String> {
    rows.iter()
        .enumerate()
        .filter(|(i, _)| !all.iter().any(|a| a.used_colls.contains(i)))
        .map(|(_, r)| format!("STALE collection row: no call in the analysed crates matches `{}`", r.prints.join(" | ")))
        .collect()
}

/// The source of a file with its `#[cfg(test)] mod ... { }` blocks removed (brace counting over lines; a brace inside a string or a comment can fool it, which the doc of
/// [`trait_dispatch_problems`] states as a limit).
pub fn without_test_modules(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < lines.len() {
        let is_test_mod = lines[i].trim() == "#[cfg(test)]" && lines.get(i + 1).is_some_and(|n| n.trim_start().starts_with("mod ") || n.trim_start().starts_with("pub mod "));
        if !is_test_mod {
            out.push_str(lines[i]);
            out.push('\n');
            i += 1;
            continue;
        }
        i += 1;
        let mut depth = 0i64;
        let mut opened = false;
        while i < lines.len() {
            for ch in lines[i].chars() {
                if ch == '{' {
                    depth += 1;
                    opened = true;
                } else if ch == '}' {
                    depth -= 1;
                }
            }
            i += 1;
            if opened && depth <= 0 {
                break;
            }
        }
    }
    out
}

fn strip_angle(s: &str) -> String {
    let mut depth = 0i32;
    let mut out = String::new();
    for ch in s.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out.trim().to_string()
}

/// `Type` of every `impl[<..>] TRAIT for Type[<..>] [where ..] {` in non-test code (the trait compared by its last path segment).
pub fn implementors_of(trait_name: &str, sources: &[String]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for src in sources {
        for line in without_test_modules(src).lines() {
            let t = line.trim_start();
            let Some(rest) = t.strip_prefix("impl") else { continue };
            if !(rest.starts_with('<') || rest.starts_with(' ')) {
                continue;
            }
            let rest = if rest.starts_with('<') { rest.find("> ").map_or(rest, |i| &rest[i + 1..]) } else { rest };
            let Some((tr, ty)) = rest.split_once(" for ") else { continue };
            let tr = strip_angle(tr.trim());
            if tr.rsplit("::").next() != Some(trait_name) {
                continue;
            }
            let ty = ty.split(" where").next().unwrap_or(ty).split('{').next().unwrap_or(ty);
            out.insert(strip_angle(ty.trim()));
        }
    }
    out
}

/// TRAIT-DISPATCH rows. A call `<A as Trait>::method` inside a function generic over `A` has no single callee; the table gives it one callee row written
/// `[crate] <A as Trait>::method` (the generic parameter is ONE capital letter) whose cost is `max(@crate::module::<X as Trait>::method, ...)`: one DERIVED row per concrete implementor,
/// each bounded from its own source, the call costing the worst of them. This returns a problem for every implementor the source has and the row lacks (a NEW implementor without a
/// bound would be a call the analysis did not cover) and for every row that names a type with no `impl Trait for` in non-test code. `sources_of(crate)` gives the texts of the crate's files.
/// Limits: the implementor scan is textual (one `impl` per line, the type compared with generics and lifetimes stripped, test modules removed by brace counting) and sees the
/// row's scope crate, every crate a derived path names and the whole `crates/` tree (key `*`); an `impl` produced by a macro is not seen.
pub fn trait_dispatch_problems(rows: &[CalleeRow], sources_of: &dyn Fn(&str) -> Vec<String>) -> Vec<String> {
    let mut p = Vec::new();
    for r in rows {
        let Some(inner) = r.callee.strip_prefix('<') else { continue };
        let Some((param, rest)) = inner.split_once(" as ") else { continue };
        let Some((trait_name, method)) = rest.split_once(">::") else { continue };
        // the trait as written may carry a path (`gate::UserMem`): it is compared, and spelled in the derived paths, by its last segment
        let tn = trait_name.trim().rsplit("::").next().unwrap_or("").trim();
        // a generic parameter (one capital letter) or a trait object (`dyn Trait`, `dyn path::Trait`): both have no single callee
        let generic = param.trim().len() == 1 && param.trim().chars().all(|c| c.is_ascii_uppercase());
        #[cfg(not(feature = "plant_wcet_dyn_dispatch_skipped"))]
        let dynamic = param.trim().starts_with("dyn ");
        #[cfg(feature = "plant_wcet_dyn_dispatch_skipped")]
        let dynamic = false;
        if !(generic || dynamic) || !r.expr.contains('@') {
            continue;
        }
        let Some(krate) = r.scope.as_deref() else {
            p.push(format!("trait-dispatch row `{}` has no [crate] scope: the implementors cannot be looked up", r.callee));
            continue;
        };
        // the implementors may live in another crate than the row's scope (synthyrion_ring's RingMem is implemented in microkernel): scan the scope crate, every crate a derived path
        // names, and the whole tree ("*"), so an implementor in a crate the row does not name is still seen and convicts a row that lacks it.
        let mut scan: Vec<String> = vec![krate.to_string(), "*".to_string()];
        for path in expr::derived_paths(&r.expr) {
            if let Some((c, _)) = path.split_once("::") {
                if !scan.iter().any(|s| s == c) {
                    scan.push(c.to_string());
                }
            }
        }
        // F29-MAP (WCET-LEAFMEM-1): `<dyn Sub as Super>::m` is a call through the trait object of the SUB trait, so the implementors it can reach are the implementors of `Sub`, not of `Super`: a type that
        // implements `Super` but not `Sub` can never be behind it (the sealed `LeafTableMem` keeps wrappers out of `Box<dyn LeafTableMem>`). The derived paths are still spelled with the trait that owns the method.
        #[cfg(not(feature = "plant_wcet_dyn_sub_as_super"))]
        let scan_trait: String = match param.trim().strip_prefix("dyn ") {
            Some(t) => match t.trim().rsplit("::").next() {
                Some(last) if !last.trim().is_empty() => last.trim().to_string(),
                _ => tn.to_string(),
            },
            None => tn.to_string(),
        };
        #[cfg(feature = "plant_wcet_dyn_sub_as_super")]
        let scan_trait: String = tn.to_string();
        #[cfg(not(feature = "plant_wcet_dispatch_scope_only"))]
        let have = implementors_of(&scan_trait, &scan.iter().flat_map(|c| sources_of(c)).collect::<Vec<_>>());
        #[cfg(feature = "plant_wcet_dispatch_scope_only")]
        let have = implementors_of(&scan_trait, &sources_of(krate));
        let mut named = BTreeSet::new();
        let tail = format!(" as {}>::{}", tn, method.trim());
        for path in expr::derived_paths(&r.expr) {
            match path.rfind("::<").and_then(|i| path[i + 3..].strip_suffix(tail.as_str()).map(strip_angle)) {
                Some(ty) => {
                    named.insert(ty);
                }
                None => p.push(format!("trait-dispatch row `{}`: `@{path}` is not spelled `crate::module::<Type{tail}`", r.callee)),
            }
        }
        for t in have.difference(&named) {
            p.push(format!("trait-dispatch row `{}`: `impl {} for {t}` exists in the source of {krate} but the row has no derived cost for it", r.callee, scan_trait));
        }
        for t in named.difference(&have) {
            p.push(format!("trait-dispatch row `{}`: the row names `{t}` but the source of {krate} has no `impl {} for {t}` (non-test)", r.callee, scan_trait));
        }
        if have.is_empty() && named.is_empty() {
            p.push(format!("trait-dispatch row `{}`: no implementor found in {krate}", r.callee));
        }
    }
    p
}

/// **WCET-USERMEM-1 (coordinator, 2026-11-26): a dyn call's cost is the maximum over EVERY implementor linked into a shipped image.** The directories whose sources a dispatch row's `*` scan
/// reads: every crate under `<os>/crates` AND every boot root `<os>/boot_*` (the bare-metal images link implementors the host crates never see: `DomWindow`, `NoUserMem`). Sorted.
/// The plant `plant_wcet_dispatch_no_boot` drops the boot roots, and `a_dyn_trait_implemented_only_in_a_boot_crate_is_found` convicts it.
/// The crates that are HOST-ONLY: no kernel image links them, so an `impl Trait for X` in them is not an implementor "linked into a shipped image" (F29-MAP, WCET-HOSTMEM-1). `synthyrion_vmm_host` holds the allocating host table memories
/// (`VecMem`, `HostMem`, `LentMem`, `LentRo`); `crates/synthyrion_vmm_host/tests/kernel_tree.rs` proves with `cargo tree` that `microkernel` and `synthyrion_vmm` do not depend on it, and convicts a planted dependency. Adding a name here needs that
/// proof; the plant `plant_wcet_host_crate_scanned` drops the exclusion (the host memories are then demanded in every `<M as TableMem>` row, and the scan test goes RED).
pub const HOST_ONLY_CRATES: [&str; 1] = ["synthyrion_vmm_host"];

pub fn dispatch_scan_dirs(os: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out: Vec<std::path::PathBuf> = Vec::new();
    let dirs_of = |top: &std::path::Path, boot_only: bool| -> Vec<std::path::PathBuf> {
        let Ok(rd) = std::fs::read_dir(top) else { return Vec::new() };
        rd.filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.is_dir()).filter(|p| !boot_only || p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("boot_"))).collect()
    };
    out.extend(dirs_of(&os.join("crates"), false));
    #[cfg(not(feature = "plant_wcet_host_crate_scanned"))]
    out.retain(|d| !d.file_name().and_then(|n| n.to_str()).is_some_and(|n| HOST_ONLY_CRATES.contains(&n)));
    #[cfg(not(feature = "plant_wcet_dispatch_no_boot"))]
    out.extend(dirs_of(os, true));
    out.sort();
    out
}

/// One row of `wcet_boot_costs.tsv` (WCET-USERMEM-1): the DECLARED cost of one trait method of an implementor that lives in a bare-metal boot root, whose MIR the host analysis cannot read.
/// `path` is spelled exactly as a dispatch row names it (`@boot_uefi::<DomWindow as UserMem>::write`, without the `@`); `cost` is an expression over the declared capacities; `bound` is the
/// capacity constant the implementor's loop trip count is limited by (`-` when it has no loop) and MUST appear in `cost`; `binding` is `FILE[path] TEST[name]` (the test reads the source and fails
/// when the code no longer enforces the bound).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootRow {
    pub path: String,
    pub cost: u64,
    pub expr: String,
    pub file: String,
    pub bound: String,
    pub binding: String,
    pub evidence: String,
}

/// `path TAB cost-expression TAB impl-file TAB loop-bound-constant|- TAB FILE[..] TEST[..] TAB evidence (>= 20 chars)`.
pub fn parse_boot_costs(text: &str, consts: &Consts) -> Result<Vec<BootRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 6, "wcet_boot_costs")? {
        let cost = expr::eval(&r[1], consts).map_err(|e| format!("wcet_boot_costs `{}`: {e}", r[0]))?;
        if r[5].len() < 20 {
            return Err(format!("wcet_boot_costs `{}`: an evidence of at least 20 characters is required", r[0]));
        }
        v.push(BootRow { path: r[0].clone(), cost, expr: r[1].clone(), file: r[2].clone(), bound: r[3].clone(), binding: r[4].clone(), evidence: r[5].clone() });
    }
    Ok(v)
}

/// The problems of the boot cost rows. `dispatch_paths` is every `@path` the dispatch rows name; `tree` is every candidate source (relative path, text); `read_file` reads a repo-relative file.
/// A boot path a dispatch row names with no cost row here is an UNCOSTED implementor (refused); a cost row no dispatch row names is stale; the listed file must hold a non-test
/// `impl Trait for Type` (by symbol); a named loop bound must appear in the cost expression (removing it from the cost convicts); the binding test must exist in its file.
pub fn boot_cost_problems(rows: &[BootRow], dispatch_paths: &[String], tree: &[(String, String)], read_file: &dyn Fn(&str) -> Option<String>) -> Vec<String> {
    #[cfg(feature = "plant_wcet_boot_rows_unchecked")]
    {
        let _ = (rows, dispatch_paths, tree, read_file);
        Vec::new()
    }
    #[cfg(not(feature = "plant_wcet_boot_rows_unchecked"))]
    {
        let mut p = Vec::new();
        for d in dispatch_paths.iter().filter(|d| d.starts_with("boot_")) {
            if !rows.iter().any(|r| &r.path == d) {
                p.push(format!("dispatch path `@{d}` names a boot implementor with no row in wcet_boot_costs.tsv: an UNCOSTED implementor of a dyn trait"));
            }
        }
        for r in rows {
            if !dispatch_paths.iter().any(|d| *d == r.path) {
                p.push(format!("boot cost row `{}` is named by no dispatch row (stale)", r.path));
            }
            let Some((krate, tail)) = r.path.split_once("::") else {
                p.push(format!("boot cost row `{}` is not `boot_crate::<Type as Trait>::method`", r.path));
                continue;
            };
            if !krate.starts_with("boot_") {
                p.push(format!("boot cost row `{}`: the crate `{krate}` is not a boot root", r.path));
            }
            let parsed = tail.strip_prefix('<').and_then(|t| t.split_once(" as ")).and_then(|(ty, rest)| rest.split_once(">::").map(|(tr, m)| (strip_angle(ty), tr.rsplit("::").next().unwrap_or(tr).to_string(), m.to_string())));
            let Some((ty, tr, _m)) = parsed else {
                p.push(format!("boot cost row `{}` is not `boot_crate::<Type as Trait>::method`", r.path));
                continue;
            };
            match tree.iter().find(|(f, _)| *f == r.file) {
                Some((_, text)) if implementors_of(&tr, std::slice::from_ref(text)).contains(&ty) => {}
                Some(_) => p.push(format!("boot cost row `{}`: `impl {tr} for {ty}` is not in {} (non-test)", r.path, r.file)),
                None => p.push(format!("boot cost row `{}`: {} does not exist", r.path, r.file)),
            }
            if r.bound != "-" && !r.expr.contains(r.bound.as_str()) {
                p.push(format!("boot cost row `{}`: the loop bound `{}` does not appear in the cost `{}` (the loop would be costed without its bound)", r.path, r.bound, r.expr));
            }
            let field = |key: &str| r.binding.split_once(&format!("{key}[")).and_then(|(_, x)| x.split_once(']')).map(|(v, _)| v.to_string());
            match (field("FILE"), field("TEST")) {
                (Some(f), Some(t)) => match read_file(&f) {
                    Some(text) if text.contains(&format!("fn {t}")) => {}
                    Some(_) => p.push(format!("boot cost row `{}`: the binding test `{t}` is not in {f}", r.path)),
                    None => p.push(format!("boot cost row `{}`: the binding file {f} does not exist", r.path)),
                },
                _ => p.push(format!("boot cost row `{}`: the binding must carry FILE[..] and TEST[..]", r.path)),
            }
        }
        p
    }
}

/// One row of `wcet_loop_bindings.tsv`: how a loop row's `max_iters` is held to the loop's code. `kind` is `SOURCE` (a test that reads the loop's source and the table row and fails when
/// they disagree), `BEHAVIOURAL` (a test that runs the code and fails when the iteration count exceeds the row) or `ASSUMED` (nothing checks the row: its expression is taken on trust).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindingRow {
    pub krate: String,
    pub func: String,
    pub header: u32,
    pub kind: String,
    pub evidence: String,
}

/// `crate TAB function TAB header-block TAB SOURCE|BEHAVIOURAL|ASSUMED TAB evidence`.
pub fn parse_bindings(text: &str) -> Result<Vec<BindingRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 5, "wcet_loop_bindings")? {
        let header = r[2].parse::<u32>().map_err(|_| format!("wcet_loop_bindings: bad header block {:?}", r[2]))?;
        if !matches!(r[3].as_str(), "SOURCE" | "BEHAVIOURAL" | "MIR" | "ASSUMED") {
            return Err(format!("wcet_loop_bindings: {}::{} block {}: kind must be SOURCE, BEHAVIOURAL, MIR or ASSUMED, not {:?}", r[0], r[1], r[2], r[3]));
        }
        if r[4].len() < 20 {
            return Err(format!("wcet_loop_bindings: {}::{} block {}: an evidence of at least 20 characters is required", r[0], r[1], r[2]));
        }
        v.push(BindingRow { krate: r[0].clone(), func: r[1].clone(), header, kind: r[3].clone(), evidence: r[4].clone() });
    }
    Ok(v)
}

/// **LOOP-ROW BINDING (F29).** `verdict` takes a loop row's `max_iters` on trust: removing a clamp from the code left `check` at 0 problems. This makes the trust explicit. Every loop row needs
/// exactly one binding row; a binding row with no loop row is stale; a SOURCE or BEHAVIOURAL row must carry `FILE[relative/path.rs]` and `TEST[name]`, where the file (found through
/// `read_file`, a path relative to the repo) contains `fn name` and the loop function's last path segment. ASSUMED is allowed but counted. Returns the problems.
pub fn binding_problems(loops: &[LoopRow], bindings: &[BindingRow], read_file: &dyn Fn(&str) -> Option<String>, binder_says: &dyn Fn(&LoopRow) -> Option<binder::Verdict>) -> Vec<String> {
    #[cfg(feature = "plant_wcet_binding_unchecked")]
    {
        let _ = (loops, bindings, read_file, binder_says);
        Vec::new()
    }
    #[cfg(not(feature = "plant_wcet_binding_unchecked"))]
    {
        let mut p = Vec::new();
        let key = |k: &str, f: &str, h: u32| format!("{k}::{f} block {h}");
        for l in loops {
            let n = bindings.iter().filter(|b| b.krate == l.krate && b.func == l.func && b.header == l.header).count();
            if n == 0 {
                p.push(format!("UNBOUND loop row: {} has no row in wcet_loop_bindings.tsv: its bound `{}` is checked against nothing (add a SOURCE or BEHAVIOURAL binding, or an explicit ASSUMED row)", key(&l.krate, &l.func, l.header), l.expr));
            } else if n > 1 {
                p.push(format!("loop row {} has {n} binding rows", key(&l.krate, &l.func, l.header)));
            }
        }
        for b in bindings {
            if !loops.iter().any(|l| l.krate == b.krate && l.func == b.func && l.header == b.header) {
                p.push(format!("STALE binding row: {} has no loop row", key(&b.krate, &b.func, b.header)));
                continue;
            }
            let lp = loops.iter().find(|l| l.krate == b.krate && l.func == b.func && l.header == b.header);
            let said = lp.and_then(|l| binder_says(l));
            if b.kind == "MIR" {
                match said {
                    Some(binder::Verdict::Proved(_)) => {}
                    Some(binder::Verdict::Refused(why)) => p.push(format!("binding row {} is MIR but the binder REFUSES it: {why}", key(&b.krate, &b.func, b.header))),
                    None => p.push(format!("binding row {} is MIR but the binder never analysed the loop", key(&b.krate, &b.func, b.header))),
                }
                continue;
            }
            if b.kind == "ASSUMED" {
                if let Some(binder::Verdict::Proved(shape)) = said {
                    p.push(format!("CONVERTIBLE loop row {}: the binder proves it ({shape}); mark it MIR in wcet_loop_bindings.tsv so it is no longer taken on trust", key(&b.krate, &b.func, b.header)));
                }
                continue;
            }
            let field = |k: &str| b.evidence.split_once(&format!("{k}[")).and_then(|(_, x)| x.split_once(']')).map(|(v, _)| v.to_string());
            let (Some(file), Some(test)) = (field("FILE"), field("TEST")) else {
                p.push(format!("binding row {} ({}) carries no FILE[..] / TEST[..]", key(&b.krate, &b.func, b.header), b.kind));
                continue;
            };
            match read_file(&file) {
                None => p.push(format!("binding row {}: test file {file} does not exist", key(&b.krate, &b.func, b.header))),
                Some(text) => {
                    let leaf = b.func.rsplit("::").next().unwrap_or(&b.func);
                    if !text.contains(&format!("fn {test}")) {
                        p.push(format!("binding row {}: {file} has no `fn {test}`", key(&b.krate, &b.func, b.header)));
                    }
                    if !text.contains(leaf) {
                        p.push(format!("binding row {}: {file} never mentions `{leaf}`: it cannot be testing this loop", key(&b.krate, &b.func, b.header)));
                    }
                }
            }
        }
        p
    }
}

/// `(source-bound, behavioural, MIR-bound, ASSUMED)` counts over the loop rows (a loop row without a binding row counts in none: `binding_problems` reports it).
pub fn binding_counts(loops: &[LoopRow], bindings: &[BindingRow]) -> (usize, usize, usize, usize) {
    let kind_of = |l: &LoopRow| bindings.iter().find(|b| b.krate == l.krate && b.func == l.func && b.header == l.header).map(|b| b.kind.as_str());
    let mut c = (0, 0, 0, 0);
    for l in loops {
        match kind_of(l) {
            Some("SOURCE") => c.0 += 1,
            Some("BEHAVIOURAL") => c.1 += 1,
            Some("MIR") => c.2 += 1,
            Some("ASSUMED") => c.3 += 1,
            _ => {}
        }
    }
    c
}

/// One `IMPLS[..]` item as its identity `(path, Type)`: `path Type`, or the legacy `path:LINE Type` with the line dropped (WCET-IMPL-PIN-1); the type is compared with generics and
/// lifetimes stripped, as [`implementors_of`] reports it. None when the item is not `path Type`.
pub fn impl_item_key(item: &str) -> Option<(String, String)> {
    let (loc, ty) = item.trim().split_once(' ')?;
    let path = match loc.rsplit_once(':') {
        Some((p, line)) if !p.is_empty() && !line.is_empty() && line.chars().all(|c| c.is_ascii_digit()) => p,
        _ => loc,
    };
    let ty = strip_angle(ty.trim());
    (!path.is_empty() && !ty.is_empty()).then(|| (path.to_string(), ty))
}

/// **The source files an ASSUMED row's implementors are looked for in** (`os` is `10_core/synthyrion_os`): every `.rs` file under `src/` of each crate in `crates/*` and `titan/*` (the IOMMU backends `VtdBackend` and `AmdViBackend`
/// live in `titan/synthyrion_kiommu`), and of each boot root `boot_*`. The path is relative to `os`. Tests and benches are not part of a library build and are not read. PLANT `plant_wcet_titan_unscanned`: `titan/*` is not read
/// (the scan as it was before R5), so a titan implementor is neither seen nor required to be listed.
pub fn assumed_scan_tree(os: &std::path::Path) -> Vec<(String, String)> {
    #[cfg(not(feature = "plant_wcet_titan_unscanned"))]
    let tops = [os.join("crates"), os.join("titan"), os.to_path_buf()];
    #[cfg(feature = "plant_wcet_titan_unscanned")]
    let tops = [os.join("crates"), os.to_path_buf()];
    let mut tree: Vec<(String, String)> = Vec::new();
    for top in tops {
        let Ok(rd) = std::fs::read_dir(&top) else { continue };
        let mut dirs: Vec<std::path::PathBuf> = rd.filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.is_dir()).collect();
        dirs.sort();
        for d in dirs {
            let name = d.file_name().and_then(|n| n.to_str()).unwrap_or("").to_string();
            if top == os && !name.starts_with("boot_") {
                continue;
            }
            for f in synthyrion_kmath::loops::crate_sources(&d) {
                let rel = f.strip_prefix(os).unwrap_or(&f).to_string_lossy().replace('\\', "/");
                tree.push((rel, std::fs::read_to_string(&f).unwrap_or_default()));
            }
        }
    }
    tree
}

/// **ASSUMED rows (WCET-PHYSMEM-1).** A callee row whose evidence starts with `ASSUMED` is a cost that was NOT counted by the analyser (the implementors are target-only boot code the host
/// analysis cannot read). Such a row must carry `IMPLS[path Type; path Type]` and `TRAIT[Name]`: this returns a problem for every listed implementor whose file `path` has no non-test
/// `impl .. Name for Type` (by SYMBOL: [`implementors_of`] over that file, the type compared with generics and lifetimes stripped), and for every non-test `impl Name for Type` in
/// `tree` (relative path, text) that the row does not list, so a NEW implementor cannot go uncosted silently. `tree` is every candidate source file. The scan is textual (see
/// [`implementors_of`]); an `impl` written by a macro is not seen.
/// **WCET-IMPL-PIN-1 (2026-11-19): NO LINE NUMBERS.** The cell used to be `path:LINE Type`, checked by reading line LINE; any edit above a listed `impl` (CTX-FPU-1, twice in one day)
/// made the row fail with nothing wrong. A legacy `path:LINE Type` item is still accepted with the line IGNORED (see [`impl_item_key`]). Limit: two impls of one trait for one type
/// in one file that differ only in generic arguments collapse to one key (none exist for a listed trait today).
pub fn assumed_problems(rows: &[CalleeRow], tree: &[(String, String)]) -> Vec<String> {
    #[cfg(feature = "plant_wcet_assumed_unchecked")]
    {
        let _ = (rows, tree);
        Vec::new()
    }
    #[cfg(not(feature = "plant_wcet_assumed_unchecked"))]
    {
        let mut p = Vec::new();
        for r in rows.iter().filter(|r| r.evidence.starts_with("ASSUMED")) {
            let field = |key: &str| r.evidence.split_once(&format!("{key}[")).and_then(|(_, x)| x.split_once(']')).map(|(v, _)| v.to_string());
            let (Some(tr), Some(list)) = (field("TRAIT"), field("IMPLS")) else {
                p.push(format!("ASSUMED row `{}` carries no TRAIT[..] / IMPLS[..]: its implementors cannot be checked", r.callee));
                continue;
            };
            let mut listed = BTreeSet::new();
            for item in list.split(';').map(|x| x.trim()).filter(|x| !x.is_empty()) {
                let Some((path, ty)) = impl_item_key(item) else {
                    p.push(format!("ASSUMED row `{}`: `{item}` is not `path Type`", r.callee));
                    continue;
                };
                listed.insert((path.clone(), ty.clone()));
                match tree.iter().find(|(f, _)| *f == path) {
                    Some((_, text)) if implementors_of(&tr, std::slice::from_ref(text)).contains(&ty) => {}
                    Some(_) => p.push(format!("ASSUMED row `{}`: `impl {tr} for {ty}` is not in {path} (the listed implementor is missing: removed, renamed or moved to another file)", r.callee)),
                    None => p.push(format!("ASSUMED row `{}`: {path} (listed for `impl {tr} for {ty}`) does not exist", r.callee)),
                }
            }
            let mut have = BTreeSet::new();
            for (f, t) in tree {
                for ty in implementors_of(&tr, std::slice::from_ref(t)) {
                    have.insert((f.clone(), ty));
                }
            }
            for (f, ty) in have.difference(&listed) {
                p.push(format!("ASSUMED row `{}`: `impl {tr} for {ty}` in {f} is not listed: an uncosted implementor", r.callee));
            }
        }
        p
    }
}

/// What [`real_core_problems`] counted (the strength statement prints it).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RealCoreStats {
    pub twin_rows: usize,
    pub compared: usize,
    pub norealt: usize,
    pub roots: usize,
    pub roots_without_instance: usize,
    pub toolchain: String,
}

/// **CORE-GENERIC ROWS AGAINST THE REAL INSTANCE (U9, run by `check` so the gate enforces it).** A callee row for a core or alloc function is a typed-in cost. `twins.tsv` says which
/// are TWIN rows (verified against an equivalent body); `real_map.tsv` maps each twin function to the REAL core/alloc instance (optimised MIR from a `-Zbuild-std` build, counted in
/// `real_core_counts.tsv`) or to `NOREAL:<reason>`. Returns a problem for: a TWIN row with no disposition; a mapped real instance with no committed count (the instance was not found:
/// never a panic); a declared cost BELOW the real count (an understatement); a NOREAL with a reason shorter than 40 characters; a stale map entry; a ROOT of `real_roots.tsv` with no
/// committed count (no instance found: the number of those must stay 0); and counts stamped with a compiler other than the one in `toolchain.txt`. `costs` is the callee table's text.
#[allow(clippy::too_many_arguments)]
pub fn real_core_problems(twins: &str, costs: &str, map: &str, counts: &str, roots: &str, toolchain: &str) -> (Vec<String>, RealCoreStats) {
    #[cfg(feature = "plant_wcet_real_core_unchecked")]
    {
        let _ = (twins, costs, map, counts, roots, toolchain);
        (Vec::new(), RealCoreStats::default())
    }
    #[cfg(not(feature = "plant_wcet_real_core_unchecked"))]
    {
        let rows_of = |t: &str| -> Vec<Vec<String>> { t.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).map(|l| l.split('\t').map(|c| c.to_string()).collect()).collect() };
        let mut p = Vec::new();
        // the first line of the real tables is a header
        let skip_header = |v: Vec<Vec<String>>| -> Vec<Vec<String>> { v.into_iter().skip(1).collect() };
        let map_rows = skip_header(rows_of(map));
        let count_rows = skip_header(rows_of(counts));
        let root_rows = skip_header(rows_of(roots));
        let map: BTreeMap<String, String> = map_rows.iter().filter(|c| c.len() >= 2).map(|c| (c[0].clone(), c[1].clone())).collect();
        let counted: BTreeMap<String, u64> = count_rows.iter().filter(|c| c.len() >= 2).filter_map(|c| c[1].parse().ok().map(|n| (c[0].clone(), n))).collect();
        let commit = count_rows.first().and_then(|c| c.get(2)).cloned().unwrap_or_default();
        let recorded = toolchain.lines().find_map(|l| l.strip_prefix("rustc_commit: ")).map(|s| s.trim().to_string()).unwrap_or_default();
        if recorded.is_empty() || recorded != commit {
            p.push(format!("real core counts are stamped with compiler `{commit}` but toolchain.txt names `{recorded}`: re-run tools/synthyrion_wcet_real/regen.sh and review every count"));
        }
        let mut stats = RealCoreStats { toolchain: commit.clone(), ..Default::default() };
        let mut used = BTreeSet::new();
        for c in rows_of(twins).iter().filter(|c| c.len() == 3 && c[1] == "TWIN") {
            stats.twin_rows += 1;
            let declared = costs.lines().find_map(|x| {
                let q: Vec<&str> = x.split('\t').collect();
                (q.first() == Some(&c[0].as_str())).then(|| q.get(1).and_then(|v| v.trim().parse::<u64>().ok()))
            });
            let Some(Some(declared)) = declared else {
                p.push(format!("TWIN row {:?} is not a plain-number row of wcet_callee_costs.tsv", c[0]));
                continue;
            };
            match map.get(&c[2]) {
                None => p.push(format!("NO REAL DISPOSITION: twin-backed row {:?} has no entry in real_map.tsv: name the real instance or NOREAL:<reason>", c[0])),
                Some(m) => {
                    used.insert(c[2].clone());
                    if let Some(why) = m.strip_prefix("NOREAL:") {
                        stats.norealt += 1;
                        if why.trim().len() < 40 {
                            p.push(format!("NOREAL for row {:?} has no real reason (needs at least 40 characters)", c[0]));
                        }
                    } else {
                        let mut count = 0u64;
                        let mut missing = false;
                        for part in m.split('+') {
                            match counted.get(part) {
                                Some(n) => count = count.max(*n),
                                None => {
                                    missing = true;
                                    p.push(format!("NO REAL INSTANCE: row {:?} maps to `{part}`, which has no committed count (the extraction found no such instance)", c[0]));
                                }
                            }
                        }
                        if !missing {
                            stats.compared += 1;
                            if declared < count {
                                p.push(format!("ROW BELOW REAL INSTANCE: row {:?} declares {declared} MIR statements but the real core instance `{m}` counts {count}", c[0]));
                            }
                        }
                    }
                }
            }
        }
        for k in map.keys().filter(|k| !used.contains(*k)) {
            p.push(format!("STALE REAL MAP: real_map.tsv names twin fn `{k}`, which no TWIN row uses"));
        }
        for r in &root_rows {
            stats.roots += 1;
            if !counted.contains_key(&r[0]) {
                stats.roots_without_instance += 1;
                p.push(format!("ROOT WITHOUT AN INSTANCE: real_roots.tsv names `{}`, which has no committed count: the extraction found no instance", r[0]));
            }
        }
        (p, stats)
    }
}

/// How many ASSUMED rows the callee table holds, and how many implementors they list in all (the strength statement shows this: "0" is a number too).
pub fn assumed_counts(rows: &[CalleeRow]) -> (usize, usize) {
    let a: Vec<&CalleeRow> = rows.iter().filter(|r| r.evidence.starts_with("ASSUMED")).collect();
    // DISTINCT implementors: three rows that each list the same five count five, not fifteen
    let mut distinct = BTreeSet::new();
    for r in &a {
        if let Some((_, x)) = r.evidence.split_once("IMPLS[") {
            if let Some((v, _)) = x.split_once(']') {
                // keyed `path Type` (WCET-IMPL-PIN-1): a legacy `path:LINE Type` and its line-free form are the same implementor
                distinct.extend(v.split(';').map(|i| i.trim()).filter(|i| !i.is_empty()).map(|i| impl_item_key(i).unwrap_or((i.to_string(), String::new()))));
            }
        }
    }
    (a.len(), distinct.len())
}

/// Callee rows no analysed crate calls: a cost for code that moved is a stale claim.
pub fn stale_callees(all: &[Analysis], rows: &[CalleeRow]) -> Vec<String> {
    rows.iter()
        .filter(|r| !all.iter().any(|a| r.scope.as_ref().is_none_or(|s| *s == a.krate) && (a.used_callees.contains(&r.callee) || a.functions.values().any(|f| f.external_calls.contains(&r.callee)))))
        .map(|r| format!("STALE callee row: nothing in the analysed crates calls `{}`{}", r.callee, r.scope.as_ref().map(|s| format!(" (scope {s})")).unwrap_or_default()))
        .collect()
}

pub fn parse_entries(text: &str) -> Result<Vec<EntryRow>, String> {
    let mut v = Vec::new();
    for r in rows(text, 5, "wcet_entries")? {
        let (bounded, reference) = match r[3].as_str() {
            "BOUNDED" => (true, false),
            "PENDING" => (false, false),
            "REFERENCE" => (false, true),
            other => return Err(format!("wcet_entries: {}: status must be BOUNDED, PENDING or REFERENCE, not {other:?}", r[0])),
        };
        if r[4].len() < 20 {
            return Err(format!("wcet_entries: {}: a note of at least 20 characters is required", r[0]));
        }
        v.push(EntryRow { name: r[0].clone(), krate: r[1].clone(), func: r[2].clone(), bounded, reference, note: r[4].clone() });
    }
    Ok(v)
}

// ----------------------------------------------------------------------------------------------------------------------------------------------------- the analysis

/// One function's result.
#[derive(Clone, Debug)]
pub struct FnReport {
    pub name: String,
    pub bound: Bound,
    /// Loop headers found (the lowest block id of each cyclic component reachable from the entry).
    pub loops: Vec<u32>,
    /// Callees found in this crate and outside it.
    pub internal_calls: BTreeSet<String>,
    pub external_calls: BTreeSet<String>,
}

/// The whole crate's analysis: function name (as `readable` gave it) -> result.
pub struct Analysis {
    /// DERIVED-ROW-KEY-1: the reports of the bodies a derived row asked for BY TYPE-QUALIFIED KEY (see [`analyse_crate_typed`]); empty for [`analyse_crate`].
    pub typed: BTreeMap<String, FnReport>,
    /// The type-qualified keys that name MORE THAN ONE distinct impl body (different `<impl at ...>` spans): a derived row naming one of them is ambiguous.
    pub typed_ambiguous: BTreeMap<String, Vec<String>>,
    /// Every type-qualified key of the crate (to name the near keys in a refusal).
    pub typed_keys: BTreeSet<String>,
    /// DERIVED-ROW-KEY-1: `TYPED BODY LOOP ROW MISMATCH: <type-qualified key> bb<n>: ...` for every typed body whose loop headers and the loop rows of its untyped key do not agree (never applied silently).
    pub typed_loop_problems: Vec<String>,
    pub krate: String,
    pub unit: &'static str,
    pub functions: BTreeMap<String, FnReport>,
    /// Loop rows and callee rows that were USED by some function (for the stale check).
    used_loops: BTreeSet<(String, u32)>,
    used_callees: BTreeSet<String>,
    used_colls: BTreeSet<usize>,
    /// The loop binder's verdict for each loop row that was used: `(function, header)`.
    pub bound: BTreeMap<(String, u32), binder::Verdict>,
    /// WCET-RESOLVE-AMBIGUOUS-1: every in-crate call whose name answers MORE THAN ONE function: `caller -> call: candidate | candidate`. Each is REFUSED (the caller is Unbounded, naming the candidates).
    pub ambiguous: Vec<String>,
    /// Functions that RUN A CLOSURE THEIR CALLER PASSED (or cannot be costed because they do so inside a loop). Their own bound does NOT include that closure: it is charged at each in-crate
    /// caller. So such a function must never be an entry point and never the source of a derived (`@crate::function`) row: both are refused by name.
    pub caller_closure_takers: BTreeSet<String>,
}

struct Ctx<'a> {
    krate: &'a str,
    cfgs: &'a BTreeMap<String, Vec<&'a Cfg>>,
    tables: &'a Tables,
    memo: BTreeMap<String, FnReport>,
    stack: Vec<String>,
    used_loops: BTreeSet<(String, u32)>,
    used_callees: BTreeSet<String>,
    used_colls: BTreeSet<usize>,
    bound: BTreeMap<(String, u32), binder::Verdict>,
    ambiguous: BTreeSet<String>,
    /// `Some` only in the `missing` mode: every call edge, every callee with no cost row and every loop with no bound row is recorded, and analysis goes on with a PROVISIONAL cost (callee 0, loop 1) so the
    /// next refusal can be seen too. The provisional numbers are never reported as a bound.
    gaps: Option<Gaps>,
}

/// **WHAT IS STILL MISSING** (the `missing` subcommand): the call graph of a crate, and for every function the callees with no cost row and the loops with no bound row. The first refusal of the normal
/// analysis hides everything behind it; this lists them all in one pass, so the work left is a count and not a surprise.
#[derive(Clone, Debug, Default)]
pub struct Gaps {
    /// caller -> the in-crate functions it calls
    pub edges: BTreeMap<String, BTreeSet<String>>,
    /// function -> callees (normalised names) that have no cost row, no collection row and no in-crate body
    pub callees: BTreeMap<String, BTreeSet<String>>,
    /// function -> loop header blocks that have no bound row
    pub loops: BTreeMap<String, BTreeSet<u32>>,
}

impl Gaps {
    /// Every function reachable from `root` through in-crate calls, `root` included.
    pub fn reachable(&self, root: &str) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut stack = vec![root.to_string()];
        while let Some(n) = stack.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            if let Some(next) = self.edges.get(&n) {
                stack.extend(next.iter().cloned());
            }
        }
        seen
    }

    /// The number the `missing` summary reports as "callee rows to write": DISTINCT callees (one cost row serves every function that calls it).
    /// PLANT (`plant_wcet_missing_summary_counts_pairs`): counts caller/callee pairs instead, the way the listing is laid out (the 190-vs-314 disagreement, found 2026-11-21).
    pub fn summary_callee_rows(&self, fns: &BTreeSet<String>) -> usize {
        if cfg!(feature = "plant_wcet_missing_summary_counts_pairs") {
            return self.callee_pairs_in(fns);
        }
        self.missing_in(fns).0.len()
    }

    /// The number of lines the `missing` listing prints under "callee rows missing": one per (callee, calling function) pair.
    pub fn callee_pairs_in(&self, fns: &BTreeSet<String>) -> usize {
        fns.iter().map(|f| self.callees.get(f).map_or(0, |cs| cs.len())).sum()
    }

    /// `(callee rows, loop rows)` missing among `fns`, DISTINCT (a callee row is one row however many functions call it; a loop row is one per function and header).
    pub fn missing_in(&self, fns: &BTreeSet<String>) -> (BTreeSet<String>, BTreeSet<(String, u32)>) {
        let mut c = BTreeSet::new();
        let mut l = BTreeSet::new();
        for f in fns {
            if let Some(cs) = self.callees.get(f) {
                c.extend(cs.iter().cloned());
            }
            if let Some(hs) = self.loops.get(f) {
                l.extend(hs.iter().map(|h| (f.clone(), *h)));
            }
        }
        (c, l)
    }
}

/// The `missing` report layout: the head, then EVERY table row, then the per-entry sections. (The rows used to be written between the sections, so with several `--entry` keys the table
/// was scattered through the document.) PLANT (`plant_wcet_missing_interleaves`): the last row is put after the sections again.
pub fn assemble_missing(head: &str, rows: &str, sections: &str) -> String {
    if cfg!(feature = "plant_wcet_missing_interleaves") {
        let mut it: Vec<&str> = rows.lines().collect();
        let last = it.pop().unwrap_or("");
        let mut out = String::from(head);
        for r in it {
            out.push_str(r);
            out.push('\n');
        }
        out.push_str(sections);
        out.push_str(last);
        out.push('\n');
        return out;
    }
    let mut out = String::from(head);
    out.push_str(rows);
    out.push_str(sections);
    out
}

fn graph_of(cfg: &Cfg, tables: &Tables, cur: &str, drop_calls: &BTreeMap<u32, String>) -> Graph {
    let mut g = Graph::new(&cfg.name);
    for b in &cfg.blocks {
        let mut wb = WBlock::new(b.id, block_cost(b));
        let mut succs: Vec<u32> = b.terminator.successors();
        succs.sort_unstable();
        succs.dedup();
        for s in succs {
            wb = wb.to(s);
        }
        if let Terminator::Unmodelled(_) = b.terminator {
            // a terminator the parser does not model has NO successors: a truncated graph. Point it at a block that does not exist so the analysis REFUSES rather than rewards the cut.
            wb = wb.to(u32::MAX);
        }
        if let Terminator::Call { func, .. } = &b.terminator {
            wb = wb.calling(&call_key(func, tables, cur));
        }
        // WCET-FMUT-DROP-1: a drop of a type with a first-party Drop impl runs that impl: the block calls it
        if let Some(f) = drop_calls.get(&b.id) {
            wb = wb.calling(f);
        }
        g.block(wb);
    }
    g
}

/// **WCET-FMUT-DROP-1 (F29 ruling, WCET-SCHED 2026-11-10): a `drop` terminator of a type that has a first-party `Drop` impl in this crate runs that impl.** The write-back guard `FMut` writes its record back in
/// `drop`; costing the terminator as one unit undercounted eight BOUNDED entries. For each block ending in a drop of a local whose declared type is `..::T<..>` (or `T`), the in-crate function(s) named `T::drop`
/// are returned (block -> function); the block then calls them and the analysis takes their bound (the worst of them when more than one). A type with no in-crate `T::drop` (a std guard such as `Ref`, a struct
/// that merely CONTAINS a guard) stays costed as one terminator: DISCLOSED LIMIT, `missing --drops` lists every such drop. PLANT (`plant_wcet_drop_impl_free`): no drop impl is ever followed.
///
/// HOW THE IMPL IS FOUND (2026-11-11): from the impl's OWN signature, never from how the dropping function happens to spell the type. A first-party Drop impl is a function whose last segment is `drop` with
/// exactly one parameter of type `&mut X`; the outermost type name of `X` (`FMut`) is its key. A drop terminator on a NORMAL path whose local's declared type MENTIONS that name anywhere (`FMut<'_, Sc, 64>`,
/// `framemap::FMut<..>`, `Option<FMut<..>>`: dropping the option runs the guard's impl) calls that function. A type that mentions the names of two different impls is not costed at all (a key no row can
/// match, so the function is refused). Matching by name can only ADD a call (a same-named type of another module is costed as if it had the impl), never lose one.
fn drop_impl_calls(cfg: &Cfg, cfgs: &BTreeMap<String, Vec<&Cfg>>) -> BTreeMap<u32, String> {
    let mut out = BTreeMap::new();
    if cfg!(feature = "plant_wcet_drop_impl_free") {
        return out;
    }
    let impls = drop_impls(cfgs);
    if impls.is_empty() {
        return out;
    }
    for (block, ty) in normal_path_drop_sites(cfg) {
        let mut hits: BTreeSet<&String> = BTreeSet::new();
        for tok in ty.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|t| !t.is_empty()) {
            if let Some(fs) = impls.get(tok) {
                hits.extend(fs.iter());
            }
        }
        let mut it = hits.into_iter();
        match (it.next(), it.next()) {
            (Some(f), None) => {
                out.insert(block, f.clone());
            }
            (Some(a), Some(b)) => {
                out.insert(block, format!("<drop of `{ty}` runs more than one first-party Drop impl: {a} | {b}>"));
            }
            _ => {}
        }
    }
    out
}

/// The first-party Drop impls of a crate: outermost type name of the dropped type -> the impl function(s). See [`drop_impl_calls`].
fn drop_impls(cfgs: &BTreeMap<String, Vec<&Cfg>>) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, bodies) in cfgs {
        if !(name == "drop" || name.ends_with("::drop")) {
            continue;
        }
        for c in bodies {
            let [p] = c.params.as_slice() else { continue };
            let Some(ty) = c.decls.iter().find(|d| d.local == *p).and_then(|d| d.ty.as_deref()) else { continue };
            let Some(x) = ty.trim().strip_prefix("&mut ") else { continue };
            let x = x.trim_start_matches("'_ ").trim();
            let head = x.split('<').next().unwrap_or("").trim();
            let last = head.rsplit("::").next().unwrap_or(head).trim();
            if last.chars().next().is_some_and(|ch| ch.is_ascii_uppercase()) {
                out.entry(last.to_string()).or_default().insert(name.clone());
            }
        }
    }
    out
}

/// The in-crate functions a call can land on. MIR prints a call by its path from the crate root, and a METHOD call as `module::method` with the type left out (`ipcx::cap_ok` is
/// `ipcx::Kernel::cap_ok`), while the census names the method with its type. Matching, most exact first: the name as written; the name with leading segments dropped; then every
/// function whose last segment is the call's last segment and which starts with the call's module path. More than one match is kept (the caller takes the WORST of them), never guessed.
fn resolve_internal(names: &[&String], callee: &str) -> Vec<String> {
    let has = |n: &str| names.iter().any(|x| x.as_str() == n);
    if has(callee) {
        return vec![callee.to_string()];
    }
    // WCET-RESOLVE-MODULE-1 (found by WCET-SCHED, 2026-11-10): the module-aware spellings are tried BEFORE the leading-segment drop. MIR prints a METHOD call as `module::method` (the type
    // left out), so `pvtime::clear` is `pvtime::PartVTime::clear`; dropping the leading segment first found the UNRELATED free function `clear` of another module and costed the wrong body
    // (the real one was never reached, its loop never counted). PLANT (`plant_wcet_resolve_strip_first`): the old order.
    if !cfg!(feature = "plant_wcet_resolve_strip_first") {
        let by_module = resolve_by_module(names, callee);
        if !by_module.is_empty() {
            return by_module;
        }
    }
    // Dropping a leading segment is for CRATE and MODULE prefixes only (`cspace::linktree::f` -> `f`). A segment that names a TYPE (`Vec::clear`, CamelCase) or the standard library (`core::slice::get`,
    // `alloc::...`) is never one of this crate's modules: dropping it matched an unrelated in-crate function of the same last name (`Vec::clear` -> the free `clear` of linktree) and hid the std call
    // that needs its own row.
    let mut rest = callee;
    while let Some(i) = rest.find("::") {
        let head = &rest[..i];
        if !cfg!(feature = "plant_wcet_resolve_strip_first")
            && (head.starts_with(|c: char| c.is_ascii_uppercase()) || matches!(head, "core" | "alloc" | "std"))
        {
            break;
        }
        rest = &rest[i + 2..];
        if has(rest) {
            return vec![rest.to_string()];
        }
    }
    resolve_by_module(names, callee)
}

/// The module-aware matches of a call: a function whose name ENDS with the call path (the census names a method with its module, `sha512::Sha512Hasher::new`, where MIR prints
/// `Sha512Hasher::new`), else a function that starts with the call's module path and ends with its last segment.
fn resolve_by_module(names: &[&String], callee: &str) -> Vec<String> {
    let suffix = format!("::{callee}");
    let by_suffix: Vec<String> = names.iter().filter(|n| n.ends_with(&suffix) && !n.contains("{closure")).map(|n| n.to_string()).collect();
    if !by_suffix.is_empty() {
        return by_suffix;
    }
    let (module, last) = match callee.rfind("::") {
        Some(i) => (&callee[..i + 2], &callee[i + 2..]),
        None => ("", callee),
    };
    if module.is_empty() || last.is_empty() {
        return Vec::new();
    }
    let tail = format!("::{last}");
    names.iter().filter(|n| n.starts_with(module) && n.ends_with(&tail) && !n.contains("{closure")).map(|n| n.to_string()).collect()
}

/// The cost of a call to a once-combinator whose closure is a function of this crate: the combinator's constant plus the closure's own bound. The closure's name is found by its
/// ORDINAL: rustc numbers a function's closures in source order, so the n-th distinct closure position among the parent's calls is `parent::{closure#n}` -- and only when the number of
/// positions seen EQUALS the number of closure bodies the parent owns (a closure stored or passed elsewhere would shift the numbering, and then the analyser refuses rather than guess).
fn closure_once_cost(cx: &mut Ctx, parent: &str, cfg: &Cfg, raw: &str) -> Option<Result<u64, String>> {
    if !is_once_combinator_with_closure(raw) && !is_direct_closure_call(raw) {
        return None;
    }
    let child = match closure_child(cx, parent, cfg, raw)? {
        Ok(c) => c,
        Err(why) => return Some(Err(why)),
    };
    Some(match analyse_fn(cx, &child).bound {
        Bound::Cycles(n) => add_combinator(n).map_err(|why| format!("closure {child}: {why}")),
        Bound::Unbounded(_) => Err(format!("closure {child} is itself unbounded")),
    })
}

/// A closure's bound plus the cost of the combinator that runs it. CHECKED: a plain `+` wraps in a release build and prints a SMALL, false bound for a closure whose own bound is at the ceiling (WCET-OVERFLOW-1). The
/// plant `plant_wcetan_plain_add` restores the plain add; `a_closure_bound_at_the_ceiling_is_refused_not_wrapped` must then be RED.
fn add_combinator(n: u64) -> Result<u64, String> {
    #[cfg(feature = "plant_wcetan_plain_add")]
    {
        Ok(n.wrapping_add(COMBINATOR_COST))
    }
    #[cfg(not(feature = "plant_wcetan_plain_add"))]
    {
        n.checked_add(COMBINATOR_COST).ok_or_else(|| "its cost plus the combinator overflowed".to_string())
    }
}

/// The closure body a call text names (`{closure@path:L:C: ..}`), by its ORDINAL among the parent's closures (see [`closure_once_cost`]). `None`: the text names no closure.
fn closure_child(cx: &Ctx, parent: &str, cfg: &Cfg, raw: &str) -> Option<Result<String, String>> {
    let pos = closure_pos(raw)?;
    let mut seen: Vec<(String, u32, u32)> = cfg
        .blocks
        .iter()
        .filter_map(|b| if let Terminator::Call { func, .. } = &b.terminator { closure_pos(func) } else { None })
        .collect();
    seen.sort();
    seen.dedup();
    let prefix = format!("{parent}::{{closure#");
    let kids: Vec<String> = cx.cfgs.keys().filter(|k| k.starts_with(&prefix) && !k[prefix.len()..].contains("::{closure#")).cloned().collect();
    if kids.len() != seen.len() {
        return Some(Err(format!("{} closure position(s) seen but {} closure body(ies) owned: the ordinal is not resolvable", seen.len(), kids.len())));
    }
    let idx = seen.iter().position(|p| *p == pos)?;
    let child = format!("{prefix}{idx}}}");
    if !cx.cfgs.contains_key(&child) {
        return Some(Err(format!("closure body {child} not found")));
    }
    Some(Ok(child))
}

/// **HOW MANY TIMES AN IN-CRATE FUNCTION MAY RUN A CLOSURE ITS CALLER PASSED.** The number of [`is_param_fnonce_call`] call sites in the function's body and in every closure body nested in it (a
/// nested closure may capture the parameter and run it). `Ok(0)`: it never does. Each site is counted as one run, which is sound only when no site can execute twice, so a function with at least
/// one site and a LOOP anywhere in those bodies is refused (`Err`): an `FnOnce` that is also `Copy` could be run once per iteration. PLANT (`plant_wcet_caller_closure_free`): always `Ok(0)`,
/// so the caller's closure is never charged (the hole this closes).
fn param_closure_sites(cfgs: &BTreeMap<String, Vec<&Cfg>>, target: &str) -> Result<u64, String> {
    if cfg!(feature = "plant_wcet_caller_closure_free") {
        return Ok(0);
    }
    let nested = format!("{target}::{{closure#");
    let (mut sites, mut looped) = (0u64, false);
    for (_, bodies) in cfgs.iter().filter(|(k, _)| k.as_str() == target || k.starts_with(&nested)) {
        for cfg in bodies {
            sites += cfg.blocks.iter().filter(|b| matches!(&b.terminator, Terminator::Call { func, .. } if is_param_fnonce_call(&normalise_callee(func)))).count() as u64;
            looped |= !loop_headers(cfg).is_empty();
        }
    }
    if sites > 0 && looped {
        Err(format!("{target} runs its caller's closure and has a loop: the number of runs is not a constant"))
    } else {
        Ok(sites)
    }
}

/// The bound of the closure ONE call text passes to a function that runs its caller's closure. The text must name exactly one closure literal (`{closure@..}`) of the calling function: a caller
/// that forwards its own parameter, or passes a function item, passes code this analysis cannot name, and is refused.
fn caller_closure_bound(cx: &mut Ctx, parent: &str, cfg: &Cfg, raw: &str) -> Result<u64, String> {
    if raw.matches("{closure@").count() != 1 {
        return Err(format!("passes {} closure literal(s) to a function that runs its caller's closure (exactly one is costed)", raw.matches("{closure@").count()));
    }
    let child = match closure_child(cx, parent, cfg, raw) {
        Some(Ok(c)) => c,
        Some(Err(why)) => return Err(why),
        None => return Err("the closure position could not be read".to_string()),
    };
    match analyse_fn(cx, &child).bound {
        Bound::Cycles(n) => Ok(n),
        Bound::Unbounded(_) => Err(format!("closure {child} is itself unbounded")),
    }
}

fn analyse_fn(cx: &mut Ctx, name: &str) -> FnReport {
    if let Some(r) = cx.memo.get(name) {
        return r.clone();
    }
    let cfgs = cx.cfgs.get(name).cloned().unwrap_or_default();
    // two bodies of one name (a `const fn` has two): the LARGER bound stands
    let mut best: Option<FnReport> = None;
    if cx.stack.iter().any(|s| s == name) {
        return FnReport {
            name: name.to_string(),
            bound: Bound::Unbounded(Reason::UncostedCall { from: 0, callee: format!("<recursive> {name}") }),
            loops: Vec::new(),
            internal_calls: BTreeSet::new(),
            external_calls: BTreeSet::new(),
        };
    }
    cx.stack.push(name.to_string());
    for cfg in cfgs {
        let drop_calls = drop_impl_calls(cfg, cx.cfgs);
        let mut g = graph_of(cfg, cx.tables, name, &drop_calls);
        let loops = loop_headers(cfg);
        let mut internal = BTreeSet::new();
        let mut external = BTreeSet::new();
        let callees: BTreeSet<String> = cfg
            .blocks
            .iter()
            .filter_map(|b| if let Terminator::Call { func, .. } = &b.terminator { Some(call_key(func, cx.tables, name)) } else { None })
            .chain(drop_calls.values().cloned())
            .collect();
        let mut refusal: Option<Bound> = None;
        // WCET-DROP-HEAP-1: a normal-path drop of a heap-owning type frees heap memory, which has no cost model here
        if let Some(t) = heap_drop_types(cfg).into_iter().next() {
            refusal = Some(Bound::Unbounded(Reason::UncostedCall { from: 0, callee: format!("<drop of heap-owning `{t}`: frees heap, allocator work has no cost model>") }));
        }
        for c in &callees {
            let names: Vec<&String> = cx.cfgs.keys().collect();
            let coll = coll_cost(cx.tables, c, name);
            let targets = if coll.is_some() || is_once_combinator_with_closure(c) || is_direct_closure_call(c) { Vec::new() } else { resolve_internal(&names, c) };
            // WCET-RESOLVE-AMBIGUOUS-1 (found by WCET-SCHED and SCHED-U5, 2026-11-10): a name that answers MORE THAN ONE function is REFUSED, with the candidates listed, never resolved to one of them
            // (SCHED-U5's private `decode` pulled in inboxcodec's `decode` by bare name; the worst-of rule hid it as a plausible bound). PLANT (`plant_wcet_resolve_strip_first`): the old worst-of.
            if targets.len() > 1 && !cfg!(feature = "plant_wcet_resolve_strip_first") {
                cx.ambiguous.insert(format!("{name} -> {c}: {}", targets.join(" | ")));
                if let Some(gp) = cx.gaps.as_mut() {
                    for t in &targets {
                        gp.edges.entry(name.to_string()).or_default().insert(t.clone());
                    }
                }
                for t in &targets {
                    internal.insert(t.clone());
                }
                if refusal.is_none() {
                    let from = cfg.blocks.iter().find(|b| matches!(&b.terminator, Terminator::Call { func, .. } if call_key(func, cx.tables, name) == *c)).map(|b| b.id).unwrap_or(0);
                    refusal = Some(Bound::Unbounded(Reason::UncostedCall { from, callee: format!("<ambiguous call: candidates {}> {c}", targets.join(" | ")) }));
                }
                continue;
            }
            if !targets.is_empty() {
                let mut worst: Option<u64> = None;
                let mut refused = false;
                for target in &targets {
                    internal.insert(target.clone());
                    if let Some(gp) = cx.gaps.as_mut() {
                        gp.edges.entry(name.to_string()).or_default().insert(target.clone());
                    }
                    match analyse_fn(cx, target).bound {
                        Bound::Cycles(n) => worst = Some(worst.map_or(n, |w| w.max(n))),
                        Bound::Unbounded(_) => refused = true,
                    }
                }
                // THE CALLER'S CLOSURE: a target that runs a closure its caller passed is charged that closure HERE, once per parameter-call site of the target, for the worst closure this
                // function passes under this call name
                let mut sites = 0u64;
                let mut closure_why: Option<String> = None;
                for target in &targets {
                    match param_closure_sites(cx.cfgs, target) {
                        Ok(n) => sites = sites.max(n),
                        Err(why) => closure_why = Some(why),
                    }
                }
                let mut extra = 0u64;
                if closure_why.is_none() && sites > 0 {
                    let raws: BTreeSet<String> = cfg.blocks.iter().filter_map(|b| if let Terminator::Call { func, .. } = &b.terminator { (call_key(func, cx.tables, name) == *c).then(|| squeeze(func)) } else { None }).collect();
                    for raw in &raws {
                        match caller_closure_bound(cx, name, cfg, raw) {
                            Ok(n) => extra = extra.max(n.saturating_mul(sites)),
                            Err(why) => {
                                closure_why = Some(why);
                                break;
                            }
                        }
                    }
                }
                if refused {
                    if refusal.is_none() {
                        let from = cfg.blocks.iter().find(|b| matches!(&b.terminator, Terminator::Call { func, .. } if call_key(func, cx.tables, name) == *c)).map(|b| b.id).unwrap_or(0);
                        refusal = Some(Bound::Unbounded(Reason::UncostedCall { from, callee: format!("{} (itself unbounded)", targets.iter().find(|t| matches!(cx.memo.get(*t).map(|r| &r.bound), Some(Bound::Unbounded(_)))).unwrap_or(&targets[0])) }));
                    }
                } else if let Some(why) = closure_why {
                    // a gap no row closes (the code or the call must change): listed by `missing` under the label the table's root cause prints, as the once-combinator refusals are
                    if let Some(gp) = cx.gaps.as_mut() {
                        gp.callees.entry(name.to_string()).or_default().insert(format!("{c} ({why})"));
                        g.callee(c, worst.unwrap_or(0)); // provisional: lets the analysis see past this call
                    }
                    if refusal.is_none() {
                        let from = cfg.blocks.iter().find(|b| matches!(&b.terminator, Terminator::Call { func, .. } if call_key(func, cx.tables, name) == *c)).map(|b| b.id).unwrap_or(0);
                        refusal = Some(Bound::Unbounded(Reason::UncostedCall { from, callee: format!("{c} ({why})") }));
                    }
                } else if let Some(n) = worst {
                    g.callee(c, n.saturating_add(extra));
                }
            } else {
                external.insert(c.clone());
                if let Some(r) = closure_once_cost(cx, name, cfg, c) {
                    match r {
                        Ok(n) => {
                            g.callee(c, n);
                        }
                        Err(why) => {
                            // `missing` lists the refusal under the same label the table's root cause prints (`and_then (5 closure position(s) seen ...)`): it is a gap no row closes (the closure
                            // ordinal cannot be resolved; the code or the analyser must change), and a list without it under-reports (found by `--cross-check`, schedule_2tier, 2026-11-09)
                            if let Some(gp) = cx.gaps.as_mut() {
                                gp.callees.entry(name.to_string()).or_default().insert(format!("{} ({why})", coll_method(c)));
                                g.callee(c, 0); // provisional: lets the analysis see past this call
                            }
                            if refusal.is_none() {
                                let from = cfg.blocks.iter().find(|b| matches!(&b.terminator, Terminator::Call { func, .. } if call_key(func, cx.tables, name) == *c)).map(|b| b.id).unwrap_or(0);
                                refusal = Some(Bound::Unbounded(Reason::UncostedCall { from, callee: format!("{} ({why})", coll_method(c)) }));
                            }
                        }
                    }
                    continue;
                }
                if let Some((i, cost)) = coll {
                    g.callee(c, cost);
                    cx.used_colls.insert(i);
                    continue;
                }
                if is_param_fnonce_call(c) {
                    // the caller's closure: its body is charged at every caller of this function (see the internal-call arm); the call itself costs a constant here
                    g.callee(c, PARAM_CALL_COST);
                    continue;
                }
                let row = cx.tables.callees.iter().filter(|r| r.callee == *c && r.scope.as_deref().is_none_or(|sc| sc == cx.krate)).max_by_key(|r| r.scope.is_some());
                if let Some(row) = row {
                    g.callee(c, row.cost);
                    cx.used_callees.insert(c.clone());
                    // PLANT (`plant_wcet_missing_lists_costed`): a callee that HAS a cost row is listed as missing anyway
                    if cfg!(feature = "plant_wcet_missing_lists_costed") {
                        if let Some(gp) = cx.gaps.as_mut() {
                            gp.callees.entry(name.to_string()).or_default().insert(c.clone());
                        }
                    }
                } else if let Some(gp) = cx.gaps.as_mut() {
                    gp.callees.entry(name.to_string()).or_default().insert(c.clone());
                    g.callee(c, 0); // provisional: lets the analysis see past this call
                }
            }
        }
        for row in cx.tables.loops.iter().filter(|r| r.krate == cx.krate && normalise_callee(&r.func) == name) {
            if loops.contains(&row.header) {
                g.bound(row.header, row.max_iters);
                cx.used_loops.insert((name.to_string(), row.header));
                let v = binder::verdict(cfg, row.header, row.max_iters, &row.expr);
                let key = (name.to_string(), row.header);
                let merged = match (cx.bound.get(&key), v) {
                    (Some(binder::Verdict::Refused(r)), _) => binder::Verdict::Refused(r.clone()),
                    (_, binder::Verdict::Refused(r)) => binder::Verdict::Refused(r),
                    (_, ok) => ok,
                };
                cx.bound.insert(key, merged);
            }
        }
        if cx.gaps.is_some() && !cfg!(feature = "plant_wcet_missing_skips_loops") {
            // PLANT (`plant_wcet_missing_skips_loops`): the missing loops are not listed
            for h in loops.iter() {
                if !cx.tables.loops.iter().any(|r| r.krate == cx.krate && normalise_callee(&r.func) == name && r.header == *h) {
                    if let Some(gp) = cx.gaps.as_mut() {
                        gp.loops.entry(name.to_string()).or_default().insert(*h);
                    }
                    g.bound(*h, 1); // provisional
                }
            }
        }
        let bound = refusal.unwrap_or_else(|| analyse(&g));
        let r = FnReport { name: name.to_string(), bound, loops, internal_calls: internal, external_calls: external };
        best = Some(match best {
            None => r,
            Some(prev) => match (&prev.bound, &r.bound) {
                (Bound::Unbounded(_), _) => prev,
                (_, Bound::Unbounded(_)) => r,
                (Bound::Cycles(a), Bound::Cycles(b)) => {
                    if b > a {
                        r
                    } else {
                        prev
                    }
                }
            },
        });
    }
    cx.stack.pop();
    let r = best.unwrap_or(FnReport {
        name: name.to_string(),
        bound: Bound::Unbounded(Reason::NoEntry),
        loops: Vec::new(),
        internal_calls: BTreeSet::new(),
        external_calls: BTreeSet::new(),
    });
    cx.memo.insert(name.to_string(), r.clone());
    r
}

/// **DIAGNOSTIC (WCET-SCHED, for F29's decision on deallocation): the types a function frees on its NORMAL paths.** rustc emits a `drop(..)` terminator only for a type with drop glue (a Vec, Box, BTreeMap,
/// String, or a struct owning one, or a type with a Drop impl). Blocks reached only through an unwind edge (cleanup) are not counted. The analyser costs such a terminator as one unit; this lists them so the
/// table can say how many BOUNDED entries free heap memory. Locals with no declared type are listed as `?`.
pub fn normal_path_drops(cfg: &Cfg) -> BTreeSet<String> {
    normal_path_drop_sites(cfg).into_iter().map(|(_, t)| t).collect()
}

/// [`normal_path_drops`] with the block of each drop: `(block id, declared type of the dropped local, or "?")`.
pub fn normal_path_drop_sites(cfg: &Cfg) -> Vec<(u32, String)> {
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<u32> = vec![0];
    let mut out = Vec::new();
    while let Some(b) = stack.pop() {
        if !seen.insert(b) {
            continue;
        }
        let Some(blk) = cfg.block(b) else { continue };
        match &blk.terminator {
            Terminator::Goto(t) => stack.push(*t),
            Terminator::SwitchInt { targets, otherwise, .. } => {
                stack.extend(targets.iter().map(|(_, t)| *t));
                stack.push(*otherwise);
            }
            Terminator::Call { target: Some(t), .. } => stack.push(*t),
            Terminator::Assert { success, .. } => stack.push(*success),
            Terminator::Drop { place, target, .. } => {
                let ty = place.and_then(|l| cfg.decls.iter().find(|d| d.local == l).and_then(|d| d.ty.clone())).unwrap_or_else(|| "?".to_string());
                out.push((b, ty));
                stack.push(*target);
            }
            _ => {}
        }
    }
    out
}

/// **WCET-DROP-HEAP-1 (F29 ruling, WCET-SCHED 2026-11-10): freeing heap memory is allocator work.** The analyser already refuses an allocation by name; a `drop` of a type that owns heap memory (a Vec, Box,
/// BTreeMap, BTreeSet, VecDeque, String, Rc, Arc, HashMap, by the outermost type of the dropped local) frees it, and costing that at one terminator would be the same hole in the other direction. Such a drop on a
/// NORMAL path refuses the function (Unbounded, naming the type). DISCLOSED LIMIT: a struct that merely CONTAINS one of these is not seen (its type name does not say so), and a local with no declared type is not
/// seen; `synthyrion_wcetan missing --drops` lists every normal-path drop of any type so the remainder can be read.
pub fn heap_drop_types(cfg: &Cfg) -> BTreeSet<String> {
    if cfg!(feature = "plant_wcet_heap_drop_free") {
        return BTreeSet::new();
    }
    const HEAP: [&str; 12] = ["Vec<", "Box<", "BTreeMap<", "BTreeSet<", "VecDeque<", "String", "Rc<", "Arc<", "HashMap<", "HashSet<", "BinaryHeap<", "LinkedList<"];
    normal_path_drops(cfg)
        .into_iter()
        .filter(|t| {
            // the OUTERMOST type: strip a leading path (`alloc::vec::Vec<..>` -> `Vec<..>`) before the first `<`
            let head = t.split('<').next().unwrap_or("");
            let last = head.rsplit("::").next().unwrap_or(head);
            let outer = format!("{last}{}", if t.contains('<') { "<" } else { "" });
            HEAP.iter().any(|h| outer == *h || (!h.ends_with('<') && last == *h))
        })
        .collect()
}

/// Analyse every function of a crate. `cfgs` is `(readable name, MIR body)`; two bodies may share a name.
pub fn analyse_crate(krate: &str, cfgs: &[(String, Cfg)], tables: &Tables) -> Analysis {
    analyse_crate_impl(krate, cfgs, tables, false, &BTreeSet::new()).0
}

/// [`analyse_crate`] that also analyses, apart, the bodies whose TYPE-QUALIFIED key (see [`normalise_typed`]) is in `wanted`: a derived row binds one body, not the maximum over every implementor of the method in
/// the module. The ordinary analysis (`functions`, every bound, every problem) is the same as [`analyse_crate`]'s.
pub fn analyse_crate_typed(krate: &str, cfgs: &[(String, Cfg)], tables: &Tables, wanted: &BTreeSet<String>) -> Analysis {
    analyse_crate_impl(krate, cfgs, tables, false, wanted).0
}

/// **CROSS-CHECK of `missing` against `check`.** The normal analysis of an entry names a root cause (`root_cause`): the function and the callee that has no declared cost. `missing` must list that row,
/// reachable from the entry. `None` = it does (or the root cause is not a callee row: a loop, recursion: not cross-checked here); `Some(why)` = `missing` UNDER-REPORTS, and its list may not be trusted.
pub fn cross_check_entry(a: &Analysis, g: &Gaps, entry: &str) -> Option<String> {
    let rc = root_cause(a, entry);
    let i = rc.find("call to `")? + "call to `".len();
    let callee = rc[i..].split('`').next()?.to_string();
    // a root cause that is a REFUSED DROP (WCET-DROP-HEAP-1) or an AMBIGUOUS name (WCET-RESOLVE-AMBIGUOUS-1) is not a callee row: `missing` lists callee rows, so it is not cross-checked here
    if callee.starts_with("<drop of ") || callee.starts_with("<ambiguous call") {
        return None;
    }
    let func = rc.strip_prefix("in `").and_then(|r| r.split('`').next()).map(str::to_string);
    let reach = g.reachable(&normalise_callee(entry));
    let listed = reach.iter().any(|f| func.as_ref().is_none_or(|x| x == f) && g.callees.get(f).is_some_and(|s| s.contains(&callee)));
    if listed {
        None
    } else {
        Some(format!("entry `{entry}`: the table's root cause is `{callee}`{} but `missing` does not list it among the {} functions it reaches", func.map(|f| format!(" in `{f}`")).unwrap_or_default(), reach.len()))
    }
}

/// The `missing` mode of [`analyse_crate`]: the same walk, with a provisional cost for every missing callee row and a provisional bound for every missing loop row, and the list of what was missing.
/// The `Analysis` it carries is NOT a claim of any bound.
pub fn missing_crate(krate: &str, cfgs: &[(String, Cfg)], tables: &Tables) -> Gaps {
    analyse_crate_impl(krate, cfgs, tables, true, &BTreeSet::new()).1.unwrap_or_default()
}

fn analyse_crate_impl(krate: &str, cfgs: &[(String, Cfg)], tables: &Tables, want_gaps: bool, wanted: &BTreeSet<String>) -> (Analysis, Option<Gaps>) {
    // SOUNDNESS of `normalise_callee` dropping the crate prefix: a row for one crate's `Type::f` must never cost ANOTHER crate's `Type::f`. When two different crates' types of one short name are
    // both called in this crate, the short name is ambiguous: every such call is rewritten to a name no row can match, so it stays uncosted (and its callers Unbounded).
    let mut prefixes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, c) in cfgs {
        for b in &c.blocks {
            if let Terminator::Call { func, .. } = &b.terminator {
                let f = normalise_callee_keep(func);
                if let Some((k, tail)) = split_crate_prefix(&f) {
                    prefixes.entry(tail.to_string()).or_default().insert(k.to_string());
                }
            }
        }
    }
    let ambiguous: BTreeSet<String> = prefixes.into_iter().filter(|(_, k)| k.len() > 1).map(|(t, _)| t).collect();
    let rewritten: Vec<(String, Cfg)>;
    let cfgs: &[(String, Cfg)] = if ambiguous.is_empty() {
        cfgs
    } else {
        rewritten = cfgs
            .iter()
            .map(|(n, c)| {
                let mut c = c.clone();
                for b in &mut c.blocks {
                    if let Terminator::Call { func, .. } = &mut b.terminator {
                        let f = normalise_callee_keep(func);
                        if split_crate_prefix(&f).is_some_and(|(_, t)| ambiguous.contains(t)) {
                            *func = format!("<ambiguous crate prefix> {f}");
                        }
                    }
                }
                (n.clone(), c)
            })
            .collect();
        &rewritten
    };
    let mut by_name: BTreeMap<String, Vec<&Cfg>> = BTreeMap::new();
    for (n, c) in cfgs {
        by_name.entry(normalise_callee(n)).or_default().push(c);
    }
    let names: Vec<String> = by_name.keys().cloned().collect();
    let mut cx = Ctx { krate, cfgs: &by_name, tables, memo: BTreeMap::new(), stack: Vec::new(), used_loops: BTreeSet::new(), used_callees: BTreeSet::new(), used_colls: BTreeSet::new(), bound: BTreeMap::new(), ambiguous: BTreeSet::new(), gaps: if want_gaps { Some(Gaps::default()) } else { None } };
    for n in &names {
        analyse_fn(&mut cx, n);
    }
    let mut gaps = cx.gaps.take();
    if let Some(gp) = gaps.as_mut() {
        // A closure body is code its parent may run (a once-combinator, an iterator adaptor, a stored callback): the parent REACHES it. The analysis enters a closure only through the combinators it
        // knows, but a report of what is missing must not stop at a closure, or every callee called from inside one is silently not listed (cnode_lookup, 2026-11-09: `and_then(|n| self.view(n))`).
        // PLANT (`plant_wcet_missing_drops_closures`): the edge is not added.
        if !cfg!(feature = "plant_wcet_missing_drops_closures") {
            for k in by_name.keys() {
                if let Some(i) = k.rfind("::{closure#") {
                    gp.edges.entry(k[..i].to_string()).or_default().insert(k.clone());
                }
            }
        }
    }
    let caller_closure_takers: BTreeSet<String> = by_name.keys().filter(|k| !matches!(param_closure_sites(&by_name, k), Ok(0))).cloned().collect();
    // DERIVED-ROW-KEY-1: the bodies a derived row names by type-qualified key, analysed APART (their own memo), so the ordinary analysis above is untouched. A typed body is analysed under a MANGLED name
    // `<untyped key>\u{1}typed#<n>` (no `::<` in it, so `normalise_callee` leaves it alone and no call can suffix-match it); the loop rows of its untyped key are copied to that name, so the loops of an impl method
    // keep their bounds exactly as in the ordinary analysis.
    let mut typed_all: BTreeMap<String, Vec<&Cfg>> = BTreeMap::new();
    let mut typed_keys: BTreeSet<String> = BTreeSet::new();
    let mut typed_raw: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut mangled_of: BTreeMap<String, String> = BTreeMap::new();
    for (n, c) in cfgs {
        let k = normalise_typed(n);
        typed_keys.insert(k.clone());
        typed_raw.entry(k.clone()).or_default().insert(c.name.clone());
        if wanted.contains(&k) {
            let idx = mangled_of.len();
            let m = mangled_of.entry(k.clone()).or_insert_with(|| format!("{}{TYPED_MARK}#{idx}", normalise_callee(n))).clone();
            typed_all.entry(m).or_default().push(c);
        }
    }
    // the closures a typed body OWNS are looked up by the owner's name (`closure_child`, `param_closure_sites`), so each wanted body brings its own closure bodies under its mangled name: the cfgs whose RAW name is
    // the body's raw name + `::{closure#..` (an exact prefix of that one body, never a sibling impl's closure)
    let mut label_of: BTreeMap<String, String> = mangled_of.iter().map(|(k, m)| (m.clone(), k.clone())).collect();
    let mut roots: Vec<(String, String, String)> = Vec::new(); // (raw name, mangled, typed key)
    for (n, _c) in cfgs {
        let k = normalise_typed(n);
        if let Some(m) = mangled_of.get(&k) {
            roots.push((n.clone(), m.clone(), k));
        }
    }
    for (n, c) in cfgs {
        for (raw, m, k) in &roots {
            let own = format!("{raw}::{{closure#");
            let u = m.split(TYPED_MARK).next().unwrap_or("");
            let norm = normalise_callee(n);
            let attach = if cfg!(feature = "plant_typed_closure_cross_attach") { norm.starts_with(&format!("{u}::{{closure#")) } else { n.starts_with(&own) };
            if attach {
                if let Some(suffix) = norm.strip_prefix(u) {
                    let child = format!("{m}{suffix}");
                    label_of.insert(child.clone(), format!("{k}{suffix}"));
                    typed_all.entry(child).or_default().push(c);
                }
            }
        }
    }
    let typed_ambiguous: BTreeMap<String, Vec<String>> = typed_raw.into_iter().filter(|(k, v)| wanted.contains(k) && v.len() > 1).map(|(k, v)| (k, v.into_iter().collect())).collect();
    let mut typed: BTreeMap<String, FnReport> = BTreeMap::new();
    let mut typed_loop_problems: Vec<String> = Vec::new();
    if !typed_all.is_empty() {
        let mut both: BTreeMap<String, Vec<&Cfg>> = by_name.clone();
        both.extend(typed_all.clone());
        let mut tables2 = tables.clone();
        for (m, _) in &typed_all {
            let k = label_of.get(m).cloned().unwrap_or_else(|| m.clone());
            let untyped = m.split(TYPED_MARK).next().unwrap_or("");
            let rows_u: Vec<&LoopRow> = tables.loops.iter().filter(|r| r.krate == krate && normalise_callee(&r.func) == untyped).collect();
            let siblings: Vec<&&Cfg> = by_name.get(untyped).map(|v| v.iter().collect()).unwrap_or_default();
            let mut mine: BTreeSet<u32> = BTreeSet::new();
            for c in typed_all.get(m).into_iter().flatten() {
                for h in loop_headers(c) {
                    mine.insert(h);
                    if rows_u.is_empty() {
                        // no loop row of this name at all: nothing to mismatch, the loop is simply unbounded (as in the ordinary analysis)
                    } else if !rows_u.iter().any(|r| r.header == h) {
                        typed_loop_problems.push(format!("TYPED BODY LOOP ROW MISMATCH: {k} bb{h}: this body has a loop header at bb{h} but no loop row of `{untyped}` names that block (the other impl bodies of `{untyped}` have their loops elsewhere): give this body its own loop row"));
                    } else {
                        let owners: BTreeSet<&str> = siblings.iter().filter(|o| loop_headers(o).contains(&h)).map(|o| o.name.as_str()).collect();
                        if owners.len() > 1 {
                            typed_loop_problems.push(format!("TYPED BODY LOOP ROW MISMATCH: {k} bb{h}: the loop row at bb{h} of `{untyped}` could belong to any of {} impl bodies that all have a loop header at bb{h} ({owners:?}): a row cannot select one", owners.len()));
                        }
                    }
                }
            }
            // only the rows whose block IS a loop header of THIS body are copied to its mangled name
            let copies: Vec<LoopRow> = rows_u.iter().filter(|r| mine.contains(&r.header)).map(|r| LoopRow { func: m.clone(), ..(*r).clone() }).collect();
            tables2.loops.extend(copies);
        }
        let mut cx2 = Ctx { krate, cfgs: &both, tables: &tables2, memo: BTreeMap::new(), stack: Vec::new(), used_loops: BTreeSet::new(), used_callees: BTreeSet::new(), used_colls: BTreeSet::new(), bound: BTreeMap::new(), ambiguous: BTreeSet::new(), gaps: None };
        for (k, m) in &mangled_of {
            let r = analyse_fn(&mut cx2, m);
            typed.insert(k.clone(), r);
        }
    }
    (Analysis { typed, typed_ambiguous, typed_keys, typed_loop_problems, krate: krate.to_string(), unit: UNIT, functions: cx.memo, used_loops: cx.used_loops, used_callees: cx.used_callees, used_colls: cx.used_colls, bound: cx.bound, ambiguous: cx.ambiguous.into_iter().collect(), caller_closure_takers }, gaps)
}

/// DERIVED-ROW-KEY-1: the refusal for a derived row's `@path` that names a type-qualified body (`tk` is its canonical key; `rows_naming` the callee rows whose expression holds the path). `None` when the key names exactly
/// one body of the crate. Refused BY NAME: `DERIVED ROW KEY DOES NOT MATCH` (no body has that key: the message lists the keys naming the same type and the keys of the same module and method, and states the canonical
/// spelling) or `DERIVED ROW KEY IS AMBIGUOUS` (two impl bodies share the key).
pub fn derived_key_problem(a: &Analysis, krate: &str, p: &str, tk: &str, rows_naming: &[&str]) -> Option<String> {
    let k = krate;
    if !a.typed_keys.contains(tk) {
        let ty = tk.trim_start_matches('<').split(" as ").next().unwrap_or("").rsplit("::<").next().unwrap_or("").to_string();
        let near: Vec<&String> = a.typed_keys.iter().filter(|f| !ty.is_empty() && f.contains(ty.as_str())).take(6).collect();
        let method = tk.rsplit("::").next().unwrap_or("");
        let same_method: Vec<&String> = a.typed_keys.iter().filter(|f| f.contains(" as ") && f.ends_with(&format!("::{method}")) && f.starts_with(tk.rsplit_once("::<").map(|x| x.0).unwrap_or(""))).take(6).collect();
        return Some(format!("DERIVED ROW KEY DOES NOT MATCH: the derived row(s) {rows_naming:?} name `@{p}`, but crate `{k}` has no function with the type-qualified key `{tk}`. Spell the path as a function the analysis holds (canonical spelling: `module::<Type as Trait>::method`, generics and path prefixes dropped). Keys naming the type: {near:?}; keys of the same module and method: {same_method:?}"));
    }
    if let Some(raws) = a.typed_ambiguous.get(tk) {
        return Some(format!("DERIVED ROW KEY IS AMBIGUOUS: the derived row(s) {rows_naming:?} name `@{p}`, whose type-qualified key `{tk}` matches {} different impl bodies: {raws:?}. Name the impl that is meant by a path that selects one body.", raws.len()));
    }
    None
}

/// **REFERENCE rows are checked, not trusted.** A `REFERENCE` entry says "this function is a reference implementation, not kernel code". The claim is mechanical: (a) in the entry's OWN crate, no function
/// reachable (through in-crate calls) from a non-REFERENCE entry calls it; (b) in EVERY OTHER analysed crate, no function at all makes a call whose name is the reference function's. A reference row that
/// names a function the kernel DOES call is a problem, by name. Strength: the MIR of each analysed crate's library build (test code is not in it); callee names are matched as the analyser matches them, so
/// it errs toward reporting. It does not see a call made through a trait object or a function pointer.
pub fn reference_problems(all: &[Analysis], entries: &[EntryRow]) -> Vec<String> {
    if cfg!(feature = "plant_wcet_reference_unchecked") {
        return Vec::new();
    }
    let mut p = Vec::new();
    for e in entries.iter().filter(|e| e.reference) {
        let want = normalise_callee(&e.func);
        let Some(own) = all.iter().find(|a| a.krate == e.krate) else {
            p.push(format!("reference entry `{}`: crate {} was not analysed", e.name, e.krate));
            continue;
        };
        // (a) the entry's own crate: reachable from the non-reference entries
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut stack: Vec<String> = entries.iter().filter(|x| x.krate == e.krate && !x.reference).map(|x| normalise_callee(&x.func)).collect();
        while let Some(n) = stack.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            if let Some(f) = own.functions.get(&n) {
                stack.extend(f.internal_calls.iter().cloned());
            }
        }
        if seen.contains(&want) {
            p.push(format!("reference entry `{}` ({}::{}) is REACHABLE from a kernel entry of its own crate: it is not a reference implementation", e.name, e.krate, e.func));
        }
        // (b) every other analysed crate
        for a in all.iter().filter(|a| a.krate != e.krate) {
            for (fname, f) in &a.functions {
                if f.external_calls.iter().chain(f.internal_calls.iter()).any(|c| normalise_callee(c) == want) {
                    p.push(format!("reference entry `{}` ({}::{}) is CALLED by {}::{}: it is in the kernel's closure", e.name, e.krate, e.func, a.krate, fname));
                }
            }
        }
    }
    p
}

/// Loop rows whose CRATE key names no analysed crate. `verdict` checks a loop row only against the analysis of its own crate, so a row keyed to a misspelt, stale or renamed crate was
/// never looked at: it covered nothing and `check` said nothing (a measurement that could not fail). `analysed` is every crate that was analysed.
pub fn orphan_loop_rows(analysed: &[String], rows: &[LoopRow]) -> Vec<String> {
    #[cfg(feature = "plant_wcet_orphan_loop_unchecked")]
    {
        let _ = (analysed, rows);
        Vec::new()
    }
    #[cfg(not(feature = "plant_wcet_orphan_loop_unchecked"))]
    rows.iter()
        .filter(|r| !analysed.iter().any(|k| *k == r.krate))
        .map(|r| format!("ORPHAN loop row: crate `{}` (function {}, block {}) is not an analysed crate: the row is never consulted", r.krate, r.func, r.header))
        .collect()
}

/// **THE VERDICT.** Every problem, by name: a stale loop row, a stale callee row, a `BOUNDED` entry that is not bounded, a `PENDING` entry that now is (the table must move with the
/// code), an entry whose function does not exist.
pub fn verdict(a: &Analysis, tables: &Tables, entries: &[EntryRow]) -> Vec<String> {
    let mut p = Vec::new();
    for r in tables.loops.iter().filter(|r| r.krate == a.krate) {
        match a.functions.get(&normalise_callee(&r.func)) {
            None => p.push(format!("STALE loop row: {}::{} no longer exists", r.krate, r.func)),
            Some(f) if !f.loops.contains(&r.header) => {
                p.push(format!("STALE loop row: {}::{} block {} is not a loop header any more (loops now: {:?})", r.krate, r.func, r.header, f.loops))
            }
            Some(_) if !a.used_loops.contains(&(normalise_callee(&r.func), r.header)) => {
                p.push(format!("STALE loop row: {}::{} block {} is a loop header but the analysis never consulted the row", r.krate, r.func, r.header))
            }
            Some(_) => {}
        }
    }
    for e in entries.iter().filter(|e| e.krate == a.krate) {
        match a.functions.get(&normalise_callee(&e.func)) {
            None => p.push(format!("entry `{}`: function {}::{} does not exist", e.name, e.krate, e.func)),
            Some(_) if e.reference => {} // not analysed for a bound: `reference_problems` checks that the kernel does not reach it
            Some(_) if a.caller_closure_takers.contains(&normalise_callee(&e.func)) => {
                p.push(format!("entry `{}`: {}::{} runs a closure its caller passes, so its own bound does not include that closure: it cannot be an entry point", e.name, e.krate, e.func))
            }
            Some(f) => match (e.bounded, &f.bound) {
                (true, Bound::Unbounded(r)) => p.push(format!("entry `{}` is registered BOUNDED but is Unbounded: {}", e.name, describe(r))),
                (false, Bound::Cycles(n)) => p.push(format!("entry `{}` is registered PENDING but is now bounded ({n} {}): move it to BOUNDED", e.name, UNIT)),
                _ => {}
            },
        }
    }
    p
}

/// A refusal in words.
pub fn describe(r: &Reason) -> String {
    match r {
        Reason::UnboundedLoop { blocks } => format!("unbounded loop at blocks {blocks:?}"),
        Reason::MissingBlock { from, to } => format!("edge bb{from} -> bb{to} leaves the graph (truncated or unmodelled control flow)"),
        Reason::NoEntry => "no entry block".to_string(),
        Reason::UncostedCall { from, callee } => format!("call to `{callee}` in bb{from} has no declared cost"),
        Reason::Overflow => "the cost arithmetic overflowed (a saturated sum is not a bound)".to_string(),
    }
}

/// Follow an Unbounded function down through the callees that are themselves Unbounded to the first refusal that is NOT "my callee is refused": the ROOT CAUSE. Depth-limited, so a cycle
/// of reports cannot loop.
pub fn root_cause(a: &Analysis, name: &str) -> String {
    let mut cur = normalise_callee(name);
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for _ in 0..64 {
        if !seen.insert(cur.clone()) {
            return format!("recursion through `{cur}`");
        }
        let Some(f) = a.functions.get(&cur) else { return format!("`{cur}` is not a function of the crate") };
        match &f.bound {
            Bound::Cycles(_) => return "bounded".to_string(),
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) if callee.contains("(closure ") && callee.contains(" is itself unbounded)") => {
                let i = callee.find("(closure ").unwrap_or(0) + "(closure ".len();
                let j = callee[i..].find(" is itself unbounded)").map_or(callee.len(), |k| k + i);
                cur = callee[i..j].to_string();
            }
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) if callee.ends_with(" (itself unbounded)") => {
                let c = callee.trim_end_matches(" (itself unbounded)");
                match resolve_internal_name(a, c) {
                    Some(t) => cur = t,
                    None => return describe(&Reason::UncostedCall { from: 0, callee: c.to_string() }),
                }
            }
            Bound::Unbounded(r) => return format!("in `{cur}`: {}", describe(r)),
        }
    }
    "call chain deeper than 64".to_string()
}

fn resolve_internal_name(a: &Analysis, callee: &str) -> Option<String> {
    let names: Vec<&String> = a.functions.keys().collect();
    resolve_internal(&names, callee).into_iter().next()
}

/// The per-entry-point table as markdown.
pub fn render_table(a: &Analysis, entries: &[EntryRow]) -> String {
    let mut s = String::new();
    s.push_str(&format!("| entry | function | status | bound ({}) | note |\n|---|---|---|---:|---|\n", UNIT));
    for e in entries.iter().filter(|e| e.krate == a.krate) {
        let (st, b) = match a.functions.get(&normalise_callee(&e.func)).map(|f| &f.bound) {
            Some(_) if e.reference => ("REFERENCE (not in the kernel closure)", "-".to_string()),
            Some(Bound::Cycles(n)) => ("BOUNDED", n.to_string()),
            Some(Bound::Unbounded(_)) => ("PENDING", format!("Unbounded; root cause {}", root_cause(a, &e.func))),
            None => ("MISSING", "-".to_string()),
        };
        s.push_str(&format!("| `{}` | `{}::{}` | {} | {} | {} |\n", e.name, e.krate, e.func, st, b.replace('|', "/"), e.note.replace('|', "/")));
    }
    s
}

/// The statement of what this document does NOT bound, generated into every copy of it so it cannot be dropped.
pub const CYCLES_OPEN: &str = "## Cycles and time: PARTIAL\n\n\
The MIR bounds in the tables below are in MIR statements of the checker's own IR; no conversion to cycles exists and none is claimed. CYCLES exist only in the section \"x86-64 cycle bounds on the compiled object\" at the end of this document, for the entries registered there, on ONE compiled object (digest in the section), under the assumptions printed there (cold memory, mispredicted branches, no overlap credit, Intel Skylake-to-Ivy-Bridge ceilings). What is still OPEN:\n\n\
1. **Every entry not registered in the x86 section** (the kernel entries are PENDING for the reasons in the MIR tables: unbounded maps, allocation, loops with no capacity).\n\
2. **AMD parts** (the desktop FX-6120 is Piledriver): needs the AMD Software Optimization Guide for Family 15h.\n\
3. **Other targets** (AArch64, RISC-V) when their backends land: one ceiling table and one disassembly slice each.\n\
4. **A measured memory price**: `MEM_ACCESS` is an SYNTHYRION-chosen cold-miss figure, not an Intel-published one; a fleet measurement replaces it.\n\
5. **A real interrupt/SMM/DMA exclusion argument** (A-ANOMALY is stated, not proved).\n\n\
Owner: F29 follow-up. `synthyrion_wcet::admits_in` REFUSES to compare a MIR-statement bound with a cycle deadline, so no consumer can mistake one for the other.\n\n";

/// The whole generated document: header, the disclosed limits, then one section per crate.
pub fn render_doc(all: &[Analysis], entries: &[EntryRow], extra: &str) -> String {
    let mut s = String::new();
    s.push_str("# Kernel WCET table (GENERATED -- do not edit)\n\n");
    s.push_str("Generated by `synthyrion_wcetan table` from the real rustc MIR of each crate and the tables in `docs/kernel/wcet/`. `synthyrion_wcetan check` fails when this file is stale.\n\n");
    s.push_str(&format!("Unit: **{UNIT}** (one per MIR statement or terminator). It is NOT cycles; `synthyrion_wcet::admits_in` refuses to compare it with a cycle deadline. A bound is only as good as the declared loop bounds and callee costs behind it; every one cites its evidence in the tables.\n\n"));
    s.push_str("`PENDING` is the honest state of an entry point the analyser REFUSES: the reason is the first thing in the way, and fixing it (a declared bound with evidence, or a capacity limit in the kernel) is the work item. A `PENDING` row that becomes bounded fails the check until it is moved to `BOUNDED`.\n\n");
    s.push_str(CYCLES_OPEN);
    for a in all {
        let total = a.functions.len();
        let bounded = a.functions.values().filter(|f| matches!(f.bound, Bound::Cycles(_))).count();
        s.push_str(&format!("## {} ({} functions analysed, {} bounded, {} refused)\n\n", a.krate, total, bounded, total - bounded));
        s.push_str(&render_table(a, entries));
        s.push('\n');
    }
    s.push_str(extra);
    s
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;
    const SRC: &str = "pub struct T<'a>(&'a u8);\nimpl LinkAccess for T<'_> {\n    fn links(&self) {}\n}\nimpl<'a> crate::x::LinkAccess for R<'a> where X: Y {\n}\n#[cfg(test)]\nmod tests {\n    impl LinkAccess for Heap {\n        fn f() { if true { } }\n    }\n}\nimpl Other for Z {}\n";
    fn row(expr: &str) -> CalleeRow {
        CalleeRow { scope: Some("k".into()), callee: "<A as LinkAccess>::links".into(), cost: 0, expr: expr.into(), evidence: "e".repeat(30) }
    }
    #[test]
    fn the_implementors_are_the_non_test_impls_of_the_trait() {
        let got: Vec<String> = implementors_of("LinkAccess", &[SRC.to_string()]).into_iter().collect();
        assert_eq!(got, vec!["R".to_string(), "T".to_string()]);
    }
    #[test]
    fn a_row_set_equal_to_the_implementor_set_passes_a_missing_or_extra_row_is_convicted() {
        let src = |_: &str| vec![SRC.to_string()];
        let both = row("max(@k::m::<T as LinkAccess>::links, @k::m::<R as LinkAccess>::links)");
        assert_eq!(trait_dispatch_problems(&[both], &src), Vec::<String>::new());
        let missing = row("max(@k::m::<T as LinkAccess>::links)");
        let p = trait_dispatch_problems(&[missing], &src);
        assert!(p.len() == 1 && p[0].contains("impl LinkAccess for R"), "{p:?}");
        let extra = row("max(@k::m::<T as LinkAccess>::links, @k::m::<R as LinkAccess>::links, @k::m::<Heap as LinkAccess>::links)");
        let p = trait_dispatch_problems(&[extra], &src);
        assert!(p.len() == 1 && p[0].contains("`Heap`"), "{p:?}");
        let new_impl = |_: &str| vec![format!("{SRC}impl LinkAccess for Fresh {{}}\n")];
        let ok_row = row("max(@k::m::<T as LinkAccess>::links, @k::m::<R as LinkAccess>::links)");
        let p = trait_dispatch_problems(&[ok_row], &new_impl);
        assert!(p.len() == 1 && p[0].contains("impl LinkAccess for Fresh"), "a new implementor without a row must fail: {p:?}");
    }
}

#[cfg(test)]
mod real_core_tests {
    use super::*;
    const HDR: &str = "h\th\th\n";
    fn counts(rows: &[(&str, u64)]) -> String {
        let mut s = String::from("real_fn\tstatements\trustc_commit\n");
        for (f, n) in rows {
            s.push_str(&format!("{f}\t{n}\tabc\n"));
        }
        s
    }
    const TOOL: &str = "rustc_commit: abc\n";
    const TWINS: &str = "# c\ncore::num::checked_add\tTWIN\tu64_checked_add\n[k] core::num::wrapping_add\tTWIN\tu64_wrapping_add\n";
    const COSTS: &str = "core::num::checked_add\t16\tevidence evidence evidence\n[k] core::num::wrapping_add\t12\tevidence evidence evidence\n";
    fn map(rows: &[(&str, &str)]) -> String {
        let mut s = String::from("twin_fn\treal_fn\tshape\n");
        for (t, r) in rows {
            s.push_str(&format!("{t}\t{r}\tx\n"));
        }
        s
    }
    fn good() -> (String, String, String) {
        (map(&[("u64_checked_add", "real_checked_add"), ("u64_wrapping_add", "real_wrapping_add")]), counts(&[("real_checked_add", 13), ("real_wrapping_add", 2)]), format!("real_fn\theader\nreal_checked_add\t::x\nreal_wrapping_add\t::y\n{HDR}").replace(HDR, ""))
    }
    #[test]
    fn a_clean_set_has_no_problem_and_counts_every_row() {
        let (m, c, r) = good();
        let (p, st) = real_core_problems(TWINS, COSTS, &m, &c, &r, TOOL);
        assert!(p.is_empty(), "{p:?}");
        assert_eq!((st.twin_rows, st.compared, st.norealt, st.roots, st.roots_without_instance), (2, 2, 0, 2, 0));
    }
    #[test]
    fn a_missing_instance_a_missing_disposition_an_understatement_and_a_root_with_no_instance_are_each_convicted() {
        let (m, c, r) = good();
        // an instance the extraction did not find: the row maps to a function with no committed count
        let (p, _) = real_core_problems(TWINS, COSTS, &m, &counts(&[("real_wrapping_add", 2)]), &r, TOOL);
        assert!(p.iter().any(|x| x.starts_with("NO REAL INSTANCE") && x.contains("real_checked_add")), "{p:?}");
        // a twin row with no entry in the map
        let (p, _) = real_core_problems(TWINS, COSTS, &map(&[("u64_wrapping_add", "real_wrapping_add")]), &c, &r, TOOL);
        assert!(p.iter().any(|x| x.starts_with("NO REAL DISPOSITION") && x.contains("checked_add")), "{p:?}");
        // a declared cost below the real count
        let (p, _) = real_core_problems(TWINS, &COSTS.replace("\t16\t", "\t12\t"), &m, &c, &r, TOOL);
        assert!(p.iter().any(|x| x.starts_with("ROW BELOW REAL INSTANCE") && x.contains("declares 12")), "{p:?}");
        // a root the extraction found no instance for
        let (p, st) = real_core_problems(TWINS, COSTS, &m, &c, &format!("{r}real_ghost\t::z\n"), TOOL);
        assert!(p.iter().any(|x| x.starts_with("ROOT WITHOUT AN INSTANCE") && x.contains("real_ghost")) && st.roots_without_instance == 1, "{p:?}");
        // a compiler other than the recorded one, a stale map entry and a NOREAL without a reason
        let (p, _) = real_core_problems(TWINS, COSTS, &m, &c, &r, "rustc_commit: zzz\n");
        assert!(p.iter().any(|x| x.contains("re-run tools/synthyrion_wcet_real/regen.sh")), "{p:?}");
        let (p, _) = real_core_problems(TWINS, COSTS, &format!("{m}u64_unused\treal_checked_add\tx\n"), &c, &r, TOOL);
        assert!(p.iter().any(|x| x.starts_with("STALE REAL MAP")), "{p:?}");
        let (p, _) = real_core_problems(TWINS, COSTS, &map(&[("u64_checked_add", "NOREAL:short"), ("u64_wrapping_add", "real_wrapping_add")]), &c, &r, TOOL);
        assert!(p.iter().any(|x| x.starts_with("NOREAL for row")), "{p:?}");
    }
}

#[cfg(test)]
mod binding_tests {
    use super::*;
    fn lr(f: &str, h: u32) -> LoopRow {
        LoopRow { krate: "k".into(), func: f.into(), header: h, max_iters: 8, expr: "8".into(), evidence: "e".repeat(30) }
    }
    fn br(f: &str, h: u32, kind: &str, ev: &str) -> BindingRow {
        BindingRow { krate: "k".into(), func: f.into(), header: h, kind: kind.into(), evidence: ev.into() }
    }
    fn files(path: &str) -> Option<String> {
        (path == "t/x.rs").then(|| "fn the_test() { scan(); }".to_string())
    }
    #[test]
    fn every_loop_row_needs_a_binding_and_a_stale_binding_is_a_problem() {
        let loops = [lr("m::scan", 3)];
        let ok = [br("m::scan", 3, "SOURCE", "FILE[t/x.rs] TEST[the_test] reads the source")];
        assert_eq!(binding_problems(&loops, &ok, &files, &|_| None), Vec::<String>::new());
        let p = binding_problems(&loops, &[], &files, &|_| None);
        assert!(p.len() == 1 && p[0].contains("UNBOUND loop row"), "{p:?}");
        let stale = [ok[0].clone(), br("m::gone", 1, "ASSUMED", "nothing checks this row at all")];
        let p = binding_problems(&loops, &stale, &files, &|_| None);
        assert!(p.len() == 1 && p[0].contains("STALE binding row"), "{p:?}");
    }
    #[test]
    fn a_bound_row_must_name_a_real_test_that_mentions_the_loop() {
        let loops = [lr("m::scan", 3)];
        for (ev, want) in [
            ("FILE[t/missing.rs] TEST[the_test] x", "does not exist"),
            ("FILE[t/x.rs] TEST[other_test] x", "has no `fn other_test`"),
            ("no file or test given here", "carries no FILE"),
        ] {
            let p = binding_problems(&loops, &[br("m::scan", 3, "BEHAVIOURAL", ev)], &files, &|_| None);
            assert!(p.iter().any(|x| x.contains(want)), "{ev}: {p:?}");
        }
        let p = binding_problems(&[lr("m::other_fn", 3)], &[br("m::other_fn", 3, "SOURCE", "FILE[t/x.rs] TEST[the_test] x")], &files, &|_| None);
        assert!(p.iter().any(|x| x.contains("never mentions `other_fn`")), "{p:?}");
    }
    #[test]
    fn assumed_rows_are_allowed_and_counted() {
        let loops = [lr("a", 1), lr("b", 2), lr("c", 3)];
        let b = [br("a", 1, "SOURCE", "FILE[t/x.rs] TEST[the_test] a"), br("b", 2, "ASSUMED", "nothing checks this one at all"), br("c", 3, "ASSUMED", "nothing checks this one at all")];
        assert_eq!(binding_counts(&loops, &b), (1, 0, 0, 2));
    }
}

#[cfg(test)]
mod assumed_tests {
    use super::*;
    fn row(ev: &str) -> CalleeRow {
        CalleeRow { scope: Some("k".into()), callee: "<M as PhysMem>::write".into(), cost: 7, expr: "7".into(), evidence: ev.into() }
    }
    fn tree(extra: &str) -> Vec<(String, String)> {
        vec![("boot/a.rs".into(), format!("// c\nimpl PhysMem for Win {{\n}}\n{extra}")), ("boot/b.rs".into(), "impl PhysMem for Ram {\n}\n".into())]
    }
    const EV: &str = "ASSUMED (not counted) TRAIT[PhysMem] IMPLS[boot/a.rs:2 Win; boot/b.rs:1 Ram] basis";
    #[test]
    fn a_complete_assumed_list_passes_and_counts() {
        assert_eq!(assumed_problems(&[row(EV)], &tree("")), Vec::<String>::new());
        assert_eq!(assumed_counts(&[row(EV), row("a real cost with enough characters to pass")]), (1, 2));
        assert_eq!(assumed_counts(&[row(EV), row(EV)]), (2, 2), "the same two implementors listed by two rows are two implementors");
    }
    /// **A `titan/*` implementor nobody listed is convicted BY NAME (R5).** A scratch tree with a listed implementor under `crates/` and an unlisted one under `titan/`: the scan sees the titan file, and the row that
    /// lists only the first is refused naming the second and its path. Planted fault `plant_wcet_titan_unscanned` (the old roots) makes the scan miss the file and this RED.
    #[test]
    fn an_unlisted_titan_iommu_implementor_is_convicted_by_name() {
        let root = std::env::temp_dir().join(format!("wcetan_titan_scan_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (rel, text) in [("crates/gate/src/lib.rs", "impl IoMmu for Listed {\n}\n"), ("titan/kiommu/src/newdrv.rs", "impl IoMmu for Unlisted {\n}\n")] {
            let p = root.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, text).unwrap();
        }
        let tree = assumed_scan_tree(&root);
        let r = CalleeRow { scope: Some("k".into()), callee: "<dyn IoMmu as IoMmu>::create_space".into(), cost: 7, expr: "7".into(), evidence: "ASSUMED (not counted) TRAIT[IoMmu] IMPLS[crates/gate/src/lib.rs Listed] basis".into() };
        let p = assumed_problems(&[r], &tree);
        let _ = std::fs::remove_dir_all(&root);
        assert!(p.iter().any(|x| x.contains("Unlisted") && x.contains("titan/kiommu/src/newdrv.rs") && x.contains("uncosted implementor")), "the titan implementor is convicted by name: {p:?}");
        assert!(!p.iter().any(|x| x.contains("Listed") && !x.contains("Unlisted")), "the listed one is not: {p:?}");
    }
    #[test]
    fn a_new_unlisted_implementor_is_convicted() {
        let p = assumed_problems(&[row(EV)], &tree("impl PhysMem for Sneaky {\n}\n"));
        assert!(p.iter().any(|x| x.contains("Sneaky") && x.contains("uncosted implementor")), "{p:?}");
        let p = assumed_problems(&[row(FREE)], &tree("impl PhysMem for Sneaky {\n}\n"));
        assert!(p.iter().any(|x| x.contains("Sneaky") && x.contains("uncosted implementor")), "line-free cells too: {p:?}");
        let bare = assumed_problems(&[row("ASSUMED but no lists at all here")], &tree(""));
        assert!(bare.iter().any(|x| x.contains("carries no TRAIT")), "{bare:?}");
    }

    // WCET-IMPL-PIN-1 (2026-11-19): the implementor is pinned by SYMBOL, never by line.
    const FREE: &str = "ASSUMED (not counted) TRAIT[PhysMem] IMPLS[boot/a.rs Win; boot/b.rs Ram] basis";

    #[test]
    fn a_line_free_cell_passes_and_counts_like_the_legacy_one() {
        assert_eq!(assumed_problems(&[row(FREE)], &tree("")), Vec::<String>::new());
        assert_eq!(assumed_counts(&[row(FREE)]), (1, 2));
        assert_eq!(assumed_counts(&[row(FREE), row(EV)]), (2, 2), "`boot/a.rs:2 Win` and `boot/a.rs Win` are ONE implementor: the strength number does not move");
    }

    #[test]
    fn a_removed_impl_fails_and_names_the_missing_implementor() {
        let gone = vec![("boot/a.rs".to_string(), "// c\nstruct Win;\n".to_string()), ("boot/b.rs".to_string(), "impl PhysMem for Ram {\n}\n".to_string())];
        for ev in [FREE, EV] {
            let p = assumed_problems(&[row(ev)], &gone);
            assert!(p.iter().any(|x| x.contains("`impl PhysMem for Win` is not in boot/a.rs")), "{p:?}");
        }
        let moved = vec![("boot/b.rs".to_string(), "impl PhysMem for Ram {\n}\n".to_string())];
        assert!(assumed_problems(&[row(FREE)], &moved).iter().any(|x| x.contains("boot/a.rs (listed for `impl PhysMem for Win`) does not exist")));
    }

    /// THE CTX-FPU-1 REGRESSION, as a test: ten lines inserted above a listed `impl` used to fail `check` ("boot/a.rs:2 is `...`, not `impl ..`").
    #[test]
    fn ten_lines_inserted_above_an_impl_do_not_fail() {
        let pad: String = (0..10).map(|i| format!("// inserted line {i}\n")).collect();
        let shifted = vec![("boot/a.rs".to_string(), format!("// c\n{pad}impl PhysMem for Win {{\n}}\n")), ("boot/b.rs".to_string(), format!("{pad}impl PhysMem for Ram {{\n}}\n"))];
        assert_eq!(assumed_problems(&[row(FREE)], &shifted), Vec::<String>::new(), "line-free cell");
        assert_eq!(assumed_problems(&[row(EV)], &shifted), Vec::<String>::new(), "legacy cell: its stale :line is ignored");
    }

    #[test]
    fn a_legacy_line_is_ignored_and_generics_are_stripped() {
        assert_eq!(impl_item_key("boot/a.rs:2 Win"), Some(("boot/a.rs".into(), "Win".into())));
        assert_eq!(impl_item_key("boot/a.rs Win"), Some(("boot/a.rs".into(), "Win".into())));
        assert_eq!(impl_item_key("boot/a.rs RegionWindow<'_>"), Some(("boot/a.rs".into(), "RegionWindow".into())));
        assert_eq!(impl_item_key("Win"), None);
        let wrong = EV.replace("boot/a.rs:2 Win", "boot/a.rs:999 Win");
        assert_eq!(assumed_problems(&[row(&wrong)], &tree("")), Vec::<String>::new());
    }
}

#[cfg(test)]
mod dyn_dispatch_tests {
    use super::*;
    const SRC: &str = "impl<M: PhysMem> UserMem for UserSpace<'_, M> {
}
";
    fn row(expr: &str) -> CalleeRow {
        CalleeRow { scope: Some("k".into()), callee: "<dyn gate::UserMem as UserMem>::write".into(), cost: 0, expr: expr.into(), evidence: "e".repeat(30) }
    }
    #[test]
    fn a_dyn_row_naming_the_only_implementor_passes_and_a_new_uncosted_implementor_convicts() {
        let src = |_: &str| vec![SRC.to_string()];
        let ok = row("@k::userwalk::<UserSpace<M> as UserMem>::write");
        assert_eq!(trait_dispatch_problems(&[ok.clone()], &src), Vec::<String>::new());
        let with_new = |_: &str| vec![format!("{SRC}impl UserMem for Sneaky {{
}}
")];
        let p = trait_dispatch_problems(&[ok], &with_new);
        assert!(p.iter().any(|x| x.contains("impl UserMem for Sneaky")), "an uncosted implementor of a dyn trait must convict: {p:?}");
    }
}

#[cfg(test)]
mod dyn_sub_dispatch_tests {
    use super::*;
    // `Wrapper` implements `Mem` (the super trait) but NOT `Leaf`: it can never sit behind a `dyn Leaf`.
    const SRC: &str = "impl Leaf for LeafA {
}
impl Mem for LeafA {
}
impl Mem for Wrapper {
}
";
    fn row(expr: &str) -> CalleeRow {
        CalleeRow { scope: Some("k".into()), callee: "<dyn Leaf as Mem>::tables".into(), cost: 0, expr: expr.into(), evidence: "e".repeat(30) }
    }
    /// **A `<dyn Sub as Super>` call scans the implementors of `Sub`** (WCET-LEAFMEM-1). Convicted by `plant_wcet_dyn_sub_as_super` (the scan uses `Super`, so the wrapper is demanded).
    #[test]
    fn a_dyn_sub_row_needs_only_the_implementors_of_the_sub_trait() {
        let src = |_: &str| vec![SRC.to_string()];
        let ok = row("@k::m::<LeafA as Mem>::tables");
        assert_eq!(trait_dispatch_problems(&[ok], &src), Vec::<String>::new(), "the wrapper implements only the super trait and is not behind the trait object");
    }
    /// A NEW implementor of the SUB trait that the row does not cost is refused by name (the seal: a wrapper given `impl Leaf` is convicted), and a row naming a type with no `impl Leaf` is refused.
    #[test]
    fn a_new_sub_implementor_and_a_phantom_row_are_refused_by_name() {
        let ok = row("@k::m::<LeafA as Mem>::tables");
        let sealed_open = |_: &str| vec![format!("{SRC}impl Leaf for Wrapper {{
}}
")];
        let p = trait_dispatch_problems(&[ok.clone()], &sealed_open);
        assert!(p.iter().any(|x| x.contains("impl Leaf for Wrapper")), "a wrapper made a Leaf must convict: {p:?}");
        let phantom = row("max(@k::m::<LeafA as Mem>::tables, @k::m::<Wrapper as Mem>::tables)");
        let src = |_: &str| vec![SRC.to_string()];
        let p = trait_dispatch_problems(&[phantom], &src);
        assert!(p.iter().any(|x| x.contains("has no `impl Leaf for Wrapper`")), "a row naming a non-Leaf type must convict: {p:?}");
    }
}

#[cfg(test)]
mod orphan_row_tests {
    use super::*;
    fn lr(k: &str) -> LoopRow {
        LoopRow { krate: k.into(), func: "f".into(), header: 3, max_iters: 8, expr: "8".into(), evidence: "e".repeat(30) }
    }
    #[test]
    fn a_loop_row_keyed_to_a_crate_that_was_not_analysed_is_an_orphan() {
        let analysed = vec!["synthyrion_ring".to_string(), "microkernel".to_string()];
        assert!(orphan_loop_rows(&analysed, &[lr("synthyrion_ring"), lr("microkernel")]).is_empty());
        let p = orphan_loop_rows(&analysed, &[lr("synthyrion_ring"), lr("synthyrion_rng")]);
        assert!(p.len() == 1 && p[0].contains("synthyrion_rng"), "{p:?}");
    }
}

#[cfg(test)]
mod dispatch_cross_crate_tests {
    use super::*;
    const IN_M: &str = "impl RingMem for MemRef<'_> {
}
impl RingMem for Direct<'_> {
}
";
    fn row(expr: &str) -> CalleeRow {
        CalleeRow { scope: Some("k".into()), callee: "<M as RingMem>::write".into(), cost: 0, expr: expr.into(), evidence: "e".repeat(30) }
    }
    /// The implementors live in crate `m` (and in the tree-wide key), not in the row's scope crate `k`.
    fn tree(key: &str) -> Vec<String> {
        match key {
            "m" | "*" => vec![IN_M.to_string()],
            _ => Vec::new(),
        }
    }
    #[test]
    fn a_row_in_one_crate_for_implementors_in_another_is_accepted() {
        let both = row("max(@m::ring::<MemRef as RingMem>::write, @m::ring::<Direct as RingMem>::write)");
        assert_eq!(trait_dispatch_problems(&[both], &tree), Vec::<String>::new());
    }
    #[test]
    fn an_implementor_in_a_crate_the_row_does_not_name_convicts_the_row() {
        let both = row("max(@m::ring::<MemRef as RingMem>::write, @m::ring::<Direct as RingMem>::write)");
        let third = |key: &str| {
            let mut v = tree(key);
            if key == "*" || key == "z" {
                v.push("impl RingMem for Sneaky {
}
".to_string());
            }
            v
        };
        let p = trait_dispatch_problems(&[both], &third);
        assert!(p.iter().any(|x| x.contains("impl RingMem for Sneaky")), "{p:?}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A counted loop in real rustc MIR shape: bb1 is the header, bb2 the body that jumps back.
    const LOOPER: &str = r#"
fn looper(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: bool;

bb0: {
    _0 = const 0_u32;
    goto -> bb1;
}

bb1: {
    _2 = Lt(copy _0, copy _1);
    switchInt(move _2) -> [0: bb3, otherwise: bb2];
}

bb2: {
    _0 = Add(copy _0, const 1_u32);
    goto -> bb1;
}

bb3: {
    return;
}
}
"#;

    const CALLER: &str = r#"
fn caller(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::external_thing(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    const RECURSE: &str = r#"
fn rec(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = rec(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    const STRAIGHT: &str = r#"
fn straight(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = Add(copy _1, const 1_u32);
    return;
}
}
"#;

    fn named(src: &str) -> Vec<(String, Cfg)> {
        synthyrion_vmir::parse(src).into_iter().map(|c| (c.name.clone(), c)).collect()
    }
    fn loops(rows: &[(&str, u32, u64)]) -> Vec<LoopRow> {
        rows.iter().map(|(f, h, n)| LoopRow { krate: "t".into(), func: f.to_string(), header: *h, max_iters: *n, expr: n.to_string(), evidence: "a bound proved by the test fixture's counter".into() }).collect()
    }
    fn get(a: &Analysis, f: &str) -> Bound {
        a.functions.get(f).unwrap_or_else(|| panic!("no function {f}")).bound.clone()
    }

    /// Two impl bodies of one method name whose loops sit at DIFFERENT blocks: `<A as Default>::default` loops at bb1, `<B as Default>::default` at bb2.
    const TWO_IMPLS: &str = r#"
fn imp::<A as Default>::default(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: bool;

bb0: {
    _0 = const 0_u32;
    goto -> bb1;
}

bb1: {
    _2 = Lt(copy _0, copy _1);
    switchInt(move _2) -> [0: bb3, otherwise: bb2];
}

bb2: {
    _0 = Add(copy _0, const 1_u32);
    goto -> bb1;
}

bb3: {
    return;
}
}

fn imp::<B as Default>::default(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: bool;

bb0: {
    _0 = const 0_u32;
    goto -> bb2;
}

bb1: {
    return;
}

bb2: {
    _2 = Lt(copy _0, copy _1);
    switchInt(move _2) -> [0: bb1, otherwise: bb3];
}

bb3: {
    _0 = Add(copy _0, const 1_u32);
    goto -> bb2;
}
}
"#;

    fn typed_wanted() -> BTreeSet<String> {
        ["imp::<A as Default>::default", "imp::<B as Default>::default"].iter().map(|s| s.to_string()).collect()
    }

    /// **DERIVED-ROW-KEY-1 (loop rows follow the typed body).** A loop row keyed by the untyped name `default` names ONE block; the two impls loop at bb1 and bb2. With a row for each block each typed body takes
    /// only the row whose block is a loop header OF ITS OWN body, and both are bounded.
    #[test]
    fn typed_bodies_take_only_the_loop_row_whose_block_is_their_own_header() {
        let t = Tables { loops: loops(&[("imp::default", 1, 5), ("imp::default", 2, 9)]), ..Tables::default() };
        let a = analyse_crate_typed("t", &named(TWO_IMPLS), &t, &typed_wanted());
        assert!(a.typed_loop_problems.is_empty(), "{:?}", a.typed_loop_problems);
        for k in typed_wanted() {
            let r = a.typed.get(&k).unwrap_or_else(|| panic!("no typed report for {k}"));
            assert!(matches!(r.bound, Bound::Cycles(_)), "{k}: {:?}", r.bound);
        }
    }

    /// **PLANT: a copied loop row that names a block which is not a loop header of the typed body is REFUSED by name, never applied silently.** Only a bb1 row exists, so `<B as Default>::default` (loop at bb2) has a
    /// loop header without a row: refused as `TYPED BODY LOOP ROW MISMATCH: imp::<B as Default>::default bb2`, and its report stays Unbounded (the bb1 row is not applied to it).
    #[test]
    fn plant_a_loop_row_for_another_impls_block_is_refused_by_name() {
        let t = Tables { loops: loops(&[("imp::default", 1, 5)]), ..Tables::default() };
        let a = analyse_crate_typed("t", &named(TWO_IMPLS), &t, &typed_wanted());
        assert!(a.typed_loop_problems.iter().any(|p| p.starts_with("TYPED BODY LOOP ROW MISMATCH: imp::<B as Default>::default bb2")), "{:?}", a.typed_loop_problems);
        assert!(!a.typed_loop_problems.iter().any(|p| p.contains("imp::<A as Default>::default")), "the correctly-rowed body was refused: {:?}", a.typed_loop_problems);
        let b = a.typed.get("imp::<B as Default>::default").expect("typed report for B");
        assert!(matches!(b.bound, Bound::Unbounded(_)), "a row for another body's block was applied to B: {:?}", b.bound);
    }

    /// Two sibling impls of one method, each passing its OWN closure (different costs) to an in-crate function that runs its caller's closure. The closure bodies of both share one untyped name
    /// (`imp::run::{closure#0}`), so only the raw names tell whose closure is whose.
    const TWO_CLOSURE_IMPLS: &str = r#"
fn update(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = <impl FnOnce(&mut u32) -> R as FnOnce<(&mut u32,)>>::call_once(move _1, copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn imp::<A as Run>::run(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = update::<{closure@src/a.rs:3:5: 3:8}, u32>(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn imp::<A as Run>::run::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::ext_a(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn imp::<B as Run>::run(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = update::<{closure@src/b.rs:7:5: 7:8}, u32>(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn imp::<B as Run>::run::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::ext_b(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    fn ext_ab_costs(a: u64, b: u64) -> Tables {
        let row = |c: &str, n: u64| CalleeRow { scope: None, callee: c.into(), cost: n, expr: n.to_string(), evidence: "fixture: declared by the test itself".into() };
        Tables { collections: Vec::new(), loops: Vec::new(), callees: vec![row("other_crate::ext_a", a), row("other_crate::ext_b", b)] }
    }

    /// **DERIVED-ROW-KEY-1: a typed body owns ITS closures.** The closures a function passes are found by the owner's name; a typed body analysed under a mangled name used to lose them (`F29-MAP` tree: 31
    /// synthyrion_vmm functions Unbounded, `map_frame` back to PENDING). Each sibling impl gets its own closure: A's bound carries ext_a (1,000), B's carries ext_b (2,000), never the sibling's, and each equals the
    /// bound the ordinary analysis gives the same function when the two impls are NOT siblings (A alone, B alone).
    #[test]
    fn a_typed_body_owns_its_own_closure_and_never_a_siblings() {
        let t = ext_ab_costs(1_000, 2_000);
        let want: BTreeSet<String> = ["imp::<A as Run>::run".to_string(), "imp::<B as Run>::run".to_string()].into_iter().collect();
        let a = analyse_crate_typed("t", &named(TWO_CLOSURE_IMPLS), &t, &want);
        let (Some(ra), Some(rb)) = (a.typed.get("imp::<A as Run>::run"), a.typed.get("imp::<B as Run>::run")) else { panic!("no typed reports: {:?}", a.typed.keys().collect::<Vec<_>>()) };
        let (Bound::Cycles(na), Bound::Cycles(nb)) = (ra.bound.clone(), rb.bound.clone()) else { panic!("a typed body lost its closure: A {:?} B {:?}", ra.bound, rb.bound) };
        assert!((1_000..2_000).contains(&na), "A must carry its own closure (ext_a, 1,000) and not B's: {na}");
        assert!(nb >= 2_000, "B must carry its own closure (ext_b, 2,000): {nb}");
        assert_eq!(nb - na, 1_000, "the two bodies differ by exactly the two closures' costs");
        assert!(a.typed_loop_problems.is_empty(), "{:?}", a.typed_loop_problems);
        // the real extraction names a function by a READABLE name (the map key) while the MIR header keeps `<impl at ..>`: the closures follow the readable name, not the raw header
        let mut renamed = named(TWO_CLOSURE_IMPLS);
        for (i, (_, c)) in renamed.iter_mut().enumerate() {
            c.name = format!("<impl at src/x.rs:{i}:1: {i}:9>::run");
        }
        let r = analyse_crate_typed("t", &renamed, &t, &want);
        let got: Vec<Bound> = ["imp::<A as Run>::run", "imp::<B as Run>::run"].iter().map(|k| r.typed.get(*k).unwrap_or_else(|| panic!("no typed report for {k}")).bound.clone()).collect();
        assert_eq!(got, vec![Bound::Cycles(na), Bound::Cycles(nb)], "a body whose MIR header is `<impl at ..>` lost its closures");
    }

    /// **PLANT (DERIVED-ROW-KEY-1): a derived row naming a type that has no such body is refused BY NAME.** `imp::<C as Default>::default` where only `<A ..>` and `<B ..>` exist: the refusal names the row, the key, the
    /// canonical spelling and the keys of the same module and method; the right keys are accepted.
    #[test]
    fn plant_a_derived_row_naming_the_wrong_type_is_refused_and_the_right_key_resolves() {
        let t = Tables { loops: loops(&[("imp::default", 1, 5), ("imp::default", 2, 9)]), ..Tables::default() };
        let mut want = typed_wanted();
        want.insert("imp::<C as Default>::default".to_string());
        let a = analyse_crate_typed("t", &named(TWO_IMPLS), &t, &want);
        let bad = derived_key_problem(&a, "t", "imp::<C as Default>::default", "imp::<C as Default>::default", &["Default::default"]).expect("a row naming a type with no body was accepted");
        assert!(bad.starts_with("DERIVED ROW KEY DOES NOT MATCH"), "{bad}");
        assert!(bad.contains("Default::default") && bad.contains("module::<Type as Trait>::method") && bad.contains("imp::<A as Default>::default") && bad.contains("imp::<B as Default>::default"), "{bad}");
        for ok in ["imp::<A as Default>::default", "imp::<B as Default>::default"] {
            assert_eq!(derived_key_problem(&a, "t", ok, ok, &["Default::default"]), None, "the correct key {ok} was refused");
        }
        // the typed bound is the body's own, not the maximum over both impls
        let ba = a.typed.get("imp::<A as Default>::default").unwrap().bound.clone();
        let bb = a.typed.get("imp::<B as Default>::default").unwrap().bound.clone();
        assert!(matches!((&ba, &bb), (Bound::Cycles(x), Bound::Cycles(y)) if x != y), "{ba:?} / {bb:?}");
    }

    /// **PLANT: two impl bodies sharing one type-qualified key make a derived row AMBIGUOUS, refused by name.**
    #[test]
    fn plant_two_bodies_under_one_typed_key_are_refused_as_ambiguous() {
        let src = TWO_IMPLS.replace("fn imp::<A as Default>::default", "fn imp::<A<u8> as Default>::default").replace("fn imp::<B as Default>::default", "fn imp::<A<u16> as Default>::default");
        let cfgs: Vec<(String, Cfg)> = synthyrion_vmir::parse(&src).into_iter().map(|c| (c.name.clone(), c)).collect();
        let t = Tables { loops: loops(&[("imp::default", 1, 5), ("imp::default", 2, 9)]), ..Tables::default() };
        let want: BTreeSet<String> = ["imp::<A as Default>::default".to_string()].into_iter().collect();
        let a = analyse_crate_typed("t", &cfgs, &t, &want);
        let msg = derived_key_problem(&a, "t", "imp::<A as Default>::default", "imp::<A as Default>::default", &["Default::default"]);
        assert!(msg.as_deref().is_some_and(|m| m.starts_with("DERIVED ROW KEY IS AMBIGUOUS")), "{msg:?}");
    }

    /// The canonical spelling: generics and path prefixes of the type and the trait are dropped, the module prefix and the method are kept.
    #[test]
    fn the_canonical_spelling_drops_generics_and_path_prefixes() {
        for s in ["m::<RoView<M> as Deref>::deref", "m::<RoView as core::ops::Deref>::deref", "m::<RoView as Deref>::deref", "m::<a::b::RoView<'_, M> as core::ops::Deref>::deref"] {
            assert_eq!(normalise_typed(s), "m::<RoView as Deref>::deref", "{s}");
        }
    }

    #[test]
    fn straight_line_code_is_bounded() {
        let a = analyse_crate("t", &named(STRAIGHT), &Tables::default());
        assert!(matches!(get(&a, "straight"), Bound::Cycles(n) if n > 0), "{:?}", get(&a, "straight"));
    }

    /// **PLANT: an unbounded loop must be refused.** Without a declared bound the analyser says Unbounded, naming the loop.
    #[test]
    fn plant_unbounded_loop_is_refused() {
        let a = analyse_crate("t", &named(LOOPER), &Tables::default());
        match get(&a, "looper") {
            Bound::Unbounded(Reason::UnboundedLoop { blocks }) => assert!(!blocks.is_empty()),
            other => panic!("an unbounded loop was not refused: {other:?}"),
        }
        assert_eq!(a.functions["looper"].loops, vec![1], "the loop header is bb1");
    }

    /// The same loop, WITH a declared bound: bounded, and the bound grows with the declaration (a bound that ignored the row could not).
    #[test]
    fn declared_loop_bound_is_used_and_monotone() {
        let t = |n| Tables { collections: Vec::new(), loops: loops(&[("looper", 1, n)]), callees: Vec::new() };
        let (a10, a20) = (analyse_crate("t", &named(LOOPER), &t(10)), analyse_crate("t", &named(LOOPER), &t(20)));
        let (Bound::Cycles(c10), Bound::Cycles(c20)) = (get(&a10, "looper"), get(&a20, "looper")) else { panic!("a declared loop must be bounded") };
        assert!(c20 > c10, "{c20} should exceed {c10}: the declared iteration count is not reaching the bound");
    }


    fn two_calls(first: &str, second: &str) -> String {
        format!("\nfn both(_1: u32) -> u32 {{\ndebug n => _1;\nlet mut _0: u32;\n\nbb0: {{\n    _0 = {first}(copy _1) -> [return: bb1, unwind continue];\n}}\n\nbb1: {{\n    _0 = {second}(copy _1) -> [return: bb2, unwind continue];\n}}\n\nbb2: {{\n    return;\n}}\n}}\n")
    }
    fn widget_row() -> Tables {
        Tables { collections: Vec::new(), loops: Vec::new(), callees: vec![CalleeRow { scope: None, callee: "Widget::go".into(), cost: 7, expr: "7".into(), evidence: "fixture: crate a's Widget::go".into() }] }
    }

    /// **SOUNDNESS of dropping the crate prefix.** A row for `Widget::go` costs the qualified AND the trimmed spelling of one crate's call (rustc flips between them) ...
    #[test]
    fn crate_prefix_spellings_of_one_type_share_one_row() {
        for src in [two_calls("synthyrion_a::Widget::go", "synthyrion_a::Widget::go"), two_calls("Widget::go", "synthyrion_a::Widget::go")] {
            let a = analyse_crate("t", &named(&src), &widget_row());
            assert!(matches!(get(&a, "both"), Bound::Cycles(n) if n >= 14), "{:?}", get(&a, "both"));
        }
    }

    /// **PLANT: two crates, one `Type::method`.** `synthyrion_a::Widget::go` and `synthyrion_b::Widget::go` are different functions; a row must not cost either of them by collapsing the names: both stay uncosted and
    /// the caller stays Unbounded, naming the ambiguity.
    #[test]
    fn plant_two_crates_same_type_method_stay_unbounded() {
        let a = analyse_crate("t", &named(&two_calls("synthyrion_a::Widget::go", "synthyrion_b::Widget::go")), &widget_row());
        match get(&a, "both") {
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) => assert!(callee.contains("ambiguous crate prefix"), "{callee}"),
            other => panic!("an ambiguous Type::method was costed: {other:?}"),
        }
    }
    #[test]
    fn external_call_is_refused_until_costed() {
        let a = analyse_crate("t", &named(CALLER), &Tables::default());
        assert!(matches!(get(&a, "caller"), Bound::Unbounded(Reason::UncostedCall { .. })));
        let t = Tables { collections: Vec::new(), loops: Vec::new(), callees: vec![CalleeRow { scope: None, callee: "other_crate::external_thing".into(), cost: 50, expr: "50".into(), evidence: "fixture: declared by the test itself".into() }] };
        let a = analyse_crate("t", &named(CALLER), &t);
        let Bound::Cycles(n) = get(&a, "caller") else { panic!("a costed callee must bound the caller") };
        assert!(n >= 50, "the callee's cost must be in the caller's bound, got {n}");
    }

    /// `outer` has a closure body that calls an external function with no cost row. The closure is code `outer` may run, so `missing` must reach it.
    const WITH_CLOSURE: &str = r#"
fn outer(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = Add(copy _1, const 1_u32);
    return;
}
}

fn outer::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::external_thing(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    /// **A callee called from inside a closure body is reached.** `missing` once stopped at a closure (cnode_lookup, 2026-11-09: `and_then(|n| self.view(n))` hid `view` and everything under it, so `missing` listed 0
    /// rows while `check` named a root cause 6 calls deep). Planted fault `plant_wcet_missing_drops_closures` (the parent-to-closure edge is not added) -> RED.
    #[test]
    fn missing_reaches_a_callee_called_from_inside_a_closure_body() {
        let g = missing_crate("t", &named(WITH_CLOSURE), &Tables::default());
        let reach = g.reachable("outer");
        assert!(reach.contains("outer::{closure#0}"), "the closure body is not reached from its parent: {reach:?}");
        let (callees, _) = g.missing_in(&reach);
        assert!(callees.iter().any(|c| c.contains("external_thing")), "the callee inside the closure is not listed: {callees:?}");
    }

    /// **The cross-check convicts an under-reporting list.** For an entry whose table root cause is an uncosted callee, the real `missing` list contains it; a list with its edges dropped, and an empty list, do not.
    #[test]
    fn the_cross_check_convicts_a_list_that_lost_an_edge() {
        let t = Tables::default();
        let a = analyse_crate("t", &named(CALLER), &t);
        let good = missing_crate("t", &named(CALLER), &t);
        assert_eq!(cross_check_entry(&a, &good, "caller"), None, "the real list contains the table's root cause");
        let mut dropped = good.clone();
        dropped.edges.clear();
        dropped.callees.clear();
        assert!(cross_check_entry(&a, &dropped, "caller").is_some(), "an empty list passed the cross-check");
        // a dropped EDGE is visible when the root cause sits in a callee, not in the entry itself: with its edges cleared the closure case reaches only the entry
        let mut cl = missing_crate("t", &named(WITH_CLOSURE), &t);
        assert_eq!(cl.reachable("outer").len(), 2, "the entry and its closure body");
        cl.edges.clear();
        assert_eq!(cl.reachable("outer").len(), 1, "no edge, nothing reached");
    }

    /// `user` calls a once-combinator with a closure, but the crate owns NO closure body for it: the closure ordinal cannot be resolved, so the analysis refuses the call.
    const ORDINAL_REFUSED: &str = r#"
fn user(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = core::option::Option::<u32>::and_then::<u32, {closure@src/x.rs:3:5: 3:8}>(copy _1, move _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    /// **A refusal no row can close is still listed, and the cross-check agrees with the table.** The table names `and_then (N closure position(s) seen but M closure body(ies) owned ...)`
    /// as its root cause (schedule_2tier, 2026-11-09); `missing` once listed nothing for it, which `--cross-check` convicted on the real tree.
    #[test]
    fn an_unresolvable_closure_ordinal_is_listed_and_agrees_with_the_table() {
        let t = Tables::default();
        let a = analyse_crate("t", &named(ORDINAL_REFUSED), &t);
        let g = missing_crate("t", &named(ORDINAL_REFUSED), &t);
        let (callees, _) = g.missing_in(&g.reachable("user"));
        assert!(callees.iter().any(|c| c.contains("closure position(s) seen")), "the refusal is not listed: {callees:?}");
        assert_eq!(cross_check_entry(&a, &g, "user"), None, "the list must contain the table's root cause: {}", root_cause(&a, "user"));
    }

    /// `update` runs a closure its CALLER passes (an `FnOnce` parameter); `user` passes it a closure literal whose body calls an external function; `forwarder` passes its own parameter on;
    /// `holder` calls a closure value it holds.
    const CALLER_CLOSURE: &str = r#"
fn update(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = <impl FnOnce(&mut u32) -> R as FnOnce<(&mut u32,)>>::call_once(move _1, copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn user(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = update::<{closure@src/x.rs:3:5: 3:8}, u32>(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn user::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::external_thing(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn forwarder(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = update::<F, u32>(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn holder(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = <{closure@src/x.rs:9:5: 9:8} as FnOnce<(u32,)>>::call_once(move _1, copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn holder::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = other_crate::external_thing(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"#;

    /// The same `update`, with a loop around the call of its caller's closure.
    const CALLER_CLOSURE_LOOP: &str = r#"
fn update(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    goto -> bb1;
}

bb1: {
    switchInt(copy _1) -> [0: bb3, otherwise: bb2];
}

bb2: {
    _0 = <impl FnOnce(&mut u32) -> R as FnOnce<(&mut u32,)>>::call_once(move _1, copy _1) -> [return: bb1, unwind continue];
}

bb3: {
    return;
}
}

fn user(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = update::<{closure@src/x.rs:3:5: 3:8}, u32>(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}

fn user::{closure#0}(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = Add(copy _1, const 1_u32);
    return;
}
}
"#;

    fn external_thing_costs(n: u64) -> Tables {
        Tables {
            collections: Vec::new(),
            loops: vec![LoopRow { krate: "t".into(), func: "update".into(), header: 1, max_iters: 4, expr: "4".into(), evidence: "fixture".into() }],
            callees: vec![CalleeRow { scope: None, callee: "other_crate::external_thing".into(), cost: n, expr: n.to_string(), evidence: "fixture: declared by the test itself".into() }],
        }
    }

    /// **THE CALLER'S CLOSURE IS CHARGED AT THE CALLER.** `update` runs a closure its caller passes; its own bound cannot contain that closure. `user` passes a closure costing 5,000: the 5,000 must be
    /// in `user`'s bound, and a costlier closure must give a larger bound (a bound that ignored the closure could not move). Planted fault `plant_wcet_caller_closure_free` (the closure is never
    /// charged) -> RED.
    #[test]
    fn a_closure_passed_to_an_in_crate_function_is_charged_at_the_caller() {
        let a = analyse_crate("t", &named(CALLER_CLOSURE), &external_thing_costs(5_000));
        let Bound::Cycles(n) = get(&a, "user") else { panic!("user must be bounded: {}", root_cause(&a, "user")) };
        assert!(n >= 5_000, "the closure user passes costs 5,000 and must be in user's bound, got {n}");
        let b = analyse_crate("t", &named(CALLER_CLOSURE), &external_thing_costs(9_000));
        let Bound::Cycles(m) = get(&b, "user") else { panic!("user must be bounded") };
        assert_eq!(m - n, 4_000, "the bound moves with the closure's cost, once per parameter-call site (one site)");
        let Bound::Cycles(u) = get(&a, "update") else { panic!("update itself is bounded (without its caller's closure)") };
        assert!(u < 5_000, "update's own bound does not contain any caller's closure");
        assert!(a.caller_closure_takers.contains("update") && !a.caller_closure_takers.contains("user"), "update is recorded as running its caller's closure: {:?}", a.caller_closure_takers);
    }

    /// **What cannot be named is refused.** A caller that forwards its own parameter passes code the analysis cannot name: Unbounded. An entry row that names a function running its caller's closure is
    /// a problem (its bound lacks the closure). A closure body that is itself Unbounded makes its caller Unbounded, and `missing` lists what is missing inside it.
    #[test]
    fn a_forwarded_parameter_an_entry_and_an_unbounded_closure_are_refused() {
        let t = external_thing_costs(5_000);
        let a = analyse_crate("t", &named(CALLER_CLOSURE), &t);
        assert!(matches!(get(&a, "forwarder"), Bound::Unbounded(_)), "forwarder passes no closure literal and must be refused");
        assert!(root_cause(&a, "forwarder").contains("closure literal"), "the refusal says why: {}", root_cause(&a, "forwarder"));
        let entry = EntryRow { name: "e".into(), krate: "t".into(), func: "update".into(), bounded: true, reference: false, note: "fixture".into() };
        assert!(verdict(&a, &t, &[entry]).iter().any(|p| p.contains("runs a closure its caller passes")), "an entry that runs its caller's closure is convicted");
        let none = Tables::default();
        let b = analyse_crate("t", &named(CALLER_CLOSURE), &none);
        assert!(matches!(get(&b, "user"), Bound::Unbounded(_)), "an unbounded closure makes its caller unbounded");
        let g = missing_crate("t", &named(CALLER_CLOSURE), &none);
        let (callees, _) = g.missing_in(&g.reachable("user"));
        assert!(callees.iter().any(|c| c.contains("external_thing")), "missing lists the callee inside the passed closure: {callees:?}");
    }

    /// **A loop around the parameter call is refused.** An `FnOnce` that is also `Copy` may be run once per iteration, and the analysis counts each call site once: with a loop in the function that
    /// runs its caller's closure, the caller is Unbounded even though the loop itself has a bound row.
    #[test]
    fn a_loop_in_the_function_that_runs_its_callers_closure_is_refused() {
        let a = analyse_crate("t", &named(CALLER_CLOSURE_LOOP), &external_thing_costs(5_000));
        assert!(matches!(get(&a, "user"), Bound::Unbounded(_)), "user must be refused: {:?}", get(&a, "user"));
        assert!(root_cause(&a, "user").contains("has a loop"), "the refusal says why: {}", root_cause(&a, "user"));
        assert!(a.caller_closure_takers.contains("update"));
    }

    /// **A call of a closure value the function holds costs that closure's body.** `holder` calls its own closure, whose body costs 5,000.
    #[test]
    fn a_call_of_a_held_closure_costs_the_closure_body() {
        let a = analyse_crate("t", &named(CALLER_CLOSURE), &external_thing_costs(5_000));
        let Bound::Cycles(n) = get(&a, "holder") else { panic!("holder must be bounded: {}", root_cause(&a, "holder")) };
        assert!(n >= 5_000, "the closure body must be in holder's bound, got {n}");
        let b = analyse_crate("t", &named(CALLER_CLOSURE), &Tables::default());
        assert!(matches!(get(&b, "holder"), Bound::Unbounded(_)), "with the closure body uncosted, holder is unbounded");
    }

    /// `outer` calls the in-crate `looper` (a loop with no bound row) and then an external function with no cost row.
    const OUTER: &str = r#"
fn outer(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = looper(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    _0 = other_crate::external_thing(copy _1) -> [return: bb2, unwind continue];
}

bb2: {
    return;
}
}
"#;

    fn outer_and_looper() -> Vec<(String, Cfg)> {
        let mut v = named(LOOPER);
        v.extend(named(OUTER));
        v
    }

    /// **`missing` lists a callee with no cost row, and does NOT list one that has a row.** Planted fault `plant_wcet_missing_lists_costed` (a costed callee is listed as missing too) -> RED.
    #[test]
    fn missing_lists_an_uncosted_callee_and_not_a_costed_one() {
        let g = missing_crate("t", &named(CALLER), &Tables::default());
        assert_eq!(g.callees.get("caller").map(|s| s.iter().cloned().collect::<Vec<_>>()), Some(vec!["other_crate::external_thing".to_string()]));
        let t = Tables { collections: Vec::new(), loops: Vec::new(), callees: vec![CalleeRow { scope: None, callee: "other_crate::external_thing".into(), cost: 50, expr: "50".into(), evidence: "fixture: the external callee, costed".into() }] };
        let g = missing_crate("t", &named(CALLER), &t);
        assert!(g.callees.is_empty(), "a callee with a cost row was listed as missing: {:?}", g.callees);
    }

    /// **`missing` lists a loop with no bound row, and does NOT list one that has a row.** Planted fault `plant_wcet_missing_skips_loops` (the missing loops are not listed) -> RED.
    #[test]
    fn missing_lists_a_loop_without_a_bound_and_not_one_with_it() {
        let g = missing_crate("t", &named(LOOPER), &Tables::default());
        assert_eq!(g.loops.get("looper").map(|s| s.iter().copied().collect::<Vec<_>>()), Some(vec![1]), "the loop header is bb1");
        let t = Tables { collections: Vec::new(), loops: loops(&[("looper", 1, 10)]), callees: Vec::new() };
        let g = missing_crate("t", &named(LOOPER), &t);
        assert!(g.loops.is_empty(), "a loop with a bound row was listed as missing: {:?}", g.loops);
    }

    /// **`missing` sees past the first refusal and follows the call graph**, and the provisional costs never leak into the normal analysis: `outer` reaches `looper`, the whole reachable set shows ONE missing
    /// callee row and ONE missing loop row, and `analyse_crate` of the same functions still refuses `outer`.
    #[test]
    fn missing_walks_the_call_graph_and_does_not_change_the_analysis() {
        let cfgs = outer_and_looper();
        let g = missing_crate("t", &cfgs, &Tables::default());
        assert!(g.edges.get("outer").is_some_and(|e| e.contains("looper")), "{:?}", g.edges);
        let reach = g.reachable("outer");
        assert!(reach.contains("outer") && reach.contains("looper") && reach.len() == 2, "{reach:?}");
        let (c, l) = g.missing_in(&reach);
        assert_eq!(c.len(), 1, "{c:?}");
        assert_eq!(l.len(), 1, "{l:?}");
        // a function the entry does not reach is not counted for it
        assert_eq!(g.missing_in(&g.reachable("looper")).0.len(), 0, "looper alone calls nothing external");
        let a = analyse_crate("t", &cfgs, &Tables::default());
        assert!(matches!(get(&a, "outer"), Bound::Unbounded(_)), "the provisional costs leaked into the analysis: {:?}", get(&a, "outer"));
    }

    #[test]
    fn recursion_is_refused() {
        let a = analyse_crate("t", &named(RECURSE), &Tables::default());
        assert!(matches!(get(&a, "rec"), Bound::Unbounded(Reason::UncostedCall { .. })), "{:?}", get(&a, "rec"));
        assert!(root_cause(&a, "rec").contains("recursion"), "{}", root_cause(&a, "rec"));
    }

    /// A function `Widget::go` in crate `synthyrion_b`, a caller of it in crate `synthyrion_a`, and a caller of it in `synthyrion_b` itself.
    const WIDGET: &str = r#"
fn Widget::go(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = Add(copy _1, const 1_u32);
    return;
}
}
"#;

    fn ref_entry(name: &str, krate: &str, func: &str, reference: bool) -> EntryRow {
        EntryRow { name: name.into(), krate: krate.into(), func: func.into(), bounded: false, reference, note: "a note of enough length".into() }
    }

    /// **A REFERENCE row is a claim the MIR can refute.** `synthyrion_b::Widget::go` marked REFERENCE: clean when no kernel function calls it; a problem, naming the caller, when a function of ANOTHER crate calls it
    /// (the spelling rustc uses, qualified or not) and when a function reachable from a kernel entry of its OWN crate calls it. Planted fault `plant_wcet_reference_unchecked` (the check is skipped) -> RED.
    #[test]
    fn a_reference_row_is_refuted_by_a_kernel_call_to_it() {
        let t = Tables::default();
        let b_alone = analyse_crate("synthyrion_b", &named(WIDGET), &t);
        let a_clean = analyse_crate("synthyrion_a", &named(STRAIGHT), &t);
        let entries = vec![ref_entry("w", "synthyrion_b", "Widget::go", true), ref_entry("s", "synthyrion_a", "straight", false)];
        assert!(reference_problems(&[a_clean, b_alone], &entries).is_empty(), "a reference function nobody calls is clean");
        // another crate calls it, in each spelling
        for call in ["synthyrion_b::Widget::go", "Widget::go"] {
            let caller = format!("
fn kernel_entry(_1: u32) -> u32 {{
debug n => _1;
let mut _0: u32;

bb0: {{
    _0 = {call}(copy _1) -> [return: bb1, unwind continue];
}}

bb1: {{
    return;
}}
}}
");
            let a = analyse_crate("synthyrion_a", &named(&caller), &t);
            let b = analyse_crate("synthyrion_b", &named(WIDGET), &t);
            let es = vec![ref_entry("w", "synthyrion_b", "Widget::go", true), ref_entry("k", "synthyrion_a", "kernel_entry", false)];
            let p = reference_problems(&[a, b], &es);
            assert!(p.iter().any(|x| x.contains("CALLED by synthyrion_a::kernel_entry")), "{call}: {p:?}");
        }
        // the entry's own crate: a kernel entry reaches the reference function
        let mut both = named(WIDGET);
        both.extend(named("
fn top(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = Widget::go(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"));
        let b = analyse_crate("synthyrion_b", &both, &t);
        let es = vec![ref_entry("w", "synthyrion_b", "Widget::go", true), ref_entry("top", "synthyrion_b", "top", false)];
        let p = reference_problems(&[b], &es);
        assert!(p.iter().any(|x| x.contains("REACHABLE from a kernel entry of its own crate")), "{p:?}");
    }

    /// A REFERENCE entry is not judged by the bound check (an unbounded reference function is not a problem), and the table says so.
    #[test]
    fn a_reference_entry_is_not_judged_by_the_bound_and_the_table_says_reference() {
        let t = Tables::default();
        let a = analyse_crate("t", &named(LOOPER), &t);
        let e = vec![ref_entry("looper", "t", "looper", true)];
        assert!(verdict(&a, &t, &e).is_empty(), "{:?}", verdict(&a, &t, &e));
        assert!(render_table(&a, &e).contains("REFERENCE (not in the kernel closure)"));
        assert!(parse_entries("x	t	looper	REFERENCE	a note of enough length here
").unwrap()[0].reference);
    }

    #[test]
    fn verdict_convicts_stale_rows_and_wrong_status() {
        let entries = |status: bool, f: &str| vec![EntryRow { name: "e".into(), krate: "t".into(), func: f.into(), bounded: status, reference: false, note: "a note of enough length".into() }];
        // clean: a PENDING entry whose function really is unbounded, a loop row on a real header
        let t = Tables { collections: Vec::new(), loops: Vec::new(), callees: Vec::new() };
        let a = analyse_crate("t", &named(LOOPER), &t);
        assert!(verdict(&a, &t, &entries(false, "looper")).is_empty());
        // a BOUNDED entry that is not bounded
        assert!(verdict(&a, &t, &entries(true, "looper")).iter().any(|p| p.contains("registered BOUNDED but is Unbounded")));
        // a PENDING entry that now is bounded
        let b = analyse_crate("t", &named(STRAIGHT), &t);
        assert!(verdict(&b, &t, &entries(false, "straight")).iter().any(|p| p.contains("registered PENDING but is now bounded")));
        // an entry whose function is gone
        assert!(verdict(&b, &t, &entries(false, "vanished")).iter().any(|p| p.contains("does not exist")));
        // a loop row on a block that is not a header, a loop row for a function that moved, a callee row nothing calls
        let stale = Tables { collections: Vec::new(), loops: loops(&[("looper", 2, 5), ("moved", 1, 5)]), callees: vec![CalleeRow { scope: None, callee: "nobody::calls_me".into(), cost: 1, expr: "1".into(), evidence: "fixture: nothing calls this".into() }] };
        let a = analyse_crate("t", &named(LOOPER), &stale);
        let v = verdict(&a, &stale, &[]);
        assert!(v.iter().any(|p| p.contains("block 2 is not a loop header")), "{v:?}");
        assert!(v.iter().any(|p| p.contains("moved") && p.contains("no longer exists")), "{v:?}");
        assert!(stale_callees(std::slice::from_ref(&a), &stale.callees).iter().any(|p| p.contains("nobody::calls_me")), "{v:?}");
    }

    #[test]
    fn tables_reject_rows_without_evidence() {
        assert!(parse_loops("t\tf\t1\t5\tshort", &Consts::new()).is_err());
        assert!(parse_loops("t\tf\t1\t0\tan evidence long enough to pass the length check", &Consts::new()).is_err());
        assert!(parse_callees("x::y\t3\tshort", &Consts::new()).is_err());
        assert!(parse_entries("e\tt\tf\tMAYBE\ta note of enough length here").is_err());
    }

    fn coll_tables(cap: u64) -> Tables {
        Tables { collections: vec![CollRow { prints: vec!["BTreeMap<u64, Task>".into(), "Values<'_, u64, Task>".into()], cap, expr: cap.to_string(), evidence: "fixture capacity".into() }], loops: Vec::new(), callees: Vec::new() }
    }

    #[test]
    fn collection_calls_are_costed_by_the_class_of_their_method_and_the_capacity() {
        let small = coll_tables(8);
        let big = coll_tables(4096);
        let get = "alloc::collections::BTreeMap::<u64, Task>::get::<u64>";
        let (_, c8) = coll_cost(&small, get, "").expect("a lookup on a covered type is costed");
        let (_, c4096) = coll_cost(&big, get, "").expect("costed");
        assert!(c4096 > c8, "a bigger capacity must cost more, got {c4096} vs {c8}");
        assert_eq!(coll_cost(&big, "alloc::collections::BTreeMap::<u64, Task>::len", "").map(|x| x.1), Some(8));
        assert!(coll_cost(&big, "<alloc::collections::BTreeMap<u64, Task> as Index<&u64>>::index", "").is_some(), "the trait-impl spelling is the same type");
        // ALLOCATING methods are never costed: the analyser must refuse them by name
        // (`remove` / `remove_entry` left this list in RULING FRAMEWORDS-REMOVE-1: a tree removal frees and never allocates; it is costed as two descents by `a_remove_is_two_descents_of_the_stated_capacity`)
        for m in ["insert", "entry", "retain", "clear", "clone"] {
            assert!(coll_cost(&big, &format!("alloc::collections::BTreeMap::<u64, Task>::{m}"), "").is_none(), "{m} allocates or frees and must stay uncosted");
        }
        // a different map type is not covered
        assert!(coll_cost(&big, "alloc::collections::BTreeMap::<u64, Notif>::get::<u64>", "").is_none());
    }

    /// **`BTreeMap::range` is two descents and each `next()` of its iterator is one tree-height step** (F29B, PREEMPTIBLE-LONG-OPS-1; derivation at the `"range"` arm of `coll_cost`).
    /// Convicted by `plant_wcet_range_one_lookup` (range costed as ONE lookup).
    #[test]
    fn a_range_is_two_descents_and_each_next_is_one_step() {
        let mut big = coll_tables(4096);
        big.collections[0].prints.push("Range<'_, u64, Task>".into()); // the iterator type a `range` returns is named in the row, as the real EPT row names it
        let get = "alloc::collections::BTreeMap::<u64, Task>::get::<u64>";
        let rng = "alloc::collections::BTreeMap::<u64, Task>::range::<u64, RangeFrom<u64>>";
        let one = coll_cost(&big, get, "").expect("a lookup is costed").1;
        let two = coll_cost(&big, rng, "").expect("a range on a covered type is costed").1;
        assert_eq!(two, one * 2, "creating a range searches both bounds: two descents (the ceiling), not one");
        // a step of the returned iterator is its own `next`, a tree-height walk, NOT folded into the creation
        let next = coll_cost(&big, "<alloc::collections::btree_map::Range<'_, u64, Task> as Iterator>::next", "");
        assert_eq!(next.map(|x| x.1), Some(expr::btree_height(4096) * expr::KEY_STEP + 16), "one step of the range costs a tree-height walk");
    }

    /// **A `BTreeMap::remove` is costed against the map's stated capacity: two descents (the ceiling), never one, and a bigger capacity costs more** (RULING FRAMEWORDS-REMOVE-1). A `VecDeque`
    /// `remove` is not a tree removal and stays uncosted. Convicted by `plant_wcet_remove_one_lookup` (remove costed as ONE lookup).
    #[test]
    fn a_remove_is_two_descents_of_the_stated_capacity() {
        let small = coll_tables(8);
        let big = coll_tables(1_048_576);
        let get = "alloc::collections::BTreeMap::<u64, Task>::get::<u64>";
        let rem = "alloc::collections::BTreeMap::<u64, Task>::remove::<u64>";
        let one = coll_cost(&big, get, "").expect("a lookup is costed").1;
        let two = coll_cost(&big, rem, "").expect("a remove on a covered map is costed").1;
        assert_eq!(two, one * 2, "a removal searches, then steals or merges one sibling per level: two descents (the ceiling), not one");
        assert!(coll_cost(&small, rem, "").expect("costed").1 < two, "the bound follows the stated capacity: MEM_MAX_FRAMES entries cost more than 8");
        assert!(coll_cost(&big, "alloc::collections::BTreeMap::<u64, Task>::remove_entry::<u64>", "").is_some(), "remove_entry is the same operation");
        assert!(coll_cost(&big, "alloc::collections::VecDeque::<u64>::remove", "").is_none(), "a ring remove is not a tree removal");
        assert!(coll_cost(&big, "alloc::collections::BTreeMap::<u64, Task>::insert::<u64>", "").is_none(), "an insert allocates and is still never costed");
    }

    /// `MEM_MAX_FRAMES` is written `1 << 20` in the source; the capacity checker must read that spelling (and refuse what it cannot read). Convicted by `plant_wcet_shift_literal_unread`.
    #[test]
    fn a_shifted_literal_is_read_and_anything_else_is_not() {
        assert_eq!(source_literal("4096"), Some(4096));
        assert_eq!(source_literal("32_768"), Some(32768));
        assert_eq!(source_literal("1 << 20"), Some(1_048_576), "MEM_MAX_FRAMES is written as a shift");
        assert_eq!(source_literal("1<<20"), Some(1_048_576));
        assert_eq!(source_literal("1 << 64"), None, "a shift that overflows is not a value");
        assert_eq!(source_literal("2 * 1024"), None, "a product is not a spelling a capacity has");
        assert_eq!(source_literal("MAX_TASKS"), None, "another constant is not read");
    }

    #[test]
    fn a_function_scoped_fingerprint_applies_only_inside_that_function() {
        let t = Tables { collections: vec![CollRow { prints: vec!["fn=Kernel::join_vtime;BTreeMap<u64, u64>".into()], cap: 256, expr: "256".into(), evidence: "fixture capacity for the one function".into() }], loops: Vec::new(), callees: Vec::new() };
        let get = "alloc::collections::BTreeMap::<u64, u64>::get::<u64>";
        assert!(coll_cost(&t, get, "Kernel::join_vtime").is_some(), "inside the named function");
        assert!(coll_cost(&t, get, "Kernel::join_vtime::{closure#0}").is_some(), "inside its closures");
        assert!(coll_cost(&t, get, "Kernel::other").is_none(), "a same-typed map elsewhere has no capacity and must stay uncosted");
    }

    #[test]
    fn ring_growth_is_costed_only_by_a_function_scoped_row() {
        let scoped = Tables { collections: vec![CollRow { prints: vec!["fn=Kernel::run_queue_enqueue;VecDeque<u64>".into()], cap: 4096, expr: "4096".into(), evidence: "fixture: built at capacity, push refused past it".into() }], loops: Vec::new(), callees: Vec::new() };
        let blanket = Tables { collections: vec![CollRow { prints: vec!["VecDeque<u64>".into()], cap: 4096, expr: "4096".into(), evidence: "fixture: a type-wide row".into() }], loops: Vec::new(), callees: Vec::new() };
        let push = "alloc::collections::VecDeque::<u64>::push_back";
        assert_eq!(coll_cost(&scoped, push, "Kernel::run_queue_enqueue").map(|x| x.1), Some(24));
        assert!(coll_cost(&scoped, push, "Kernel::elsewhere").is_none(), "the same type in another function stays uncosted");
        assert!(coll_cost(&blanket, push, "Kernel::run_queue_enqueue").is_none(), "a type-wide row never covers a growing operation");
        let contains = "alloc::collections::VecDeque::<u64>::contains";
        let btree = "alloc::collections::BTreeMap::<u64, u64>::contains_key";
        assert!(coll_cost(&blanket, contains, "").map(|x| x.1) >= Some(4096 * 12), "a ring `contains` is a LINEAR scan of the capacity, not a tree lookup");
        let _ = btree;
    }

    #[test]
    fn method_extraction_drops_trailing_generics() {
        assert_eq!(coll_method("alloc::collections::BTreeMap::<u64, Task>::get::<u64>"), "get");
        assert_eq!(coll_method("<alloc::collections::BTreeMap<u64, Task> as Index<&u64>>::index"), "index");
        assert_eq!(coll_method("BTreeSet::<u64>::contains::<u64>"), "contains");
        assert_eq!(coll_method("alloc::collections::BTreeMap::<(u64, u64), FilePage>::remove::<(u64, u64)>"), "remove");
    }

    #[test]
    fn a_collection_row_nothing_matches_is_convicted_as_stale() {
        let t = coll_tables(8);
        let a = analyse_crate("t", &named(STRAIGHT), &t);
        assert!(stale_collections(std::slice::from_ref(&a), &t.collections).iter().any(|p| p.contains("BTreeMap<u64, Task>")));
    }

    /// **WCET-RESOLVE-MODULE-1.** A method call printed `pvtime::clear` must reach `pvtime::PartVTime::clear`, never a free function `clear` of another module that merely shares the last segment.
    #[test]
    fn a_module_method_call_is_not_resolved_to_a_free_function_of_the_same_last_name() {
        let (free, method, other) = ("clear".to_string(), "pvtime::PartVTime::clear".to_string(), "ipcx::Kernel::clear".to_string());
        let names: Vec<&String> = vec![&free, &method, &other];
        assert_eq!(resolve_internal(&names, "pvtime::clear"), vec!["pvtime::PartVTime::clear".to_string()]);
        // the spellings that already worked keep working
        assert_eq!(resolve_internal(&names, "pvtime::PartVTime::clear"), vec!["pvtime::PartVTime::clear".to_string()]);
        let only_free: Vec<&String> = vec![&free];
        assert_eq!(resolve_internal(&only_free, "cspace::linktree::clear"), vec!["clear".to_string()]);
        // a std type or a std path is never one of this crate's modules: it stays an EXTERNAL call (no in-crate function), so it needs its own row
        assert!(resolve_internal(&only_free, "Vec::clear").is_empty(), "Vec::clear is not the free function `clear`");
        assert!(resolve_internal(&only_free, "alloc::vec::clear").is_empty());
        assert!(resolve_internal(&only_free, "core::slice::clear").is_empty());
    }

    /// **WCET-RESOLVE-MODULE-1, the two cases found on main by name.** Its own test, so the plant (`plant_wcet_resolve_strip_first`, the old order) is convicted by THESE lines and not only by the
    /// `Vec::clear` case above.
    #[test]
    fn a_type_method_of_another_crate_is_never_the_free_function_of_that_name() {
        // THE TWO CASES FOUND ON MAIN (HEAP-C and IPC-INFRAME, 2026-11-11), by name: `Type::method` of ANOTHER crate must never land on a free function of this crate named `method`.
        // `Guarded::word_ok` (synthyrion_kheal, called from framemap::FMap::word_of) was costed as the free `word_ok` of cspace/caprec.rs, so `signal` was reported BOUNDED through the wrong body;
        // `TaskXCore::words` was costed as the free `words` of gate.rs. Both stay EXTERNAL (a row or a derived row costs them); with the method in this crate, the METHOD is taken.
        let (word_ok, words, tx) = ("word_ok".to_string(), "words".to_string(), "gate::TaskXCore::words".to_string());
        let frees: Vec<&String> = vec![&word_ok, &words];
        assert!(resolve_internal(&frees, "Guarded::word_ok").is_empty(), "Guarded::word_ok was resolved to the free function `word_ok`");
        assert!(resolve_internal(&frees, "synthyrion_kheal::Guarded::word_ok").is_empty(), "the crate-qualified spelling was resolved to the free function `word_ok`");
        assert!(resolve_internal(&frees, "TaskXCore::words").is_empty(), "TaskXCore::words was resolved to the free function `words`");
        let with_method: Vec<&String> = vec![&word_ok, &words, &tx];
        assert_eq!(resolve_internal(&with_method, "TaskXCore::words"), vec!["gate::TaskXCore::words".to_string()]);
        // the free function itself is still reached by its own name and through a module path
        assert_eq!(resolve_internal(&frees, "word_ok"), vec!["word_ok".to_string()]);
        assert_eq!(resolve_internal(&frees, "cspace::caprec::word_ok"), vec!["word_ok".to_string()]);
    }

    /// **An AMBIGUOUS call name is never silently resolved to ONE candidate.** Two functions that both answer `Kernel::go` are BOTH returned (the caller then takes the worst of them and refuses
    /// when either is refused); an exact name still answers exactly one.
    #[test]
    fn an_ambiguous_call_name_returns_every_candidate_never_one() {
        let (a, b, c) = ("ipcx::Kernel::go".to_string(), "objects::Kernel::go".to_string(), "vcpu::Kernel::other".to_string());
        let names: Vec<&String> = vec![&a, &b, &c];
        let mut got = resolve_internal(&names, "Kernel::go");
        got.sort();
        assert_eq!(got, vec!["ipcx::Kernel::go".to_string(), "objects::Kernel::go".to_string()], "both candidates, not the first");
        assert_eq!(resolve_internal(&names, "ipcx::Kernel::go"), vec!["ipcx::Kernel::go".to_string()], "an exact name answers one");
        assert!(resolve_internal(&names, "Kernel::missing").is_empty());
    }

    /// **WCET-RESOLVE-AMBIGUOUS-1 (fixture from SCHED-U5's `decode` collision).** Two modules each define a free `decode` (different bodies, different costs); a third module's caller calls bare `decode`.
    /// The analyser must REFUSE the caller and name BOTH candidates, never pick one. Plant (`plant_wcet_resolve_strip_first`): the old worst-of keeps the caller bounded -> this goes RED.
    #[test]
    fn a_bare_call_that_two_modules_answer_is_refused_with_both_candidates() {
        let body = |name: &str, extra: &str| format!("
fn {name}(_1: u32) -> u32 {{
debug n => _1;
let mut _0: u32;

bb0: {{
    _0 = copy _1;
{extra}    return;
}}
}}
");
        let src = format!(
            "{}{}{}",
            body("m1::decode", ""),
            body("m2::decode", "    _0 = copy _1;
    _0 = copy _1;
    _0 = copy _1;
"),
            "
fn m3::caller(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = decode(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
"
        );
        let a = analyse_crate("t", &named(&src), &Tables::default());
        match get(&a, "m3::caller") {
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) => {
                assert!(callee.contains("ambiguous call") && callee.contains("m1::decode") && callee.contains("m2::decode"), "{callee}");
            }
            other => panic!("an ambiguous bare name was resolved or costed instead of refused: {other:?}"),
        }
        assert_eq!(a.ambiguous.len(), 1, "{:?}", a.ambiguous);
        assert!(a.ambiguous[0].contains("m1::decode") && a.ambiguous[0].contains("m2::decode"));
        // an unambiguous name still resolves
        let one = format!("{}{}", body("m1::decode", ""), "
fn m3::caller(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;

bb0: {
    _0 = decode(copy _1) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
");
        let a = analyse_crate("t", &named(&one), &Tables::default());
        assert!(matches!(get(&a, "m3::caller"), Bound::Cycles(_)), "{:?}", get(&a, "m3::caller"));
        assert!(a.ambiguous.is_empty());
    }

    /// **WCET-DROP-HEAP-1.** A drop of a heap-owning local on a NORMAL path refuses the function, naming the type; the same drop on an unwind-only (cleanup) path does not; a type with a guard drop (a
    /// borrow flag) is not heap. Plant (`plant_wcet_heap_drop_free`): the drop costs one terminator -> this goes RED.
    #[test]
    fn a_normal_path_drop_of_a_heap_owning_local_refuses_the_function() {
        let heap = "
fn frees(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: alloc::vec::Vec<u32>;

bb0: {
    _0 = copy _1;
    drop(_2) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
";
        let a = analyse_crate("t", &named(heap), &Tables::default());
        match get(&a, "frees") {
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) => assert!(callee.contains("heap-owning") && callee.contains("Vec<u32>"), "{callee}"),
            other => panic!("a drop of a Vec was costed as one terminator: {other:?}"),
        }
        let guard = heap.replace("alloc::vec::Vec<u32>", "core::cell::Ref<'_, u64>").replace("fn frees", "fn guards");
        let a = analyse_crate("t", &named(&guard), &Tables::default());
        assert!(matches!(get(&a, "guards"), Bound::Cycles(_)), "a borrow-guard drop is not heap: {:?}", get(&a, "guards"));
        // the refused drop is not a callee row: the cross-check of `missing` against `check` skips it instead of reporting a false under-report
        let a2 = analyse_crate("t", &named(heap), &Tables::default());
        assert!(cross_check_entry(&a2, &Gaps::default(), "frees").is_none());
        // a drop that is reached only through an unwind edge is not on the normal path
        let cleanup = "
fn unwinds(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: alloc::vec::Vec<u32>;

bb0: {
    _0 = copy _1;
    return;
}

bb1 (cleanup): {
    drop(_2) -> [return: bb2, unwind terminate(cleanup)];
}

bb2 (cleanup): {
    resume;
}
}
";
        let a = analyse_crate("t", &named(cleanup), &Tables::default());
        assert!(matches!(get(&a, "unwinds"), Bound::Cycles(_)), "{:?}", get(&a, "unwinds"));
    }

    /// **WCET-FMUT-DROP-1.** A drop of a local whose type has a first-party `Drop` impl costs that impl: the caller's bound includes `W::drop`'s. Plant (`plant_wcet_drop_impl_free`): the terminator costs one
    /// unit -> this goes RED.
    #[test]
    fn a_drop_of_a_type_with_a_drop_impl_costs_the_impl() {
        let drop_impl = "
fn m::drop(_1: &mut W) -> () {
debug self => _1;
let mut _0: ();
let mut _2: u32;

bb0: {
    _2 = const 1_u32;
    _2 = const 2_u32;
    _2 = const 3_u32;
    _2 = const 4_u32;
    _2 = const 5_u32;
    _2 = const 6_u32;
    _2 = const 7_u32;
    _2 = const 8_u32;
    return;
}
}
";
        let caller = "
fn m::user(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: m::W<'_, 64>;

bb0: {
    _0 = copy _1;
    drop(_2) -> [return: bb1, unwind continue];
}

bb1: {
    return;
}
}
";
        let a = analyse_crate("t", &named(&format!("{drop_impl}{caller}")), &Tables::default());
        let (Bound::Cycles(imp), Bound::Cycles(user)) = (get(&a, "m::drop"), get(&a, "m::user")) else { panic!("both must be bounded: {:?} {:?}", get(&a, "m::drop"), get(&a, "m::user")) };
        assert!(user > imp, "the caller ({user}) must include the Drop impl ({imp})");
        // a type with no Drop impl in the crate stays one terminator
        let none = analyse_crate("t", &named(caller), &Tables::default());
        let Bound::Cycles(alone) = get(&none, "m::user") else { panic!("bounded") };
        assert!(user > alone + imp / 2, "with the impl {user} vs without {alone}");
        assert_eq!(user, alone + imp, "the drop block costs exactly the impl on top of the terminator");
        // the impl is found from ITS signature, so the spelling of the type at the drop site does not matter: unqualified, and wrapped in an Option (dropping the option runs the guard's impl)
        for spelling in ["W<'_, 64>", "core::option::Option<W<'_, 64>>", "Option<m::W<'_, 64>>"] {
            let c = caller.replace("m::W<'_, 64>", spelling);
            let a = analyse_crate("t", &named(&format!("{drop_impl}{c}")), &Tables::default());
            assert_eq!(get(&a, "m::user"), Bound::Cycles(user), "a drop of `{spelling}` did not cost the impl");
        }
        // a Drop impl that is itself UNBOUNDED refuses the function that drops the type, and the root cause is traced into the impl (never a number)
        let unbounded_impl = drop_impl.replace("    _2 = const 8_u32;\n    return;", "    _2 = uncosted_thing() -> [return: bb1, unwind continue];\n}\n\nbb1: {\n    return;");
        let a = analyse_crate("t", &named(&format!("{unbounded_impl}{caller}")), &Tables::default());
        assert!(matches!(get(&a, "m::drop"), Bound::Unbounded(_)), "the fixture's impl must be unbounded: {:?}", get(&a, "m::drop"));
        match get(&a, "m::user") {
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) => assert!(callee.contains("m::drop"), "{callee}"),
            other => panic!("a drop of a type whose Drop impl is unbounded was given a bound: {other:?}"),
        }
        let rc = root_cause(&a, "m::user");
        assert!(rc.contains("m::drop") && rc.contains("uncosted_thing"), "the root cause is not traced into the impl: {rc}");
        // a drop reached only through an unwind edge is not on the normal path: the impl is not charged there
        let cleanup = "
fn m::unwinds(_1: u32) -> u32 {
debug n => _1;
let mut _0: u32;
let mut _2: m::W<'_, 64>;

bb0: {
    _0 = side(copy _1) -> [return: bb1, unwind: bb2];
}

bb1: {
    return;
}

bb2 (cleanup): {
    drop(_2) -> [return: bb3, unwind terminate(cleanup)];
}

bb3 (cleanup): {
    resume;
}
}
";
        let side = "
fn side(_1: u32) -> u32 {
let mut _0: u32;

bb0: {
    _0 = copy _1;
    return;
}
}
";
        let with = analyse_crate("t", &named(&format!("{drop_impl}{side}{cleanup}")), &Tables::default());
        let without = analyse_crate("t", &named(&format!("{side}{cleanup}")), &Tables::default());
        assert!(matches!(get(&with, "m::unwinds"), Bound::Cycles(_)), "{:?}", get(&with, "m::unwinds"));
        assert_eq!(get(&with, "m::unwinds"), get(&without, "m::unwinds"), "an unwind-only drop was charged the impl");
        // a type that names TWO first-party Drop impls is refused, not costed as one of them
        let second = drop_impl.replace("fn m::drop(_1: &mut W)", "fn k::drop(_1: &mut V<'_>)");
        let both = caller.replace("m::W<'_, 64>", "(m::W<'_, 64>, k::V<'_>)");
        let a = analyse_crate("t", &named(&format!("{drop_impl}{second}{both}")), &Tables::default());
        match get(&a, "m::user") {
            Bound::Unbounded(Reason::UncostedCall { callee, .. }) => assert!(callee.contains("more than one first-party Drop impl"), "{callee}"),
            other => panic!("a drop that runs two Drop impls was costed: {other:?}"),
        }
    }
}

#[cfg(test)]
mod boot_dispatch_tests {
    use super::*;

    fn tmp(tag: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("wcetan_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// **A dyn trait with an implementor only in a boot crate is found** (WCET-USERMEM-1). Convicted by `plant_wcet_dispatch_no_boot` (the boot roots are dropped from the scan).
    #[test]
    fn a_dyn_trait_implemented_only_in_a_boot_crate_is_found() {
        let os = tmp("scan");
        std::fs::create_dir_all(os.join("crates/k/src")).unwrap();
        std::fs::create_dir_all(os.join("boot_x/src")).unwrap();
        std::fs::create_dir_all(os.join("tools/t/src")).unwrap();
        std::fs::write(os.join("crates/k/src/lib.rs"), "pub trait Tr {}\nimpl Tr for InCrate {\n}\n").unwrap();
        std::fs::write(os.join("boot_x/src/main.rs"), "impl microkernel::Tr for OnlyInBoot {\n}\n").unwrap();
        let dirs = dispatch_scan_dirs(&os);
        let mut texts = Vec::new();
        for d in &dirs {
            for f in ["src/lib.rs", "src/main.rs"] {
                if let Ok(t) = std::fs::read_to_string(d.join(f)) {
                    texts.push(t);
                }
            }
        }
        let have = implementors_of("Tr", &texts);
        assert!(have.contains("InCrate"), "{have:?}");
        assert!(have.contains("OnlyInBoot"), "an implementor that lives only in a boot_* root must be seen by the dispatch scan: {have:?}");
        assert!(!dirs.iter().any(|d| d.ends_with("t")), "tools/ is not an image root and is not scanned");
        let _ = std::fs::remove_dir_all(&os);
    }

    /// **A host-only crate is not scanned for implementors** (WCET-HOSTMEM-1): `crates/synthyrion_vmm_host` holds `impl TableMem` for allocating host memories no image links; every other crate is still scanned. Convicted by
    /// `plant_wcet_host_crate_scanned` (the exclusion is dropped).
    #[test]
    fn a_host_only_crate_is_not_scanned_and_every_other_crate_is() {
        let os = tmp("hostscan");
        std::fs::create_dir_all(os.join("crates/k/src")).unwrap();
        std::fs::create_dir_all(os.join("crates/synt_vmm_host/src")).unwrap();
        let dirs = dispatch_scan_dirs(&os);
        assert!(dirs.iter().any(|d| d.ends_with("k")), "an ordinary crate is scanned: {dirs:?}");
        assert!(!dirs.iter().any(|d| d.ends_with("synthyrion_vmm_host")), "the host-only crate must not be scanned: {dirs:?}");
        let _ = std::fs::remove_dir_all(&os);
    }

    fn row(path: &str, expr: &str, bound: &str) -> BootRow {
        BootRow { path: path.into(), cost: 1, expr: expr.into(), file: "boot_x/src/main.rs".into(), bound: bound.into(), binding: "FILE[b.rs] TEST[t_ok]".into(), evidence: "e".repeat(30) }
    }
    const SRC: &str = "impl microkernel::UserMem for Win {\n}\n";
    fn tree() -> Vec<(String, String)> {
        vec![("boot_x/src/main.rs".into(), SRC.into())]
    }
    fn read(f: &str) -> Option<String> {
        (f == "b.rs").then(|| "fn t_ok() {}".to_string())
    }

    /// **The analyser REFUSES a dispatch path into a boot crate that has no cost row** (an uncosted implementor), a stale cost row, a missing impl, a loop bound left out of the cost, and a missing
    /// binding test. Convicted by `plant_wcet_boot_rows_unchecked`.
    #[test]
    fn an_uncosted_boot_implementor_and_every_other_boot_row_fault_convicts() {
        let path = "boot_x::<Win as UserMem>::write";
        let good = row(path, "64 + 24 * MAX_USER_COPY", "MAX_USER_COPY");
        assert_eq!(boot_cost_problems(&[good.clone()], &[path.to_string()], &tree(), &read), Vec::<String>::new());
        let p = boot_cost_problems(&[], &[path.to_string()], &tree(), &read);
        assert!(p.iter().any(|x| x.contains("UNCOSTED implementor")), "a dyn path into a boot crate with no cost row must convict: {p:?}");
        let p = boot_cost_problems(&[good.clone()], &[], &tree(), &read);
        assert!(p.iter().any(|x| x.contains("stale")), "{p:?}");
        let p = boot_cost_problems(&[row(path, "64", "MAX_USER_COPY")], &[path.to_string()], &tree(), &read);
        assert!(p.iter().any(|x| x.contains("loop bound `MAX_USER_COPY` does not appear")), "{p:?}");
        let p = boot_cost_problems(&[good.clone()], &[path.to_string()], &[("boot_x/src/main.rs".into(), "impl microkernel::UserMem for Other {\n}\n".into())], &read);
        assert!(p.iter().any(|x| x.contains("impl UserMem for Win")), "{p:?}");
        let mut nb = good.clone();
        nb.binding = "FILE[b.rs] TEST[t_missing]".into();
        let p = boot_cost_problems(&[nb], &[path.to_string()], &tree(), &read);
        assert!(p.iter().any(|x| x.contains("binding test `t_missing`")), "{p:?}");
    }

    #[test]
    fn a_boot_cost_row_parses_and_a_bad_one_is_refused() {
        let mut c = Consts::new();
        c.insert("MAX_USER_COPY".into(), 1 << 20);
        let ok = "boot_x::<Win as UserMem>::write\t64 + 24 * MAX_USER_COPY\tboot_x/src/main.rs\tMAX_USER_COPY\tFILE[b.rs] TEST[t]\tdeclared cost of the byte loop, clamped to the bound";
        let v = parse_boot_costs(ok, &c).unwrap();
        assert_eq!(v[0].cost, 64 + 24 * (1 << 20));
        assert!(parse_boot_costs(&ok.replace("MAX_USER_COPY\tFILE", "MAX_USER_COPY\tFILE").replace("64 + 24 * MAX_USER_COPY", "64 + 24 * NOPE"), &c).is_err(), "an unknown capacity is refused");
    }
}

#[cfg(test)]
mod overflow_tests {
    use super::*;

    /// WCET-OVERFLOW-1: a closure whose own bound is at (or within the combinator's cost of) the ceiling is REFUSED, never wrapped to a small number. The plant `plant_wcetan_plain_add` wraps and turns this RED.
    #[test]
    fn a_closure_bound_at_the_ceiling_is_refused_not_wrapped() {
        assert_eq!(add_combinator(100), Ok(100 + COMBINATOR_COST), "an ordinary closure bound plus the combinator");
        assert_eq!(add_combinator(u64::MAX - COMBINATOR_COST), Ok(u64::MAX), "the last representable sum is still a sum (the analyser then refuses a result AT the ceiling)");
        assert!(add_combinator(u64::MAX - COMBINATOR_COST + 1).is_err(), "one past the ceiling must be refused, not wrapped to {}", COMBINATOR_COST - 1);
        assert!(add_combinator(u64::MAX).is_err());
    }
}
