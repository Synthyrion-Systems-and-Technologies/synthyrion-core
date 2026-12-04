// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! CAPABILITY-DISTRIBUTION CHECKER, capDL-class (lane VALPARITY-15, 2026-10-15; VALIDATOR-SUPERIOR-1 row S3).
//!
//! **What seL4's capDL gives and SYNTHYRION lacked.** capDL is a capability-only DESCRIPTION of a system (which objects exist,
//! which subject holds which capability with which rights) plus a proof that the initialiser builds EXACTLY that
//! system; authority analyses over the description then answer "can subject A ever obtain right R over object O?".
//! SYNTHYRION checked capability flow over the live kernel (V-546 message flow, V-555 re-sharing consent) but had no
//! description, no exact-match check of a built distribution against one, and no transitive authority analysis.
//!
//! **What this module is (implemented from the facts of the model, rule 6a, in SYNTHYRION's own rights algebra):**
//!   * a small description language (`parse`), using `synthyrion_caps::{ObjKind, Rights}` -- the kernel's own types;
//!   * `exact`: every difference between a DESCRIBED distribution and an ACTUAL one (a dump of what an initialiser
//!     built): missing cap, extra cap, rights widened, rights narrowed, wrong target, unknown object;
//!   * `closure`: the authority every task can ever reach, to a fixed point, under SYNTHYRION's transfer rule
//!     (below), with a derivation chain for every right that was not held at the start;
//!   * `policy`: every `forbid` the closure breaks, with the chain that breaks it.
//!
//! **Transfer rule (SYNTHYRION semantics, `synthyrion_caps::Rights::GRANT` = "may pass (a subset of) this cap to another
//! holder").** Task S can pass capability C to task R when S holds C with GRANT, S holds a capability on some
//! endpoint E with WRITE, and R holds a capability on the same E with READ. R then holds C's rights (attenuation can
//! only narrow, so the closure takes the maximum). Rights only ever grow along the closure; it terminates because
//! the set of (task, object, right) triples is finite.
//!
//! **Limits, stated.** The closure is an OVER-approximation of what the kernel permits (it assumes every possible
//! send happens), which is the safe direction for `forbid`. It models endpoint transfer only; a manager that mints
//! capabilities from a `Vault` or `Device` is outside it and must be described as a holder of what it can mint.
//!
//! LOCATION: `tests/common/` while lane kmath6 holds `synthyrion_kmath/src/lib.rs` (same as `xproc.rs`, `witness.rs`).
use synthyrion_caps::{ObjKind, Rights};
use std::collections::BTreeMap;

/// One object of the description.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    pub kind: ObjKind,
    pub id: u64,
}

/// One held capability: `holder`'s `slot` names `target` with `rights`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub target: String,
    pub rights: Rights,
}

/// A policy statement: `holder` must never obtain any of `rights` over `target`, directly or transitively.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forbid {
    pub holder: String,
    pub target: String,
    pub rights: Rights,
    pub line: usize,
}

/// A parsed system description (or a dump of a built system).
#[derive(Clone, Debug, Default)]
pub struct System {
    pub objects: BTreeMap<String, Object>,
    /// holder -> slot -> capability.
    pub caps: BTreeMap<String, BTreeMap<u32, Held>>,
    pub forbids: Vec<Forbid>,
}

fn kind(s: &str) -> Option<ObjKind> {
    Some(match s {
        "memory" => ObjKind::Memory,
        "endpoint" => ObjKind::Endpoint,
        "device" => ObjKind::Device,
        "vault" => ObjKind::Vault,
        "task" => ObjKind::Task,
        _ => return None,
    })
}

/// Rights from letters: r w x m g s d (READ WRITE EXECUTE MAP GRANT SIGN DECRYPT); `-` = none.
pub fn rights(s: &str) -> Option<Rights> {
    let mut r = Rights::EMPTY;
    if s == "-" {
        return Some(r);
    }
    for c in s.chars() {
        let f = match c {
            'r' => Rights::READ,
            'w' => Rights::WRITE,
            'x' => Rights::EXECUTE,
            'm' => Rights::MAP,
            'g' => Rights::GRANT,
            's' => Rights::SIGN,
            'd' => Rights::DECRYPT,
            _ => return None,
        };
        if r.contains(f) {
            return None; // a repeated letter is a typo, never silently absorbed
        }
        r = r.union(f);
    }
    Some(r)
}

/// Letters for a rights set, in a fixed order.
pub fn letters(r: Rights) -> String {
    let all = [(Rights::READ, 'r'), (Rights::WRITE, 'w'), (Rights::EXECUTE, 'x'), (Rights::MAP, 'm'), (Rights::GRANT, 'g'), (Rights::SIGN, 's'), (Rights::DECRYPT, 'd')];
    let s: String = all.iter().filter(|(f, _)| r.contains(*f)).map(|(_, c)| *c).collect();
    if s.is_empty() { "-".into() } else { s }
}

/// Parse a description. Lines: `object <name> <kind> <id>`, `cap <task> <slot> <object> <rights>`,
/// `forbid <task> <object> <rights>`; `#` starts a comment. Every malformed line is an error naming it: a checker
/// that skipped an unreadable line would check a smaller system than the one written.
pub fn parse(text: &str) -> Result<System, String> {
    let mut sys = System::default();
    let mut pending: Vec<(usize, Vec<String>)> = Vec::new();
    for (i, raw) in text.lines().enumerate() {
        let n = i + 1;
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let w: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        match w[0].as_str() {
            "object" if w.len() == 4 => {
                let k = kind(&w[2]).ok_or_else(|| format!("line {n}: unknown object kind `{}`", w[2]))?;
                let id = w[3].parse::<u64>().map_err(|_| format!("line {n}: object id `{}` is not a number", w[3]))?;
                if sys.objects.values().any(|o| o.id == id) {
                    return Err(format!("line {n}: object id {id} used twice"));
                }
                if sys.objects.insert(w[1].clone(), Object { kind: k, id }).is_some() {
                    return Err(format!("line {n}: object `{}` declared twice", w[1]));
                }
            }
            "cap" if w.len() == 5 => pending.push((n, w)),
            "forbid" if w.len() == 4 => pending.push((n, w)),
            _ => return Err(format!("line {n}: cannot read `{line}`")),
        }
    }
    // Caps and forbids after every object is known, so declaration order does not matter.
    for (n, w) in pending {
        let task_ok = |name: &str| matches!(sys.objects.get(name), Some(o) if o.kind == ObjKind::Task);
        if !task_ok(&w[1]) {
            return Err(format!("line {n}: holder `{}` is not a declared task", w[1]));
        }
        let (target, r) = if w[0] == "cap" { (&w[3], &w[4]) } else { (&w[2], &w[3]) };
        if !sys.objects.contains_key(target.as_str()) {
            return Err(format!("line {n}: `{target}` is not a declared object"));
        }
        let rights = rights(r).ok_or_else(|| format!("line {n}: bad rights `{r}`"))?;
        if w[0] == "cap" {
            let slot = w[2].parse::<u32>().map_err(|_| format!("line {n}: slot `{}` is not a number", w[2]))?;
            let slots = sys.caps.entry(w[1].clone()).or_default();
            if slots.insert(slot, Held { target: target.clone(), rights }).is_some() {
                return Err(format!("line {n}: slot {slot} of `{}` filled twice", w[1]));
            }
        } else {
            sys.forbids.push(Forbid { holder: w[1].clone(), target: target.clone(), rights, line: n });
        }
    }
    Ok(sys)
}

/// One difference between a described and an actual distribution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diff {
    ObjectMissing(String),
    ObjectExtra(String),
    ObjectChanged(String),
    CapMissing { holder: String, slot: u32 },
    CapExtra { holder: String, slot: u32, target: String, rights: String },
    WrongTarget { holder: String, slot: u32, described: String, actual: String },
    RightsWidened { holder: String, slot: u32, extra: String },
    RightsNarrowed { holder: String, slot: u32, missing: String },
}

/// Every difference between `described` and `actual` (objects, then each holder's slots). Empty = EXACTLY the
/// described system was built.
pub fn exact(described: &System, actual: &System) -> Vec<Diff> {
    let mut d = Vec::new();
    for (n, o) in &described.objects {
        match actual.objects.get(n) {
            None => d.push(Diff::ObjectMissing(n.clone())),
            Some(a) if a != o => d.push(Diff::ObjectChanged(n.clone())),
            _ => {}
        }
    }
    for n in actual.objects.keys().filter(|n| !described.objects.contains_key(*n)) {
        d.push(Diff::ObjectExtra(n.clone()));
    }
    let empty = BTreeMap::new();
    let holders: std::collections::BTreeSet<&String> = described.caps.keys().chain(actual.caps.keys()).collect();
    for h in holders {
        let ds = described.caps.get(h).unwrap_or(&empty);
        let as_ = actual.caps.get(h).unwrap_or(&empty);
        for (slot, want) in ds {
            match as_.get(slot) {
                None => d.push(Diff::CapMissing { holder: h.clone(), slot: *slot }),
                Some(got) if got.target != want.target => d.push(Diff::WrongTarget {
                    holder: h.clone(),
                    slot: *slot,
                    described: want.target.clone(),
                    actual: got.target.clone(),
                }),
                Some(got) => {
                    let extra = Rights::from_bits_truncate(got.rights.bits() & !want.rights.bits());
                    let missing = Rights::from_bits_truncate(want.rights.bits() & !got.rights.bits());
                    if extra != Rights::EMPTY {
                        d.push(Diff::RightsWidened { holder: h.clone(), slot: *slot, extra: letters(extra) });
                    }
                    if missing != Rights::EMPTY {
                        d.push(Diff::RightsNarrowed { holder: h.clone(), slot: *slot, missing: letters(missing) });
                    }
                }
            }
        }
        for (slot, got) in as_.iter().filter(|(s, _)| !ds.contains_key(*s)) {
            d.push(Diff::CapExtra { holder: h.clone(), slot: *slot, target: got.target.clone(), rights: letters(got.rights) });
        }
    }
    d
}

/// How a task came to hold a right it did not start with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub from: String,
    pub via: String,
    pub rights: Rights,
}

/// The authority closure: (task, object) -> (rights reachable, derivation of the latest growth; empty = held at start).
pub type Closure = BTreeMap<(String, String), (Rights, Vec<Step>)>;

/// Compute the closure under the transfer rule in the module doc, to a fixed point.
pub fn closure(sys: &System) -> Closure {
    let mut c: Closure = BTreeMap::new();
    for (h, slots) in &sys.caps {
        for held in slots.values() {
            let e = c.entry((h.clone(), held.target.clone())).or_insert((Rights::EMPTY, Vec::new()));
            e.0 = e.0.union(held.rights);
        }
    }
    let endpoint = |name: &str| matches!(sys.objects.get(name), Some(o) if o.kind == ObjKind::Endpoint);
    loop {
        let snapshot = c.clone();
        let mut grew = false;
        for ((s, e), (se, _)) in snapshot.iter().filter(|((_, e), (r, _))| endpoint(e) && r.contains(Rights::WRITE)) {
            let _ = se;
            for ((r, e2), (re, _)) in snapshot.iter() {
                if e2 != e || r == s || !re.contains(Rights::READ) {
                    continue;
                }
                for ((s2, obj), (held, chain)) in snapshot.iter() {
                    if s2 != s || !held.contains(Rights::GRANT) {
                        continue;
                    }
                    let entry = c.entry((r.clone(), obj.clone())).or_insert((Rights::EMPTY, Vec::new()));
                    if !entry.0.contains(*held) {
                        entry.0 = entry.0.union(*held);
                        let mut path = chain.clone();
                        path.push(Step { from: s.clone(), via: e.clone(), rights: *held });
                        entry.1 = path;
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            return c;
        }
    }
}

/// A broken `forbid`, with the chain that breaks it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub line: usize,
    pub holder: String,
    pub target: String,
    pub obtained: String,
    pub chain: Vec<Step>,
}

/// Every `forbid` of `sys` the closure breaks.
pub fn policy(sys: &System) -> Vec<Violation> {
    let c = closure(sys);
    sys.forbids
        .iter()
        .filter_map(|f| {
            let (got, chain) = c.get(&(f.holder.clone(), f.target.clone()))?;
            let bad = Rights::from_bits_truncate(got.bits() & f.rights.bits());
            (bad != Rights::EMPTY).then(|| Violation {
                line: f.line,
                holder: f.holder.clone(),
                target: f.target.clone(),
                obtained: letters(bad),
                chain: chain.clone(),
            })
        })
        .collect()
}
