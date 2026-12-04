// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CYCLE BOUND ON COMPILED x86-64 CODE** (F29 part 5). `synthyrion_wcetan`'s MIR bound is in MIR statements, not time. This module bounds the MACHINE CODE: it reads the disassembly
//! of a compiled object (`objdump -dr -M intel`), builds each function's basic blocks and control-flow graph, charges every instruction a per-mnemonic CEILING in cycles from a table
//! that cites its source, adds a named memory and branch charge, follows direct calls inside the object, and hands the graph to `synthyrion_wcet::analyse` (the same engine, the same
//! refusals: an undeclared loop, an uncosted callee, recursion, a truncated graph).
//!
//! # What it refuses (never rounds up to a number)
//!
//! * a mnemonic with no ceiling row (the table is the closed list of what the kernel object uses; a new instruction is a new row with its source, never a default);
//! * an indirect call or jump (no static target);
//! * `rep`-prefixed string instructions (the iteration count is a run-time value; declare the loop as a callee with a bound, or refuse);
//! * a direct call to a symbol that is neither in the object nor in the declared-callee table;
//! * a loop whose header address has no row in the loop table (bounds are keyed by `(symbol, header address)` and bound to the object's digest: a rebuilt object has new addresses,
//!   so its rows are stale until re-declared, which the check reports).
//!
//! # The assumptions, named (not hidden)
//!
//! Every number this module produces is true ONLY under the assumptions in `x86_assumptions.tsv`, and the generated document prints them next to the bound. In short: A-SERIAL (the
//! bound is the sum of per-instruction ceilings, no overlap credit), A-MEM (every memory access is charged a cold-miss price), A-BRANCH (every branch is charged a mispredict price),
//! A-ANOMALY (no microcode assist, partial-flag stall, cache-line split, 4K-aliasing or SMM/interrupt/DMA interference beyond the table), A-PANIC (a call into the panic machinery ends
//! the path: the kernel is built `panic = abort` and the no-panic gate keeps those paths unreachable in shipped code), A-ARCH (the ceilings are Intel's, Skylake/Broadwell/Haswell/Ivy
//! Bridge columns, worst of the four; AMD parts such as the desktop FX-6120 are NOT covered and the document says so).

use std::collections::{BTreeMap, BTreeSet};

use synthyrion_wcet::{analyse, Block as WBlock, Bound, Graph, Reason};

/// One decoded line of the disassembly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Insn {
    pub addr: u64,
    pub mnem: String,
    pub ops: String,
    /// `(relocation type, symbol)` when the line carries one (`R_X86_64_PLT32 sym-0x4`).
    pub reloc: Option<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XFunc {
    pub name: String,
    pub insns: Vec<Insn>,
    /// The function's own disassembly text (header line and instruction lines), kept so a slice of an object can be written back out byte for byte.
    pub raw: String,
}

/// Parse `objdump -dr -M intel --no-show-raw-insn -w` output into functions.
pub fn parse_objdump(text: &str) -> Vec<XFunc> {
    let mut out: Vec<XFunc> = Vec::new();
    for line in text.lines() {
        let l = line.trim_end_matches('\r');
        // `0000000000000000 <symbol>:`
        if let Some(rest) = l.strip_suffix(">:") {
            if let Some(i) = rest.find(" <") {
                out.push(XFunc { name: rest[i + 2..].to_string(), insns: Vec::new(), raw: format!("{l}\n") });
                continue;
            }
        }
        let Some(cur) = out.last_mut() else { continue };
        if l.trim().is_empty() || l.starts_with("Disassembly of section") {
            continue;
        }
        cur.raw.push_str(l);
        cur.raw.push('\n');
        // a standalone relocation line (objdump prints some on their own): `\t\t\t12: R_X86_64_PLT32\tsym-0x4`
        let fields: Vec<&str> = l.split('\t').collect();
        if fields.len() >= 3 && fields[0].trim().is_empty() && fields[fields.len() - 2].contains("R_X86_64") {
            if let Some(last) = cur.insns.last_mut() {
                last.reloc = Some((fields[fields.len() - 2].split_whitespace().last().unwrap_or("").to_string(), strip_addend(fields[fields.len() - 1])));
            }
            continue;
        }
        if fields.len() < 2 {
            continue;
        }
        let head = fields[0].trim();
        let Some(addr_txt) = head.strip_suffix(':') else { continue };
        let Ok(addr) = u64::from_str_radix(addr_txt.trim(), 16) else { continue };
        let body = fields[1].split('#').next().unwrap_or("").trim();
        if body.is_empty() {
            continue;
        }
        let (mnem, ops) = match body.split_once(char::is_whitespace) {
            Some((m, o)) => (m.to_string(), o.trim().to_string()),
            None => (body.to_string(), String::new()),
        };
        let reloc = fields.iter().skip(2).position(|f| f.contains("R_X86_64")).map(|p| {
            let t = fields[2 + p].split_whitespace().last().unwrap_or("").to_string();
            let sym = fields.get(3 + p).map(|s| strip_addend(s)).unwrap_or_default();
            (t, sym)
        });
        cur.insns.push(Insn { addr, mnem, ops, reloc });
    }
    out
}

fn strip_addend(s: &str) -> String {
    let s = s.trim();
    match s.rfind(['+', '-']) {
        Some(i) if s[i + 1..].starts_with("0x") => s[..i].to_string(),
        _ => s.to_string(),
    }
}

// ----------------------------------------------------------------------------------------------------------------------------------------------------- the tables

/// `mnemonics (separated by |) TAB cycles TAB TABLED|ASSUMED TAB source`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ceiling {
    pub mnems: Vec<String>,
    pub cycles: u64,
    pub tabled: bool,
    pub source: String,
}

/// `symbol-substring TAB cycles TAB evidence`: a callee outside the object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XCallee {
    pub needle: String,
    pub cycles: u64,
    pub evidence: String,
}

/// `symbol-substring TAB header address (hex) TAB max iterations TAB evidence`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XLoop {
    pub symbol: String,
    pub header: u64,
    pub max_iters: u64,
    pub evidence: String,
}

#[derive(Clone, Debug, Default)]
pub struct XTables {
    pub ceilings: Vec<Ceiling>,
    pub callees: Vec<XCallee>,
    pub loops: Vec<XLoop>,
    /// `NAME -> value` for the numeric assumptions (`MEM_ACCESS`, `STACK_ACCESS`, `BRANCH_PENALTY`).
    pub assume: BTreeMap<String, u64>,
}

fn data_rows(text: &str, cols: usize, what: &str) -> Result<Vec<Vec<String>>, String> {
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

pub fn parse_ceilings(text: &str) -> Result<Vec<Ceiling>, String> {
    let mut v = Vec::new();
    for r in data_rows(text, 4, "x86_cycle_ceilings")? {
        let cycles = r[1].parse::<u64>().map_err(|_| format!("x86_cycle_ceilings: bad cycles {:?}", r[1]))?;
        let tabled = match r[2].as_str() {
            "TABLED" => true,
            "ASSUMED" => false,
            o => return Err(format!("x86_cycle_ceilings: kind must be TABLED or ASSUMED, not {o:?}")),
        };
        if r[3].len() < 20 {
            return Err(format!("x86_cycle_ceilings: {}: a ceiling needs a source of at least 20 characters", r[0]));
        }
        v.push(Ceiling { mnems: r[0].split('|').map(|m| m.trim().to_string()).filter(|m| !m.is_empty()).collect(), cycles, tabled, source: r[3].clone() });
    }
    Ok(v)
}

pub fn parse_xcallees(text: &str) -> Result<Vec<XCallee>, String> {
    let mut v = Vec::new();
    for r in data_rows(text, 3, "x86_callee_costs")? {
        let cycles = r[1].parse::<u64>().map_err(|_| format!("x86_callee_costs: bad cycles {:?}", r[1]))?;
        if r[2].len() < 20 {
            return Err(format!("x86_callee_costs: {}: a cost needs an evidence of at least 20 characters", r[0]));
        }
        v.push(XCallee { needle: r[0].clone(), cycles, evidence: r[2].clone() });
    }
    Ok(v)
}

pub fn parse_xloops(text: &str) -> Result<Vec<XLoop>, String> {
    let mut v = Vec::new();
    for r in data_rows(text, 4, "x86_loop_bounds")? {
        let header = u64::from_str_radix(r[1].trim_start_matches("0x"), 16).map_err(|_| format!("x86_loop_bounds: bad header address {:?}", r[1]))?;
        let max_iters = r[2].parse::<u64>().map_err(|_| format!("x86_loop_bounds: bad iteration bound {:?}", r[2]))?;
        if max_iters == 0 || r[3].len() < 20 {
            return Err(format!("x86_loop_bounds: {} {}: a bound needs max_iters >= 1 and an evidence of at least 20 characters", r[0], r[1]));
        }
        v.push(XLoop { symbol: r[0].clone(), header, max_iters, evidence: r[3].clone() });
    }
    Ok(v)
}

/// `NAME TAB value TAB statement`: the numeric prices used by the analysis and the prose assumptions printed next to every bound.
pub fn parse_assumption_rows(text: &str) -> Result<Vec<(String, u64, String)>, String> {
    let mut v = Vec::new();
    for r in data_rows(text, 3, "x86_assumptions")? {
        let n = r[1].parse::<u64>().map_err(|_| format!("x86_assumptions: bad value {:?}", r[1]))?;
        if r[2].len() < 20 {
            return Err(format!("x86_assumptions: {}: an assumption needs a statement of at least 20 characters", r[0]));
        }
        v.push((r[0].clone(), n, r[2].clone()));
    }
    for need in ["MEM_ACCESS", "STACK_ACCESS", "BRANCH_PENALTY"] {
        if !v.iter().any(|(n, _, _)| n == need) {
            return Err(format!("x86_assumptions: `{need}` is not declared: a cycle bound with an unstated memory or branch price is not a bound"));
        }
    }
    Ok(v)
}

pub fn parse_assumptions(text: &str) -> Result<BTreeMap<String, u64>, String> {
    Ok(parse_assumption_rows(text)?.into_iter().map(|(n, v, _)| (n, v)).collect())
}

/// `name TAB symbol substring TAB BOUNDED|PENDING TAB note`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XEntry {
    pub name: String,
    pub symbol: String,
    pub bounded: bool,
    pub note: String,
}

pub fn parse_xentries(text: &str) -> Result<Vec<XEntry>, String> {
    let mut v = Vec::new();
    for r in data_rows(text, 4, "x86_entries")? {
        let bounded = match r[2].as_str() {
            "BOUNDED" => true,
            "PENDING" => false,
            o => return Err(format!("x86_entries: {}: status must be BOUNDED or PENDING, not {o:?}", r[0])),
        };
        if r[3].len() < 20 {
            return Err(format!("x86_entries: {}: a note of at least 20 characters is required", r[0]));
        }
        v.push(XEntry { name: r[0].clone(), symbol: r[1].clone(), bounded, note: r[3].clone() });
    }
    Ok(v)
}

/// The functions an object slice must hold for these entries: each entry and everything it reaches through a relocation (calls and tail calls), transitively.
pub fn closure<'a>(funcs: &'a [XFunc], entry_symbols: &[String]) -> Vec<&'a XFunc> {
    let mut out: Vec<&XFunc> = Vec::new();
    let mut work: Vec<&XFunc> = Vec::new();
    for s in entry_symbols {
        let m: Vec<&XFunc> = funcs.iter().filter(|f| f.name == *s || f.name.contains(s.as_str())).collect();
        if m.len() == 1 {
            work.push(m[0]);
        }
    }
    while let Some(f) = work.pop() {
        if out.iter().any(|x| x.name == f.name) {
            continue;
        }
        out.push(f);
        for i in &f.insns {
            if let Some((_, sym)) = &i.reloc {
                if let Some(c) = funcs.iter().find(|x| x.name == *sym) {
                    work.push(c);
                }
            }
        }
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

/// The text of a slice: a header naming the object, then each function's own lines.
pub fn slice_text(object_sha512: &str, funcs: &[&XFunc]) -> String {
    let mut s = format!("# synthyrion_wcetan x86 slice of the object with SHA-512 {object_sha512}
# (objdump -dr -M intel --no-show-raw-insn -w; only the functions the registered entries reach)
");
    for f in funcs {
        s.push('\n');
        s.push_str(&f.raw);
    }
    s
}

/// The generated section: assumptions first, then one row per entry, then the stale-row verdict. Returns `(markdown, problems)`.
pub fn x86_section(slice: &str, object_sha512: &str, entries: &[XEntry], t: &XTables, assumption_rows: &[(String, u64, String)]) -> (String, Vec<String>) {
    let funcs = parse_objdump(slice);
    let mut cx = XCtx::new(&funcs, t);
    let mut reports: Vec<XReport> = Vec::new();
    let mut problems = Vec::new();
    let mut md = String::new();
    md.push_str("## x86-64 cycle bounds on the compiled object (PARTIAL: Intel cores only, under the assumptions below)\n\n");
    md.push_str(&format!("Object SHA-512 `{object_sha512}`. Slice: {} function(s). Cycles are UPPER BOUNDS under the stated assumptions, not measurements.\n\n", funcs.len()));
    md.push_str("### Assumptions (each one is a way this bound can be false)\n\n");
    for (n, v, text) in assumption_rows {
        let tag = if matches!(n.as_str(), "MEM_ACCESS" | "STACK_ACCESS" | "BRANCH_PENALTY") { format!(" (= {v} cycles)") } else { String::new() };
        md.push_str(&format!("* `{n}`{tag}: {}\n", text.replace('|', "/")));
    }
    let assumed: Vec<&Ceiling> = t.ceilings.iter().filter(|c| !c.tabled).collect();
    md.push_str(&format!("\nCeilings: {} rows, {} TABLED from Intel (document and table cited per row) and {} ASSUMED (Intel does not tabulate them): {}.\n\n", t.ceilings.len(), t.ceilings.len() - assumed.len(), assumed.len(), assumed.iter().flat_map(|c| c.mnems.iter().cloned()).collect::<Vec<_>>().join(", ")));
    md.push_str("| entry | symbol | status | cycles (upper bound) | note |\n|---|---|---|---:|---|\n");
    for e in entries {
        let r = cx.analyse(&e.symbol);
        let (st, cy) = match &r.cycles {
            Ok(n) => ("BOUNDED", n.to_string()),
            Err(why) => ("PENDING", format!("Unbounded: {why}")),
        };
        match (e.bounded, &r.cycles) {
            (true, Err(why)) => problems.push(format!("x86 entry `{}` is registered BOUNDED but is Unbounded: {why}", e.name)),
            (false, Ok(n)) => problems.push(format!("x86 entry `{}` is registered PENDING but is now bounded ({n} cycles): move it to BOUNDED", e.name)),
            _ => {}
        }
        md.push_str(&format!("| `{}` | `{}` | {} | {} | {} |\n", e.name, e.symbol, st, cy.replace('|', "/"), e.note.replace('|', "/")));
        reports.push(r);
    }
    problems.extend(x86_verdict(&cx, t, &funcs, &reports));
    md.push('\n');
    (md, problems)
}

// ----------------------------------------------------------------------------------------------------------------------------------------------------- the analysis

fn is_jcc(m: &str) -> bool {
    m.starts_with('j') && m != "jmp"
}

fn mem_operand(ops: &str) -> bool {
    ops.contains('[')
}

/// The first hexadecimal token of a branch operand (`7c <sym+0x7c>` -> 0x7c).
fn target(ops: &str) -> Option<u64> {
    let t = ops.split_whitespace().next()?;
    u64::from_str_radix(t.trim_start_matches("0x"), 16).ok()
}

fn is_panic_symbol(s: &str) -> bool {
    // v0-mangled `core::panicking::*`, `core::result::unwrap_failed`, `alloc::alloc::handle_alloc_error`, slice/array index failures
    s.contains("9panicking") || s.contains("unwrap_failed") || s.contains("handle_alloc_error") || s.contains("slice_index") || s.contains("expect_failed") || s.contains("slice_end_index")
}

/// Why a function has no cycle bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum XRefusal {
    UnknownMnemonic { addr: u64, mnem: String },
    Indirect { addr: u64, what: String },
    Rep { addr: u64 },
    UncostedCall { addr: u64, callee: String },
    Recursion { callee: String },
    NoSuchFunction(String),
    Engine(String),
    CalleeRefused { callee: String },
}

impl std::fmt::Display for XRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            XRefusal::UnknownMnemonic { addr, mnem } => write!(f, "instruction `{mnem}` at {addr:#x} has no cycle ceiling row"),
            XRefusal::Indirect { addr, what } => write!(f, "{what} at {addr:#x} has no static target"),
            XRefusal::Rep { addr } => write!(f, "`rep` string instruction at {addr:#x}: its iteration count is a run-time value"),
            XRefusal::UncostedCall { addr, callee } => write!(f, "call at {addr:#x} to `{callee}`, which is neither in the object nor a declared callee"),
            XRefusal::Recursion { callee } => write!(f, "recursion through `{callee}`"),
            XRefusal::NoSuchFunction(s) => write!(f, "no function matches `{s}`"),
            XRefusal::Engine(s) => write!(f, "{s}"),
            XRefusal::CalleeRefused { callee } => write!(f, "callee `{callee}` is itself unbounded"),
        }
    }
}

/// What one function's analysis found.
#[derive(Clone, Debug)]
pub struct XReport {
    pub name: String,
    pub cycles: Result<u64, XRefusal>,
    /// Loop header addresses found (lowest address of each cyclic component).
    pub loops: Vec<u64>,
    pub insns: usize,
}

pub struct XCtx<'a> {
    funcs: &'a [XFunc],
    tables: &'a XTables,
    memo: BTreeMap<String, XReport>,
    stack: Vec<String>,
    pub used_loops: BTreeSet<(String, u64)>,
    pub used_callees: BTreeSet<String>,
}

impl<'a> XCtx<'a> {
    pub fn new(funcs: &'a [XFunc], tables: &'a XTables) -> Self {
        XCtx { funcs, tables, memo: BTreeMap::new(), stack: Vec::new(), used_loops: BTreeSet::new(), used_callees: BTreeSet::new() }
    }

    fn ceiling(&self, mnem: &str) -> Option<u64> {
        self.tables.ceilings.iter().find(|c| c.mnems.iter().any(|m| m == mnem)).map(|c| c.cycles)
    }

    /// The function whose symbol equals `sym`, else the unique one containing it as a substring.
    pub fn find(&self, sym: &str) -> Option<&'a XFunc> {
        self.funcs.iter().find(|f| f.name == sym).or_else(|| {
            let m: Vec<&XFunc> = self.funcs.iter().filter(|f| f.name.contains(sym)).collect();
            if m.len() == 1 {
                Some(m[0])
            } else {
                None
            }
        })
    }

    pub fn analyse(&mut self, sym: &str) -> XReport {
        let Some(f) = self.find(sym) else {
            return XReport { name: sym.to_string(), cycles: Err(XRefusal::NoSuchFunction(sym.to_string())), loops: Vec::new(), insns: 0 };
        };
        let name = f.name.clone();
        if let Some(r) = self.memo.get(&name) {
            return r.clone();
        }
        if self.stack.contains(&name) {
            return XReport { name: name.clone(), cycles: Err(XRefusal::Recursion { callee: name }), loops: Vec::new(), insns: f.insns.len() };
        }
        self.stack.push(name.clone());
        let r = self.analyse_func(f);
        self.stack.pop();
        self.memo.insert(name, r.clone());
        r
    }

    fn insn_cost(&self, i: &Insn) -> Result<u64, XRefusal> {
        let base = self.ceiling(&i.mnem).ok_or_else(|| XRefusal::UnknownMnemonic { addr: i.addr, mnem: i.mnem.clone() })?;
        let a = &self.tables.assume;
        let mut c = base;
        match i.mnem.as_str() {
            "push" | "pop" => c += a["STACK_ACCESS"],
            "ret" => c += a["STACK_ACCESS"] + a["BRANCH_PENALTY"],
            "call" => c += a["STACK_ACCESS"] + a["BRANCH_PENALTY"],
            "jmp" => c += a["BRANCH_PENALTY"],
            m if is_jcc(m) => c += a["BRANCH_PENALTY"],
            "lea" => {}
            m => {
                if mem_operand(&i.ops) {
                    // a read-modify-write form touches the line twice; a plain load or store once
                    let rmw = !matches!(m, "mov" | "movzx" | "movsxd" | "movabs" | "cmp" | "test" | "bt") && i.ops.trim_start().starts_with(|c: char| c.is_ascii_uppercase());
                    c += a["MEM_ACCESS"] * if rmw { 2 } else { 1 };
                }
            }
        }
        Ok(c)
    }

    fn analyse_func(&mut self, f: &XFunc) -> XReport {
        let name = f.name.clone();
        let insns = &f.insns;
        let refuse = |why: XRefusal, loops: Vec<u64>| XReport { name: name.clone(), cycles: Err(why), loops, insns: insns.len() };
        if insns.is_empty() {
            return refuse(XRefusal::NoSuchFunction(format!("{name} (no instructions)")), Vec::new());
        }
        // leaders
        let mut leaders: BTreeSet<u64> = BTreeSet::new();
        leaders.insert(insns[0].addr);
        for (k, i) in insns.iter().enumerate() {
            let branch = i.mnem == "jmp" || is_jcc(&i.mnem) || i.mnem == "ret" || i.mnem == "ud2";
            if branch {
                if let Some(next) = insns.get(k + 1) {
                    leaders.insert(next.addr);
                }
                if (i.mnem == "jmp" || is_jcc(&i.mnem)) && i.reloc.is_none() {
                    if let Some(t) = target(&i.ops) {
                        leaders.insert(t);
                    }
                }
            }
        }
        // blocks
        struct Blk {
            id: u64,
            cost: u64,
            succ: Vec<u64>,
            calls: Vec<(u64, String)>,
        }
        let mut blocks: Vec<Blk> = Vec::new();
        let mut cur: Option<Blk> = None;
        let mut refusal: Option<XRefusal> = None;
        for (k, i) in insns.iter().enumerate() {
            if leaders.contains(&i.addr) {
                if let Some(mut b) = cur.take() {
                    b.succ.push(i.addr);
                    blocks.push(b);
                }
                cur = Some(Blk { id: i.addr, cost: 0, succ: Vec::new(), calls: Vec::new() });
            }
            let Some(b) = cur.as_mut() else { continue };
            if i.mnem == "rep" || i.mnem.starts_with("rep") {
                refusal.get_or_insert(XRefusal::Rep { addr: i.addr });
            }
            match self.insn_cost(i) {
                Ok(c) => b.cost += c,
                Err(e) => {
                    refusal.get_or_insert(e);
                }
            }
            let mut ended = false;
            match i.mnem.as_str() {
                "ret" | "ud2" => ended = true,
                "jmp" => {
                    ended = true;
                    if let Some((_, sym)) = &i.reloc {
                        // a tail call through a relocation: the callee's cost, then the function ends
                        b.calls.push((i.addr, sym.clone()));
                    } else if mem_operand(&i.ops) || target(&i.ops).is_none() {
                        refusal.get_or_insert(XRefusal::Indirect { addr: i.addr, what: format!("`jmp {}`", i.ops) });
                    } else if let Some(t) = target(&i.ops) {
                        if insns.iter().any(|x| x.addr == t) {
                            b.succ.push(t);
                        } else {
                            // a jump out of the function with no relocation: a tail call to a local symbol; refuse rather than guess
                            refusal.get_or_insert(XRefusal::Indirect { addr: i.addr, what: format!("jump to {t:#x} outside the function") });
                        }
                    }
                }
                m if is_jcc(m) => {
                    ended = true;
                    if let Some(t) = target(&i.ops) {
                        b.succ.push(t);
                    } else {
                        refusal.get_or_insert(XRefusal::Indirect { addr: i.addr, what: format!("`{} {}`", i.mnem, i.ops) });
                    }
                    if let Some(next) = insns.get(k + 1) {
                        b.succ.push(next.addr);
                    }
                }
                "call" => {
                    if let Some((_, sym)) = &i.reloc {
                        if is_panic_symbol(sym) {
                            // A-PANIC: the path ends here
                            ended = true;
                        } else {
                            b.calls.push((i.addr, sym.clone()));
                        }
                    } else {
                        refusal.get_or_insert(XRefusal::Indirect { addr: i.addr, what: format!("`call {}`", i.ops) });
                    }
                }
                _ => {}
            }
            if ended {
                if let Some(b) = cur.take() {
                    // fall-through into the next leader is NOT an edge for a block that ended in jmp/ret/ud2/panic-call; jcc's fall-through was pushed above
                    blocks.push(b);
                }
            }
        }
        if let Some(b) = cur.take() {
            blocks.push(b);
        }
        // loop headers on this graph
        let ids: Vec<u32> = blocks.iter().map(|b| b.id as u32).collect();
        let succs: Vec<Vec<u32>> = blocks.iter().map(|b| b.succ.iter().map(|s| *s as u32).collect()).collect();
        let heads = crate::loop_headers_graph(&ids, &succs, insns[0].addr as u32);
        let loops: Vec<u64> = heads.iter().map(|h| *h as u64).collect();
        if let Some(r) = refusal {
            return refuse(r, loops);
        }
        // callees
        let mut g = Graph::new(&name);
        let mut callee_costs: BTreeMap<String, u64> = BTreeMap::new();
        for b in &blocks {
            for (addr, sym) in &b.calls {
                if callee_costs.contains_key(sym) {
                    continue;
                }
                if self.funcs.iter().any(|x| x.name == *sym) {
                    let r = self.analyse(sym);
                    match r.cycles {
                        Ok(c) => {
                            callee_costs.insert(sym.clone(), c);
                        }
                        Err(XRefusal::Recursion { callee }) => return refuse(XRefusal::Recursion { callee }, loops),
                        Err(_) => return refuse(XRefusal::CalleeRefused { callee: sym.clone() }, loops),
                    }
                } else if let Some(row) = self.tables.callees.iter().find(|c| sym.contains(c.needle.as_str())) {
                    self.used_callees.insert(row.needle.clone());
                    callee_costs.insert(sym.clone(), row.cycles);
                } else {
                    return refuse(XRefusal::UncostedCall { addr: *addr, callee: sym.clone() }, loops);
                }
            }
        }
        for b in &blocks {
            let mut wb = WBlock::new(b.id as u32, b.cost);
            let mut s: Vec<u64> = b.succ.clone();
            s.sort_unstable();
            s.dedup();
            for t in s {
                wb = wb.to(t as u32);
            }
            for (_, sym) in &b.calls {
                wb = wb.calling(sym);
            }
            g.block(wb);
        }
        for (sym, c) in &callee_costs {
            g.callee(sym, *c);
        }
        for row in self.tables.loops.iter().filter(|r| name.contains(&r.symbol) || r.symbol == name) {
            if heads.contains(&(row.header as u32)) {
                g.bound(row.header as u32, row.max_iters);
                self.used_loops.insert((row.symbol.clone(), row.header));
            }
        }
        match analyse(&g) {
            Bound::Cycles(n) => XReport { name, cycles: Ok(n), loops, insns: insns.len() },
            Bound::Unbounded(r) => XReport { name, cycles: Err(XRefusal::Engine(describe_reason(&r))), loops, insns: insns.len() },
        }
    }
}

fn describe_reason(r: &Reason) -> String {
    match r {
        Reason::UnboundedLoop { blocks } => format!("unbounded loop at blocks {}", blocks.iter().map(|b| format!("{b:#x}")).collect::<Vec<_>>().join(", ")),
        Reason::MissingBlock { from, to } => format!("edge {from:#x} -> {to:#x} leaves the graph"),
        Reason::NoEntry => "no entry block".to_string(),
        Reason::UncostedCall { from, callee } => format!("call to `{callee}` in block {from:#x} has no declared cost"),
        Reason::Overflow => "the cost arithmetic overflowed (a saturated sum is not a bound)".to_string(),
    }
}

/// Stale rows: a loop row whose symbol no longer has a loop header at that address, a callee row nothing calls.
pub fn x86_verdict(ctx: &XCtx, tables: &XTables, funcs: &[XFunc], reports: &[XReport]) -> Vec<String> {
    let mut p = Vec::new();
    for r in &tables.loops {
        match funcs.iter().find(|f| f.name.contains(&r.symbol)) {
            None => p.push(format!("STALE x86 loop row: no function matches `{}` in the object", r.symbol)),
            Some(_) => {
                let known = reports.iter().any(|rep| rep.name.contains(&r.symbol) && rep.loops.contains(&r.header));
                let used = ctx.used_loops.contains(&(r.symbol.clone(), r.header));
                if !known && !used {
                    p.push(format!("STALE x86 loop row: `{}` has no loop header at {:#x} in this object (rebuilt? re-declare against the new addresses)", r.symbol, r.header));
                }
            }
        }
    }
    for c in &tables.callees {
        if !ctx.used_callees.contains(&c.needle) {
            p.push(format!("STALE x86 callee row: nothing in the analysed functions calls `{}`", c.needle));
        }
    }
    p
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tables() -> XTables {
        let c = |m: &str, cy: u64| Ceiling { mnems: m.split('|').map(String::from).collect(), cycles: cy, tabled: true, source: "fixture ceiling for the unit tests".into() };
        XTables {
            ceilings: vec![c("mov|add|sub|cmp|test|xor|inc|push|pop|lea", 1), c("div", 26), c("ret", 1), c("call", 1), c("jmp", 1), c("je|jne|jb|jae", 1), c("ud2", 1)],
            callees: Vec::new(),
            loops: Vec::new(),
            assume: [("MEM_ACCESS", 300u64), ("STACK_ACCESS", 300), ("BRANCH_PENALTY", 20)].into_iter().map(|(k, v)| (k.to_string(), v)).collect(),
        }
    }

    const STRAIGHT: &str = "0000000000000000 <straight>:\n   0:\tmov    rax,rdi\n   3:\tadd    rax,0x1\n   7:\tret\n";
    const LOOPY: &str = "0000000000000000 <looper>:\n   0:\txor    eax,eax\n   2:\tinc    rax\n   5:\tcmp    rax,rdi\n   8:\tjb     2 <looper+0x2>\n   a:\tret\n";
    const INDIRECT: &str = "0000000000000000 <ind>:\n   0:\tcall   rax\n   2:\tret\n";
    const REP: &str = "0000000000000000 <repper>:\n   0:\trep movs QWORD PTR es:[rdi],QWORD PTR ds:[rsi]\n   3:\tret\n";
    const UNKNOWN: &str = "0000000000000000 <odd>:\n   0:\tvfmadd231pd ymm0,ymm1,ymm2\n   5:\tret\n";
    const CALLS: &str = "0000000000000000 <caller>:\n   0:\tcall   10 <callee>\t1: R_X86_64_PLT32\tcallee-0x4\n   5:\tret\n\n0000000000000010 <callee>:\n  10:\tmov    rax,rdi\n  13:\tret\n";
    const MEM: &str = "0000000000000000 <loader>:\n   0:\tmov    rax,QWORD PTR [rdi+0x8]\n   4:\tret\n";

    fn run(text: &str, sym: &str, t: &XTables) -> XReport {
        let f = parse_objdump(text);
        let mut cx = XCtx::new(&f, t);
        cx.analyse(sym)
    }

    #[test]
    fn straight_line_code_is_the_sum_of_its_ceilings_plus_the_named_charges() {
        // mov 1 + add 1 + ret (1 + STACK 300 + BRANCH 20)
        assert_eq!(run(STRAIGHT, "straight", &tables()).cycles, Ok(1 + 1 + 1 + 300 + 20));
    }

    #[test]
    fn a_memory_operand_is_charged_the_named_memory_price_and_the_price_is_the_assumptions_not_a_constant() {
        let a = run(MEM, "loader", &tables()).cycles.unwrap();
        let mut t = tables();
        t.assume.insert("MEM_ACCESS".into(), 10);
        let b = run(MEM, "loader", &t).cycles.unwrap();
        assert_eq!(a - b, 290, "changing MEM_ACCESS by 290 must change the bound by 290 for one access");
    }

    /// **PLANT: a loop with no declared bound is refused; the same loop with a row is bounded and grows with the bound.**
    #[test]
    fn plant_an_undeclared_loop_is_refused_and_a_declared_one_is_bounded() {
        let r = run(LOOPY, "looper", &tables());
        assert!(matches!(r.cycles, Err(XRefusal::Engine(ref s)) if s.contains("unbounded loop")), "{:?}", r.cycles);
        assert_eq!(r.loops, vec![2], "the loop header is the target of the back edge");
        let row = |n: u64| XLoop { symbol: "looper".into(), header: 2, max_iters: n, evidence: "fixture: the counter reaches rdi".into() };
        let (mut t10, mut t20) = (tables(), tables());
        t10.loops.push(row(10));
        t20.loops.push(row(20));
        let (a, b) = (run(LOOPY, "looper", &t10).cycles.unwrap(), run(LOOPY, "looper", &t20).cycles.unwrap());
        assert!(b > a, "the declared bound must reach the cycle count ({a} vs {b})");
    }

    #[test]
    fn indirect_rep_and_unknown_instructions_are_refused_by_name() {
        assert!(matches!(run(INDIRECT, "ind", &tables()).cycles, Err(XRefusal::Indirect { .. })));
        assert!(matches!(run(REP, "repper", &tables()).cycles, Err(XRefusal::Rep { .. })));
        assert!(matches!(run(UNKNOWN, "odd", &tables()).cycles, Err(XRefusal::UnknownMnemonic { ref mnem, .. }) if mnem == "vfmadd231pd"));
    }

    #[test]
    fn a_call_inside_the_object_adds_the_callees_bound() {
        let t = tables();
        let callee = run(CALLS, "callee", &t).cycles.unwrap();
        let caller = run(CALLS, "caller", &t).cycles.unwrap();
        assert!(caller > callee, "the caller carries the callee's {callee}, got {caller}");
    }

    #[test]
    fn a_call_outside_the_object_needs_a_declared_cost() {
        let text = "0000000000000000 <caller>:\n   0:\tcall   0 <x>\t1: R_X86_64_PLT32\tsome_external_fn-0x4\n   5:\tret\n";
        assert!(matches!(run(text, "caller", &tables()).cycles, Err(XRefusal::UncostedCall { ref callee, .. }) if callee == "some_external_fn"));
        let mut t = tables();
        t.callees.push(XCallee { needle: "some_external".into(), cycles: 77, evidence: "fixture: declared by the test itself".into() });
        assert!(run(text, "caller", &t).cycles.unwrap() >= 77);
    }

    #[test]
    fn a_panic_call_ends_the_path() {
        let text = "0000000000000000 <f>:\n   0:\ttest   rdi,rdi\n   3:\tje     9 <f+0x9>\n   5:\tmov    rax,rdi\n   8:\tret\n   9:\tcall   0 <x>\t0xa: R_X86_64_PLT32\t_RNvNtCs_4core9panicking5panic-0x4\n";
        assert!(run(text, "f", &tables()).cycles.is_ok(), "{:?}", run(text, "f", &tables()).cycles);
    }

    #[test]
    fn recursion_is_refused() {
        let text = "0000000000000000 <rec>:\n   0:\tcall   0 <rec>\t1: R_X86_64_PLT32\trec-0x4\n   5:\tret\n";
        assert!(matches!(run(text, "rec", &tables()).cycles, Err(XRefusal::Recursion { .. }) | Err(XRefusal::CalleeRefused { .. })), "{:?}", run(text, "rec", &tables()).cycles);
    }

    #[test]
    fn parser_reads_addresses_mnemonics_operands_and_relocations() {
        let f = parse_objdump(CALLS);
        assert_eq!(f.len(), 2);
        let call = &f[0].insns[0];
        assert_eq!((call.addr, call.mnem.as_str()), (0, "call"));
        assert_eq!(call.reloc, Some(("R_X86_64_PLT32".into(), "callee".into())));
    }

    #[test]
    fn assumptions_must_name_the_memory_and_branch_prices() {
        assert!(parse_assumptions("MEM_ACCESS\t300\tcold miss price chosen by SYNTHYRION, not Intel-published\n").is_err());
    }
}
