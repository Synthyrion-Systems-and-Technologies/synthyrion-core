// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The tiny expression language of the WCET tables: a loop bound or a callee cost is not a bare number but a formula over NAMED kernel capacities, so that changing a capacity
//! (`MAX_TASKS`) changes every bound that depends on it, and a bound can never silently disagree with the limit the kernel enforces.
//!
//! ```text
//! expr  := term ('+' term)*
//! term  := atom ('*' atom)*
//! atom  := integer | NAME | btree(expr) | ceil_div(expr, expr) | assert_le(expr, expr) | max(expr, ...) | @crate::function | '(' expr ')'
//! ```
//! `assert_le(a, b)` is 0 when a <= b and an ERROR otherwise: a cost that is only true for inputs up to a size states that size, and the table stops loading when the code's own
//! capacity no longer fits it. `@crate::function` is the bound the analyser derives for that function (resolved by the caller of `eval_with`).
//!
//! `btree(N)` is the declared cost, in MIR statements, of ONE lookup/insert/remove in a `BTreeMap`/`BTreeSet` of at most N entries: the tree has fanout >= 6 (B = 6), so its height is at
//! most `1 + ceil(log6(N + 1))`, a node is searched linearly over at most `2B - 1 = 11` keys, and one key comparison is costed at `KEY_STEP` statements. It is a DECLARED model of
//! `alloc`'s algorithm (the standard library is not analysed), with the margin stated in `KEY_STEP`.

use std::collections::BTreeMap;

/// Named capacities: `NAME -> value`, each checked against the source constant it names.
pub type Consts = BTreeMap<String, u64>;

/// MIR statements charged per key comparison inside a B-tree node search (an `Ord::cmp` call, a match on its result, an index bump), with margin.
pub const KEY_STEP: u64 = 12;
/// Keys searched per node at most (`2B - 1`, B = 6).
pub const KEYS_PER_NODE: u64 = 11;
/// Fixed per-operation overhead (entry, rebalancing bookkeeping, return), with margin.
pub const OP_FIXED: u64 = 40;

/// Height of a B-tree (B = 6) holding at most `n` entries: `1 + ceil(log6(n + 1))`.
pub fn btree_height(n: u64) -> u64 {
    let (mut h, mut cap) = (1u64, 1u64);
    while cap < n.saturating_add(1) {
        cap = cap.saturating_mul(6);
        h += 1;
    }
    h
}

pub fn btree_cost(n: u64) -> u64 {
    OP_FIXED + btree_height(n) * KEYS_PER_NODE * KEY_STEP
}

/// Where the path of an `@` atom ends. A path is `crate::module::function`, or a trait-impl method spelled the way the census names it, `crate::module::<Type as Trait>::method`:
/// inside `<` .. `>` any character (spaces included) belongs to the path, outside them only letters, digits, `_` and `:`.
fn path_end(b: &[u8], st: usize) -> usize {
    let (mut i, mut depth) = (st, 0usize);
    while i < b.len() {
        let ch = b[i];
        if ch == b'<' {
            depth += 1;
        } else if ch == b'>' && depth > 0 {
            depth -= 1;
        } else if depth == 0 && ch == b'{' {
            // a closure segment, spelled the way rustc names the body: `{closure#<digits>}` (F29 batch L: the callback of UserSpace::pages is costed from its two closures)
            match closure_segment(b, i) {
                Some(end) => {
                    i = end;
                    continue;
                }
                None => break,
            }
        } else if depth == 0 && !((ch as char).is_ascii_alphanumeric() || ch == b'_' || ch == b':') {
            break;
        }
        i += 1;
    }
    i
}

/// The end of a `{closure#<digits>}` segment that starts at `i`, or None when the bytes there are anything else (a path never contains another brace form).
fn closure_segment(b: &[u8], i: usize) -> Option<usize> {
    if cfg!(feature = "plant_wcet_closure_path_cut") {
        return None;
    }
    let rest = b.get(i..)?.strip_prefix(b"{closure#")?;
    let digits = rest.iter().take_while(|c| c.is_ascii_digit()).count();
    (digits > 0 && rest.get(digits) == Some(&b'}')).then_some(i + "{closure#".len() + digits + 1)
}

struct P<'a> {
    s: &'a [u8],
    i: usize,
    c: &'a Consts,
    r: &'a dyn Fn(&str) -> Option<u64>,
}

impl P<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && (self.s[self.i] as char).is_whitespace() {
            self.i += 1;
        }
    }
    fn eat(&mut self, ch: u8) -> bool {
        self.ws();
        if self.s.get(self.i) == Some(&ch) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn expr(&mut self) -> Result<u64, String> {
        let mut v = self.term()?;
        while self.eat(b'+') {
            v = v.checked_add(self.term()?).ok_or("overflow")?;
        }
        Ok(v)
    }
    fn term(&mut self) -> Result<u64, String> {
        let mut v = self.atom()?;
        while self.eat(b'*') {
            v = v.checked_mul(self.atom()?).ok_or("overflow")?;
        }
        Ok(v)
    }
    fn atom(&mut self) -> Result<u64, String> {
        self.ws();
        if self.eat(b'(') {
            let v = self.expr()?;
            if !self.eat(b')') {
                return Err("missing ')'".into());
            }
            return Ok(v);
        }
        if self.s.get(self.i) == Some(&b'@') {
            let st = self.i + 1;
            self.i = path_end(self.s, st);
            let path = std::str::from_utf8(&self.s[st..self.i]).unwrap_or("");
            return (self.r)(path).ok_or_else(|| format!("@{path} is not bounded (yet)"));
        }
        let st = self.i;
        while self.i < self.s.len() && ((self.s[self.i] as char).is_ascii_alphanumeric() || self.s[self.i] == b'_') {
            self.i += 1;
        }
        let word = std::str::from_utf8(&self.s[st..self.i]).unwrap_or("");
        if word.is_empty() {
            return Err(format!("expected a number or a name at column {}", st + 1));
        }
        if let Ok(n) = word.parse::<u64>() {
            return Ok(n);
        }
        if word == "max" {
            // `max(a, b, ...)`: the worst of several alternatives (one derived row per implementor of a trait, the cost of a call through the trait is the worst of them)
            if !self.eat(b'(') {
                return Err("max needs '('".into());
            }
            let mut best = self.expr()?;
            while self.eat(b',') {
                best = best.max(self.expr()?);
            }
            if !self.eat(b')') {
                return Err("max missing ')'".into());
            }
            return Ok(best);
        }
        if word == "btree" || word == "ceil_div" || word == "assert_le" {
            if !self.eat(b'(') {
                return Err(format!("{word} needs '('"));
            }
            let a = self.expr()?;
            let out = if word == "btree" {
                btree_cost(a)
            } else if word == "assert_le" {
                if !self.eat(b',') {
                    return Err("assert_le needs ', limit'".into());
                }
                let lim = self.expr()?;
                if a > lim {
                    return Err(format!("assert_le: {a} > {lim} -- the cost below was only declared for inputs up to {lim}"));
                }
                0
            } else {
                if !self.eat(b',') {
                    return Err("ceil_div needs ', divisor'".into());
                }
                let d = self.expr()?;
                if d == 0 {
                    return Err("ceil_div by zero".into());
                }
                a.div_ceil(d)
            };
            if !self.eat(b')') {
                return Err(format!("{word} missing ')'"));
            }
            return Ok(out);
        }
        self.c.get(word).copied().ok_or_else(|| format!("unknown capacity name `{word}` (declare it in wcet_constants.tsv)"))
    }
}

/// Evaluate an expression against the declared capacities (no derived `@` atoms).
pub fn eval(text: &str, consts: &Consts) -> Result<u64, String> {
    eval_with(text, consts, &|_| None)
}

/// Evaluate with a resolver for `@crate::function` atoms.
pub fn eval_with(text: &str, consts: &Consts, resolve: &dyn Fn(&str) -> Option<u64>) -> Result<u64, String> {
    let mut p = P { s: text.as_bytes(), i: 0, c: consts, r: resolve };
    let v = p.expr()?;
    p.ws();
    if p.i != p.s.len() {
        return Err(format!("unexpected `{}` after the expression", &text[p.i..]));
    }
    Ok(v)
}

/// Every `@crate::function` an expression mentions.
pub fn derived_paths(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'@' {
            let st = i + 1;
            i = path_end(b, st);
            out.push(text[st..i].to_string());
        } else {
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn c() -> Consts {
        [("MAX_TASKS".to_string(), 1024u64), ("TWO".to_string(), 2)].into_iter().collect()
    }
    #[test]
    fn arithmetic_and_names() {
        assert_eq!(eval("2 + 3 * 4", &c()), Ok(14));
        assert_eq!(eval("MAX_TASKS * TWO", &c()), Ok(2048));
        assert_eq!(eval("ceil_div(MAX_TASKS, 3)", &c()), Ok(342));
        assert!(eval("NOPE", &c()).unwrap_err().contains("unknown capacity"));
        assert!(eval("2 +", &c()).is_err());
        assert!(eval("2 3", &c()).is_err());
        assert_eq!(eval("assert_le(2, 5) + 7", &c()), Ok(7));
        assert!(eval("assert_le(6, 5)", &c()).unwrap_err().contains("only declared"));
        assert_eq!(eval_with("@k::f * 2", &c(), &|p| (p == "k::f").then_some(21)), Ok(42));
        assert!(eval("@k::f", &c()).unwrap_err().contains("not bounded"));
        assert_eq!(derived_paths("3 + @a::b + 2 * @c::d::e"), vec!["a::b".to_string(), "c::d::e".to_string()]);
        assert_eq!(eval("max(3, 9, 4) + 1", &c()), Ok(10));
        assert!(eval("max(3, 9", &c()).is_err());
        let m = "max(@k::m::<A as T>::f, @k::m::<B<'_> as T>::f) + 1";
        assert_eq!(derived_paths(m), vec!["k::m::<A as T>::f".to_string(), "k::m::<B<'_> as T>::f".to_string()]);
        assert_eq!(eval_with(m, &c(), &|p| Some(if p.contains("<A ") { 5 } else { 8 })), Ok(9));
    }
    /// A derived row may name a closure body (`parent::{closure#n}`); any other brace ends the path (plant_wcet_closure_path_cut cuts the path at the brace: RED).
    #[test]
    fn a_closure_body_is_a_path_and_no_other_brace_is() {
        let m = "max(@k::m::read::{closure#0}, @k::m::write::{closure#12}) + 1";
        assert_eq!(derived_paths(m), vec!["k::m::read::{closure#0}".to_string(), "k::m::write::{closure#12}".to_string()]);
        assert_eq!(eval_with(m, &c(), &|p| Some(if p.ends_with("{closure#0}") { 5 } else if p.ends_with("{closure#12}") { 8 } else { 1000 })), Ok(9));
        assert_eq!(derived_paths("@k::f::{closure#0}::{closure#1}"), vec!["k::f::{closure#0}::{closure#1}".to_string()]);
        for bad in ["@k::f::{closure#}", "@k::f::{closure#x}", "@k::f::{closure#1", "@k::f::{other}"] {
            assert_eq!(derived_paths(bad), vec!["k::f::".to_string()], "{bad}");
        }
    }
    #[test]
    fn btree_cost_grows_with_the_capacity_not_linearly() {
        assert_eq!(btree_height(5), 2);
        assert_eq!(btree_height(1024), 5); // 6^4 = 1296 >= 1025
        assert!(btree_cost(1_000_000) > btree_cost(1024));
        assert!(btree_cost(1_000_000) < 2 * btree_cost(1024), "logarithmic, not linear");
        assert_eq!(eval("btree(MAX_TASKS)", &c()), Ok(btree_cost(1024)));
    }
}
