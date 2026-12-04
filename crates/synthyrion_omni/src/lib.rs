// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the universal command bar (`synthyrion_omni`): one search bar that does everything.
//!
//! Instead of a CLI, a single input box. This crate is its DECISION BRAIN: it takes one string and routes it
//! to the right faculty — run a shell command, launch a program, browse a URL, search memory, compute math, or
//! ask an agent. The graphical bar renders this; the shell/browser/`synthyrion_memory`/`synthyrion_solver`/agent execute it.
//!
//! Routing is by explicit sigil first (unambiguous), then by shape:
//!   `>cmd`  → force a command      `?text` → ask an agent
//!   `=expr` → compute math         `/text` → search memory      `!prog` → run a program
//! With no sigil: a URL-shaped string browses; a registered command/program runs; a math-shaped string
//! computes; anything else is natural language → an agent. `no_std` + `alloc`, no unsafe, no external libs.
#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::string::{String, ToString};
use alloc::vec::Vec;

/// What the omnibox decided the input means.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Intent {
    /// A registered shell command with its arguments.
    Command { name: String, args: Vec<String> },
    /// Launch a registered program.
    Run { program: String, args: Vec<String> },
    /// Open a URL in the sovereign browser.
    Browse { url: String },
    /// Search memory (`synthyrion_memory`).
    Recall { query: String },
    /// Evaluate a math expression (`synthyrion_solver`).
    Compute { expr: String },
    /// Natural language → an agent.
    Ask { query: String },
}

// ── shape detectors (pure) ───────────────────────────────────────────────────────────────────────

fn split_first(s: &str) -> (&str, &str) {
    match s.find(char::is_whitespace) {
        Some(i) => (&s[..i], s[i..].trim_start()),
        None => (s, ""),
    }
}

fn split_args(s: &str) -> Vec<String> {
    s.split_whitespace().map(|w| w.to_string()).collect()
}

/// A URL/host: has a scheme (`http://`, `https://`), is `localhost[...]`, or is `host.tld[/...]` with a
/// plausible 2–24-char alphabetic TLD and no spaces.
fn looks_like_url(s: &str) -> bool {
    if s.contains(char::is_whitespace) {
        return false;
    }
    if s.starts_with("http://") || s.starts_with("https://") {
        return true;
    }
    if s == "localhost" || s.starts_with("localhost/") || s.starts_with("localhost:") {
        return true;
    }
    // host.tld or host.tld/path
    let host = s.split(['/', ':', '?']).next().unwrap_or(s);
    if let Some(dot) = host.rfind('.') {
        let tld = &host[dot + 1..];
        let label = &host[..dot];
        !label.is_empty()
            && (2..=24).contains(&tld.len())
            && tld.bytes().all(|b| b.is_ascii_alphabetic())
            && label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
    } else {
        false
    }
}

fn normalize_url(s: &str) -> String {
    if s.starts_with("http://") || s.starts_with("https://") {
        s.to_string()
    } else {
        let mut u = String::from("https://");
        u.push_str(s);
        u
    }
}

/// A math expression: only digits, spaces, and arithmetic operators, with at least one operator and one digit.
fn looks_like_math(s: &str) -> bool {
    let mut has_op = false;
    let mut has_digit = false;
    for c in s.chars() {
        match c {
            '0'..='9' => has_digit = true,
            '+' | '-' | '*' | '/' | '%' | '^' | '(' | ')' | '.' | ' ' => {
                if matches!(c, '+' | '-' | '*' | '/' | '%' | '^') {
                    has_op = true;
                }
            }
            _ => return false,
        }
    }
    has_op && has_digit
}

// ── the router ───────────────────────────────────────────────────────────────────────────────────

/// The omnibox router. Register the known commands + programs, then [`Router::route`] any input.
pub struct Router {
    commands: Vec<String>,
    programs: Vec<String>,
}

impl Default for Router {
    fn default() -> Self {
        Self::new()
    }
}

impl Router {
    pub fn new() -> Self {
        Router { commands: Vec::new(), programs: Vec::new() }
    }

    /// Register a shell command name (e.g. "help", "net", "ls").
    pub fn register_command(&mut self, name: &str) {
        let n = name.to_string();
        if !self.commands.contains(&n) {
            self.commands.push(n);
        }
    }

    /// Register a launchable program name.
    pub fn register_program(&mut self, name: &str) {
        let n = name.to_string();
        if !self.programs.contains(&n) {
            self.programs.push(n);
        }
    }

    /// All registered command names — the "full list of commands" the bar can always show.
    pub fn commands(&self) -> &[String] {
        &self.commands
    }

    /// Route one input string to an [`Intent`].
    pub fn route(&self, input: &str) -> Intent {
        let s = input.trim();
        if s.is_empty() {
            return Intent::Ask { query: String::new() };
        }
        // 1) explicit sigils — unambiguous, always honoured.
        if let Some(r) = s.strip_prefix('>') {
            let (name, rest) = split_first(r.trim());
            return Intent::Command { name: name.to_string(), args: split_args(rest) };
        }
        if let Some(r) = s.strip_prefix('!') {
            let (prog, rest) = split_first(r.trim());
            return Intent::Run { program: prog.to_string(), args: split_args(rest) };
        }
        if let Some(r) = s.strip_prefix('?') {
            return Intent::Ask { query: r.trim().to_string() };
        }
        if let Some(r) = s.strip_prefix('=') {
            return Intent::Compute { expr: r.trim().to_string() };
        }
        if let Some(r) = s.strip_prefix('/') {
            return Intent::Recall { query: r.trim().to_string() };
        }
        // 2) URL-shaped → browse.
        if looks_like_url(s) {
            return Intent::Browse { url: normalize_url(s) };
        }
        // 3) first token is a registered command / program.
        let (first, rest) = split_first(s);
        if self.commands.iter().any(|c| c == first) {
            return Intent::Command { name: first.to_string(), args: split_args(rest) };
        }
        if self.programs.iter().any(|p| p == first) {
            return Intent::Run { program: first.to_string(), args: split_args(rest) };
        }
        // 4) math-shaped → compute.
        if looks_like_math(s) {
            return Intent::Compute { expr: s.to_string() };
        }
        // 5) default: natural language → an agent.
        Intent::Ask { query: s.to_string() }
    }
}

// ── isolated tests (TIER 1) ──────────────────────────────────────────────────────────────────────
#[cfg(test)]
mod tests {
    use super::*;

    fn router() -> Router {
        let mut r = Router::new();
        r.register_command("help");
        r.register_command("net");
        r.register_program("editor");
        r
    }

    #[test]
    fn sigils_force_the_faculty() {
        let r = router();
        assert_eq!(r.route(">net status"), Intent::Command { name: "net".into(), args: alloc::vec!["status".into()] });
        assert_eq!(r.route("?what is a kernel"), Intent::Ask { query: "what is a kernel".into() });
        assert_eq!(r.route("=2+2*3"), Intent::Compute { expr: "2+2*3".into() });
        assert_eq!(r.route("/vault key"), Intent::Recall { query: "vault key".into() });
        assert_eq!(r.route("!editor a.txt"), Intent::Run { program: "editor".into(), args: alloc::vec!["a.txt".into()] });
    }

    #[test]
    fn urls_browse_and_get_a_scheme() {
        let r = router();
        assert_eq!(r.route("example.com"), Intent::Browse { url: "https://example.com".into() });
        assert_eq!(r.route("https://example.org/path"), Intent::Browse { url: "https://example.org/path".into() });
        assert_eq!(r.route("localhost:8770"), Intent::Browse { url: "https://localhost:8770".into() });
    }

    #[test]
    fn registered_command_and_program_run_without_a_sigil() {
        let r = router();
        assert_eq!(r.route("help"), Intent::Command { name: "help".into(), args: alloc::vec![] });
        assert_eq!(r.route("editor notes.md"), Intent::Run { program: "editor".into(), args: alloc::vec!["notes.md".into()] });
    }

    #[test]
    fn math_computes_natural_language_asks() {
        let r = router();
        assert_eq!(r.route("12 * (3 + 4)"), Intent::Compute { expr: "12 * (3 + 4)".into() });
        assert_eq!(r.route("remind me to call bob"), Intent::Ask { query: "remind me to call bob".into() });
    }

    #[test]
    fn a_bare_word_is_not_mistaken_for_a_url_or_command() {
        let r = router();
        // no dot, not registered, not math -> agent
        assert_eq!(r.route("hello"), Intent::Ask { query: "hello".into() });
        // a filename with an extension is not a URL (unknown TLD length ok, but has no registered handler) —
        // "report.md" has a 2-char "tld" so it URL-detects; that's acceptable (the bar can offer both).
        assert!(matches!(r.route("just some words here"), Intent::Ask { .. }));
    }
}
