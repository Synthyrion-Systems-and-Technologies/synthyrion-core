// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Human-readable specification format for [`Automaton`](crate::Automaton) monitors.
//!
//! A monitor built from bare integers works, but its violation reports read like
//! `state 1, event 0` — which is exactly the wrong thing to be handed at 3am. This module parses a
//! small named format so the same fault reports as
//! `'acquire' not permitted in state 'locked'`.
//!
//! ```text
//! # lines starting with '#' are comments
//! name:    mutual_exclusion
//! states:  unlocked locked
//! events:  acquire release
//! initial: unlocked
//!
//! unlocked -acquire-> locked
//! locked   -release-> unlocked
//! ```
//!
//! Anything not listed as a transition is forbidden — the safe default, since forgetting to *permit*
//! something surfaces immediately in testing, while forgetting to *forbid* something surfaces in
//! production.
//!
//! The format is parsed by hand rather than via a config crate: this crate stays dependency-free and
//! `no_std`, and the grammar is small enough that a real parser would be more code than the thing it
//! parses.

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::{Automaton, Violation};

/// Why a specification failed to parse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecError {
    /// 1-based line number in the source.
    pub line: usize,
    /// What went wrong.
    pub message: String,
}

impl SpecError {
    fn at(line: usize, message: impl Into<String>) -> Self {
        SpecError {
            line,
            message: message.into(),
        }
    }
}

/// A parsed specification: an automaton plus the names that make its reports legible.
#[derive(Clone, Debug)]
pub struct Spec {
    /// The monitor name.
    pub name: String,
    /// The compiled automaton.
    pub automaton: Automaton,
    /// State names, indexed by state id.
    pub states: Vec<String>,
    /// Event names, indexed by event id.
    pub events: Vec<String>,
}

impl Spec {
    /// The id of a named event, if it exists.
    pub fn event_id(&self, name: &str) -> Option<usize> {
        self.events.iter().position(|e| e == name)
    }

    /// The id of a named state, if it exists.
    pub fn state_id(&self, name: &str) -> Option<usize> {
        self.states.iter().position(|s| s == name)
    }

    /// The name of a state id, or `?` if out of range.
    pub fn state_name(&self, id: usize) -> &str {
        self.states.get(id).map(|s| s.as_str()).unwrap_or("?")
    }

    /// The name of an event id, or `?` if out of range.
    pub fn event_name(&self, id: usize) -> &str {
        self.events.get(id).map(|e| e.as_str()).unwrap_or("?")
    }

    /// Translate a trace of event names into event ids, reporting the first unknown name.
    pub fn encode_trace(&self, names: &[&str]) -> Result<Vec<usize>, String> {
        names
            .iter()
            .map(|n| {
                self.event_id(n).ok_or_else(|| {
                    format!("unknown event '{n}' (known: {})", self.events.join(", "))
                })
            })
            .collect()
    }

    /// A human-readable description of a violation.
    pub fn describe(&self, v: &Violation) -> String {
        format!(
            "event '{}' is not permitted in state '{}' (at event #{})",
            self.event_name(v.event),
            self.state_name(v.state),
            v.position
        )
    }
}

/// Parse a specification.
pub fn parse(src: &str) -> Result<Spec, SpecError> {
    let mut name = String::from("unnamed");
    let mut states: Vec<String> = Vec::new();
    let mut events: Vec<String> = Vec::new();
    let mut initial: Option<String> = None;
    // Transitions are collected as names first, because a rule may legally appear before... no: the
    // header must come first, but collecting keeps the two passes separate and the errors precise.
    let mut rules: Vec<(usize, String, String, String)> = Vec::new();

    for (i, raw) in src.lines().enumerate() {
        let lineno = i + 1;
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }

        if let Some(rest) = line.strip_prefix("name:") {
            name = rest.trim().to_string();
        } else if let Some(rest) = line.strip_prefix("states:") {
            states = rest.split_whitespace().map(|s| s.to_string()).collect();
        } else if let Some(rest) = line.strip_prefix("events:") {
            events = rest.split_whitespace().map(|s| s.to_string()).collect();
        } else if let Some(rest) = line.strip_prefix("initial:") {
            initial = Some(rest.trim().to_string());
        } else {
            // A transition: `from -event-> to`
            let Some((from, tail)) = line.split_once('-') else {
                return Err(SpecError::at(
                    lineno,
                    "expected `from -event-> to` or a header key",
                ));
            };
            let Some((event, to)) = tail.split_once("->") else {
                return Err(SpecError::at(lineno, "missing `->` in transition"));
            };
            rules.push((
                lineno,
                from.trim().to_string(),
                event.trim().to_string(),
                to.trim().to_string(),
            ));
        }
    }

    if states.is_empty() {
        return Err(SpecError::at(0, "no `states:` declared"));
    }
    if events.is_empty() {
        return Err(SpecError::at(0, "no `events:` declared"));
    }
    if let Some(dup) = first_duplicate(&states) {
        return Err(SpecError::at(0, format!("duplicate state name '{dup}'")));
    }
    if let Some(dup) = first_duplicate(&events) {
        return Err(SpecError::at(0, format!("duplicate event name '{dup}'")));
    }

    let idx = |v: &Vec<String>, n: &str| v.iter().position(|x| x == n);
    let initial_name = initial.unwrap_or_else(|| states[0].clone());
    let initial_id = idx(&states, &initial_name).ok_or_else(|| {
        SpecError::at(0, format!("initial state '{initial_name}' is not declared"))
    })?;

    let mut b = Automaton::builder(states.len(), events.len());
    for (lineno, from, event, to) in rules {
        let f = idx(&states, &from)
            .ok_or_else(|| SpecError::at(lineno, format!("unknown state '{from}'")))?;
        let e = idx(&events, &event)
            .ok_or_else(|| SpecError::at(lineno, format!("unknown event '{event}'")))?;
        let t = idx(&states, &to)
            .ok_or_else(|| SpecError::at(lineno, format!("unknown state '{to}'")))?;

        // Determinism is enforced here rather than silently last-write-wins: two rules for the same
        // (state, event) mean the author believes something the automaton cannot express.
        if b.peek(f, e).is_some() {
            return Err(SpecError::at(
                lineno,
                format!(
                    "duplicate rule for '{from}' on '{event}' — automata must be deterministic"
                ),
            ));
        }
        b = b.transition(f, e, t);
    }

    Ok(Spec {
        name,
        automaton: b.build(initial_id),
        states,
        events,
    })
}

fn first_duplicate(v: &[String]) -> Option<&String> {
    v.iter()
        .enumerate()
        .find_map(|(i, x)| v[..i].contains(x).then_some(x))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Monitor;

    const LOCK: &str = "
# a lock must alternate
name:    mutual_exclusion
states:  unlocked locked
events:  acquire release
initial: unlocked

unlocked -acquire-> locked
locked   -release-> unlocked
";

    #[test]
    fn parses_and_compiles_a_spec() {
        let spec = parse(LOCK).expect("parses");
        assert_eq!(spec.name, "mutual_exclusion");
        assert_eq!(spec.states, ["unlocked", "locked"]);
        assert_eq!(spec.events, ["acquire", "release"]);
        assert_eq!(spec.automaton.initial(), 0);

        let mut m = Monitor::new(spec.automaton.clone());
        let trace = spec
            .encode_trace(&["acquire", "release", "acquire"])
            .unwrap();
        assert!(m.run(&trace).is_ok());
    }

    #[test]
    fn violations_are_reported_with_names_not_integers() {
        let spec = parse(LOCK).expect("parses");
        let mut m = Monitor::new(spec.automaton.clone());
        let _ = m.step(spec.event_id("acquire").unwrap());
        let _ = m.step(spec.event_id("acquire").unwrap());

        let v = m.first_violation().expect("violated");
        assert_eq!(
            spec.describe(&v),
            "event 'acquire' is not permitted in state 'locked' (at event #1)"
        );
    }

    #[test]
    fn a_nondeterministic_spec_is_rejected_rather_than_silently_resolved() {
        let src = "
states: a b c
events: go
initial: a
a -go-> b
a -go-> c
";
        let err = parse(src).expect_err("must reject");
        assert!(
            err.message.contains("deterministic"),
            "got: {}",
            err.message
        );
    }

    #[test]
    fn unknown_names_are_reported_with_line_numbers() {
        let src = "
states: a b
events: go
initial: a
a -go-> zzz
";
        let err = parse(src).expect_err("must reject");
        assert_eq!(err.line, 5);
        assert!(err.message.contains("zzz"));
    }

    #[test]
    fn unknown_event_names_in_a_trace_are_reported_helpfully() {
        let spec = parse(LOCK).expect("parses");
        let err = spec
            .encode_trace(&["acquire", "unlok"])
            .expect_err("must reject");
        assert!(
            err.contains("unlok") && err.contains("acquire, release"),
            "got: {err}"
        );
    }
}
