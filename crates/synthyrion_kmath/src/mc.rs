// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! K21 — kani-class model checking of the KERNEL TREE: the first-party bounded model checker
//! (`synthyrion_prover`, the Kani/CBMC-shaped stack synthyrion_vmir -> synthyrion_vsat -> synthyrion_vcompile) run over the
//! microkernel's dependency-free decision functions in `crates/microkernel/src/pure.rs`.
//!
//! # Why one file, and why it must stay dependency-free
//!
//! The checker compiles a single file with `rustc --crate-type=lib` and lifts its MIR, so it can only
//! reach kernel code that stands alone. `pure.rs` holds exactly that code (the stride scheduler's core and
//! the mapping-overlap predicate), MOVED there from `lib.rs` / `space.rs` for this reason; if anyone makes it
//! depend on the rest of the crate, the file stops compiling standalone and this check says DID NOT RUN
//! rather than passing.
//!
//! # The verdict, and the line it will not blur
//!
//! For every function the checker examines, the panic-freedom property is one of:
//! * `Proven` — sound within the checker's stated encoding;
//! * `Possible` WITH a recorded refusal — the checker hit its own stated limit (a loop beyond its
//!   unwinding bound) and says so. Disclosed BY NAME, never counted as proven and never as a bug;
//! * `Possible` with NO refusal — a reachable panic block the checker could not rule out: a CANDIDATE
//!   panic in kernel code. That FAILS.
//! * `Unknown` — an untrusted input or limit: nothing established; the whole run is `Incomplete`.
//!
//! Disclosed limit: the prover models control flow plus a partial data layer; `Proven` is relative to
//! that encoding (`synthyrion_prover`'s own header says so), and callees outside the file are not re-proven.

use synthyrion_prover::{run::check_file, Verdict};
use std::path::{Path, PathBuf};

/// The kernel file this harness checks.
pub fn kernel_pure_file() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("microkernel").join("src").join("pure.rs")
}

/// The outcome over the kernel's pure file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum McProof {
    /// No candidate panic. `proven` checks proven; `refused` names checks the prover declined at its limit.
    Clean { proven: usize, refused: Vec<String> },
    /// A function has a reachable panic block the checker could not rule out.
    CandidatePanic { function: String, detail: String },
    /// The checker could not run (file does not compile standalone, no rustc) or returned `Unknown`.
    Incomplete { why: String },
}

/// **THE HARNESS.** Model-check `path` (the kernel's `pure.rs` in production; a test may point it elsewhere).
pub fn prove_kernel_pure(path: &Path) -> McProof {
    let session = match check_file(path, synthyrion_vcompile::Bound::default(), synthyrion_vcompile::Target::host()) {
        Ok(s) => s,
        Err(e) => return McProof::Incomplete { why: e },
    };
    if session.checks.is_empty() {
        return McProof::Incomplete { why: "the checker examined no function -- nothing established".into() };
    }
    let (mut proven, mut refused) = (0usize, Vec::new());
    for c in &session.checks {
        match &c.verdict {
            Verdict::Proven => proven += 1,
            Verdict::Possible { detail } => match &c.regime.refusal {
                Some(limit) => refused.push(format!("{} ({:?}): {limit}", c.function, c.property)),
                None => return McProof::CandidatePanic { function: c.function.clone(), detail: detail.clone() },
            },
            Verdict::Unknown { reason } => {
                return McProof::Incomplete { why: format!("{} ({:?}): {reason}", c.function, c.property) }
            }
        }
    }
    McProof::Clean { proven, refused }
}

#[cfg(test)]
#[path = "mc_tests.rs"]
mod mc_tests;
