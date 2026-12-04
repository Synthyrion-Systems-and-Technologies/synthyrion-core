// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **PROOFS FOR THE CONTRACT ITSELF**, driven against a fake backend whose bound set the test
//! chooses.
//!
//! # WHY A FAKE BACKEND IS THE RIGHT INSTRUMENT HERE AND NOT A CHEAT
//!
//! The failing shape this estate keeps finding is **a verdict no input can change**: a decision
//! computed inline from data the function built itself, so no test can put it in front of a
//! violation. [`super::admit`] is the opposite by construction — its verdict is a function of
//! `(required, bound)` and both come from outside it. [`Fake`] is what lets a test supply the
//! second one, which is exactly the *"extract to `verdict(&Facts) -> Status` and test THAT"* repair
//! this tree applies twelve times over.
//!
//! **A fake backend proves nothing about Windows and is not used for that.** Every claim about what
//! is actually bound on this machine is proven in `win_lowbox_tests.rs` against a real child
//! process; the claims here are about the GATE, and the gate is platform-neutral code that compiles
//! on the bare-metal target.

use super::*;

/// A backend that binds exactly what the test says, or refuses to be probed.
struct Fake {
    name: &'static str,
    answer: Result<MechanismSet, Unprobeable>,
}

impl Backend for Fake {
    fn name(&self) -> &'static str {
        self.name
    }
    fn bound(&self) -> Result<MechanismSet, Unprobeable> {
        self.answer
    }
}

fn binding(set: MechanismSet) -> Fake {
    Fake { name: "fake", answer: Ok(set) }
}

// ── THE VOCABULARY ───────────────────────────────────────────────────────────────────────────────

/// **The four names are the four names, and a fifth mechanism cannot be added silently.**
///
/// `Mechanism::ALL.len()` is the denominator of every "n of four" sentence in this tree — including
/// `exercise::REQUIRED_MECHANISMS.len()`, which this vocabulary must agree with character for
/// character. A DENOMINATOR IS A DISCLOSURE, NEVER A SCORE, and one that can drift is one that can
/// be narrowed.
#[test]
fn the_four_mechanism_names_are_exactly_the_four_the_validator_requires() {
    let names: Vec<&str> = Mechanism::ALL.iter().map(|m| m.name()).collect();
    assert_eq!(
        names,
        vec![
            "filesystem confinement",
            "network confinement",
            "resource capping",
            "kill on job close",
        ],
        "left = this contract's mechanism names; right = `exercise::REQUIRED_MECHANISMS`' first \
         column, character for character. TWO SPELLINGS OF ONE QUESTION is a defect shape this \
         estate has found three times in a day, and the reader lacking the concept always decides"
    );
    assert_eq!(
        (Mechanism::ALL.len(), MechanismSet::ALL.len()),
        (4, 4),
        "left = (mechanisms declared, mechanisms in the ALL set); right = (4, 4). `MechanismSet::ALL` \
         is built FROM `Mechanism::ALL` so a fifth variant is one it cannot silently omit"
    );
}

/// **`parse` does not fall back to a weaker arm** — the `synthyrion_watchctl::ledger::Digest::parse` rule.
#[test]
fn an_unrecognised_mechanism_name_is_none_and_never_a_fallback() {
    for m in Mechanism::ALL {
        assert_eq!(
            Mechanism::parse(m.name()),
            Some(m),
            "left = `parse({:?})`; right = the mechanism it names. A name that does not round-trip \
             is a vocabulary with two spellings in it",
            m.name()
        );
    }
    for bogus in ["", "filesystem", "Filesystem Confinement", "kill on close", "network"] {
        assert_eq!(
            Mechanism::parse(bogus),
            None,
            "left = `parse({bogus:?})`; right = None. A near-miss that resolved to SOMETHING would \
             let a caller require a mechanism it did not mean — and `kill on close` versus `kill on \
             job close` is exactly the near miss that would happen"
        );
    }
}

// ── THE GATE ─────────────────────────────────────────────────────────────────────────────────────

/// **THE CENTRAL PROOF: a required mechanism the backend does not bind is REFUSED, one at a time.**
///
/// Driven per mechanism rather than once over the set. A single case would be satisfied by an
/// implementation that refused on one hard-coded mechanism and admitted the rest — which is a
/// verdict no input can change, wearing the output of one that can.
#[test]
fn requiring_a_mechanism_the_backend_does_not_bind_is_refused_one_at_a_time() {
    for missing_one in Mechanism::ALL {
        let bound = MechanismSet::ALL.without(MechanismSet::NONE.with(missing_one));
        let backend = binding(bound);
        // Everything else is admitted...
        assert!(
            admit(&backend, bound).is_ok(),
            "a backend was refused the exact set it binds, with `{}` absent from both",
            missing_one.name()
        );
        // ...and the one it lacks is not.
        let got = admit(&backend, MechanismSet::ALL);
        assert_eq!(
            got,
            Err(Refusal::Unbound {
                backend: "fake",
                required: MechanismSet::ALL,
                bound,
                missing: MechanismSet::NONE.with(missing_one),
            }),
            "left = the verdict when `{}` is required and not bound; right = a refusal naming it. \
             A backend that silently provides less than asked for is the defect this whole \
             programme exists on",
            missing_one.name()
        );
        let rendered = format!("{}", got.unwrap_err());
        assert!(
            rendered.contains(missing_one.name()),
            "THE MESSAGE IS CHECKED AS WELL AS THE VALUE — a refusal that does not name the missing \
             mechanism is one a reader cannot act on. Got: {rendered}"
        );
    }
}

/// **A backend that could not be probed is not a backend that binds nothing.**
///
/// The two produce the same empty set and only one of them is news — the distinction
/// `exercise::HostBox::Absent` already draws. An implementation that mapped `Unprobeable` to
/// `MechanismSet::NONE` would pass every other test in this file.
#[test]
fn a_backend_that_cannot_be_probed_is_refused_as_unprobeable_and_not_as_empty() {
    let broken = Fake {
        name: "fake",
        answer: Err(Unprobeable { backend: "fake", call: "CreateJobObjectW", code: 5 }),
    };
    let empty = binding(MechanismSet::NONE);

    let from_broken = admit(&broken, MechanismSet::NONE.with(Mechanism::ResourceCapping));
    let from_empty = admit(&empty, MechanismSet::NONE.with(Mechanism::ResourceCapping));

    assert_eq!(
        from_broken,
        Err(Refusal::NotProbeable(Unprobeable {
            backend: "fake",
            call: "CreateJobObjectW",
            code: 5
        })),
        "left = the verdict for a backend that could not answer; right = NotProbeable. An \
         INSTRUMENT THAT COULD NOT TAKE A READING MUST NOT LOOK LIKE A READING OF ZERO"
    );
    assert_ne!(
        from_broken, from_empty,
        "a backend that could not be probed and a backend that binds nothing produced the SAME \
         verdict. They are different facts and exactly one of them is news"
    );
    assert!(
        format!("{}", from_broken.unwrap_err()).contains("CreateJobObjectW"),
        "the refusal did not name the call that failed"
    );
}

/// **`MechanismSet::NONE` admits anything, and that is why there is no `Default`.**
///
/// This test exists to hold the reason in place, not to celebrate the behaviour: the derived
/// `Default` for a bitset IS this value, so a `#[derive(Default)]` on `MechanismSet` would make
/// "the caller did not decide" indistinguishable from "the caller decided to require nothing".
#[test]
fn requiring_nothing_admits_a_backend_that_binds_nothing_which_is_why_there_is_no_default() {
    let nothing = binding(MechanismSet::NONE);
    let adm = admit(&nothing, MechanismSet::NONE).expect("requiring nothing is not a refusal");
    assert_eq!(
        (adm.required().len(), adm.bound().len(), adm.unbound().len()),
        (0, 0, 4),
        "left = (required, bound, unbound); right = (0, 0, 4). The report still has to say that all \
         four are unbound — a caller who required nothing is not a caller who was told nothing"
    );
}

// ── THE REPORT ───────────────────────────────────────────────────────────────────────────────────

/// **All four lines, on a GREEN admission, with the unbound ones marked.**
///
/// Driven with one mechanism flipped, so an implementation that printed a constant is caught.
#[test]
fn the_report_names_all_four_on_a_green_run_and_moves_when_the_bound_set_moves() {
    let three = MechanismSet::ALL.without(MechanismSet::NONE.with(Mechanism::NetworkConfinement));
    let with_fs = admit(&binding(three), MechanismSet::NONE.with(Mechanism::FilesystemConfinement))
        .expect("three-of-four admits filesystem confinement");
    let without_fs = admit(
        &binding(three.without(MechanismSet::NONE.with(Mechanism::FilesystemConfinement))),
        MechanismSet::NONE,
    )
    .expect("two-of-four admits nothing");

    let mut a = alloc::string::String::new();
    let mut b = alloc::string::String::new();
    with_fs.write_report(&mut a).expect("report");
    without_fs.write_report(&mut b).expect("report");
    println!("MEASURED report A:\n{a}MEASURED report B:\n{b}");

    for m in Mechanism::ALL {
        assert!(
            a.contains(m.name()) && b.contains(m.name()),
            "`{}` is absent from a report. THIS IS A GREEN ADMISSION and it still has to say what \
             is not bound — a report listing only good news is how the fourth line stops being \
             something a reader can notice.\nA:\n{a}\nB:\n{b}",
            m.name()
        );
        assert!(
            a.contains(m.stops()),
            "the report named `{}` without saying what it stops. A mechanism named without its \
             purpose is a word the reader cannot act on.\n{a}",
            m.name()
        );
    }
    let line_a = a.lines().find(|l| l.contains("filesystem confinement")).expect("fs line in A");
    let line_b = b.lines().find(|l| l.contains("filesystem confinement")).expect("fs line in B");
    assert_eq!(
        (line_a.contains("UNBOUND"), line_b.contains("UNBOUND")),
        (false, true),
        "left = (does report A call filesystem confinement UNBOUND, does report B); right = \
         (no, yes). ONE MECHANISM WAS FLIPPED AND THE REPORT MUST FOLLOW IT.\n  A: {line_a}\n  B: {line_b}"
    );
    assert!(
        a.contains("3 of 4") && b.contains("2 of 4"),
        "the header must carry the count against the full denominator.\nA:\n{a}\nB:\n{b}"
    );
}

// ── SET ALGEBRA ──────────────────────────────────────────────────────────────────────────────────

/// The three set operations [`admit`] and the report are built on, checked over every subset.
///
/// Exhaustive over all 16 subsets rather than a handful of cases: the universe is four elements, so
/// "some examples" and "all of them" cost the same and only one of them is a proof.
#[test]
fn the_set_operations_are_exhaustively_correct_over_all_sixteen_subsets() {
    let subsets: Vec<MechanismSet> = (0u8..16)
        .map(|bits| {
            let mut s = MechanismSet::NONE;
            for (i, m) in Mechanism::ALL.into_iter().enumerate() {
                if bits & (1 << i) != 0 {
                    s = s.with(m);
                }
            }
            s
        })
        .collect();
    for a in &subsets {
        assert_eq!(
            a.iter().count(),
            a.len(),
            "left = how many the iterator yields; right = `len()`. A set whose iterator and \
             cardinality disagree would make the report and the arithmetic tell different stories"
        );
        for m in Mechanism::ALL {
            assert_eq!(
                a.contains(m),
                a.iter().any(|x| x == m),
                "`contains` and `iter` disagree about `{}` in {a}",
                m.name()
            );
        }
        for b in &subsets {
            let diff = a.without(*b);
            for m in Mechanism::ALL {
                assert_eq!(
                    diff.contains(m),
                    a.contains(m) && !b.contains(m),
                    "set difference is wrong for `{}`: ({a}) without ({b}) gave {diff}",
                    m.name()
                );
            }
            assert_eq!(
                a.with_all(*b).len(),
                a.iter().chain(b.iter()).collect::<alloc::collections::BTreeSet<_>>().len(),
                "union cardinality is wrong for ({a}) | ({b})"
            );
        }
    }
    assert_eq!(
        format!("{}", MechanismSet::NONE),
        "none",
        "left = how an empty set renders; right = `none`. An empty string would produce \
         `mechanism(s) missing: ` — a sentence that reads as a formatting bug and gets dismissed \
         as one"
    );
}

/// **THE FIFTH DECLARATION — the half of the `#[cfg(test)]` seal that stayed in `synthyrion_hal` when the
/// backends left, 2026-08-22, lane FP.**
///
/// # Why this test exists, stated as the defect it prevents rather than the property it asserts
///
/// `win_lowbox_tests.rs::every_test_module_in_this_crate_is_declared_under_cfg_test` swept **five**
/// `#[cfg(test)] #[path = "*_tests.rs"] mod proofs;` declarations — `confine.rs`, `win_job.rs`,
/// `win_lowbox.rs`, `win_appcontainer.rs`, `win_prio.rs` — and asserted the COUNT as well as the
/// attribute, so that a declaration renamed out of its sight failed loudly instead of quietly
/// shrinking the sweep.
///
/// The 2026-08-22 split moved the four `win_*` modules to `synthyrion_hal_win_unsafe`. That sweep resolves
/// its subject from `CARGO_MANIFEST_DIR`, so it correctly stopped seeing `confine.rs` and went red
/// at `left: 4, right: 5` — **the only test in the tree that reacted to the split at all.**
///
/// The cheap repair was to change `5` to `4`. That would have been a **silently narrowed
/// denominator** — the estate's most-repeated defect, and the one the original assertion was
/// written to prevent. The count would once again agree with the files it scanned, every test would
/// be green, and NOTHING ANYWHERE would ask whether `confine.rs`'s declaration still carried
/// `#[cfg(test)]`. Dropping the attribute here compiles, ships `confine_tests.rs` into every
/// production build of `synthyrion_hal`, and makes any fake backend it declares reachable from a real
/// `admit` — which is precisely the hazard the sibling test documents, in the crate the KERNEL
/// LINKS.
///
/// So the property crossed the crate boundary with its subject instead of being dropped at it. The
/// sibling's count is now 4 and its message names this test by name; this test is the fifth.
///
/// # How to make it fail
///
/// Delete the `#[cfg(test)]` on line 787 of `confine.rs` (leaving `#[path = ...] mod proofs;`).
/// This test then reports the line it found above the declaration instead of `#[cfg(test)]`. Put it
/// back and it is green again — and note that the crate still COMPILES with the attribute removed,
/// which is why an assertion is needed and a compiler is not enough.
#[test]
fn the_confine_test_module_is_declared_under_cfg_test() {
    let text = include_str!("confine.rs");
    let lines: Vec<&str> = text.lines().collect();
    let mut checked = 0usize;
    for (i, line) in lines.iter().enumerate() {
        if !(line.contains("#[path = ") && line.contains("_tests.rs")) {
            continue;
        }
        let before = i
            .checked_sub(1)
            .and_then(|j| lines.get(j))
            .map(|l| l.trim())
            .unwrap_or("<start of file>");
        assert_eq!(
            before, "#[cfg(test)]",
            "left = the line immediately above `{}` in confine.rs; right = `#[cfg(test)]`. Without \
             it, confine_tests.rs is compiled into every build of synthyrion_hal — the crate `kernel` \
             links — and the stand-in backends it declares become reachable from a production \
             `admit`",
            line.trim()
        );
        checked += 1;
    }
    assert_eq!(
        checked, 1,
        "left = how many `#[path = \"*_tests.rs\"]` declarations were found in confine.rs; right = \
         1. **THIS IS THE NON-VACUITY GUARD AND IT IS THE POINT OF THE TEST.** Without it, renaming \
         the declaration — or moving `confine_tests.rs` the way the four `win_*` modules were moved \
         on 2026-08-22 — makes the loop above iterate zero times and pass, which is exactly the \
         failure this test was created to stop happening a second time. A count of 0 means the \
         subject left; a count above 1 means `confine.rs` grew a declaration nobody recorded."
    );
}
