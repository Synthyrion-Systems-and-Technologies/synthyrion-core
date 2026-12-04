// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CONFINEMENT CONTRACT** — "run this confined, with THESE mechanisms", expressed once, in
//! first-party Rust, so that the backend under it can be replaced without touching a caller.
//!
//! # Why a contract and not just a better box — the owner's ruling, 2026-08-21
//!
//! Told that `synthyrion_hal_win_unsafe::win_job`'s Job Object binds two of the four mechanisms
//! `synthyrion_suitectl::checks::exercise::REQUIRED_MECHANISMS` demands, the owner asked:
//!
//! > *"Aren't we going to make everything non necessary to be directly on the drive into a
//! > sandbox/container? If so, wouldn't it make sense to do it now?"*
//!
//! The reconciliation, put to him and accepted: **the Windows implementation is throwaway; the
//! interface is not.** SYNTHYRION OS is where containment gets done properly — we control the kernel
//! there and can bind syscalls directly, without a token, a job object or an AppContainer SID.
//! Everything built on Windows is a host-platform workaround for a host we are migrating off.
//!
//! That kills the *implementation*, not the *work*. If "run this confined, with these four
//! mechanisms" is a first-party CONTRACT, SYNTHYRION OS implements the same contract natively later and
//! the Windows backend is swapped underneath it. **Every caller, every test and every proof
//! survives the migration.** So the contract is the deliverable and Windows is the first backend.
//!
//! # THE FOUR RULES THIS FILE EXISTS TO ENFORCE
//!
//! ## 1. A limit is stated at the granularity of the MECHANISM, never the platform
//!
//! This estate has already paid for the platform-granularity version of this sentence: *"there is
//! no sandbox on Windows"* travelled to four lanes as a fact, and it is two claims wearing one
//! coat — TRUE of a native child process bound by the four confinement crates, and FALSE of a
//! QEMU guest that `checks/runtime.rs` boots three times per suite run. So [`Mechanism`] is an
//! enum with one variant per mechanism, and a backend answers **per mechanism**. There is no
//! `confined: bool` anywhere in this file, and there cannot be one, because the type that would
//! hold it does not exist.
//!
//! ## 2. A caller REQUIRES, and a backend that cannot bind what was required REFUSES
//!
//! **Best-effort confinement is the defect this whole programme exists on.** A backend that
//! silently provides less than was asked for produces a run that looks confined, reads as
//! confined in every log, and is not. So the only way to get a run out of this contract is
//! [`admit`], which takes the required set, asks the backend what it BINDS, and returns
//! [`Refusal`] when the difference is non-empty. [`Sandbox::run`] demands the [`Admission`] that
//! call mints, so **skipping the check is not a branch to forget — it is a call that does not
//! compile.** That is the same shape `exercise::Sandbox` uses for its own mint, deliberately.
//!
//! ## 3. There is no `Default`, no `unwrap_or`, and no "assume bound"
//!
//! `synthyrion_watchctl::ledger::Digest` is the house pattern and this file follows it: no `Default`,
//! every `match` exhaustive with no catch-all, and [`Mechanism::parse`] returns `None` for an
//! unrecognised name rather than falling back to the weaker arm. A defaulted mechanism set is the
//! shape in which a boundary nobody chose reads as a boundary somebody did.
//!
//! **[`MechanismSet`] has no `Default` for the same reason and it matters more here**, because
//! `Default` for a bitset is `NONE`, and `NONE` is the value that admits everything. A caller who
//! genuinely requires nothing writes [`MechanismSet::NONE`] at the call site, in a diff, where a
//! reviewer sees it.
//!
//! ## 4. UNBOUND IS REPORTED ON GREEN RUNS TOO
//!
//! [`Admission::write_report`] prints **all four** mechanisms with `BOUND` or `UNBOUND` beside
//! each, on every run, including the ones that succeed. A report that lists only what is bound is
//! how a 3-of-4 box comes to be described as a sandbox: the reader is never shown the fourth line,
//! so there is nothing for them to notice.
//!
//! # HOW WE KNOW AN SYNTHYRION-OS BACKEND CAN BE ADDED WITHOUT CHANGING A CALLER
//!
//! Stated as *what would have to break*, because "it's a trait, so it's fine" is an assertion and
//! this file is about not making those.
//!
//! * **[`Mechanism`], [`MechanismSet`], [`Admission`], [`Refusal`], [`Unprobeable`] and
//!   [`Backend`] name no operating system, hold no handle, and use nothing outside `core`.** They
//!   compile for the bare-metal target, where `synthyrion_hal_win_unsafe::win_job` does not exist at all — this
//!   crate is `no_std` in a non-test build and this module is not `#[cfg(windows)]`. That is a
//!   compiler-checked fact and not a promise: `cargo build -p synthyrion_hal --target x86_64-unknown-none`
//!   compiles this file and does not compile the Windows backend.
//! * **A caller names the backend once, as a `&dyn Backend` / `&dyn Sandbox`, and everything after
//!   that is contract types.** Swapping `WindowsBox::at(Integrity::Low)` for an SYNTHYRION-OS box is one
//!   line at the construction site; `admit`, the required set, the refusal handling and the report
//!   are untouched.
//! * **What WOULD break, said plainly rather than left for the next reader to find:** the *run*
//!   half of the contract — [`Sandbox`], and the [`Spec`] / [`Completion`] types it moves — is
//!   `#[cfg(windows)]` TODAY, because those types are `std`-shaped (`Path`, `OsStr`, `Vec<u8>`)
//!   and this crate only links `std` on Windows. **Nothing in their SHAPE is Windows-specific** —
//!   there is not a handle, a SID or a job object among them — but their LOCATION is a `cfg`.
//!   Adding an SYNTHYRION-OS backend therefore widens one `cfg` in this file. **Widening a `cfg` is not
//!   changing a caller**, and it is written down here so the claim in the heading is the exact
//!   size of the claim being made.
//! * The run types were re-exported through this module *from* `win_job` until 2026-08-22, so that
//!   a caller spells them `confine::Limits` and is decoupled from the backend. On that day the
//!   split made the re-export a dependency CYCLE and the definitions moved HERE for real, exactly
//!   as the note at [`Limits`] predicted. `win_job` now re-exports them back, and no caller changed
//!   spelling. **The links in this header are deliberately plain code spans, not intra-doc links:**
//!   `synthyrion_hal` does not depend on `synthyrion_hal_win_unsafe` and must never, so rustdoc cannot resolve
//!   a path into it from here — an unresolvable link would be a warning today and a temptation to
//!   add the dependency tomorrow.
//!
//! # WHAT THIS FILE DOES *NOT* DO
//!
//! It does not confine anything. It is the vocabulary and the gate; the binding is in the
//! backends. A backend that returns [`MechanismSet::ALL`] from [`Backend::bound`] while binding
//! nothing would pass every check in this file — which is why [`Backend::bound`] is documented as
//! a **probe**, why `synthyrion_hal_win_unsafe::win_lowbox::WindowsBox` performs real system calls to answer it, and
//! why the proofs beside each backend are written against the SUBJECT's behaviour and not against
//! the set this file returns.

use core::fmt;

// ── THE MECHANISM ────────────────────────────────────────────────────────────────────────────────

/// One confinement mechanism. **The unit at which a limit is stated.**
///
/// The four variants are exactly the four rows of
/// `synthyrion_suitectl::checks::exercise::REQUIRED_MECHANISMS`, and [`Mechanism::name`] returns that
/// table's first column **character for character**. That is not tidiness: two spellings of one
/// question is a defect shape this estate has found three times in a day, and the reader lacking
/// the concept always decides. One vocabulary, no translation table.
///
/// No `Default`. There is no such thing as "the default mechanism", and a type that offered one
/// would be answering a question nobody asked with a value nobody chose.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mechanism {
    /// Stops a child writing anywhere on the disk, including into this repository.
    FilesystemConfinement,
    /// Stops a child opening a socket and exfiltrating or fetching.
    NetworkConfinement,
    /// Stops a child exhausting memory or saturating I/O for the whole box.
    ResourceCapping,
    /// Stops a child's OWN children outliving the timeout after the direct child is killed.
    KillOnClose,
}

impl Mechanism {
    /// Every mechanism, in the order [`Admission::write_report`] prints them.
    ///
    /// An array rather than a method returning an iterator so that the length is a compile-time
    /// constant and `ALL.len()` is the denominator of every "n of four" sentence in this tree.
    /// **A denominator is a disclosure, never a score**, and one that can be read off a constant
    /// cannot be silently narrowed by a filter somebody added upstream.
    pub const ALL: [Mechanism; 4] = [
        Mechanism::FilesystemConfinement,
        Mechanism::NetworkConfinement,
        Mechanism::ResourceCapping,
        Mechanism::KillOnClose,
    ];

    /// The name, spelled exactly as `exercise::REQUIRED_MECHANISMS` spells it.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Mechanism::FilesystemConfinement => "filesystem confinement",
            Mechanism::NetworkConfinement => "network confinement",
            Mechanism::ResourceCapping => "resource capping",
            Mechanism::KillOnClose => "kill on job close",
        }
    }

    /// What this mechanism STOPS — the second column of the same table.
    ///
    /// Carried on the mechanism rather than looked up, because a refusal that names a mechanism
    /// without saying what it was for is a sentence the reader cannot act on.
    #[must_use]
    pub const fn stops(self) -> &'static str {
        match self {
            Mechanism::FilesystemConfinement => {
                "a child writing anywhere on the disk, including into this repository"
            }
            Mechanism::NetworkConfinement => "a child opening a socket and exfiltrating or fetching",
            Mechanism::ResourceCapping => {
                "a child exhausting memory or saturating I/O for the whole box"
            }
            Mechanism::KillOnClose => {
                "a child's OWN children outliving the timeout after the direct child is killed"
            }
        }
    }

    /// Read a mechanism name back.
    ///
    /// `None` for anything unrecognised — **deliberately NOT a fallback to a weaker arm**, exactly
    /// as `synthyrion_watchctl::ledger::Digest::parse` refuses to turn an unknown algorithm into
    /// `Sha256`. A name this contract does not know is a mechanism it cannot reason about, and
    /// guessing which one was meant is how a caller ends up requiring something else.
    #[must_use]
    pub fn parse(name: &str) -> Option<Mechanism> {
        match name {
            "filesystem confinement" => Some(Mechanism::FilesystemConfinement),
            "network confinement" => Some(Mechanism::NetworkConfinement),
            "resource capping" => Some(Mechanism::ResourceCapping),
            "kill on job close" => Some(Mechanism::KillOnClose),
            _ => None,
        }
    }

    /// This mechanism's bit in a [`MechanismSet`]. Private: the bit layout is an implementation
    /// detail and a caller that could see it could build a set this module never sanctioned.
    const fn bit(self) -> u8 {
        match self {
            Mechanism::FilesystemConfinement => 1 << 0,
            Mechanism::NetworkConfinement => 1 << 1,
            Mechanism::ResourceCapping => 1 << 2,
            Mechanism::KillOnClose => 1 << 3,
        }
    }
}

impl fmt::Display for Mechanism {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// ── A SET OF MECHANISMS ──────────────────────────────────────────────────────────────────────────

/// A set of [`Mechanism`]s. Used for *required*, for *bound*, and for *missing*.
///
/// **No `Default`, and this is the type where that rule earns its keep.** The derived `Default` for
/// a bitset is the empty set, and the empty set is the one value that makes [`admit`] succeed
/// against a backend that binds nothing at all. A caller who requires nothing must write
/// [`MechanismSet::NONE`] where a reviewer can see it.
///
/// A `u8` bitset rather than a `[bool; 4]` so that set difference is one instruction and so that
/// the type is `Copy` and `const`-constructible — [`MechanismSet::ALL`] is a compile-time constant
/// and a caller can name it in a `const`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MechanismSet(u8);

impl MechanismSet {
    /// The empty set. **Named rather than defaulted** — see the type's own note.
    pub const NONE: MechanismSet = MechanismSet(0);

    /// Every mechanism in [`Mechanism::ALL`].
    ///
    /// Built from the array rather than typed as `0b1111`, so a fifth mechanism added to
    /// [`Mechanism::ALL`] is one this constant does not silently fail to include.
    pub const ALL: MechanismSet = {
        let mut bits = 0u8;
        let mut i = 0;
        while i < Mechanism::ALL.len() {
            bits |= Mechanism::ALL[i].bit();
            i += 1;
        }
        MechanismSet(bits)
    };

    /// This set plus `m`.
    #[must_use]
    pub const fn with(self, m: Mechanism) -> MechanismSet {
        MechanismSet(self.0 | m.bit())
    }

    /// Whether `m` is in this set.
    #[must_use]
    pub const fn contains(self, m: Mechanism) -> bool {
        self.0 & m.bit() != 0
    }

    /// The union of two sets. Used where a backend assembles what it binds from more than one
    /// mechanism source — a job object AND a token, for instance.
    #[must_use]
    pub const fn with_all(self, other: MechanismSet) -> MechanismSet {
        MechanismSet(self.0 | other.0)
    }

    /// The mechanisms in `self` that are **not** in `other`. The set difference [`admit`] uses to
    /// compute what is missing.
    #[must_use]
    pub const fn without(self, other: MechanismSet) -> MechanismSet {
        MechanismSet(self.0 & !other.0)
    }

    /// Whether this set is empty. The predicate a refusal turns on.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// How many mechanisms are in this set.
    #[must_use]
    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    /// Iterate the mechanisms in this set, in [`Mechanism::ALL`] order.
    #[must_use]
    pub const fn iter(self) -> MechanismIter {
        MechanismIter { bits: self.0, idx: 0 }
    }
}

impl fmt::Display for MechanismSet {
    /// `a | b | c`, or the word `none` for the empty set.
    ///
    /// **`none` rather than an empty string**, because an empty string interpolated into a refusal
    /// produces *"mechanism(s) missing: "* — a sentence that reads as a formatting bug and gets
    /// dismissed as one.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("none");
        }
        let mut first = true;
        for m in self.iter() {
            if !first {
                f.write_str(" | ")?;
            }
            f.write_str(m.name())?;
            first = false;
        }
        Ok(())
    }
}

/// Iterator over a [`MechanismSet`]. Hand-rolled because this crate is `no_std` and the set is a
/// bitset over a fixed four-element universe — there is nothing to allocate and nothing to borrow.
#[derive(Clone, Copy, Debug)]
pub struct MechanismIter {
    bits: u8,
    idx: usize,
}

impl Iterator for MechanismIter {
    type Item = Mechanism;
    fn next(&mut self) -> Option<Mechanism> {
        while self.idx < Mechanism::ALL.len() {
            let m = Mechanism::ALL[self.idx];
            self.idx += 1;
            if self.bits & m.bit() != 0 {
                return Some(m);
            }
        }
        None
    }
}

// ── WHAT A BACKEND IS ────────────────────────────────────────────────────────────────────────────

/// **The backend could not be asked what it binds.** Not "it binds nothing" — a different fact.
///
/// The distinction is the one `exercise::HostBox::Absent` already draws and for the same reason: an
/// instrument that could not take a reading must not look like a reading of zero. A machine where
/// `CreateJobObjectW` fails and a machine with no confinement at all produce the same empty set,
/// and only one of them is news.
///
/// `code` is the OS error where there was one and `0` where the failure had no code. It is a plain
/// integer rather than a platform error type so this struct stays `core`-only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unprobeable {
    /// The backend that could not answer.
    pub backend: &'static str,
    /// The call that failed, named so a reader can find it — e.g. `"CreateJobObjectW"`.
    pub call: &'static str,
    /// The OS error code, or `0` when the failure carried none.
    pub code: u32,
}

impl fmt::Display for Unprobeable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "backend `{}` could not be probed: {} failed (code={}) — this is NOT a reading of zero \
             bound mechanisms, it is the absence of a reading, and the two must not be confused",
            self.backend, self.call, self.code
        )
    }
}

/// **A confinement backend.** The neutral half of the contract: it names itself and says, per
/// mechanism, what it binds ON THIS MACHINE.
///
/// Nothing in this trait mentions an operating system, a process, or a handle. It compiles for the
/// bare-metal target. That is what makes the SYNTHYRION-OS backend a new `impl` rather than a new API.
pub trait Backend {
    /// The backend's name, as it appears in a refusal. Stable, lowercase, hyphenated — e.g.
    /// `"windows-job-object+low-integrity-token"`.
    ///
    /// `&'static str` rather than `String` so this trait is object-safe in a `no_std` build and so
    /// that the name cannot be computed per-call from something that varies.
    fn name(&self) -> &'static str;

    /// **What this backend BINDS on this machine, PROBED — not declared.**
    ///
    /// The distinction is the whole of `exercise::HostBox`'s reason to exist: a source tree that
    /// CONTAINS a binding and a machine on which that binding can be established are two different
    /// claims, and only the second licenses anything. An implementation that returns a constant is
    /// reporting the source tree.
    ///
    /// Returning [`Unprobeable`] is the honest answer when the question could not be asked.
    /// **Returning `Ok(MechanismSet::NONE)` in that case would be the defect** — it is the shape in
    /// which a broken instrument reads as a clean one.
    ///
    /// # Errors
    ///
    /// [`Unprobeable`] when the backend could not determine what it binds.
    fn bound(&self) -> Result<MechanismSet, Unprobeable>;
}

// ── THE GATE ─────────────────────────────────────────────────────────────────────────────────────

/// **Why no run happened.** Every variant is a refusal, and every refusal names the mechanism.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The caller required mechanisms this backend does not bind.
    ///
    /// All four sets travel, not just `missing`: a reader shown only what is absent cannot tell a
    /// 3-of-4 box from no box at all, and that ambiguity is exactly how a partial box gets
    /// described as a sandbox.
    Unbound {
        /// The backend that refused.
        backend: &'static str,
        /// What the caller asked for.
        required: MechanismSet,
        /// What the backend actually binds here.
        bound: MechanismSet,
        /// `required` minus `bound`. Never empty in this variant.
        missing: MechanismSet,
    },
    /// The backend could not be asked. See [`Unprobeable`].
    NotProbeable(Unprobeable),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Unbound { backend, required, bound, missing } => write!(
                f,
                "REFUSED by backend `{backend}` — {} of {} required confinement mechanism(s) are \
                 NOT BOUND here: {missing}. Required: {required}. Bound: {bound}. A partial box is \
                 not a smaller sandbox, it is a boundary the subject walks around",
                missing.len(),
                required.len()
            ),
            Refusal::NotProbeable(u) => write!(f, "{u}"),
        }
    }
}

/// **Proof that a required mechanism set was checked against a backend's bound set.**
///
/// Private fields and no public constructor: [`admit`] is the only thing that can mint one, so a
/// caller cannot manufacture permission. [`Sandbox::run`] takes one by reference, which makes
/// "run without checking" a call that does not compile rather than a branch somebody forgot.
///
/// It carries the backend NAME as well as the sets, so that using an admission minted against one
/// backend to run on another is a detectable error rather than a silent one — see
/// [`RunError::AdmissionForAnotherBackend`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Admission {
    backend: &'static str,
    required: MechanismSet,
    bound: MechanismSet,
}

impl Admission {
    /// The backend this admission was minted against.
    #[must_use]
    pub const fn backend(&self) -> &'static str {
        self.backend
    }

    /// What the caller required. Every one of these is in [`Admission::bound`] — that is what
    /// minting means.
    #[must_use]
    pub const fn required(&self) -> MechanismSet {
        self.required
    }

    /// What the backend binds. A superset of [`Admission::required`], possibly strictly.
    #[must_use]
    pub const fn bound(&self) -> MechanismSet {
        self.bound
    }

    /// **The mechanisms this backend does NOT bind** — the half a green run still has to say.
    #[must_use]
    pub const fn unbound(&self) -> MechanismSet {
        MechanismSet::ALL.without(self.bound)
    }

    /// **THE MECHANISM REPORT — all four mechanisms, every run, including the green ones.**
    ///
    /// Written into a [`fmt::Write`] rather than returned as a `String` so it works in a `no_std`
    /// build and so a caller chooses where it goes. `core::fmt::Write` is implemented by
    /// `alloc::string::String`, so `let mut s = String::new(); adm.write_report(&mut s)` is the
    /// `std` spelling.
    ///
    /// Every line is one of `BOUND` / `UNBOUND`, and a required mechanism is marked. The UNBOUND
    /// lines are the reason this method exists: a report listing only what is bound is how the
    /// fourth line stops being something a reader can notice.
    ///
    /// # Errors
    ///
    /// Whatever the sink returns.
    pub fn write_report(&self, w: &mut impl fmt::Write) -> fmt::Result {
        writeln!(
            w,
            "confinement mechanisms — backend `{}` — {} of {} BOUND:",
            self.backend,
            self.bound.len(),
            Mechanism::ALL.len()
        )?;
        for m in Mechanism::ALL {
            let state = if self.bound.contains(m) { "BOUND  " } else { "UNBOUND" };
            let want = if self.required.contains(m) { "REQUIRED" } else { "not required" };
            writeln!(w, "  {state}  {:<24} [{want}]  stops {}", m.name(), m.stops())?;
        }
        Ok(())
    }
}

/// **THE GATE. Require mechanisms of a backend, or be refused by name.**
///
/// This is the only way to obtain an [`Admission`], and [`Sandbox::run`] is the only thing that
/// consumes one. Between them there is no path from "I have a backend" to "something ran" that
/// does not pass through this function.
///
/// # Why the refusal is the DEFAULT and not an option
///
/// There is no `admit_best_effort`, no `required: Option<MechanismSet>` and no flag that turns the
/// check off. A backend that provides less than was asked for is the failure mode this contract
/// exists to make impossible, and an escape hatch for it would be used — every escape hatch is,
/// eventually, by somebody in a hurry who did not read this paragraph.
///
/// # Errors
///
/// [`Refusal::Unbound`] when `required` contains a mechanism the backend does not bind, and
/// [`Refusal::NotProbeable`] when the backend could not be asked at all. **The second is not
/// treated as "binds nothing"** — it is propagated as its own fact.
pub fn admit(backend: &dyn Backend, required: MechanismSet) -> Result<Admission, Refusal> {
    let bound = backend.bound().map_err(Refusal::NotProbeable)?;
    let missing = required.without(bound);
    if missing.is_empty() {
        Ok(Admission { backend: backend.name(), required, bound })
    } else {
        Err(Refusal::Unbound { backend: backend.name(), required, bound, missing })
    }
}

// ── THE RUN HALF ─────────────────────────────────────────────────────────────────────────────────
//
// `#[cfg(windows)]` TODAY, and the module header says exactly what that costs and why it is a `cfg`
// widening rather than an API change. The types below are `std`-shaped and this crate links `std`
// only on Windows; nothing in their shape is Windows-specific.

// ── THE DEFINITIONS ARRIVED HERE ON 2026-08-22, ON THE DAY THIS FILE SAID THEY WOULD ─────────────
//
// The block below used to read, in full:
//
//     /// The run description — **re-exported through the contract rather than moved into it.**
//     ///
//     /// A caller writes `confine::Limits` and `confine::Spec`, so it names these types through the
//     /// contract and not through the backend, and is already decoupled on the day a second backend
//     /// exists. On that day the definitions move HERE and [`crate::win_job`] re-exports them back — a
//     /// move inside one crate, invisible to every caller that reached them through `confine::`.
//     ///
//     /// They are not moved today for one reason, stated rather than dressed up: `crate::win_job` landed
//     /// hours before this file and its nine proofs name these types directly. Moving a definition that
//     /// another lane's tests are built on, on the same night, buys nothing this re-export does not.
//     #[cfg(windows)]
//     pub use crate::win_job::{Captured, Completion, KillReason, Limits, Spec};
//
// It is quoted rather than deleted because it was RIGHT, including about its own expiry, and a
// prediction that came true is worth more in the file than a tidy diff.
//
// **What made 2026-08-22 the day was not a second backend — it was the owner's split ruling**, and the
// re-export turned out to be the one thing standing in its way. `synthyrion_hal_win_unsafe` depends on
// `synthyrion_hal`; a contract re-exporting five types DEFINED in a backend is a back-edge, so leaving
// this line in place would have made the split a dependency CYCLE rather than a move. The
// definitions therefore moved here exactly as written above, `win_job` re-exports them back, and
// **not one caller in the tree changed spelling** — `confine::Limits` and `win_job::Limits` both
// still resolve, which is what "invisible to every caller" was promising.
//
// The types remain `#[cfg(windows)]`, and the module header above already states the exact size of
// that claim: their SHAPE holds no handle, no SID and no job object, but their LOCATION is a `cfg`
// because `Path`/`OsStr`/`Vec<u8>` are `std`-shaped and this crate links `std` only on Windows.
// Adding an SYNTHYRION-OS backend widens that one `cfg`; it does not change a caller. Moving the
// definitions here did not change that sentence, and did not make it any more true — it is recorded
// so the next reader does not mistake this move for the `cfg` widening, which is still owed.
//
// ── THE WIDENING LANDED, 2026-08-23, AND IT IS THE ONE THIS FILE PREDICTED — NOT A DIFFERENT ONE ──
//
// the owner asked whether the Windows layer's Linux counterpart existed. It did not, and
// `synthyrion_hal_linux_unsafe::netns::NetNsBox` is the first backend built to answer that — a HOST-OS
// backend, exactly the kind this header already reasoned about, not the native SYNTHYRION-OS kernel
// backend the paragraph above was written for. **The same sentence governs both**, because what
// widens the `cfg` is "another platform needs these `std`-shaped types", and that condition does
// not care whether the platform asking is a second host or the eventual native one. Every
// `#[cfg(windows)]` below this comment is now `#[cfg(any(windows, target_os = "linux"))]`, and
// `lib.rs`'s `extern crate std` widened with it. **Nothing in the run types' SHAPE changed** — no
// field, no variant, no signature — which is the whole content of "widening a `cfg` is not
// changing a caller": every existing Windows caller compiles unchanged, and `synthyrion_hal_linux_unsafe`
// is simply now a second crate for which this compiles instead of the reader having to add a
// second copy of `Limits`/`Spec`/`Captured`/`Completion`/`KillReason`/`RunError`/`Sandbox`.

/// The `std` items the five run types below are shaped from.
///
/// Behind the same `#[cfg(any(windows, target_os = "linux"))]` as the types themselves, and
/// reached through `extern crate std` (declared in `lib.rs` under
/// `cfg(all(any(windows, target_os = "linux"), not(test)))`), because this crate is `#![no_std]`
/// in a non-test build. `Path` and `OsStr` have no `core`/`alloc` equivalent, which is the whole of
/// why the run half is `cfg`-gated and the mechanism half is not.
#[cfg(any(windows, target_os = "linux"))]
use std::borrow::Cow;
#[cfg(any(windows, target_os = "linux"))]
use std::ffi::OsStr;
#[cfg(any(windows, target_os = "linux"))]
use std::path::Path;
#[cfg(any(windows, target_os = "linux"))]
use std::string::String;
#[cfg(any(windows, target_os = "linux"))]
use std::time::Duration;
#[cfg(any(windows, target_os = "linux"))]
use std::vec::Vec;

/// What the box will enforce. Every field is a real kernel limit; none of them is advisory.
///
/// There is no `Default` on purpose. A caller that has not decided how much memory a subject may
/// have has not decided to confine it, and a defaulted cap is the shape in which a limit nobody
/// chose reads as a limit somebody did.
#[cfg(any(windows, target_os = "linux"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// `JOB_OBJECT_LIMIT_ACTIVE_PROCESS`. **The child itself counts as one**, so `1` means "may not
    /// fork at all" and is the value a caller who does not expect a helper process wants.
    pub active_processes: u32,
    /// `JOB_OBJECT_LIMIT_JOB_MEMORY`, in bytes, charged against COMMITTED memory across every
    /// process in the job. An allocation that would cross it FAILS in the child; a Rust child
    /// aborts, a C child gets a null back.
    pub memory_bytes: u64,
    /// Wall clock. On expiry the whole job is terminated — see [`Completion::Killed`].
    ///
    /// Wall clock rather than the job's `per_job_user_time_limit` because a child that blocks
    /// forever on a socket burns no user time at all and would sit under a CPU-time limit until the
    /// machine was rebooted. The kernel limit is the wrong instrument for a hang.
    pub deadline: Duration,
    /// How many bytes of the child's stdout and stderr are kept, EACH.
    ///
    /// A cap on OUR memory, not on the child's: a subject that writes gigabytes to a pipe would
    /// otherwise exhaust the process doing the confining, which is a denial of service performed by
    /// the sandbox on its own operator. Truncation is reported, never silent — see
    /// [`Captured::truncated`].
    pub capture_bytes: usize,
}

#[cfg(any(windows, target_os = "linux"))]
impl Limits {
    /// The limits `exercise` uses for a produced binary asked to print its help.
    ///
    /// Named rather than typed at the call site so that "what does the suite allow a subject" is one
    /// answer in one place, and so that a change to it is a change to a constant somebody can find.
    pub const SUITE_DEFAULT: Limits = Limits {
        active_processes: 4,
        memory_bytes: 512 * 1024 * 1024,
        deadline: Duration::from_secs(30),
        capture_bytes: 1024 * 1024,
    };
}

/// What to run. Borrowed rather than owned so a caller cannot be made to allocate to describe a run.
#[cfg(any(windows, target_os = "linux"))]
pub struct Spec<'a> {
    /// The program. Passed to `CreateProcess` by `std`, which does its own quoting.
    pub program: &'a Path,
    pub args: &'a [&'a OsStr],
    /// The working directory. **Required, not optional** — a child inheriting this process's cwd
    /// starts inside the repository, and a box whose subject begins life in the tree being
    /// validated is one `fopen("w")` away from writing into it.
    pub cwd: &'a Path,
    /// The COMPLETE environment. `env_clear()` is always called first and there is no inherit
    /// option; see the module header on why this is a list and not a flag.
    pub env: &'a [(&'a OsStr, &'a OsStr)],
}

/// One stream, and whether we stopped listening before the child stopped talking.
#[cfg(any(windows, target_os = "linux"))]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Captured {
    pub bytes: Vec<u8>,
    /// `true` when [`Limits::capture_bytes`] was reached. A truncated capture that reads as a
    /// complete one is how "the binary printed nothing about the error" gets believed.
    pub truncated: bool,
}

#[cfg(any(windows, target_os = "linux"))]
impl Captured {
    /// Lossy UTF-8, for reporting. The bytes stay available for anything that needs them exactly.
    pub fn text(&self) -> Cow<'_, str> {
        String::from_utf8_lossy(&self.bytes)
    }
}

/// **HOW THE RUN ENDED, AND THE TWO CASES ARE NOT TOLD APART BY AN EXIT CODE.**
///
/// [`Completion::Killed`] is returned because THE BACKEND called `TerminateJobObject`, which is a
/// fact it holds rather than one it infers.
///
/// *(Read "THIS MODULE" for "THE BACKEND" if you are comparing against the pre-2026-08-22 text: this
/// type was defined in `win_job` until the split, and the sentence was written from there. The
/// **fact is unchanged** — it is still the terminating backend that holds it, and this type is still
/// the only place that distinction is expressible — but a contract that says "this module called
/// `TerminateJobObject`" would now be claiming something `confine.rs` does not do.)* A child that exits with the same numeric code we would
/// have terminated it with is [`Completion::Exited`], and nothing about the two can be confused.
///
/// This is the distinction `exercise::Outcome` needs and could never take from `std`: after a
/// `child.kill()` the exit status is just a status, and "it died" and "we killed it" arrive in the
/// same shape.
#[cfg(any(windows, target_os = "linux"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Completion {
    /// The subject ran to completion of its own accord, inside the deadline.
    ///
    /// **This says how the SUBJECT ended, and nothing about what it left behind.** When the direct
    /// child exits, `win_job::run_confined` terminates the job before it returns — so a grandchild the
    /// subject started is killed on this path too, and `Exited` is not a claim that the box stayed
    /// open. See the `job.terminate()` call after the wait loop for why that ordering is required
    /// rather than tidy.
    Exited {
        code: i32,
        elapsed: Duration,
        stdout: Captured,
        stderr: Captured,
    },
    /// **We terminated the whole job.** `after` is measured, not the deadline restated — a kill that
    /// reports the deadline it was given rather than the time it actually took cannot show a poll
    /// loop that overran.
    Killed {
        reason: KillReason,
        after: Duration,
        stdout: Captured,
        stderr: Captured,
    },
}

/// Why the job was terminated. One variant today; an enum because "the deadline" and "the operator
/// asked" are different facts and a `bool` would lose the second the day it exists.
#[cfg(any(windows, target_os = "linux"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KillReason {
    /// [`Limits::deadline`] passed and the subject was still running.
    Deadline,
}


/// **Why a run failed after it was admitted.** Distinct from [`Refusal`], which is why one never
/// started.
#[cfg(any(windows, target_os = "linux"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    /// The backend failed. `detail` is the backend's own error, rendered.
    Backend {
        /// The backend that failed.
        backend: &'static str,
        /// Its error, as it rendered itself.
        detail: alloc::string::String,
    },
    /// **An [`Admission`] minted against a DIFFERENT backend was presented.**
    ///
    /// A caller holding two backends can hold two admissions, and the compiler cannot tell them
    /// apart — they are the same type. So the name travels in the admission and is checked at the
    /// point of use. Without this, requiring four mechanisms of a guest backend and then running on
    /// the Windows one would be accepted, and the run would be confined by two.
    AdmissionForAnotherBackend {
        /// The backend the admission was minted against.
        minted_for: &'static str,
        /// The backend it was presented to.
        presented_to: &'static str,
    },
}

#[cfg(any(windows, target_os = "linux"))]
impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::Backend { backend, detail } => {
                write!(f, "backend `{backend}` failed the run: {detail}")
            }
            RunError::AdmissionForAnotherBackend { minted_for, presented_to } => write!(
                f,
                "REFUSED — the admission was minted against backend `{minted_for}` and presented to \
                 `{presented_to}`. The two bind different mechanism sets, so permission granted \
                 against one is not permission against the other"
            ),
        }
    }
}

/// **A backend that can actually run something.** [`Backend`] plus the run.
///
/// Separate from [`Backend`] rather than folded into it, because "what do you bind" is answerable
/// on a machine that cannot spawn anything and is the question `exercise` asks when it is deciding
/// whether to refuse. A backend that could only ever report would still implement [`Backend`]
/// honestly.
#[cfg(any(windows, target_os = "linux"))]
pub trait Sandbox: Backend {
    /// Run `spec` under `limits`, inside this backend's box.
    ///
    /// `admission` is not advisory and is not logging: it is the proof that [`admit`] was called,
    /// and its backend name is checked against [`Backend::name`] before anything is spawned.
    ///
    /// # Errors
    ///
    /// [`RunError::AdmissionForAnotherBackend`] when the admission belongs to another backend, and
    /// [`RunError::Backend`] for any failure of the run itself.
    fn run(
        &self,
        admission: &Admission,
        limits: &Limits,
        spec: &Spec<'_>,
    ) -> Result<Completion, RunError>;
}

#[cfg(test)]
#[path = "confine_tests.rs"]
mod proofs;
