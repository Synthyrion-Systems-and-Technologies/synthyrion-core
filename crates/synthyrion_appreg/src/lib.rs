// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — the application registry + runtime capability ladder (`synthyrion_appreg`).
//!
//! **Apps are known but OFF by default.** The registry holds a manifest of every app that exists; each is
//! [`AppState::Dormant`] (zero frames, no task) until the OS actually needs it:
//!   * [`AppRegistry::request`] — *demand-load*: a dormant app allocates its frames and becomes resident.
//!   * [`AppRegistry::release`] — *unload*: frames are freed and the app goes dormant again. Nothing is left
//!     "asleep but resident" burning memory.
//!
//! **Predictive preload.** A first-order transition model ([`synthyrion_predict::sequence::Transition`]) learns
//! the launch sequence; each [`tick`](AppRegistry::tick) preloads the imminent app — but only when the guess
//! is confident and the frames fit — and closes a speculative preload that goes unused.
//!
//! **A runtime capability ladder — one codebase, from a Raspberry Pi to a full install.**
//! [`RuntimeLevel`] is an ordered ladder `Minimum → Diagnostic → Networked → Full`; each app declares the
//! [`AppTier`] (hence the minimum level) at which it may run. Two independent controls sit on top:
//!   * A deployment **ceiling** ([`AppRegistry::with_ceiling`]) — a tiny board ships with `Minimum`, a
//!     workstation with `Full`. The live level can never exceed the ceiling.
//!   * The live **level** ([`AppRegistry::set_level`], [`descend_to_minimum`](AppRegistry::descend_to_minimum),
//!     [`restore`](AppRegistry::restore)) — slide down toward the minimum build and back up, **with no
//!     reboot**, unloading whatever the new level forbids. (Safe Mode is simply `Minimum`; Safe Mode with
//!     Networking is `Networked`.) Handy for shedding to a smaller footprint or running self-diagnostics.
//!
//! **Network kill-switch — sever on intrusion, reconnect on a fresh identity, and stay invisible to the
//! attacker.** Independently of the level, [`sever_network`](AppRegistry::sever_network) cuts the network
//! capability at *any* level (unloading every network app live — the response to a detected intruder), and
//! [`reconnect_network`](AppRegistry::reconnect_network) re-permits it and **bumps a generation counter** the
//! netstack watches to rebind on a different IP. [`sever_network_from`](AppRegistry::sever_network_from) also
//! **blacklists the attacker**; the blacklist *survives the reconnect*, so when the host returns on its fresh
//! IP the attacker is refused — and [`stealth_to`](AppRegistry::stealth_to) tells the netstack to drop the
//! attacker's packets **silently** (no RST, no ICMP), so it cannot even tell the host is there.
//!
//! Composes `synthyrion_pmm` (the real frame budget the pager/kernel share) and `synthyrion_predict`. Pure policy — the
//! actual ELF load / ring-3 launch / NIC rebind is downstream (`synthyrion_init`, the netstack). `no_std` +
//! `alloc`, `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use synthyrion_pmm::{Frame, FrameAllocator};
use synthyrion_predict::sequence::Transition;

mod idmap;
use idmap::IdMap;
/// The anchor pin and name binding on [`Admitted`] (KERNEL8).
mod pin;

/// The runtime capability ladder, low to high. Each rung is a superset of the one below.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RuntimeLevel {
    /// Bare minimum: only [`AppTier::Core`]. The tiny-board build and the Safe Mode recovery floor.
    Minimum = 0,
    /// Core plus self-diagnostics ([`AppTier::Diagnostic`]).
    Diagnostic = 1,
    /// Core, diagnostics, and networking ([`AppTier::Network`]) — Safe Mode with Networking.
    Networked = 2,
    /// Everything, including ordinary apps ([`AppTier::Normal`]) — a full system install.
    Full = 3,
}

impl RuntimeLevel {
    /// Whether this level, on the ladder alone, admits `tier` (network masking is applied separately).
    pub fn admits(self, tier: AppTier) -> bool {
        (self as u8) >= (tier.min_level() as u8)
    }
}

/// Which capability tier an app belongs to — this fixes the lowest [`RuntimeLevel`] that may run it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AppTier {
    /// Essential to the system — runs at every level, including the minimum build / Safe Mode.
    Core,
    /// A self-diagnostic — runs at [`RuntimeLevel::Diagnostic`] and above.
    Diagnostic,
    /// A networking service — runs at [`RuntimeLevel::Networked`] and above, and only while the network is
    /// not severed.
    Network,
    /// An ordinary application — runs only at [`RuntimeLevel::Full`].
    Normal,
}

impl AppTier {
    /// The lowest ladder level at which an app of this tier may be resident.
    pub fn min_level(self) -> RuntimeLevel {
        match self {
            AppTier::Core => RuntimeLevel::Minimum,
            AppTier::Diagnostic => RuntimeLevel::Diagnostic,
            AppTier::Network => RuntimeLevel::Networked,
            AppTier::Normal => RuntimeLevel::Full,
        }
    }
}

/// An opaque network peer identity assigned by the netstack (e.g. a hash of an IP or DID). The registry
/// treats it as a bare token so it stays `no_std` and address-family agnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PeerId(pub u64);

/// An opaque file identity assigned by the filesystem/storage layer (e.g. an inode or content hash). A
/// quarantined file is fully severed — no open, read, or execute — for the life of the registry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FileId(pub u64);

/// A registry entry: an app that *exists*, whether or not it is loaded. The manifest is how "the OS always
/// knows what apps are available" — the spec is present even while the app is off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AppSpec {
    pub id: u32,
    pub name: &'static str,
    /// Physical frames this app needs while resident (its memory cost when loaded).
    pub frames: usize,
    pub tier: AppTier,
}

/// The state of an app right now. Dormant is the default and costs nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AppState {
    /// Known and available, but OFF — no frames held.
    Dormant,
    /// Loaded because the OS asked for it (demand-load).
    Resident,
    /// Loaded *speculatively* by the predictor, not yet actually used — closed if the guess proves wrong.
    Preloaded,
}

/// Why a load could not happen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AppError {
    /// No such app is registered.
    Unknown,
    /// Not enough free physical frames to back the app.
    OutOfFrames,
    /// The current level or the network kill-switch forbids this app's tier.
    NotPermitted,
    /// The app has been quarantined as a rogue (sandbox abuser) and is locked out from running.
    Quarantined,
    /// **The app has no admission.** It is in the manifest — the OS knows it exists — but the
    /// admission gate (`synthyrion_admit`) has never returned a runnable disposition for it, so it does not
    /// run. See [`AppRegistry::admit`].
    ///
    /// This is the refusal that makes the manifest a list of *known* apps rather than a list of
    /// *permitted* ones, and it is the default for anything registered without evidence.
    NotAdmitted,
}

/// How an app in the manifest may run, as decided by the admission gate.
///
/// ⚠ SUPERSEDED 2026-09-13 (KERNEL7): *"This mirrors `synthyrion_admit::Disposition` deliberately rather than
/// importing it. `synthyrion_appreg` sits below `synthyrion_admit` in the dependency order … making the registry
/// depend on the signature stack would drag ML-DSA into the pager's dependency graph."* That ordering is
/// what kept the token forgeable, and it is reversed: `synthyrion_appreg` now depends on `synthyrion_admit`, and the
/// record is built from its `AdmissionGrant`. What matters for the refusal is not which crate owns the enum but that
/// **there is no variant meaning "runs unconfined and unverified"** — the registry cannot express one,
/// so a caller cannot record one.
///
/// # Why this is a struct with a private field and not a public enum
///
/// It *was* a public enum, and that was a bypass with the shape this project keeps finding: a gate
/// nothing has to go through. `Admitted::FirstParty` was a token any crate could write down without
/// holding a verdict, a signature, or a content name — so `admit(id, Admitted::FirstParty)` granted the
/// highest privilege in the system from a value the caller invented. The gate in `synthyrion_admit` was
/// unforgeable; the *record* of its output was not, and only the record is what
/// [`request`](AppRegistry::request) consults.
///
/// ⚠ SUPERSEDED 2026-09-13 (lane KERNEL7). The paragraph that stood here said the only ways in were
/// `from_disposition(runs, requires_sandbox)` and a `cfg`-gated `first_party_boot()`, and that this left
/// the registry "unable to manufacture a permission". It was not: both booleans were the CALLER'S, so
/// `Admitted::from_disposition(true, false)` followed by an unwrap minted a first-party admission from any crate with
/// nothing verified (`tests/the_token_is_forgeable_from_outside.rs` ran it), and `boot_admission` was a
/// Cargo feature — unified across the graph, so never confined to the kernel.
///
/// # How an `Admitted` is obtained now — one way
///
/// [`Admitted::from_grant`], which CONSUMES an [`synthyrion_admit::AdmissionGrant`]. A grant has private fields
/// and is created only inside `synthyrion_admit::admit_granting`, on the branch where an ML-DSA-87 signature
/// over the measured content name verified under a trusted key and the resulting disposition runs. The
/// registry now depends on `synthyrion_admit` for exactly this; the separation that used to be argued here is
/// what made the token forgeable. `from_disposition` and `first_party_boot` no longer exist, so the
/// old forgery is `error[E0599]` from every crate.
///
/// The record carries what the grant proved — the privilege bit, the admitted content name and the
/// fingerprint of the verifying key — so a consumer can pin the artifact ([`Admitted::name`]) or the
/// key ([`Admitted::anchored_by`]). A consumer that pins neither accepts a grant under ANY key its caller
/// chose to trust; see `synthyrion_admit::AdmissionGrant` for that limit, stated in full.
#[derive(Debug, PartialEq, Eq)]
// `repr(C)`, 2026-09-13 (lane KERNEL6): `kernel_legacy` declares its ring-3 entry symbol as
// `fn enter_user_at(entry: u64, admitted: &synthyrion_appreg::Admitted)` in an `extern "C"` block, and a reference
// to a struct with unspecified layout there is `improper_ctypes`. KERNEL7 added two `[u8; 64]` fields, which
// are FFI-safe; the assembly still never reads the struct. It changes nothing about who can construct one.
#[repr(C)]
pub struct Admitted {
    /// `true` = runs as a first-party OS component; `false` = runs confined.
    ///
    /// Private. This single bit is the whole privilege difference, which is exactly why it must not be
    /// settable by a struct literal from outside.
    first_party: bool,
    /// The content name the gate admitted (`synthyrion_admit::content_name`). Private.
    name: [u8; 64],
    /// `synthyrion_admit::anchor_fingerprint` of the trusted key the signature verified under. Private.
    anchor: [u8; 64],
    /// The REGISTERED anchor that key is (KERNEL8): every token names one of the closed
    /// `synthyrion_admit::Anchor` set, because the gate mints nothing under any other key. Private.
    role: synthyrion_admit::Anchor,
    /// Whether `app_id`/`segment` below were recorded — `true` exactly when the grant came from BYTES
    /// (`synthyrion_admit::image::admit_image_granting`). Three plain fields rather than an `Option` because
    /// this struct is `repr(C)`. Private.
    bound: bool,
    /// The app id the admitted name was measured under (meaningful only when `bound`). Private.
    app_id: u64,
    /// The segment id the admitted name was measured under (meaningful only when `bound`). Private.
    segment: u64,
}

impl Admitted {
    /// **The only constructor.** Turn the gate's proof of admission into the registry's record of it.
    ///
    /// Consumes the grant: one verification, one token. There is no fallible arm because there is
    /// nothing left to decide — a grant exists only for a disposition that runs, and its privilege bit is
    /// the one that disposition chose (`RunFirstParty` → first-party; `RunSandboxed`/`RunSandboxedWarned`
    /// → confined). A refusal has no grant, so it has no call to make here.
    ///
    /// # Unforgeable — proven by the compiler, each refusal beside a twin that must compile
    ///
    /// **The control.** The same paths, used the sanctioned way, compile — so the refusals below cannot
    /// be passing because of a typo:
    ///
    /// ```
    /// let token = synthyrion_appreg::Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    /// assert!(token.requires_sandbox());
    /// ```
    ///
    /// **The old forgery** — `error[E0599]`: no function `from_disposition`:
    ///
    /// ```compile_fail,E0599
    /// let forged = synthyrion_appreg::Admitted::from_disposition(true, false).unwrap();
    /// ```
    ///
    /// **The old feature-gated boot constructor** — `error[E0599]`:
    ///
    /// ```compile_fail,E0599
    /// let forged = synthyrion_appreg::Admitted::first_party_boot();
    /// ```
    ///
    /// **A struct literal of the token** — `error[E0451]`: private fields. Written as a functional update of a
    /// REAL token that flips only the privilege bit — exactly the attack — so the error stays E0451 however many
    /// fields the token grows (a literal naming three fields became a codeless missing-fields error when KERNEL8
    /// added more, and stopped proving what it claimed):
    ///
    /// ```compile_fail,E0451
    /// let real = synthyrion_appreg::Admitted::from_grant(synthyrion_admit::fixture::sandboxed());
    /// let forged = synthyrion_appreg::Admitted { first_party: true, ..real };
    /// ```
    ///
    /// **A struct literal of the grant** — `error[E0451]`: private fields, declared in `synthyrion_admit`; the same
    /// functional-update shape over a real grant:
    ///
    /// ```compile_fail,E0451
    /// let real = synthyrion_admit::fixture::sandboxed();
    /// let g = synthyrion_admit::AdmissionGrant { first_party: true, ..real };
    /// let forged = synthyrion_appreg::Admitted::from_grant(g);
    /// ```
    pub fn from_grant(grant: synthyrion_admit::AdmissionGrant) -> Admitted {
        let (bound, app_id, segment) = match grant.subject() {
            Some((app, seg)) => (true, app, seg),
            None => (false, 0, 0),
        };
        Admitted {
            first_party: grant.is_first_party(),
            name: grant.name(),
            anchor: grant.anchor(),
            role: grant.role(),
            bound,
            app_id,
            segment,
        }
    }

    // KERNEL8: `role`, `subject`, `require`, `binds_image`, `binds_name` and `pin_image` live in `src/pin.rs`.

    /// The content name the admitting gate measured. A consumer holding the bytes it is about to run can
    /// compare this against `synthyrion_admit::content_name` of them.
    pub fn name(&self) -> [u8; 64] {
        self.name
    }

    /// The fingerprint of the key the admission verified under (`synthyrion_admit::anchor_fingerprint`).
    pub fn anchor(&self) -> [u8; 64] {
        self.anchor
    }

    /// Whether the admission verified under exactly `public_key`. The pin a consumer with its own anchor
    /// applies so that a grant under a key some other caller chose to trust is refused.
    pub fn anchored_by(&self, public_key: &[u8]) -> bool {
        self.anchor == synthyrion_admit::anchor_fingerprint(public_key)
    }

    /// Whether this records a first-party component (runs as an OS component rather than confined).
    pub fn is_first_party(&self) -> bool {
        self.first_party
    }

    /// Whether the app this records must be confined when it runs.
    pub fn requires_sandbox(&self) -> bool {
        !self.first_party
    }
}

struct Loaded {
    frames: Vec<Frame>, // the exact physical frames this app holds — freed verbatim on unload
    speculative: bool,
    last_touch: u64,
}

/// Tuning for the predictive preloader.
#[derive(Clone, Copy, Debug)]
pub struct Policy {
    /// Minimum predictor confidence (per-mille, 0..=1000) before preloading a guess. Higher = act only on
    /// strong predictions, wasting fewer frames on wrong guesses.
    pub confidence_min: i64,
    /// Ticks a speculative preload may sit unused before it is closed.
    pub stale_ticks: u64,
}

impl Default for Policy {
    fn default() -> Self {
        // Preload only when >60% of the time this successor follows, and let go after 8 idle ticks. A
        // deliberately cautious default: the point of load-on-demand is to NOT hoard memory on a hunch.
        Policy { confidence_min: 600, stale_ticks: 8 }
    }
}

/// The application registry: the manifest, what is resident, the launch predictor, the deployment ceiling,
/// the live runtime level, and the network kill-switch.
pub struct AppRegistry {
    // `IdMap`, not `BTreeMap`: 16,759 B of per-value-type btree code in the disk-slot kernel. See `idmap`.
    specs: IdMap<AppSpec>,
    loaded: IdMap<Loaded>,
    predictor: Transition,
    policy: Policy,
    ceiling: RuntimeLevel,
    level: RuntimeLevel,
    network_severed: bool,
    network_generation: u32,
    peer_blacklist: BTreeSet<u64>, // attacker peers refused + kept invisible; survives reconnects
    app_blacklist: BTreeSet<u32>,  // rogue apps locked out of ever running again
    admitted: IdMap<Admitted>, // THE ADMISSION RECORD — absent means NOT ADMITTED, and absent
    // is the state every app starts in. See `admit` / `request`.
    file_blacklist: BTreeSet<u64>, // poisoned files fully severed (no open/read/exec)
    isolated_frames: Vec<Frame>,   // RAM sequestered from compromised subjects, held out of circulation
                                   // until scrubbed — never recycled unwiped
    pub demand_loads: u64,
    pub preloads: u64,
    pub prefetch_hits: u64,
    pub speculative_closed: u64,
    pub forced_unloads: u64,
    pub quarantines: u64,
}

impl Default for AppRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl AppRegistry {
    /// A full-install registry (ceiling and level both [`RuntimeLevel::Full`]).
    pub fn new() -> Self {
        Self::with_ceiling(RuntimeLevel::Full)
    }

    /// A registry for a deployment capped at `ceiling` — e.g. `Minimum` for a tiny board. The live level
    /// starts at the ceiling (the most this build can do) and can only ever descend from there.
    pub fn with_ceiling(ceiling: RuntimeLevel) -> Self {
        Self::configured(ceiling, Policy::default())
    }

    pub fn configured(ceiling: RuntimeLevel, policy: Policy) -> Self {
        AppRegistry {
            specs: IdMap::new(),
            loaded: IdMap::new(),
            predictor: Transition::new(),
            policy,
            ceiling,
            level: ceiling,
            network_severed: false,
            network_generation: 0,
            peer_blacklist: BTreeSet::new(),
            app_blacklist: BTreeSet::new(),
            admitted: IdMap::new(),
            file_blacklist: BTreeSet::new(),
            isolated_frames: Vec::new(),
            demand_loads: 0,
            preloads: 0,
            prefetch_hits: 0,
            speculative_closed: 0,
            forced_unloads: 0,
            quarantines: 0,
        }
    }

    /// Add (or replace) an app in the manifest. It starts [`AppState::Dormant`] — registering does not load.
    /// A quarantined app id is refused: a rogue cannot be resurrected by re-downloading and re-registering.
    /// # Registering is NOT admitting
    ///
    /// **This puts an app in the list of things that exist. It does not permit it to run.** The manifest
    /// is *"the OS always knows what apps are available"*, and knowing about a program is not the same
    /// as being willing to execute it. An app registered and never admitted is refused by
    /// [`request`](Self::request) with [`AppError::NotAdmitted`].
    ///
    /// Re-registering an app **clears** any admission it had — see [`admit`](Self::admit).
    pub fn register(&mut self, spec: AppSpec) {
        if self.app_blacklist.contains(&spec.id) {
            return;
        }
        // A replaced spec is a different artifact, so whatever was decided about the old one says
        // nothing about the new one. Dropping the admission here is what stops "register once, get
        // admitted, then swap the payload" — the substitution attack, at the registry layer.
        self.admitted.remove(spec.id);
        self.specs.insert(spec.id, spec);
    }

    /// **Record the admission gate's verdict for an app.** This is the only way an app becomes runnable.
    ///
    /// The caller runs `synthyrion_admit::admit_granting(origin, content_name, verdict, trust, now)` and turns
    /// the grant it returns into a record with [`Admitted::from_grant`]:
    ///
    /// ```ignore
    /// let (d, grant) = synthyrion_admit::admit_granting(origin, content_name, verdict, &trust, now);
    /// if let Some(g) = grant {
    ///     reg.admit(id, Admitted::from_grant(g));
    /// }   // else: refused (`d` says why) — and the absence of the call IS the refusal
    /// ```
    ///
    /// | `synthyrion_admit::Disposition` | grant |
    /// |---|---|
    /// | `RunFirstParty` | first-party |
    /// | `RunSandboxed` / `RunSandboxedWarned` | sandboxed |
    /// | `Refuse` / `BlockAndAnalyse` | **`None`** — there is nothing to pass |
    ///
    /// Note the shape: the refusing dispositions have **no representation here at all**. There is no
    /// `admit(id, Admitted::Refused)` to be got wrong, and no way to record a refusal *as* an
    /// admission. A refusal is simply the absence of a call, and absence is the default.
    ///
    /// **And an `Admitted` cannot be conjured.** Its field is private with no public constructor, so
    /// the value passed here can only have come from a `Disposition` that ran — a caller cannot invent
    /// the permission, only forward one. That is the difference between a gate and a convention.
    ///
    /// Refused for a quarantined app and for an app not in the manifest: admitting something that does
    /// not exist would leave a permission waiting for whatever later claims that id.
    ///
    /// Returns whether the admission was recorded.
    pub fn admit(&mut self, id: u32, how: Admitted) -> bool {
        if self.app_blacklist.contains(&id) || !self.specs.contains_key(id) {
            return false;
        }
        self.admitted.insert(id, how);
        true
    }

    /// The recorded admission for `id`, or `None` — **and `None` means it does not run.**
    ///
    /// # Why this hands out a BORROW and not a value
    ///
    /// It returned `Option<Admitted>` until 2026-09-07, by way of `.copied()`, and that `.copied()`
    /// was the last thing keeping `Copy` on [`Admitted`]. `Copy` is `synthyrion_mediation`'s witness
    /// criterion W6, and failing it is why this type — the token behind every `Gated` disposition
    /// this tree reports — was NOT among the witness types that check proves unforgeable. A
    /// duplicable permission is a permission that outlives the check that issued it: hand one out
    /// once and every holder has one for ever, with nothing in the type saying where it came from.
    ///
    /// A borrow is also the right shape for what a caller does with it. `run_process(&Admitted, …)`
    /// and every other gated signature in this tree take `&Admitted`; not one of them needs to own
    /// the record, and the registry is the only place it should live.
    pub fn admission(&self, id: u32) -> Option<&Admitted> {
        self.admitted.get(id)
    }

    /// Whether `id` must be confined when it runs. True for a sandboxed admission, and **also true
    /// for an app with no admission at all** — an app we have decided nothing about is not one to run
    /// loose, and phrasing it this way means a caller that consults only this predicate still never
    /// runs an undecided artifact unconfined.
    pub fn requires_sandbox(&self, id: u32) -> bool {
        match self.admitted.get(id) {
            Some(a) => a.requires_sandbox(),
            // No admission at all. Written as an explicit arm rather than folded into a `matches!`
            // negation so the undecided case is a decision someone made, not a fallthrough.
            None => true,
        }
    }

    /// **Withdraw an admission** without quarantining — the response to a verdict that expired or a
    /// re-verification that failed. The app stays in the manifest and stops being runnable.
    ///
    /// Deliberately does not unload a resident instance: tearing down a running app is
    /// [`quarantine_app`](Self::quarantine_app)'s job, and conflating the two would make a routine
    /// expiry look like an intrusion response in the ledger.
    pub fn withdraw_admission(&mut self, id: u32) -> bool {
        self.admitted.remove(id).is_some()
    }

    /// Every app the OS knows about, loaded or not (ascending by id).
    pub fn available(&self) -> Vec<u32> {
        self.specs.keys().collect()
    }

    pub fn spec(&self, id: u32) -> Option<&AppSpec> {
        self.specs.get(id)
    }

    pub fn ceiling(&self) -> RuntimeLevel {
        self.ceiling
    }

    pub fn level(&self) -> RuntimeLevel {
        self.level
    }

    pub fn network_severed(&self) -> bool {
        self.network_severed
    }

    /// The network identity generation. Bumped by [`reconnect_network`](Self::reconnect_network); the
    /// netstack rebinds on a fresh IP whenever it observes this change.
    pub fn network_generation(&self) -> u32 {
        self.network_generation
    }

    /// Whether an app of `tier` may currently be resident: admitted by the live level AND, for network apps,
    /// not cut off by the kill-switch.
    pub fn permits(&self, tier: AppTier) -> bool {
        self.level.admits(tier) && !(tier == AppTier::Network && self.network_severed)
    }

    /// Current state of `id`.
    pub fn state(&self, id: u32) -> AppState {
        match self.loaded.get(id) {
            None => AppState::Dormant,
            Some(l) if l.speculative => AppState::Preloaded,
            Some(_) => AppState::Resident,
        }
    }

    pub fn is_loaded(&self, id: u32) -> bool {
        self.loaded.contains_key(id)
    }

    /// Total frames held by all resident apps right now.
    pub fn resident_frames(&self) -> usize {
        self.loaded.values().map(|l| l.frames.len()).sum()
    }

    /// The OS needs app `id` **now**. Demand-loads it if dormant; if it was speculatively preloaded this is
    /// a prefetch *hit*. Records the launch so the predictor learns the sequence.
    pub fn request(&mut self, id: u32, pmm: &mut FrameAllocator, now: u64) -> Result<(), AppError> {
        if self.app_blacklist.contains(&id) {
            return Err(AppError::Quarantined);
        }
        let spec = *self.specs.get(id).ok_or(AppError::Unknown)?;
        // THE ADMISSION GATE. Absence of a recorded verdict is a denial, not a gap. Checked BEFORE the
        // tier and frame checks so an undecided artifact is refused for being undecided rather than
        // reported as merely out of memory, which would make the refusal look transient and retryable.
        if !self.admitted.contains_key(id) {
            return Err(AppError::NotAdmitted);
        }
        if !self.permits(spec.tier) {
            return Err(AppError::NotPermitted);
        }
        // A launch is fed to the sequence model only where a launch HAPPENED. This call used to sit
        // ABOVE `alloc_frames`, so a load refused for `OutOfFrames` trained the predictor as though it
        // had run — and [`tick`](Self::tick) SPENDS FRAMES on whatever [`predict_next`](Self::predict_next)
        // names. Every failure caused by memory scarcity therefore steered the preloader toward the app
        // that had just failed to fit: a scarcity failure feeding the mechanism that consumes scarcity.
        // Measured RED-first at `synthyrion_admit/tests/grouping.rs` — five refused loads moved `predict_next`
        // from `None` to `Some(the refused app)` while the frames and the resident set were untouched,
        // which is why every existing assertion here stayed green.
        if let Some(l) = self.loaded.get_mut(id) {
            if l.speculative {
                l.speculative = false; // promote: the prediction was correct
                self.prefetch_hits += 1;
            }
            l.last_touch = now;
            self.predictor.observe(id); // a real launch — feed the sequence model
            return Ok(());
        }
        let frames = self.alloc_frames(spec.frames, pmm).ok_or(AppError::OutOfFrames)?;
        self.predictor.observe(id); // a real launch — feed the sequence model
        self.loaded.insert(id, Loaded { frames, speculative: false, last_touch: now });
        self.demand_loads += 1;
        Ok(())
    }

    /// The OS is done with `id`: free its frames and return it to dormant. No lingering resident sleep.
    pub fn release(&mut self, id: u32, pmm: &mut FrameAllocator) -> bool {
        match self.loaded.remove(id) {
            Some(l) => {
                Self::free_frames(l.frames, pmm);
                true
            }
            None => false,
        }
    }

    /// The app the registry expects next — the predictor's guess, restricted to one that is dormant,
    /// **admitted**, and currently permitted. `None` if there is nothing worth preloading.
    ///
    /// The admission condition matters more here than anywhere: a preload is a load nobody asked for,
    /// so a predictor that could pull an unadmitted artifact into memory would be an admission bypass
    /// driven by a *statistical model* — the gate would be open to whatever the launch history happened
    /// to make likely.
    pub fn predict_next(&self) -> Option<u32> {
        let cand = self.predictor.predict_next()?;
        let spec = self.specs.get(cand)?;
        if !self.is_loaded(cand) && self.admitted.contains_key(cand) && self.permits(spec.tier) {
            Some(cand)
        } else {
            None
        }
    }

    /// The predictive engine, run each scheduler tick:
    ///   1. Close speculative preloads that have sat unused past `stale_ticks`.
    ///   2. Preload the predicted-next app when confidence clears the floor and its frames fit — but never
    ///      re-grab something just reclaimed as stale this tick. Returns the app it preloaded, if any.
    pub fn tick(&mut self, pmm: &mut FrameAllocator, now: u64) -> Option<u32> {
        let stale: Vec<u32> = self
            .loaded
            .iter()
            .filter(|(_, l)| l.speculative && now.saturating_sub(l.last_touch) >= self.policy.stale_ticks)
            .map(|(id, _)| id)
            .collect();
        for id in &stale {
            if let Some(l) = self.loaded.remove(*id) {
                Self::free_frames(l.frames, pmm);
                self.speculative_closed += 1;
            }
        }
        if self.predictor.confidence() < self.policy.confidence_min {
            return None;
        }
        let cand = self.predict_next()?;
        if stale.contains(&cand) {
            return None;
        }
        let spec = *self.specs.get(cand)?;
        if spec.frames > pmm.free_count() {
            return None; // no budget — stay lazy rather than starve real demand
        }
        let frames = self.alloc_frames(spec.frames, pmm)?;
        self.loaded.insert(cand, Loaded { frames, speculative: true, last_touch: now });
        self.preloads += 1;
        Some(cand)
    }

    /// Set the live runtime level, clamped to the deployment ceiling. Descending unloads every resident app
    /// the new level forbids (freeing frames) with **no reboot**; ascending simply re-permits. Returns the
    /// apps it unloaded. This is how the system sheds to a smaller footprint (down to the minimum build) and
    /// grows back — Safe Mode is just `set_level(Minimum)`.
    pub fn set_level(&mut self, level: RuntimeLevel, pmm: &mut FrameAllocator) -> Vec<u32> {
        self.level = level.min(self.ceiling);
        self.reconcile(pmm)
    }

    /// Shed all the way to the minimum build (Core only), live.
    pub fn descend_to_minimum(&mut self, pmm: &mut FrameAllocator) -> Vec<u32> {
        self.set_level(RuntimeLevel::Minimum, pmm)
    }

    /// Grow back up to the full capability this deployment allows (its ceiling), live.
    pub fn restore(&mut self, pmm: &mut FrameAllocator) -> Vec<u32> {
        self.set_level(self.ceiling, pmm)
    }

    /// **Sever the network layer immediately** — the intrusion response. Cuts the network capability at the
    /// current level (regardless of it) and unloads every resident network app, freeing their frames.
    /// Returns the apps it unloaded. Local, non-network apps keep running.
    pub fn sever_network(&mut self, pmm: &mut FrameAllocator) -> Vec<u32> {
        self.network_severed = true;
        self.reconcile(pmm)
    }

    /// Re-permit networking after a severance and **bump the network generation** so the netstack rebinds on
    /// a fresh IP. Returns the new generation. Nothing is force-loaded — network apps come back on demand.
    /// The attacker blacklist is deliberately **kept**: the host returns on a new IP but still refuses (and
    /// stays invisible to) every peer quarantined before the severance.
    pub fn reconnect_network(&mut self, _pmm: &mut FrameAllocator) -> u32 {
        self.network_severed = false;
        self.network_generation = self.network_generation.wrapping_add(1);
        self.network_generation
    }

    // ── Containment: peers, apps, files ──────────────────────────────────────────────────────────────
    // Three attacker surfaces, one pattern: a denylist that PERSISTS across recovery, so the threat cannot
    // return when the system comes back. The registry owns the policy; the netstack / FS / launcher enforce.

    /// Blacklist a network peer. It survives reconnects — a permanent refusal.
    pub fn blacklist_peer(&mut self, peer: PeerId) {
        self.peer_blacklist.insert(peer.0);
    }

    pub fn is_blacklisted(&self, peer: PeerId) -> bool {
        self.peer_blacklist.contains(&peer.0)
    }

    /// Whether `peer` may reach this host at all — false for a blacklisted attacker.
    pub fn peer_admitted(&self, peer: PeerId) -> bool {
        !self.is_blacklisted(peer)
    }

    /// Whether the netstack must drop `peer`'s traffic **silently** (no RST, no ICMP) so the attacker cannot
    /// even tell the host exists. True exactly for blacklisted peers; with the fresh IP from a reconnect the
    /// attacker loses the target entirely.
    pub fn stealth_to(&self, peer: PeerId) -> bool {
        self.is_blacklisted(peer)
    }

    pub fn blacklisted_peers(&self) -> usize {
        self.peer_blacklist.len()
    }

    /// Intrusion response bound to the attacker: **blacklist them, then sever the network**. The blacklist
    /// outlives the reconnect, so when the host returns on a fresh IP the attacker is still refused and kept
    /// invisible. Returns the network apps unloaded by the severance.
    pub fn sever_network_from(&mut self, attacker: PeerId, pmm: &mut FrameAllocator) -> Vec<u32> {
        self.peer_blacklist.insert(attacker.0);
        self.sever_network(pmm)
    }

    pub fn is_app_quarantined(&self, id: u32) -> bool {
        self.app_blacklist.contains(&id)
    }

    /// **Lock out a rogue app** (e.g. one abusing or holding its sandbox open). Severs its hold by force-
    /// unloading it (freeing its frames), blacklists the id so it can never run again — even if re-downloaded
    /// and re-registered — removes it from the manifest, and drops the whole system into **Diagnostic mode**
    /// to isolate and self-check. Returns every app unloaded (the rogue plus whatever the diagnostic drop
    /// shed). The lockout persists for the life of the registry.
    pub fn quarantine_app(&mut self, id: u32, pmm: &mut FrameAllocator) -> Vec<u32> {
        let mut unloaded = Vec::new();
        if let Some(l) = self.loaded.remove(id) {
            // Sever the sandbox hold AND isolate its RAM: the rogue's frames are sequestered, not returned
            // to the pool, so its payload can never be observed through recycled memory before a scrub.
            self.isolated_frames.extend(l.frames);
            self.forced_unloads += 1;
            unloaded.push(id);
        }
        self.app_blacklist.insert(id); // prevent it running again
        self.admitted.remove(id); // and revoke its admission — belt and braces with the blacklist
        self.specs.remove(id); // remove from the manifest
        self.quarantines += 1;
        // Isolate: fall to Diagnostic mode to run self-diagnostics. Merge in whatever else it sheds.
        for other in self.set_level(RuntimeLevel::Diagnostic, pmm) {
            if !unloaded.contains(&other) {
                unloaded.push(other);
            }
        }
        unloaded
    }

    pub fn is_file_quarantined(&self, file: FileId) -> bool {
        self.file_blacklist.contains(&file.0)
    }

    /// Whether a file may be opened / read / executed — false once quarantined.
    pub fn file_admitted(&self, file: FileId) -> bool {
        !self.is_file_quarantined(file)
    }

    /// **Fully sever and isolate a file** — a poisoned artifact. Blacklists it so the FS refuses every open,
    /// read, and execute against it, permanently. Returns `true` if this newly quarantined it.
    pub fn quarantine_file(&mut self, file: FileId) -> bool {
        let newly = self.file_blacklist.insert(file.0);
        if newly {
            self.quarantines += 1;
        }
        newly
    }

    /// Frames currently sequestered in RAM isolation (from quarantined subjects), awaiting a scrub.
    pub fn isolated_frame_count(&self) -> usize {
        self.isolated_frames.len()
    }

    /// Complete the RAM-isolation lifecycle: **scrub** the sequestered frames (the HAL zeroes the physical
    /// pages downstream — the compromised contents are destroyed) and return them to the pool for reuse.
    /// Returns how many frames were reclaimed. Until this runs, isolated RAM stays out of circulation.
    pub fn scrub_isolated(&mut self, pmm: &mut FrameAllocator) -> usize {
        let n = self.isolated_frames.len();
        let frames = core::mem::take(&mut self.isolated_frames);
        Self::free_frames(frames, pmm); // physical zeroization is the HAL's step before reuse
        n
    }

    /// Unload every resident app the current level / kill-switch no longer permits. Returns their ids.
    fn reconcile(&mut self, pmm: &mut FrameAllocator) -> Vec<u32> {
        let forbidden: Vec<u32> = self
            .loaded
            .keys()
            .filter(|&id| self.specs.get(id).map(|s| !self.permits(s.tier)).unwrap_or(false))
            .collect();
        for &id in &forbidden {
            if let Some(l) = self.loaded.remove(id) {
                Self::free_frames(l.frames, pmm);
                self.forced_unloads += 1;
            }
        }
        forbidden
    }

    /// Back an app with `n` real frames, all-or-nothing (any partial allocation is handed back on failure).
    /// Returns the exact frames so unload frees precisely what was taken — no fungible-index guessing.
    fn alloc_frames(&self, n: usize, pmm: &mut FrameAllocator) -> Option<Vec<Frame>> {
        if pmm.free_count() < n {
            return None;
        }
        let mut taken: Vec<Frame> = Vec::with_capacity(n);
        for _ in 0..n {
            match pmm.alloc() {
                Some(f) => taken.push(f),
                None => {
                    for f in taken {
                        pmm.free(f);
                    }
                    return None;
                }
            }
        }
        Some(taken)
    }

    fn free_frames(frames: Vec<Frame>, pmm: &mut FrameAllocator) {
        for f in frames {
            pmm.free(f);
        }
    }
}

// ═══════════════════════════════════════════ the kernel's spawn calls, for a caller that holds an `Admitted` (B0) ═══════════════════════════════════════════

/// **`spawn_admitted` and its siblings, now OUTSIDE the kernel.** `microkernel::Kernel` no longer depends on this crate (B0, lane SEL4-EQUIV, 2026-10-20: the
/// kernel's closure shrinks by the admission policy, about 6,200 lines). It asks for a spawn CAPABILITY instead (`Kernel::spawn_authorized`). This trait
/// keeps the old calls for a caller that holds an [`Admitted`]: the `&Admitted` parameter is still what a caller cannot conjure, and the
/// trait turns the token's confinement bit into the call the kernel now takes. Import the trait to use the methods.
///
/// The authority used is the one the kernel mints for L1 (`Kernel::sealed_spawn_cap`). That a caller holding `&mut Kernel` can mint it is the same
/// statement as before: the boot code owns the kernel. What changed is where admission is VERIFIED, not who may spawn.
pub trait KernelAdmit {
    /// The admitted spawn: weight 1.
    fn spawn_admitted(&mut self, admitted: &Admitted, weight: u64) -> u64;
    /// The admitted proportional-share spawn.
    fn spawn_weighted_admitted(&mut self, admitted: &Admitted, weight: u64) -> u64;
    /// The admitted real-time spawn.
    fn spawn_rt_admitted(&mut self, admitted: &Admitted, period: u64, deadline: u64) -> u64;
}

impl KernelAdmit for microkernel::Kernel {
    fn spawn_admitted(&mut self, admitted: &Admitted, weight: u64) -> u64 {
        self.spawn_weighted_admitted(admitted, weight)
    }

    fn spawn_weighted_admitted(&mut self, admitted: &Admitted, weight: u64) -> u64 {
        let auth = self.sealed_spawn_cap(synthyrion_caps::Rights::WRITE);
        // A capability this kernel has just minted always verifies; `Err` is unreachable, and 0 is never a task id.
        self.spawn_authorized(&auth, admitted.requires_sandbox(), weight).unwrap_or(0)
    }

    fn spawn_rt_admitted(&mut self, admitted: &Admitted, period: u64, deadline: u64) -> u64 {
        let auth = self.sealed_spawn_cap(synthyrion_caps::Rights::WRITE);
        self.spawn_authorized_rt(&auth, admitted.requires_sandbox(), period, deadline).unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHELL: u32 = 1; // Core
    const SELFTEST: u32 = 2; // Diagnostic
    const NETD: u32 = 3; // Network
    const EDITOR: u32 = 4; // Normal
    const COMPILER: u32 = 5; // Normal

    /// The two admissions a real `synthyrion_admit::Disposition` produces, obtained the only way anything can
    /// obtain one: a genuine grant from the gate (`synthyrion_admit::fixture` runs the real ML-DSA-87
    /// verification over the committed self-test artifact) consumed by [`Admitted::from_grant`].
    ///
    /// These are helpers, not constructors — they hold no privilege the gate did not hand over.
    fn first_party() -> Admitted {
        Admitted::from_grant(synthyrion_admit::fixture::first_party())
    }
    fn sandboxed() -> Admitted {
        Admitted::from_grant(synthyrion_admit::fixture::sandboxed())
    }

    /// A registry with the five apps registered **and admitted** — the state after the gate has run and
    /// returned a runnable disposition for each. The admission calls are explicit here rather than
    /// folded into `register` on purpose: every test below that exercises loading has to say out loud
    /// that these apps were admitted, and `an_unadmitted_app_does_not_run` is the case that does not.
    fn full() -> (AppRegistry, FrameAllocator) {
        let mut r = AppRegistry::new();
        r.register(AppSpec { id: SHELL, name: "shell", frames: 2, tier: AppTier::Core });
        r.register(AppSpec { id: SELFTEST, name: "selftest", frames: 3, tier: AppTier::Diagnostic });
        r.register(AppSpec { id: NETD, name: "netd", frames: 3, tier: AppTier::Network });
        r.register(AppSpec { id: EDITOR, name: "editor", frames: 4, tier: AppTier::Normal });
        r.register(AppSpec { id: COMPILER, name: "compiler", frames: 6, tier: AppTier::Normal });
        // First-party OS components; the two ordinary apps are third-party and stay confined.
        for id in [SHELL, SELFTEST, NETD] {
            assert!(r.admit(id, first_party()));
        }
        for id in [EDITOR, COMPILER] {
            assert!(r.admit(id, sandboxed()));
        }
        (r, FrameAllocator::new(64))
    }

    /// **A refusing disposition cannot become an admission record.**
    ///
    /// Superseded 2026-09-13: this used to assert `from_disposition(false, _) == None`, a refusal on the
    /// caller's own booleans. It now puts a TAMPERED artifact to the real gate under both origins —
    /// `BlockAndAnalyse` (first-party) and `Refuse` (third-party) — and requires that no grant exists, so
    /// there is nothing to hand `from_grant` and so nothing to hand `admit`. The two admitted cases then
    /// carry the privilege bit the gate chose, the name it measured and the anchor that verified.
    #[test]
    fn a_disposition_that_does_not_run_yields_no_admission_record() {
        use synthyrion_admit::{fixture, Disposition, Origin};
        let (d, g) = fixture::tampered(Origin::SynthyrionFirstParty);
        assert!(matches!(d, Disposition::BlockAndAnalyse(_)) && g.is_none(), "first-party tamper: {d:?}");
        let (d, g) = fixture::tampered(Origin::ThirdParty);
        assert!(matches!(d, Disposition::Refuse(_)) && g.is_none(), "third-party tamper: {d:?}");
        // The two running dispositions do produce records, with the privilege bit the gate chose.
        assert!(first_party().is_first_party() && !first_party().requires_sandbox());
        assert!(!sandboxed().is_first_party() && sandboxed().requires_sandbox());
        let a = sandboxed();
        assert_eq!(a.name(), synthyrion_admit::content_name(fixture::APP_ID, &[(fixture::SEG, fixture::IMAGE)]));
        assert!(a.anchored_by(fixture::ANCHOR), "the record names the key that verified");
        // One bit of the anchor flipped: `anchored_by` compares fingerprints of the exact bytes.
        let mut other_pk = fixture::ANCHOR.to_vec();
        other_pk[0] ^= 0x80;
        assert!(!a.anchored_by(&other_pk), "and no other key");
    }

    #[test]
    fn apps_are_off_by_default_and_release_frees_their_frames() {
        let (mut r, mut pmm) = full();
        assert_eq!(r.available(), alloc::vec![SHELL, SELFTEST, NETD, EDITOR, COMPILER]);
        assert_eq!(r.state(EDITOR), AppState::Dormant);
        assert_eq!(r.resident_frames(), 0);

        let free0 = pmm.free_count();
        r.request(EDITOR, &mut pmm, 1).unwrap();
        assert_eq!(r.state(EDITOR), AppState::Resident);
        assert_eq!(pmm.free_count(), free0 - 4);

        assert!(r.release(EDITOR, &mut pmm));
        assert_eq!(r.state(EDITOR), AppState::Dormant);
        assert_eq!(pmm.free_count(), free0);
        assert_eq!(r.demand_loads, 1);
    }

    #[test]
    fn predictive_preload_fires_on_a_confident_guess_and_becomes_a_hit() {
        let (mut r, mut pmm) = full();
        for t in 0..5 {
            r.request(EDITOR, &mut pmm, t * 2).unwrap();
            r.release(EDITOR, &mut pmm);
            r.request(COMPILER, &mut pmm, t * 2 + 1).unwrap();
            r.release(COMPILER, &mut pmm);
        }
        r.request(EDITOR, &mut pmm, 100).unwrap();
        assert_eq!(r.tick(&mut pmm, 100), Some(COMPILER));
        assert_eq!(r.state(COMPILER), AppState::Preloaded);

        r.request(COMPILER, &mut pmm, 101).unwrap();
        assert_eq!(r.state(COMPILER), AppState::Resident);
        assert_eq!(r.prefetch_hits, 1);
        assert_eq!(r.preloads, 1);
    }

    #[test]
    fn an_unused_speculative_preload_is_closed() {
        let (mut r, mut pmm) = full();
        for t in 0..5 {
            r.request(EDITOR, &mut pmm, t * 2).unwrap();
            r.release(EDITOR, &mut pmm);
            r.request(COMPILER, &mut pmm, t * 2 + 1).unwrap();
            r.release(COMPILER, &mut pmm);
        }
        r.request(EDITOR, &mut pmm, 100).unwrap();
        assert_eq!(r.tick(&mut pmm, 100), Some(COMPILER));
        let with_preload = r.resident_frames();
        r.tick(&mut pmm, 100 + Policy::default().stale_ticks);
        assert_eq!(r.state(COMPILER), AppState::Dormant);
        assert!(r.resident_frames() < with_preload);
        assert_eq!(r.speculative_closed, 1);
    }

    #[test]
    fn descending_the_ladder_unloads_forbidden_apps_live_and_restore_grows_back() {
        let (mut r, mut pmm) = full();
        r.request(SHELL, &mut pmm, 1).unwrap();
        r.request(NETD, &mut pmm, 2).unwrap();
        r.request(EDITOR, &mut pmm, 3).unwrap();
        let all_free = { r.release(SHELL, &mut pmm); r.request(SHELL, &mut pmm, 4).unwrap(); pmm.free_count() };
        let _ = all_free;

        // Safe Mode with Networking: the Normal editor is dropped; core + network survive.
        let dropped = r.set_level(RuntimeLevel::Networked, &mut pmm);
        assert_eq!(dropped, alloc::vec![EDITOR]);
        assert!(r.is_loaded(SHELL) && r.is_loaded(NETD));
        assert_eq!(r.request(EDITOR, &mut pmm, 5), Err(AppError::NotPermitted));

        // Down to the minimum build: only Core remains.
        let dropped = r.descend_to_minimum(&mut pmm);
        assert_eq!(dropped, alloc::vec![NETD]);
        assert!(r.is_loaded(SHELL));
        assert_eq!(r.level(), RuntimeLevel::Minimum);
        assert_eq!(r.request(NETD, &mut pmm, 6), Err(AppError::NotPermitted));

        // Grow back to the ceiling (full install) — everything is loadable again, still no reboot.
        assert!(r.restore(&mut pmm).is_empty());
        assert_eq!(r.level(), RuntimeLevel::Full);
        assert!(r.request(EDITOR, &mut pmm, 7).is_ok());
    }

    #[test]
    fn a_tiny_board_ceiling_forbids_rising_above_its_build() {
        let mut r = AppRegistry::with_ceiling(RuntimeLevel::Minimum);
        r.register(AppSpec { id: SHELL, name: "shell", frames: 2, tier: AppTier::Core });
        r.register(AppSpec { id: NETD, name: "netd", frames: 3, tier: AppTier::Network });
        assert!(r.admit(SHELL, first_party()));
        assert!(r.admit(NETD, first_party()));
        let mut pmm = FrameAllocator::new(32);
        assert_eq!(r.level(), RuntimeLevel::Minimum, "starts at its ceiling");
        r.request(SHELL, &mut pmm, 1).unwrap();
        // Even asking for Full is clamped to the Minimum ceiling — a network app never becomes loadable.
        r.set_level(RuntimeLevel::Full, &mut pmm);
        assert_eq!(r.level(), RuntimeLevel::Minimum);
        assert_eq!(r.request(NETD, &mut pmm, 2), Err(AppError::NotPermitted));
    }

    #[test]
    fn sever_network_cuts_net_apps_live_and_reconnect_bumps_the_identity() {
        let (mut r, mut pmm) = full();
        r.request(SHELL, &mut pmm, 1).unwrap(); // Core, local
        r.request(NETD, &mut pmm, 2).unwrap(); // Network
        r.request(EDITOR, &mut pmm, 3).unwrap(); // Normal, local

        // Intrusion: sever the network. Only the network daemon is torn down; local work keeps running.
        let cut = r.sever_network(&mut pmm);
        assert_eq!(cut, alloc::vec![NETD]);
        assert!(r.network_severed());
        assert!(r.is_loaded(SHELL) && r.is_loaded(EDITOR), "non-network apps are untouched");
        assert_eq!(r.request(NETD, &mut pmm, 4), Err(AppError::NotPermitted), "no network while severed");

        // Reconnect on a fresh identity: the generation advances so the netstack rebinds a new IP.
        let g0 = r.network_generation();
        let g1 = r.reconnect_network(&mut pmm);
        assert_eq!(g1, g0 + 1);
        assert!(!r.network_severed());
        assert!(r.request(NETD, &mut pmm, 5).is_ok(), "networking available again after reconnect");
    }

    #[test]
    fn diagnostic_level_lights_up_only_the_self_test() {
        let (mut r, mut pmm) = full();
        r.set_level(RuntimeLevel::Diagnostic, &mut pmm);
        assert!(r.request(SHELL, &mut pmm, 1).is_ok(), "core always runs");
        assert!(r.request(SELFTEST, &mut pmm, 2).is_ok(), "diagnostics run at the diagnostic level");
        assert_eq!(r.request(NETD, &mut pmm, 3), Err(AppError::NotPermitted));
        assert_eq!(r.request(EDITOR, &mut pmm, 4), Err(AppError::NotPermitted));
    }

    #[test]
    fn sever_from_attacker_blacklists_it_across_reconnect_and_stays_invisible() {
        let (mut r, mut pmm) = full();
        r.request(NETD, &mut pmm, 1).unwrap();
        let attacker = PeerId(0xDEAD_BEEF);
        let friend = PeerId(0x1234);

        let cut = r.sever_network_from(attacker, &mut pmm);
        assert_eq!(cut, alloc::vec![NETD]);
        assert!(r.is_blacklisted(attacker) && !r.peer_admitted(attacker));
        assert!(r.stealth_to(attacker), "attacker's packets are dropped silently -> host is invisible to it");
        assert!(r.peer_admitted(friend) && !r.stealth_to(friend), "an innocent peer is unaffected");

        // Reconnect on a fresh IP: the blacklist survives, so the attacker still cannot reach or see us.
        r.reconnect_network(&mut pmm);
        assert!(r.is_blacklisted(attacker), "blacklist persists across the reconnect");
        assert!(r.stealth_to(attacker));
        assert_eq!(r.blacklisted_peers(), 1);
    }

    #[test]
    fn a_rogue_app_is_locked_out_its_ram_isolated_and_the_system_goes_diagnostic() {
        let (mut r, mut pmm) = full();
        r.request(SHELL, &mut pmm, 1).unwrap();
        r.request(NETD, &mut pmm, 2).unwrap();
        r.request(EDITOR, &mut pmm, 3).unwrap(); // the rogue (holding its sandbox open)
        let free_before = pmm.free_count();

        let torn = r.quarantine_app(EDITOR, &mut pmm);
        assert!(torn.contains(&EDITOR), "the rogue was force-unloaded");
        assert!(torn.contains(&NETD), "dropping to Diagnostic shed the network app too");
        assert!(r.is_app_quarantined(EDITOR));
        assert_eq!(r.level(), RuntimeLevel::Diagnostic, "system isolated itself in Diagnostic mode");
        assert_eq!(r.spec(EDITOR), None, "removed from the manifest");

        // RAM isolation: the rogue's 4 frames are sequestered, NOT returned to the pool yet.
        assert_eq!(r.isolated_frame_count(), 4);
        assert_eq!(pmm.free_count(), free_before + 3, "only netd's 3 frames returned; the rogue's are held");
        // It cannot run again, even re-registered (re-download).
        r.register(AppSpec { id: EDITOR, name: "editor", frames: 4, tier: AppTier::Normal });
        assert_eq!(r.spec(EDITOR), None, "re-registering a quarantined app is refused");
        assert_eq!(r.request(EDITOR, &mut pmm, 4), Err(AppError::Quarantined));

        // Scrub completes the lifecycle: the sequestered RAM is wiped and reclaimed.
        assert_eq!(r.scrub_isolated(&mut pmm), 4);
        assert_eq!(r.isolated_frame_count(), 0);
        assert_eq!(pmm.free_count(), free_before + 3 + 4, "scrubbed frames returned to the pool");
    }

    #[test]
    fn a_poisoned_file_is_fully_severed() {
        let (mut r, _pmm) = full();
        let bad = FileId(0xBAD_F11E);
        let ok = FileId(0x600D);
        assert!(r.file_admitted(bad) && r.file_admitted(ok));
        assert!(r.quarantine_file(bad));
        assert!(!r.quarantine_file(bad), "already quarantined");
        assert!(!r.file_admitted(bad) && r.is_file_quarantined(bad), "no open/read/exec on the poisoned file");
        assert!(r.file_admitted(ok), "other files are unaffected");
    }

    #[test]
    fn unknown_and_out_of_frames_are_reported() {
        let (mut r, mut pmm) = full();
        assert_eq!(r.request(999, &mut pmm, 1), Err(AppError::Unknown));
        r.register(AppSpec { id: 7, name: "huge", frames: 1000, tier: AppTier::Normal });
        assert!(r.admit(7, sandboxed()));
        assert_eq!(r.request(7, &mut pmm, 1), Err(AppError::OutOfFrames));
        assert_eq!(r.resident_frames(), 0);
    }

    #[test]
    fn an_unadmitted_app_does_not_run() {
        let (mut r, mut pmm) = full();
        // Registered — the OS knows it exists — but no admission was ever recorded.
        r.register(AppSpec { id: 42, name: "downloaded.wasm", frames: 2, tier: AppTier::Normal });
        assert!(r.available().contains(&42), "it IS in the manifest");
        assert_eq!(r.admission(42), None);
        assert_eq!(r.request(42, &mut pmm, 1), Err(AppError::NotAdmitted));
        assert_eq!(r.state(42), AppState::Dormant);
        assert_eq!(r.resident_frames(), 0);
        // And an undecided app is never treated as safe to run loose.
        assert!(r.requires_sandbox(42));

        // Admitting it — and only that — makes it runnable, confined.
        assert!(r.admit(42, sandboxed()));
        assert!(r.request(42, &mut pmm, 2).is_ok());
        assert!(r.requires_sandbox(42));
    }

    #[test]
    fn re_registering_clears_the_admission_so_the_payload_cannot_be_swapped() {
        let (mut r, mut pmm) = full();
        assert!(r.request(EDITOR, &mut pmm, 1).is_ok());
        r.release(EDITOR, &mut pmm);
        // A new artifact under the same id: the old verdict said nothing about these bytes.
        r.register(AppSpec { id: EDITOR, name: "editor", frames: 4, tier: AppTier::Normal });
        assert_eq!(r.admission(EDITOR), None, "the admission did not survive the replacement");
        assert_eq!(r.request(EDITOR, &mut pmm, 2), Err(AppError::NotAdmitted));
    }

    #[test]
    fn an_unadmitted_app_is_never_preloaded_by_the_predictor() {
        let (mut r, mut pmm) = full();
        // Train EDITOR -> COMPILER hard, then withdraw COMPILER's admission.
        for t in 0..5 {
            r.request(EDITOR, &mut pmm, t * 2).unwrap();
            r.release(EDITOR, &mut pmm);
            r.request(COMPILER, &mut pmm, t * 2 + 1).unwrap();
            r.release(COMPILER, &mut pmm);
        }
        assert!(r.withdraw_admission(COMPILER));
        r.request(EDITOR, &mut pmm, 100).unwrap();
        assert_eq!(r.predict_next(), None, "the predictor must not name an unadmitted app");
        assert_eq!(r.tick(&mut pmm, 100), None, "and must not pull it into memory");
        assert_eq!(r.state(COMPILER), AppState::Dormant);
    }

    #[test]
    fn admission_cannot_be_recorded_for_a_ghost_or_a_rogue() {
        let (mut r, mut pmm) = full();
        // Nothing with this id exists — a permission left waiting for whatever later claims the id.
        assert!(!r.admit(4242, first_party()));
        assert_eq!(r.admission(4242), None);
        // A quarantined rogue cannot be re-admitted.
        r.quarantine_app(EDITOR, &mut pmm);
        assert!(!r.admit(EDITOR, sandboxed()));
        assert_eq!(r.admission(EDITOR), None);
        assert_eq!(r.request(EDITOR, &mut pmm, 1), Err(AppError::Quarantined));
    }
}
