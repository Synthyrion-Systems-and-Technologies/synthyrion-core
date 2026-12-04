// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The **one** sandbox mechanism (formerly the standalone `synthyrion_unisandbox` design-lane PoC crate;
//! merged into `synthyrion_sandbox` 2026-09-24, owner ruling K17 / #25), §25.66(1).
//!
//! The estate had four divergent sandbox impls, each re-implementing the same shape from scratch:
//!
//!   * [`wasm_host::Sandbox`] — runs WASM `Op`s; boundary is `may_call(id)` over MAC-sealed host-call caps.
//!   * [`crate::ext_sandbox::Sandbox`] — a `Permission` set; boundary is `may(req)`; children are the
//!     `spawn_child` **intersection** (never more than the parent).
//!   * [`synthyrion_hal::confine::Sandbox`] — OS-process confinement; `run(admission, limits, spec)` with the
//!     admission's backend name checked at the point of use.
//!   * [`synthyrion_abixlat::admit`] — native-syscall routing; a [`SandboxFloor`] (finite exposed function set,
//!     checked first-and-last) over `Descriptors` that mint sealed caps through the real gate.
//!
//! Read side by side, the four share ONE mechanism and differ only in *what a capability is* and *what
//! an operation is*:
//!
//!   1. a **floor** — a finite exposed surface, checked before and independent of any capability, that no
//!      grant, known-record or interactive escalation can enlarge (defense in depth);
//!   2. a **capability check** — an op is allowed past the floor only if the instance HOLDS the capability
//!      that op names (no ambient authority);
//!   3. **intersection-derivation** — a child instance holds only capabilities its parent already holds,
//!      so a derived box can never out-reach the box that derived it.
//!
//! This module factors exactly that into [`Instance`] (the shared mechanism) parameterized by a
//! [`SandboxKind`] (the per-context binding: `Op`, `Cap`, the floor, and the op→cap map). The four impls
//! above become `SandboxKind` implementations; the mediation code is written ONCE, here. The tests drive
//! TWO different contexts — a native-syscall floor and a WASM-op allow-list — through the *same*
//! [`Instance::mediate`] and [`Instance::derive`], which is the proof the single mechanism serves ≥2
//! contexts.
//!
//! Intersection-derivation is also the enforceable core of §25.66(2), the AI-swarm-per-layer upward
//! isolation invariant: each system layer's AI runs in an `Instance` **derived from** the layer above it,
//! so — by construction, not by convention — a lower layer holds no capability naming a higher layer's
//! domain. See the spec for the full three-mechanism argument (derivation ∧ per-layer floor ∧ the
//! non-reconstructable minting authority of the real contexts).
//!
//! Part of `synthyrion_sandbox`'s `no_std` + `alloc`, `#![forbid(unsafe_code)]` crate; zero external deps.

use alloc::vec::Vec;

/// The outcome of asking a sandbox whether one attempted operation may proceed. The variants are the
/// union of the distinctions the four real impls already make, so each maps onto one of these:
/// `wasm_host`'s `Trap::Denied` and `abixlat`'s `RouteError::NoCapability` are [`Decision::NoCapability`];
/// `abixlat`'s `RouteError::NotExposed` is [`Decision::BelowFloor`]; its `NoEquivalent` is
/// [`Decision::NoEquivalent`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision {
    /// Exposed by the floor AND a held capability authorizes it. The only "yes".
    Allow,
    /// The floor does not expose this op — refused **regardless** of the held capabilities. This is the
    /// hard boundary; no grant or escalation reaches past it.
    BelowFloor,
    /// Exposed, but no held capability authorizes it — the no-ambient-authority refusal. (An interactive
    /// broker, when one is wired, is consulted at exactly this point; the floor was already cleared.)
    NoCapability,
    /// The op has no capability equivalent in this context at all (a modelling gap, e.g. `fork` in
    /// `abixlat`). Distinct from [`NoCapability`](Decision::NoCapability): not "you lack the cap" but
    /// "there is no cap that would help", so the honest reason survives the mediation.
    NoEquivalent,
}

/// What an op needs once it is past the floor — the op→capability map's answer.
pub enum Requirement<C> {
    /// Needs exactly this capability present in the held set.
    Needs(C),
    /// Exposed and always permitted with no capability (e.g. `exit`).
    Free,
    /// No capability equivalent exists in this context.
    Gap,
}

/// **The per-context binding — the ONLY thing a new sandbox context must supply.** It answers two
/// questions: what does the floor expose, and what capability does an op require? Everything else — the
/// floor-first ordering, the capability lookup, the intersection-derivation — lives in [`Instance`] and is
/// written once.
///
/// A context implements this over its own `Op` and `Cap` types (a syscall number and a granted fd; a
/// host-call id and a sealed cap; a permission request and a permission; a process spec and a mechanism
/// set). The mechanism does not care which; it only composes `exposed` and `required`.
pub trait SandboxKind {
    /// What a guest attempts (a syscall, a host call, an API request, a spawn).
    type Op;
    /// The unit of authority the instance holds. `PartialEq` is the whole contract the mechanism needs:
    /// "does the held set contain the cap this op requires", and "is a requested child cap one the parent
    /// holds". In the real contexts the equality is authenticated (a MAC verify), which is *stronger* than
    /// a field compare and slots in behind this same bound.
    type Cap: Clone + PartialEq;

    /// **The floor.** Is this op exposed by the app/layer surface at all? Checked first and last; no
    /// capability, known record, or interactive escalation can make an un-exposed op return [`Decision::Allow`].
    fn exposed(&self, op: &Self::Op) -> bool;

    /// The capability this op requires (or that it is free / has no equivalent). Only consulted once the
    /// floor has already exposed the op.
    fn required(&self, op: &Self::Op) -> Requirement<Self::Cap>;
}

/// **THE ONE SANDBOX.** A [`SandboxKind`] binding plus the exact capability set this instance holds.
/// Every context's box is an `Instance<K>` for its own `K`; there is no second mediation path.
pub struct Instance<K: SandboxKind> {
    kind: K,
    held: Vec<K::Cap>,
}

impl<K: SandboxKind> Instance<K> {
    /// Build an instance holding exactly `held` (least privilege — nothing ambient is added).
    pub fn new(kind: K, held: Vec<K::Cap>) -> Self {
        Instance { kind, held }
    }

    /// The capabilities this instance holds.
    pub fn held(&self) -> &[K::Cap] {
        &self.held
    }

    /// The context binding.
    pub fn kind(&self) -> &K {
        &self.kind
    }

    /// **THE MEDIATION MECHANISM — written once, shared by every context.** Floor first (defense in
    /// depth), then the capability check. This is the single function `wasm_host::may_call`,
    /// `synthyrion_ext_sandbox::mediate` and `synthyrion_abixlat::Admission::route` each hand-rolled separately.
    pub fn mediate(&self, op: &K::Op) -> Decision {
        // 1. FLOOR FIRST. An un-exposed op is refused before any capability is even looked at.
        if !self.kind.exposed(op) {
            return Decision::BelowFloor;
        }
        // 2. CAPABILITY. Past the floor, allow only if the held set contains the required cap.
        match self.kind.required(op) {
            Requirement::Free => Decision::Allow,
            Requirement::Gap => Decision::NoEquivalent,
            Requirement::Needs(need) => {
                if self.held.contains(&need) {
                    Decision::Allow
                } else {
                    Decision::NoCapability
                }
            }
        }
    }
}

impl<K: SandboxKind + Clone> Instance<K> {
    /// **Derive a child instance — the intersection, never more than the parent.** The child holds only
    /// the requested capabilities that THIS instance already holds; a requested capability the parent
    /// lacks is silently dropped. This is `synthyrion_ext_sandbox::spawn_child` generalized to any context, and
    /// it is the enforceable core of the upward-isolation invariant (§25.66(2)): the AI running layer N is
    /// an instance derived from layer N+1, so it cannot hold a capability naming layer N+1's domain,
    /// because that capability was never in the parent set to be intersected in.
    ///
    /// `child_kind` is the child's own floor/op→cap binding — it may be *narrower* than the parent's
    /// (a lower layer exposing fewer functions), never used to re-widen the held set, which is bounded by
    /// the intersection regardless of what the child floor claims.
    pub fn derive(&self, child_kind: K, requested: &[K::Cap]) -> Instance<K> {
        let held = requested
            .iter()
            .filter(|c| self.held.iter().any(|h| h == *c))
            .cloned()
            .collect();
        Instance { kind: child_kind, held }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ======================================================================================
    // CONTEXT A — a native-syscall floor, modelling `synthyrion_abixlat::SandboxFloor` + `Descriptors`.
    //   Op  = a syscall attempt (a Linux-ish nr plus the fd it names).
    //   Cap = a granted fd (u64). Descriptor-resolving ops need the fd; `exit` is free; `fork` is a gap.
    // ======================================================================================
    #[derive(Clone)]
    struct SyscallFloor {
        /// The finite set of exposed syscall numbers — the hard floor.
        exposed: Vec<u32>,
    }
    struct SyscallOp {
        nr: u32,
        fd: u64,
    }
    impl SandboxKind for SyscallFloor {
        type Op = SyscallOp;
        type Cap = u64;
        fn exposed(&self, op: &SyscallOp) -> bool {
            self.exposed.contains(&op.nr)
        }
        fn required(&self, op: &SyscallOp) -> Requirement<u64> {
            match op.nr {
                0 | 1 => Requirement::Needs(op.fd), // read(0)/write(1): need a cap for the fd
                60 => Requirement::Free,            // exit: exposed, no capability
                57 => Requirement::Gap,             // fork: no capability equivalent
                _ => Requirement::Gap,
            }
        }
    }

    // ======================================================================================
    // CONTEXT B — a WASM host-call allow-list, modelling `wasm_host::Sandbox::may_call`.
    //   Op  = a host-call id (u32). Cap = a granted host-call id (u32). Everything is capability-gated;
    //   the floor here exposes every id (wasm_host has no separate floor), so the discriminator is the cap.
    // ======================================================================================
    #[derive(Clone)]
    struct WasmOps;
    impl SandboxKind for WasmOps {
        type Op = u32;
        type Cap = u32;
        fn exposed(&self, _id: &u32) -> bool {
            true
        }
        fn required(&self, id: &u32) -> Requirement<u32> {
            Requirement::Needs(*id)
        }
    }

    // ---- The SAME Instance::mediate serves context A ----
    #[test]
    fn context_a_syscall_floor_mediates() {
        let floor = SyscallFloor { exposed: alloc::vec![0, 1, 60] }; // read/write/exit; NOT mmap/fork
        let a = Instance::new(floor, alloc::vec![1u64]); // holds a cap for fd 1 only

        // write to fd 1 — exposed AND held -> Allow.
        assert_eq!(a.mediate(&SyscallOp { nr: 1, fd: 1 }), Decision::Allow);
        // write to fd 5 — exposed but NOT held -> NoCapability (no ambient authority).
        assert_eq!(a.mediate(&SyscallOp { nr: 1, fd: 5 }), Decision::NoCapability);
        // mmap (nr 9) — not on the floor -> BelowFloor, regardless of any cap.
        assert_eq!(a.mediate(&SyscallOp { nr: 9, fd: 1 }), Decision::BelowFloor);
        // exit — exposed, free.
        assert_eq!(a.mediate(&SyscallOp { nr: 60, fd: 0 }), Decision::Allow);
        // fork — exposed here would be false (not in floor) -> BelowFloor; put it on the floor to show
        // the Gap path is distinct from BelowFloor:
        let floor2 = SyscallFloor { exposed: alloc::vec![57] };
        let a2 = Instance::new(floor2, alloc::vec![]);
        assert_eq!(a2.mediate(&SyscallOp { nr: 57, fd: 0 }), Decision::NoEquivalent);
    }

    // ---- The SAME Instance::mediate serves context B ----
    #[test]
    fn context_b_wasm_ops_mediates() {
        let b = Instance::new(WasmOps, alloc::vec![7u32]); // granted host-call id 7 only
        assert_eq!(b.mediate(&7), Decision::Allow); // holds it
        assert_eq!(b.mediate(&8), Decision::NoCapability); // does not
    }

    // ---- The SAME Instance::derive gives upward isolation in BOTH contexts ----
    #[test]
    fn derive_is_intersection_upward_isolation_context_b() {
        // Parent (a higher layer) holds ids 7 and 9.
        let parent = Instance::new(WasmOps, alloc::vec![7u32, 9u32]);
        // The child (a lower layer) asks for 7 and 8. It gets 7 (parent had it); 8 is dropped.
        let child = parent.derive(WasmOps, &[7u32, 8u32]);
        assert_eq!(child.held(), &[7u32]);
        // The child can use what it was granted...
        assert_eq!(child.mediate(&7), Decision::Allow);
        // ...but CANNOT reach id 8 it requested-but-was-never-in-the-parent: no upward reach.
        assert_eq!(child.mediate(&8), Decision::NoCapability);
        // And it cannot reach id 9, a capability the parent HELD but never delegated: constitution
        // downward is deliberate, not ambient.
        assert_eq!(child.mediate(&9), Decision::NoCapability);
    }

    #[test]
    fn derive_is_intersection_upward_isolation_context_a() {
        let floor = SyscallFloor { exposed: alloc::vec![0, 1, 60] };
        let parent = Instance::new(floor.clone(), alloc::vec![1u64, 2u64]);
        // A lower layer, derived with a NARROWER floor (write+exit only, no read) asking for fds 1 and 9.
        let child_floor = SyscallFloor { exposed: alloc::vec![1, 60] };
        let child = parent.derive(child_floor, &[1u64, 9u64]);
        assert_eq!(child.held(), &[1u64]); // fd 9 was never the parent's -> dropped
        assert_eq!(child.mediate(&SyscallOp { nr: 1, fd: 1 }), Decision::Allow);
        assert_eq!(child.mediate(&SyscallOp { nr: 1, fd: 9 }), Decision::NoCapability);
        // The narrower child floor also hides `read`, which the parent floor exposed.
        assert_eq!(child.mediate(&SyscallOp { nr: 0, fd: 1 }), Decision::BelowFloor);
    }

    // The single-mechanism claim, stated as an executable fact: the two contexts above share ONE
    // `Instance` type and ONE `mediate`/`derive` body. If that were not so, one of these would not compile.
    #[test]
    fn one_mechanism_two_contexts() {
        let a = Instance::new(SyscallFloor { exposed: alloc::vec![1] }, alloc::vec![1u64]);
        let b = Instance::new(WasmOps, alloc::vec![1u32]);
        // same method name, same generic body, two different (Op, Cap) bindings.
        assert_eq!(a.mediate(&SyscallOp { nr: 1, fd: 1 }), Decision::Allow);
        assert_eq!(b.mediate(&1u32), Decision::Allow);
    }
}
