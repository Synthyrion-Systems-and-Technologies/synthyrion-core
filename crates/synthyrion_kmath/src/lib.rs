// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — `synthyrion_kmath`: KERNEL-MATH-1 machine checks of the frozen core's invariants.
//!
//! Owner ruling KERNEL-MATH-1 (2026-10-08): *"there is no point in proving the math if the math does not
//! work."* Each module here drives the REAL pure functions of the frozen core (`microkernel`,
//! `synthyrion_sched_rt`, `synthyrion_capauth`, `synthyrion_abi`) over every state of a stated, bounded domain and returns
//! `Proven` with the domain it covered, `Refuted` with a witness, or `Incomplete` past a stated cap —
//! never a pass by default. Each is a validator register row whose planted fault must turn it RED.
//!
//! * [`sched`] — time partitioning as the code enforces it + scheduler liveness (the stride wait bound).
//! * [`flow`] — capability-IPC message flow: no flow without a live granted WRITE capability, derived never
//!   exceeds parent, revocation is total, receive is owner-only.
//! * [`mc`] — K21: the first-party model checker over the kernel's dependency-free decision functions.
//! * [`tpart`] — time partitioning: only the window's partition runs, its window is never lost or lent.
//! * [`sep`] — C6 refinement: the real address-space code refines the abstract separation model V-543 proves.
//! * [`loops`] — C10: the loops the model checker refused, proven panic-free by induction (every back edge cut).
//! * [`fair`] — C13: the temporal / fairness layer -- eventually, always-eventually, weak and strong fairness,
//!   checked by fair-cycle (lasso) search over the bounded state graphs the other checkers build.
//! * [`live`] — C13 first targets: every runnable task eventually runs (stride, time-partitioned).
//! * [`schedref`] — scheduler REFINEMENT: the real `Kernel` scheduler glue refines [`live`]'s model.
//! * [`ipcref`] — the IPC endpoint model: the real Send / Recv / Exit / revoke refine it; delivery liveness.
//! * [`untyped`] — the untyped-memory tree: the real retype / budgeted revoke refine it (lane SEL4-EQUIV).
//! * [`cspace`] — the capability-slot forest: the real copy / mint / move / mutate / delete / budgeted revoke refine it (lane SEL4-EQUIV).
//! * [`census`] — the KERNEL-MATH CENSUS: every kernel decision function classified (proven, blocked by a
//!   named construct, or covered by named rows); the "kernel math finished" definition, as a gate.
//!
//! First-party, std, `forbid(unsafe_code)`, zero third-party crates. Kani / CBMC / TLA+ stay OUTSIDE as
//! second opinions run on a copy (rule 6b), never a dependency.
#![forbid(unsafe_code)]

pub mod sched;
pub mod flow;
pub mod mc;
pub mod tpart;
pub mod sep;
pub mod loops;
pub mod xcall;
pub mod sinv;
pub mod ssa;
pub mod fair;
pub mod live;
pub mod schedref;
pub mod ipcref;
pub mod smp;
pub mod smplock;
pub mod smptlb;
pub mod smpsched;
pub mod smpcap;
pub mod mkproof;
pub mod mkmem;
pub mod untyped;
pub mod cspace;
pub mod regions;
pub mod census;
pub mod tcb;
pub mod dropfree;
pub mod ind;
