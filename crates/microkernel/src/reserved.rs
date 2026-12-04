// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **RESERVED AUTHORITY OBJECTS, AND THE ONE PREDICATE THAT KEEPS THEM OUT OF EVERY GENERIC MINT** (unit hv_mint, lane B0-FS, 2026-10-23; the class of hole F10 found
//! for the IOMMU authority: a public mint that takes a caller-chosen object id can produce the capability of any object, an authority included).
//!
//! The kernel has two kinds of capability mint:
//!
//! * the NAMED mints of one authority (`sealed_spawn_cap`, `sealed_sandbox_cap`, `sealed_schedule_cap`, `sealed_exec_map_cap`, `sealed_hv_cap`, the crate-private
//!   `sealed_iommu_cap`): each produces exactly one authority object, for the trusted bootstrap that hands it on; and
//! * the GENERIC mints, which take the object id from their caller: [`Kernel::sealed_irq_cap`] (a Device capability for any `line`), [`Kernel::sealed_task_cap`] (a
//!   Task capability for any `task`), [`Kernel::sealed_endpoint_cap`] (an Endpoint capability for any `target`) and [`Kernel::sealed_wait_cap`] (a wait capability
//!   for any notification `n`). Asked for the object of an authority, a generic mint would produce the authority itself (the interrupt-line mint with
//!   `IOMMU_OBJECT` or `HV_OBJECT`, the task mint with `SPAWN_OBJECT`, `SANDBOX_OBJECT`, `SCHEDULE_OBJECT` or `EXEC_MAP_OBJECT`).
//!
//! [`is_reserved_authority`] is the ONE predicate every generic mint consults: for a reserved id it confers NO rights (the capability is minted inert, and every
//! authority check in the kernel needs at least one right). A reserved id is
//!
//! * one of [`RESERVED_AUTHORITY_OBJECTS`], the fixed authority objects, enumerated here from the constants of the kernel; or
//! * any id at or above [`KERNEL_OBJECT_FLOOR`] (`1 << 57`, the lowest tag bit the kernel uses): the ranges of the objects the kernel allocates (EPT, VCPU, IO
//!   space, scheduling context, frame, untyped, badged-endpoint, signal, wait and reply objects). Task ids, device ids, interrupt lines and notification ids are
//!   counters or small numbers and never reach it, so no legitimate caller of a generic mint is affected.
//!
//! A new reserved object cannot be forgotten: `tests/reserved_mint.rs` reads every `*_OBJECT` and `*_BASE` constant of the kernel's source and requires the
//! predicate to cover it, and walks every reserved id over every generic mint.
use crate::{Kernel, EXEC_MAP_OBJECT, HV_OBJECT, IOMMU_OBJECT, IOPORT_CONTROL_OBJECT, IRQ_CONTROL_OBJECT, SCHEDULE_OBJECT};

/// The fixed authority objects, in the order: schedule, spawn, sandbox controller, map-exec, IOMMU, hypervisor, I/O-port control, IRQControl.
pub const RESERVED_AUTHORITY_OBJECTS: [u64; 8] = [SCHEDULE_OBJECT, Kernel::SPAWN_OBJECT, Kernel::SANDBOX_OBJECT, EXEC_MAP_OBJECT, IOMMU_OBJECT, HV_OBJECT, IOPORT_CONTROL_OBJECT, IRQ_CONTROL_OBJECT];

/// The lowest object id the kernel's own object allocation can reach: `HV_OBJECT`, `1 << 57`. Every id at or above it is the kernel's.
pub const KERNEL_OBJECT_FLOOR: u64 = 1 << 57;
/// The scan length of `is_reserved_authority`, pinned to the table by the assertion below (a longer table stops the build).
const RESERVED_SCAN: usize = 8;
const _: () = assert!(RESERVED_AUTHORITY_OBJECTS.len() == RESERVED_SCAN);

/// **Is `obj` reserved for the kernel's authorities and its own object allocation?** The one predicate of every generic mint.
pub fn is_reserved_authority(obj: u64) -> bool {
    // R15: a counted pass over the eight fixed authority objects (no `contains`: the WCET table cannot cost the slice scan)
    for i in 0..RESERVED_SCAN {
        if let Some(&o) = RESERVED_AUTHORITY_OBJECTS.get(i) {
            if o == obj {
                return true;
            }
        }
    }
    obj >= KERNEL_OBJECT_FLOOR
}
