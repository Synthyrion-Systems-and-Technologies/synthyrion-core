// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT THE THREE **PERSISTING** SYSCALLS ARE UNREACHABLE WITHOUT A LIVE BOX
//! (G-C / G-I, `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §3.7).
//!
//! # The hole these close, measured 2026-08-05
//!
//! Of the seven syscalls in the ABI, four (`Send`, `Recv`, `Yield`, `Exit`) cannot persist anything.
//! The remaining three — `MapMemory`, `Unmap`, `VaultOp` — were a single arm:
//!
//! ```text
//! // MapMemory / Unmap / VaultOp are modeled as authorized no-ops until the HAL/VM lands.
//! _ => SysResult::Ok(0),
//! ```
//!
//! Two defects in one line. First, it is a **measurement that cannot fail**: a stub that reports
//! success and changes nothing is indistinguishable from a working implementation, so no test could
//! ever have caught a wrong one. Second, and worse, `microkernel` *recorded* `requires_sandbox` on
//! the task (`spawn_admitted`, since M-3) and **acted on it nowhere** — `synthyrion_task` parked, `synthyrion_proc`
//! parked, and the crate that actually dispatches syscalls did not. The confinement bit was a field in
//! three crates and a boundary in two.
//!
//! These syscalls are therefore written *with* the confinement already in, rather than retrofitted
//! onto a working stub later — which is the whole reason this was the highest-value pass: every week
//! they stayed unwritten was a week the retrofit got more expensive, and every other gap on the list
//! is the result of exactly that retrofit problem.
//!
//! # The enforcement shape — the tree's own, not a new one
//!
//! `synthyrion_sandbox::Placement`: private fields, no public constructor, minted only by
//! `SessionBox::placement()` on a live un-scrubbed box, `None` once scrubbed. Demanded as a
//! PARAMETER by `Kernel::place`, which is the only exit from parking. So "let a confined subject
//! persist state outside a sandbox" is an argument that cannot be produced, not a branch that could
//! be forgotten. Identical to `synthyrion_task::place`, `synthyrion_proc::place`, `synthyrion_appreg::Admitted` and
//! `wasm_host::run_admitted`.
//!
//! # RED-WHEN-NEUTERED
//!
//! Each proof names what it catches; every assertion below held with the OPPOSITE value before this
//! landed. Verified by neutering (2026-08-05, transcript in `SYNTHYRION_OS_BUILD_PLAN.md`): removing the
//! three `if t.awaiting_placement { return SysResult::Denied }` guards in `dispatch` makes
//! `a_parked_confined_task_cannot_map_unmap_or_vault` fail naming the site; restoring the old
//! `_ => SysResult::Ok(0)` arm additionally makes `the_persisting_syscalls_actually_persist` fail,
//! because a no-op leaves no mapping to observe.

use synthyrion_vaultsvc::KernelVault;
use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, Syscall, SysResult};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::Sandboxer;
use microkernel::Kernel;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001")
}

fn cap_res() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// Rights-correct capabilities for each persisting call, so a `Denied` in these proofs can only come
/// from the CONFINEMENT gate and never from the rights gate. Without this the proofs would be
/// satisfied by `authorize` refusing for an unrelated reason — the classic wrong-end-of-the-pipe read.
fn map_cap(obj: u64) -> Cap {
    Cap::new(ObjKind::Memory, obj, Rights::MAP)
}
fn vault_cap(obj: u64) -> Cap {
    Cap::new(ObjKind::Memory, obj, Rights::SIGN)
}

/// **G-C/1 — A PARKED CONFINED TASK IS REFUSED ON ALL THREE PERSISTING SYSCALLS.**
///
/// The exact behaviour that was the hole, asserted absent. This test passed with `Ok(0)` on every
/// one of these three lines before the fix — it is the probe that demonstrated the hole, kept.
#[test]
fn a_parked_confined_task_cannot_map_unmap_or_vault() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);

    assert_eq!(k.requires_sandbox(id), Some(true), "the gate said confine it");
    assert!(k.awaiting_placement(id), "and a confined admission must PARK");
    assert_eq!(k.aspace_root(id), Some(0), "a parked task has no address space to persist into");

    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x1000, 0x1000, 0, 0] }),
        SysResult::Denied,
        "MapMemory outside a sandbox must be refused"
    );
    assert_eq!(
        k.syscall(id, Request { call: Syscall::Unmap, cap: map_cap(id), args: [0x1000, 0, 0, 0] }),
        SysResult::Denied,
        "Unmap outside a sandbox must be refused"
    );
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0, 0, 0, 0] }),
        SysResult::Denied,
        "VaultOp outside a sandbox must be refused"
    );

    // And nothing was persisted by the refusals — a `Denied` that still mutated would be worse than
    // an `Ok`, because it would be invisible.
    assert_eq!(k.mappings(id).0, Some(vec![]), "a refused map leaves no mapping");
    assert_eq!(k.vault_ops(id), Some(0), "a refused vault op is not counted");
}

/// **G-C/2 — THE NON-PERSISTING SYSCALLS ARE UNAFFECTED (THE DENOMINATOR CONTROL).**
///
/// Four of seven syscalls cannot persist anything, so confinement has nothing to say about them and
/// must not touch them. Without this control an enforcement that refused a parked task EVERYTHING
/// would pass G-C/1 while quietly making confined subjects undispatchable — a different defect that
/// would look like the same green.
#[test]
fn parking_does_not_touch_the_four_non_persisting_syscalls() {
    let mut k = kernel();
    let sender = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    let receiver = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.awaiting_placement(sender) && k.awaiting_placement(receiver), "both parked");

    let wr = Kernel::endpoint_cap(receiver, Rights::WRITE);
    assert_eq!(
        k.syscall(sender, Request { call: Syscall::Send, cap: wr, args: [7, 0, 0, 0] }),
        SysResult::Ok(0),
        "IPC is not a persistence surface; parking must not break it"
    );
    let rd = Kernel::endpoint_cap(receiver, Rights::READ);
    assert_eq!(
        k.syscall(receiver, Request { call: Syscall::Recv, cap: rd, args: [0; 4] }),
        SysResult::Ok(7),
        "and the message arrives"
    );
    let yc = Cap::new(ObjKind::Task, sender, Rights::EMPTY);
    assert_eq!(
        k.syscall(sender, Request { call: Syscall::Yield, cap: yc, args: [0; 4] }),
        SysResult::Ok(0),
        "Yield persists nothing"
    );
}

/// **G-C/3 — PLACEMENT INTO A LIVE BOX IS THE ONLY EXIT, AND THE BOX'S ADDRESS SPACE WINS.**
///
/// After `place`, the persisting syscalls work — in the SessionBox's address space. The
/// address-space assertion is load-bearing: an enforcement that "placed" the task back at a
/// caller-chosen root would pass every other assertion here, and the box would be a permission slip
/// rather than a location. That is precisely the limitation `Admitted` has and `Placement` was built
/// to avoid (a boolean with no object binding).
#[test]
fn placement_into_a_live_box_unlocks_persistence_in_the_boxes_address_space() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);

    let mut sb = Sandboxer::new(DirId(1));
    let session = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    let placement = session.placement().expect("a live box hosts");

    assert!(k.place(id, &placement), "placement must succeed for a parked task");
    assert!(!k.awaiting_placement(id), "and unparks it");
    assert_eq!(k.aspace_root(id), Some(session.aspace_root()), "the task persists in the BOX's space");
    assert_ne!(k.aspace_root(id), Some(0), "and not in nowhere");

    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x4000, 0x1000, 0, 0] }),
        SysResult::Ok(0x4000),
        "a placed confined task may map"
    );
    // **UPDATED 2026-08-06 (item 3).** This asserted `Ok(1)` against a kernel with no vault attached —
    // the same pinned hole as in `the_persisting_syscalls_actually_persist`. The property this proof is
    // actually about is *placement unlocks the persisting syscalls*, so the vault is attached and
    // granted here and the assertion keeps its meaning while no longer being satisfiable by a stub.
    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.confinement.test.2synt.keyvault.confinement.test.2");
    let h = vault.seal(keyvault::selftest_material(3), 0, alloc_vec());
    k.attach_vault(vault, h);
    assert!(k.grant_vault(id, Rights::SIGN));
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Ok(1),
        "and may use the vault"
    );
}

/// **G-C/4 — A SCRUBBED BOX MINTS NO TOKEN, SO A PARKED TASK STAYS PARKED (R-3 LOAD-BEARING).**
///
/// The disposable sandbox must revoke hosting on disposal, or "persist it into the box we already
/// closed" becomes a laundering step exactly like "it is on disk now" (R-2). The refusal is at MINT
/// time: a closed box produces no `Placement`, so there is nothing to pass.
#[test]
fn a_scrubbed_box_mints_no_placement_so_persistence_stays_refused() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);

    let mut sb = Sandboxer::new(DirId(1));
    let mut session = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(sb.close(&mut session), "teardown");
    assert!(session.placement().is_none(), "a scrubbed box refuses to mint the token");

    assert!(k.awaiting_placement(id), "so the task stays parked");
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x1000, 0x1000, 0, 0] }),
        SysResult::Denied,
        "and persistence stays refused"
    );
}

/// **G-C/5 — THE CONTROL: AN UNCONFINED ADMISSION IS UNCHANGED, AND `place` REFUSES IT.**
///
/// First-party boot tasks spawn exactly as before and may persist at once. Without this control an
/// enforcement that parked EVERYTHING would pass G-C/1. And `place` is not a general address-space
/// setter — it only exits parking, so it cannot be used to relocate an unconfined task into a box it
/// was never admitted to.
#[test]
fn an_unconfined_admission_is_not_parked_and_place_refuses_it() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1);

    assert!(!k.awaiting_placement(id), "unconfined -> not parked");
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x2000, 0x1000, 0, 0] }),
        SysResult::Ok(0x2000),
        "a first-party task persists immediately"
    );

    let mut sb = Sandboxer::new(DirId(1));
    let session = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    let placement = session.placement().expect("live box");
    assert!(!k.place(id, &placement), "place only exits parking; it is not a relocation primitive");
}

/// **G-C/6 — THE PERSISTING SYSCALLS ACTUALLY PERSIST.**
///
/// The direct answer to "a measurement that cannot fail". Every assertion here FAILS against the old
/// `_ => SysResult::Ok(0)` arm, because a no-op leaves nothing behind to observe: the map list stays
/// empty, `Unmap` of a never-mapped address reports success, and the vault counter never moves.
#[test]
fn the_persisting_syscalls_actually_persist() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1);

    assert_eq!(k.mappings(id).0, Some(vec![]), "nothing mapped yet");
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x1000, 0x1000, 0, 0] }),
        SysResult::Ok(0x1000)
    );
    assert_eq!(k.mappings(id).0, Some(vec![(0x1000, 0x1000)]), "the mapping is OBSERVABLE");

    // Overlap is refused — a mapping that silently replaced another would make the list a lie.
    //
    // **UPDATED 2026-08-06 (item 2), and the reason is worth recording rather than quietly editing.**
    // This line used to map `0x1800`, which is NOT page-aligned. That expressed "overlap" in a model
    // where a mapping was an arbitrary `(virt, len)` interval in a private per-task `Vec`. Now that the
    // arm installs real PTEs in an `synthyrion_vmm::AddressSpace`, an unaligned virtual address is refused by
    // `synthyrion_vmm::map` itself and comes back `Invalid` — the address cannot name a page, so there is no
    // page to overlap. The overlap property is unchanged and still asserted; it is asserted at an
    // address paging can actually represent. **The old assertion was not pinning a hole** — it was
    // pinning a weaker model, and the alignment refusal it now trips is a strictly stronger check that
    // did not exist before. Both refusals are proven separately below and in `aspace_consulted.rs`.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x1000, 0x1000, 0, 0] }),
        SysResult::Denied,
        "an overlapping map must be refused, not silently accepted"
    );
    assert_eq!(k.mappings(id).0.map(|m| m.len()), Some(1), "and leaves the list unchanged");

    // An unaligned virtual address cannot name a page, so it is Invalid — the check the line above
    // used to trip by accident, kept explicitly so it is proven rather than incidental.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x1800, 0x1000, 0, 0] }),
        SysResult::Invalid,
        "an unaligned virtual address names no page"
    );
    assert_eq!(k.mappings(id).0.map(|m| m.len()), Some(1), "and leaves the list unchanged too");

    // Zero length is Invalid, not a silent success.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [0x9000, 0, 0, 0] }),
        SysResult::Invalid
    );

    // Unmap of a live mapping returns its length and removes it.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::Unmap, cap: map_cap(id), args: [0x1000, 0, 0, 0] }),
        SysResult::Ok(0x1000)
    );
    assert_eq!(k.mappings(id).0, Some(vec![]), "and it is GONE");

    // Unmapping what was never mapped is Invalid — the difference from `Ok(0)` is the whole point.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::Unmap, cap: map_cap(id), args: [0x1000, 0, 0, 0] }),
        SysResult::Invalid,
        "unmapping nothing is not a success"
    );

    // VaultOp counts, monotonically — it is an audit trail, not a boolean.
    //
    // **UPDATED 2026-08-06 (item 3). THIS BLOCK WAS PINNING THE HOLE.** It asserted `Ok(1..=3)` from a
    // kernel with NO VAULT ATTACHED, and it passed for exactly the reason item 3 exists: the arm was
    // `t.vault_ops += 1; Ok(t.vault_ops)` — a counter that reached no vault, so "the operation
    // succeeded" and "there was nowhere to send it" were the same answer. An assertion that a syscall
    // returns `Ok` when its subsystem is absent is the project's named defect class, and this one was
    // load-bearing enough that the counter it read *could not have failed*.
    //
    // The vault is now attached and granted explicitly, and the un-attached case is asserted `Invalid`
    // FIRST — so the test that used to require the stub's answer now requires the stub's answer to be
    // impossible.
    assert_eq!(k.vault_ops(id), Some(0));
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Invalid,
        "with NO vault attached the op did not happen, and must not report Ok"
    );
    assert_eq!(k.vault_ops(id), Some(0), "and a refusal does not advance the audit counter");

    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.confinement.test.1synt.keyvault.confinement.test.1");
    let h = vault.seal(keyvault::selftest_material(9), 0, alloc_vec());
    k.attach_vault(vault, h);
    // Still refused: attached is not granted. A task holds authority only if it was given a cap.
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Denied,
        "attached but ungranted is Denied, not Ok"
    );
    assert!(k.grant_vault(id, Rights::SIGN), "the bootstrap grants authority over the key");

    for expect in 1..=3u64 {
        assert_eq!(
            k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
            SysResult::Ok(expect)
        );
    }
    assert_eq!(k.vault_ops(id), Some(3), "the vault trail is observable and monotone");
    assert!(k.last_vault_tag(id).is_some(), "and the vault returned a REAL tag, not a counter");
}

/// The empty approver list `seal` wants. A named helper so the `vec![]` type is unambiguous.
fn alloc_vec() -> Vec<Vec<u8>> {
    Vec::new()
}

/// **G-C/7 — THE SEALED (AUTHENTICATED) DISPATCHER ENFORCES THE SAME CONFINEMENT.**
///
/// `syscall` and `syscall_sealed` share `dispatch`, so this cannot drift — but two entry points
/// where only one was tested is exactly how the `spawn`/`spawn_weighted` gate was left opt-in (M-3).
/// The hostile-caller path is the one that matters, so it is asserted, not inferred.
#[test]
fn the_sealed_dispatcher_refuses_a_parked_task_too() {
    let mut k = kernel();
    let id = k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1);
    assert!(k.awaiting_placement(id));

    // A genuine, kernel-minted, verifying capability — so the ONLY thing that can refuse is confinement.
    let sealed = k.sealed_endpoint_cap(id, Rights::MAP);
    let req = synthyrion_abi::SealedRequest { call: Syscall::MapMemory, cap: sealed, args: [0x1000, 0x1000, 0, 0] };
    assert_eq!(k.syscall_sealed(id, req), SysResult::Denied, "authenticated but unconfined is still refused");
}
