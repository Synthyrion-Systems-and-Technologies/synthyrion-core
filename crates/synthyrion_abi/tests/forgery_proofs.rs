// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER-4 — THE SYSCALL AUTHORITY GATE IS UNFORGEABLE AND REVOCABLE.
//!
//! `synthyrion_abi::authorize` reads the rights field of a caller-supplied `synthyrion_caps::Cap`. `Cap::new` is a
//! public `const fn`, so a userspace task asking to `Send` on an endpoint it was never granted simply
//! writes `Cap::new(Endpoint, victim, WRITE)` into the request and `authorize` returns `Ok`. That is
//! demonstrated here — **deliberately, as a live assertion** — so the difference between the two gates is
//! recorded in runnable form rather than in prose that could quietly stop being true.
//!
//! `authorize_sealed` is the superseding gate, and the same three attacks are shown to fail against it,
//! with the legitimate request passing beside each one.
//!
//! The last section runs the whole thing through `microkernel::Kernel::syscall_sealed`, because a gate
//! nothing calls is a gate that cannot fail: the ABI-level proof would be inert if no dispatcher used it.

use synthyrion_abi::{authorize, authorize_sealed, required_rights, Request, SealedRequest, Syscall, SysResult};
use synthyrion_capauth::CapAuthority;
use synthyrion_caps::{Cap, ObjKind, Rights};
use microkernel::Kernel;

const KERNEL_SECRET: [u8; 64] = *b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001";
const VICTIM_ENDPOINT: u64 = 42;

// ── 0. THE OLD GATE, PINNED — this is what "field-check-only" means ────────────────────────────────

#[test]
fn the_unauthenticated_gate_accepts_a_self_minted_cap_and_that_is_why_it_was_superseded() {
    // No authority anywhere. The "capability" is manufactured by the attacker out of thin air.
    let self_minted = Cap::new(ObjKind::Endpoint, VICTIM_ENDPOINT, Rights::WRITE);
    let req = Request { call: Syscall::Send, cap: self_minted, args: [0; 4] };
    assert_eq!(authorize(&req), SysResult::Ok(0),
               "authorize is a rights-CONTAINMENT predicate; it has no authority to consult and never \
                claimed one. Pinned so the crate docs cannot drift away from the behaviour.");
}

// ── 1. THE SEALED GATE REFUSES THE SAME ATTACK ─────────────────────────────────────────────────────

#[test]
fn a_cap_minted_by_a_foreign_authority_is_refused_by_the_sealed_gate() {
    let kernel_authority = CapAuthority::new512(KERNEL_SECRET);
    let attacker = CapAuthority::new([0xEE; 32]);
    let forged = attacker.mint(ObjKind::Endpoint, VICTIM_ENDPOINT, Rights::WRITE);
    let req = SealedRequest { call: Syscall::Send, cap: forged, args: [0; 4] };

    assert_eq!(authorize_sealed(&kernel_authority, &req), SysResult::Denied,
               "a cap this kernel did not mint must not authorise a syscall");
}

#[test]
fn the_legitimate_request_still_passes_side_by_side_with_the_forgery() {
    let kernel_authority = CapAuthority::new512(KERNEL_SECRET);
    let attacker = CapAuthority::new([0xEE; 32]);

    let forged = attacker.mint(ObjKind::Endpoint, VICTIM_ENDPOINT, Rights::WRITE);
    let genuine = kernel_authority.mint(ObjKind::Endpoint, VICTIM_ENDPOINT, Rights::WRITE);
    assert_eq!(forged.kind(), genuine.kind());
    assert_eq!(forged.object(), genuine.object());
    assert_eq!(forged.rights(), genuine.rights());

    let bad = SealedRequest { call: Syscall::Send, cap: forged, args: [0; 4] };
    let good = SealedRequest { call: Syscall::Send, cap: genuine, args: [0; 4] };
    assert_eq!(authorize_sealed(&kernel_authority, &bad), SysResult::Denied);
    assert_eq!(authorize_sealed(&kernel_authority, &good), SysResult::Ok(0),
               "the genuine request must still pass — a gate that refuses everyone is not a fix");
}

#[test]
fn insufficient_rights_are_still_refused_on_a_genuine_cap() {
    // The containment half must survive the new authenticity half rather than be masked by it.
    let a = CapAuthority::new512(KERNEL_SECRET);
    let read_only = a.mint(ObjKind::Endpoint, 3, Rights::READ);
    let send = SealedRequest { call: Syscall::Send, cap: read_only, args: [0; 4] };
    let recv = SealedRequest { call: Syscall::Recv, cap: read_only, args: [0; 4] };
    assert_eq!(authorize_sealed(&a, &send), SysResult::Denied, "Send needs WRITE");
    assert_eq!(authorize_sealed(&a, &recv), SysResult::Ok(0), "Recv needs READ");
}

#[test]
fn every_syscall_is_gated_the_same_way_by_both_halves() {
    // Exhaustive over the ABI: for every syscall, a GENUINE cap with exactly the required rights passes,
    // and a FORGED cap with the same rights does not. This is the property, stated over the whole surface
    // rather than one example — a single-syscall proof would leave six unchecked.
    const CALLS: [Syscall; 7] = [
        Syscall::Yield, Syscall::Send, Syscall::Recv,
        Syscall::MapMemory, Syscall::Unmap, Syscall::VaultOp, Syscall::Exit,
    ];
    let kernel = CapAuthority::new512(KERNEL_SECRET);
    let attacker = CapAuthority::new([0xEE; 32]);

    for call in CALLS {
        let need = required_rights(call);
        let genuine = kernel.mint(ObjKind::Endpoint, 9, need);
        let forged = attacker.mint(ObjKind::Endpoint, 9, need);
        assert_eq!(
            authorize_sealed(&kernel, &SealedRequest { call, cap: genuine, args: [0; 4] }),
            SysResult::Ok(0), "genuine cap must authorise {call:?}");
        assert_eq!(
            authorize_sealed(&kernel, &SealedRequest { call, cap: forged, args: [0; 4] }),
            SysResult::Denied, "forged cap must NOT authorise {call:?}");
    }
}

#[test]
fn attenuation_survives_and_amplification_does_not() {
    let a = CapAuthority::new512(KERNEL_SECRET);
    let rw = a.mint(ObjKind::Endpoint, 5, Rights::READ.union(Rights::WRITE));
    let narrowed = rw.attenuate(Rights::READ);
    assert_eq!(authorize_sealed(&a, &SealedRequest { call: Syscall::Recv, cap: narrowed, args: [0; 4] }),
               SysResult::Ok(0), "narrowing must not break the MAC");
    assert_eq!(authorize_sealed(&a, &SealedRequest { call: Syscall::Send, cap: narrowed, args: [0; 4] }),
               SysResult::Denied, "and must not be re-widenable");
}

// ── 2. REVOCATION ──────────────────────────────────────────────────────────────────────────────────

#[test]
fn a_revoked_capability_no_longer_authorises_a_syscall() {
    let mut a = CapAuthority::new512(KERNEL_SECRET);
    let cap = a.mint(ObjKind::Endpoint, VICTIM_ENDPOINT, Rights::WRITE);
    let req = SealedRequest { call: Syscall::Send, cap, args: [0; 4] };
    assert_eq!(authorize_sealed(&a, &req), SysResult::Ok(0));

    a.revoke_object(VICTIM_ENDPOINT);
    assert_eq!(authorize_sealed(&a, &req), SysResult::Denied,
               "the holder still has the value; it simply no longer verifies");
}

#[test]
fn revoking_one_endpoint_does_not_disturb_another() {
    let mut a = CapAuthority::new512(KERNEL_SECRET);
    let c1 = a.mint(ObjKind::Endpoint, 1, Rights::WRITE);
    let c2 = a.mint(ObjKind::Endpoint, 2, Rights::WRITE);
    a.revoke_object(1);
    assert_eq!(authorize_sealed(&a, &SealedRequest { call: Syscall::Send, cap: c1, args: [0; 4] }),
               SysResult::Denied);
    assert_eq!(authorize_sealed(&a, &SealedRequest { call: Syscall::Send, cap: c2, args: [0; 4] }),
               SysResult::Ok(0), "over-revoking is also a defect");
}

// ── 3. END TO END THROUGH THE REAL DISPATCHER — the gate is actually CALLED ────────────────────────

#[test]
fn the_kernel_dispatcher_refuses_a_forged_cap_and_no_message_is_delivered() {
    let mut k = Kernel::with_secret(KERNEL_SECRET);
    #[allow(deprecated)]
    let (sender, victim) = (k.spawn(), k.spawn());

    // The attacker mints itself a WRITE cap for the victim's endpoint under its own authority.
    let attacker = CapAuthority::new([0xEE; 32]);
    let forged = attacker.mint(ObjKind::Endpoint, victim, Rights::WRITE);
    let r = k.syscall_sealed(sender, SealedRequest { call: Syscall::Send, cap: forged, args: [0xBAD, 0, 0, 0] });
    assert_eq!(r, SysResult::Denied, "the dispatcher must refuse a forged capability");

    // And the victim's inbox must be EMPTY — the refusal has to mean no effect occurred, not just a
    // Denied return value beside a delivered message.
    let recv = k.syscall_sealed(
        victim,
        SealedRequest { call: Syscall::Recv, cap: k.sealed_endpoint_cap(victim, Rights::READ), args: [0; 4] },
    );
    assert_eq!(recv, SysResult::WouldBlock, "nothing was delivered");
}

#[test]
fn the_kernel_dispatcher_delivers_under_a_genuine_cap() {
    let mut k = Kernel::with_secret(KERNEL_SECRET);
    #[allow(deprecated)]
    let (sender, victim) = (k.spawn(), k.spawn());

    let genuine = k.sealed_endpoint_cap(victim, Rights::WRITE);
    let r = k.syscall_sealed(sender, SealedRequest { call: Syscall::Send, cap: genuine, args: [0xA10, 0, 0, 0] });
    assert_eq!(r, SysResult::Ok(0), "a genuine cap must still work end to end");

    let recv = k.syscall_sealed(
        victim,
        SealedRequest { call: Syscall::Recv, cap: k.sealed_endpoint_cap(victim, Rights::READ), args: [0; 4] },
    );
    assert_eq!(recv, SysResult::Ok(0xA10), "and the message must actually arrive");
}

#[test]
fn the_kernel_dispatcher_honours_revocation_mid_flight() {
    let mut k = Kernel::with_secret(KERNEL_SECRET);
    #[allow(deprecated)]
    let (sender, victim) = (k.spawn(), k.spawn());
    let cap = k.sealed_endpoint_cap(victim, Rights::WRITE);

    assert_eq!(k.syscall_sealed(sender, SealedRequest { call: Syscall::Send, cap, args: [1, 0, 0, 0] }),
               SysResult::Ok(0));
    k.revoke_object_caps(victim);
    assert_eq!(k.syscall_sealed(sender, SealedRequest { call: Syscall::Send, cap, args: [2, 0, 0, 0] }),
               SysResult::Denied, "a revoked endpoint cap must stop sending");

    // Exactly one message got through: the first. Proves the revocation cut the second, and that the
    // first was not also lost (which would make the assertion above pass for the wrong reason).
    let rcap = k.sealed_endpoint_cap(victim, Rights::READ);
    assert_eq!(k.syscall_sealed(victim, SealedRequest { call: Syscall::Recv, cap: rcap, args: [0; 4] }),
               SysResult::Ok(1));
    assert_eq!(k.syscall_sealed(victim, SealedRequest { call: Syscall::Recv, cap: rcap, args: [0; 4] }),
               SysResult::WouldBlock);
}

#[test]
fn a_task_cannot_recv_on_another_tasks_endpoint_even_with_a_genuine_cap() {
    // The confused-deputy check must survive the refactor that moved dispatch into a shared helper.
    let mut k = Kernel::with_secret(KERNEL_SECRET);
    #[allow(deprecated)]
    let (a, b) = (k.spawn(), k.spawn());
    let bs_cap = k.sealed_endpoint_cap(b, Rights::READ);
    assert_eq!(k.syscall_sealed(a, SealedRequest { call: Syscall::Recv, cap: bs_cap, args: [0; 4] }),
               SysResult::Denied, "a genuinely-issued cap for B does not let A read B's inbox");
}
