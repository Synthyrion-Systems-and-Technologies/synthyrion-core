// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 / ABI-SUPERSEDE-1 (row 5): `vault_op` through the gate is the kernel's FOUR-WORD `VaultOp`. No user pointer is read or written; the capability is a Vault capability with SIGN, named by a pointer in the
//! caller's own CSpace. Each vault answer maps to its status: Done -> OK with the vault's count, NoGrant and Refused -> DENIED (the counter does not move), NoSuchKey or no vault attached -> INVALID.
//! The service here is a double (the key vault's cryptography is `keyvault`'s own proof); what is proven is the gate path.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, VaultEvidence, VaultOutcome, VaultService};

/// A memory that refuses every access: the gate must not touch user memory for this row.
struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _addr: u64, _out: &mut [u8]) -> bool {
        panic!("vault_op read user memory")
    }
    fn write(&mut self, _addr: u64, _data: &[u8]) -> bool {
        panic!("vault_op wrote user memory")
    }
}

struct Double {
    answer: fn(u64) -> VaultOutcome,
}
impl VaultService for Double {
    fn grant(&mut self, _id: u64, _rights: Rights) -> bool {
        true
    }
    fn revoke_all(&mut self) -> u32 {
        1
    }
    fn operate(&mut self, caller: u64, _request: &[u8; 40]) -> VaultOutcome {
        (self.answer)(caller)
    }
}

const D: u64 = 3;

/// `t`'s CSpace: 1 Vault SIGN, 2 Vault READ only, 3 an endpoint (wrong kind).
fn world(service: Option<fn(u64) -> VaultOutcome>) -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.vault.0001synt.microkernel.gate.vault.0001");
    #[allow(deprecated)]
    let t = k.spawn();
    let ut = k.create_root_untyped(16).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("root").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &root, 1, ObjKind::Vault, 1, Rights::READ.union(Rights::SIGN), 0).expect("vault SIGN");
    k.cnode_install_initial(&auth, &root, 2, ObjKind::Vault, 1, Rights::READ, 0).expect("vault READ");
    k.cnode_install_initial(&auth, &root, 3, ObjKind::Endpoint, t, Rights::WRITE, 0).expect("endpoint");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    if let Some(answer) = service {
        k.attach_vault_service(Box::new(Double { answer }));
    }
    (k, t)
}

fn vault_op(k: &mut Kernel, t: u64, cptr: u64) -> (u64, u64) {
    let r = k.kernel_gate(t, GateCall { selector: 5, cptr, depth: D, args: [1, 2, 3, 4] }, &mut NoMem);
    (r.status, r.value)
}

fn done(_: u64) -> VaultOutcome {
    VaultOutcome::Done(VaultEvidence::Mac([7; 32]))
}

/// **A performed operation answers OK with the vault's count, and the count moves once per operation.** Plant `plant_gate_wrong_refusal` is not needed: the count and the evidence are read back.
#[test]
fn a_performed_operation_counts_and_keeps_its_evidence_in_the_kernel() {
    let (mut k, t) = world(Some(done));
    assert_eq!(vault_op(&mut k, t, 1), (st::OK, 1));
    assert_eq!(vault_op(&mut k, t, 1), (st::OK, 2));
    assert_eq!(k.vault_ops(t), Some(2));
    assert!(k.last_vault_evidence(t).is_some(), "the evidence stays in the kernel");
}

/// **Every vault refusal has its status and moves no counter.**
#[test]
fn vault_refusals_map_to_their_statuses_and_move_nothing() {
    for (answer, status) in [(((|_| VaultOutcome::NoGrant) as fn(u64) -> VaultOutcome), st::DENIED), (|_| VaultOutcome::Refused, st::DENIED), (|_| VaultOutcome::NoSuchKey, st::INVALID)] {
        let (mut k, t) = world(Some(answer));
        assert_eq!(vault_op(&mut k, t, 1), (status, 0));
        assert_eq!(k.vault_ops(t), Some(0), "a refusal does not move the counter");
    }
    let (mut k, t) = world(None);
    assert_eq!(vault_op(&mut k, t, 1), (st::INVALID, 0), "no vault attached is INVALID, never OK");
}

/// **The capability is checked before the vault is asked.** An empty slot is LOOKUP, a Vault capability without SIGN and a capability of another kind are DENIED; the vault double would answer OK to all of them.
#[test]
fn the_capability_is_checked_before_the_vault_is_asked() {
    let (mut k, t) = world(Some(done));
    assert_eq!(vault_op(&mut k, t, 5).0, st::LOOKUP, "an empty slot");
    assert_eq!(vault_op(&mut k, t, 2).0, st::DENIED, "a Vault capability without SIGN");
    assert_eq!(vault_op(&mut k, t, 3).0, st::DENIED, "an endpoint is no vault");
    assert_eq!(k.vault_ops(t), Some(0), "nothing was performed");
}
