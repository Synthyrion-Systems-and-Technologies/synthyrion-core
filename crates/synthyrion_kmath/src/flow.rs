// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-1 item (3) MESSAGE-FLOW RULES — capability-IPC information flow, checked against the REAL
//! `microkernel::Kernel::syscall_sealed` (and through it `synthyrion_abi::authorize_sealed` and
//! `synthyrion_capauth::CapAuthority::verify`) over every grant policy of a bounded domain.
//!
//! # The property, stated as the code enforces it
//!
//! In the separation kernel every cross-task datum crosses `Syscall::Send`, and `Send` delivers to the
//! object the PRESENTED capability names — never to an address the caller chooses separately (no
//! confused deputy). A capability is a MAC-sealed token minted only by the kernel's authority; a holder
//! may narrow it (`attenuate` only clears bits) but cannot widen it, retarget it, or forge one. A message
//! payload is a single `u64`, so a sealed capability (which carries a MAC) cannot travel through IPC at
//! all: delegation can come only from the kernel's mint. So, for every pair of tasks `h -> t`:
//!
//! 1. **No flow without a capability.** A `Send` by `h` lands in `t`'s inbox ONLY IF `h` presented a cap
//!    the kernel granted it for `t`, carrying `WRITE`, not since revoked. Every other attempt is refused
//!    and delivers nothing to anyone.
//! 2. **Derived never exceeds parent.** Every attenuation of a granted cap has rights contained in the
//!    parent's, for every one of the 128 keep-masks.
//! 3. **Revocation is total.** After `revoke_object_caps(t)`, no previously granted cap — nor any
//!    attenuation of one — moves a message to `t`.
//! 4. **Receive is owner-only.** `Recv` on another task's endpoint is refused even with a granted `READ`
//!    cap for it — the read side of the flow relation.
//!
//! This is the static relation FLOW-MAP-1's runtime flow firewall enforces: observed flows must be a
//! subset of granted `WRITE` edges. Recording at this chokepoint is complete by construction because
//! there is no other channel between tasks in the core (memory sharing is the separate, explicit
//! `Share` handshake that `synthyrion_suitectl`'s `sepkernel` proves).
//!
//! # Domain and stated limit
//!
//! Three tasks; every grant policy that gives each ordered pair `h != t` one of {nothing, READ, WRITE,
//! READ|WRITE} (4^6 = 4096 policies); every attenuation mask of every granted cap; then every single-object
//! revocation. Rights bits beyond READ/WRITE are carried by the 128 masks but are not separately granted.

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::Kernel;

/// The rights a policy may grant on one edge.
const GRANTS: [u32; 4] = [0, 1 << 0, 1 << 1, (1 << 0) | (1 << 1)]; // none, READ, WRITE, READ|WRITE
/// Tasks in the modelled system.
pub const TASKS: usize = 3;

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlowProof {
    /// Every policy, every presented cap, every revocation obeyed the four rules. `sends` attempts made.
    Proven { policies: usize, sends: usize },
    /// A rule broke; the witness names the policy, the edge and the rule.
    Refuted { witness: String },
}

fn send(k: &mut Kernel, caller: u64, cap: synthyrion_capauth::SealedCap, msg: u64) -> SysResult {
    k.syscall_sealed(caller, SealedRequest { call: Syscall::Send, cap, args: [msg, 0, 0, 0] })
}

/// Drain `t`'s inbox through the kernel itself (t receiving on its OWN endpoint with a kernel-minted READ).
fn drain(k: &mut Kernel, t: u64) -> Vec<u64> {
    let own = k.sealed_endpoint_cap(t, Rights::READ);
    let mut got = Vec::new();
    while let SysResult::Ok(m) = k.syscall_sealed(t, SealedRequest { call: Syscall::Recv, cap: own, args: [0; 4] }) {
        got.push(m);
    }
    got
}

/// **THE PROOF.** See the module header for the four rules and the domain.
#[allow(deprecated)] // `Kernel::new` / `spawn` are the reviewed unadmitted surfaces kernel tests use
pub fn prove_capability_flow() -> FlowProof {
    let edges: Vec<(usize, usize)> =
        (0..TASKS).flat_map(|h| (0..TASKS).filter(move |&t| t != h).map(move |t| (h, t))).collect();
    let policies = GRANTS.len().pow(edges.len() as u32);
    let mut sends = 0usize;
    for p in 0..policies {
        // decode policy p: one GRANTS index per edge
        let mut code = p;
        let grant: Vec<u32> = edges
            .iter()
            .map(|_| {
                let g = GRANTS[code % GRANTS.len()];
                code /= GRANTS.len();
                g
            })
            .collect();

        let mut k = Kernel::new();
        let ids: Vec<u64> = (0..TASKS).map(|_| k.spawn()).collect();
        // the kernel mints each holder's grants
        let caps: Vec<Option<synthyrion_capauth::SealedCap>> = edges
            .iter()
            .zip(&grant)
            .map(|(&(_, t), &g)| (g != 0).then(|| k.sealed_endpoint_cap(ids[t], Rights::from_bits_truncate(g))))
            .collect();

        // rules 1 + 2: every holder presents every attenuation of every cap it holds
        for (e, &(h, t)) in edges.iter().enumerate() {
            let Some(cap) = caps[e] else { continue };
            for mask in 0u32..128 {
                let derived = cap.attenuate(Rights::from_bits_truncate(mask));
                if !cap.rights().contains(derived.rights()) {
                    return FlowProof::Refuted {
                        witness: format!("policy {p}: attenuation mask {mask:#x} of {h}->{t} widened the cap"),
                    };
                }
                let msg = ((p as u64) << 16) | ((e as u64) << 8) | mask as u64;
                let r = send(&mut k, ids[h], derived, msg);
                sends += 1;
                let may = derived.rights().contains(Rights::WRITE);
                let inboxes: Vec<Vec<u64>> = (0..TASKS).map(|x| drain(&mut k, ids[x])).collect();
                let delivered_to: Vec<usize> = (0..TASKS).filter(|&x| inboxes[x].contains(&msg)).collect();
                let ok = matches!(r, SysResult::Ok(_));
                if ok != may || (ok && delivered_to != vec![t]) || (!ok && !delivered_to.is_empty()) {
                    return FlowProof::Refuted {
                        witness: format!(
                            "policy {p}: {h}->{t} rights {:#x} returned {r:?}, delivered to {delivered_to:?}",
                            derived.rights().bits()
                        ),
                    };
                }
            }
            // rule 4: a READ grant for someone else's endpoint never lets the holder receive from it
            if cap.rights().contains(Rights::READ) {
                let r = k.syscall_sealed(ids[h], SealedRequest { call: Syscall::Recv, cap, args: [0; 4] });
                if r != SysResult::Denied {
                    return FlowProof::Refuted {
                        witness: format!("policy {p}: {h} received on {t}'s endpoint: {r:?}"),
                    };
                }
            }
        }

        // rule 3: revoke each object in turn; no earlier cap or attenuation for it may move a message
        for t in 0..TASKS {
            k.revoke_object_caps(ids[t]);
            for (e, &(h, et)) in edges.iter().enumerate() {
                if et != t {
                    continue;
                }
                let Some(cap) = caps[e] else { continue };
                for mask in [Rights::ALL.bits(), Rights::WRITE.bits()] {
                    let derived = cap.attenuate(Rights::from_bits_truncate(mask));
                    let msg = 0xDEAD_0000 | ((e as u64) << 8) | mask as u64;
                    let r = send(&mut k, ids[h], derived, msg);
                    sends += 1;
                    let leaked = (0..TASKS).any(|x| drain(&mut k, ids[x]).contains(&msg));
                    if r != SysResult::Denied || leaked {
                        return FlowProof::Refuted {
                            witness: format!("policy {p}: revoked {h}->{t} cap returned {r:?}, leaked={leaked}"),
                        };
                    }
                }
            }
        }
    }
    FlowProof::Proven { policies, sends }
}

#[cfg(test)]
#[path = "flow_tests.rs"]
mod flow_tests;
