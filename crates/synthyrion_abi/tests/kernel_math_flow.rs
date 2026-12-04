// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-1 row that proves this crate's sealed authority gate, run from the crate itself so that an
//! edit to `authorize_sealed` stales its row. The sweep lives in `synthyrion_kmath::flow`.
#![forbid(unsafe_code)]

/// **Row V-546** — through the real `Kernel::syscall_sealed`, messages flow only along live, granted WRITE
/// capabilities; attenuation never widens; revocation is total; receive is owner-only.
#[test]
fn authorize_sealed_lets_messages_flow_only_along_live_granted_write_caps() {
    match synthyrion_kmath::flow::prove_capability_flow() {
        synthyrion_kmath::flow::FlowProof::Proven { policies, sends } => {
            assert_eq!(policies, 4096);
            assert!(sends > 100_000, "only {sends} sends");
        }
        other => panic!("the capability flow rules do not hold: {other:?}"),
    }
}
