// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The PROOF-ONLY trust anchor (feature `proof_anchor`): the ML-DSA-87 public key of the keypair derived from [`SEED`]. The seed is PUBLIC and is in the host client, so a build that carries this
//! anchor accepts a signed command from anyone: it exists to prove the accept / refuse paths end to end in a VM, and a shipped set never contains it (`virtcon_proof_anchor` is a proof feature).
//! `tests/command_sink.rs` proves the bytes in `proof_anchor.pk` ARE the public key of [`SEED`] (a drifted file is convicted), and regenerates it with `SYNTHYRION_REGEN_PROOF_ANCHOR=1`.
pub const SEED: [u8; 32] = [0x42; 32];
pub const PK: &[u8; synthyrion_remotecmd::PK_LEN] = include_bytes!("proof_anchor.pk");
