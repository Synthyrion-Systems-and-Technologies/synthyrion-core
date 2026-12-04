// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The PUBLIC release anchor: the ML-DSA-87 public key whose private half signs Synthyrion releases (published with a release as `synthyrion_release_anchor.bin`; `release_sign.ps1` copies the key
//! ceremony's `synthyrion_release_anchor.bin` into the release directory). This module READS the tree's one stored copy of that public key (`boot_legacy/kernel_legacy/anchors/synthyrion_release_anchor.bin`);
//! nothing here is a second copy, and no private key, seed or vault is touched or needed: a PUBLIC key only verifies.
//!
//! The default image's guest-link COMMAND sink trusts exactly this key (F28d). A command is accepted only if it carries a signature by the release key's holder over the challenge the box chose;
//! the proof builds that need to ACCEPT a command carry [`crate::proof_anchor`] (a public test key) instead, never both, and a shipped set never contains the proof anchor.
//! `tests/command_sink.rs` pins the SHA-512 of these bytes ([`SHA512_HEX`]) so a changed file is convicted, and proves a command signed by the public TEST key is refused by a sink anchored on this key.
pub const PK: &[u8; synthyrion_remotecmd::PK_LEN] = include_bytes!("../../../fixtures/synthyrion_release_anchor.bin");

/// SHA-512 of the public key file (the key ceremony's fingerprint of `synthyrion_release_anchor.bin`), lower-case hex.
pub const SHA512_HEX: &str = "8f953d3e91caf5d8e316134dfa5f1d1e7cad744a4b02afaa22e0f0f084fcdcd81e445c646982f1f6fa9d1cad635f9c5a67c2187fde66129122c1a9ee0f1ec5b1";
