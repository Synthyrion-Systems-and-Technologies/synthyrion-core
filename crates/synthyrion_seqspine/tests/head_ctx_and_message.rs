// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use synthyrion_seqspine::{HEAD_CTX, ChainHash, head_message};

#[test]
fn test_head_ctx() {
    assert_eq!(HEAD_CTX, b"synt-seqspine/head/v1");
}

#[test]
fn test_head_message() {
    let seq = 0x0102030405060708u64;
    let head: ChainHash = std::array::from_fn(|i| i as u8);
    let mut expected = seq.to_be_bytes().to_vec();
    expected.extend_from_slice(&head);
    assert_eq!(head_message(seq, &head), expected);
}
