// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its own crate root: `src/lib.rs`'s inner `forbid` does not reach it.
#![forbid(unsafe_code)]

//! `synthyrion_remotecmd::capture` -- the remote-command output capture and the reply the kernel builds from it.
//!
//! `old_reply` below is the kernel's capture and `serve` reply loop as they stood before lane KERNEL5, reproduced verbatim
//! in effect (`cap_push` kept a byte only while `len < 8192`; the reply streamed exactly the kept bytes, `more = off +
//! chunk < total`). Every size is fed to both: the data the operator receives must be IDENTICAL, and the only permitted
//! difference is that the new reply ends with a notice exactly when bytes were dropped.

use synthyrion_remotecmd::capture::{self, CaptureCount, ReplyChunk, CAPTURE_BYTES, NOTICE_MAX, TRUNCATED_MARKER};

/// The kernel's reply datagram payload size (`REMOTE_OUT_CHUNK`).
const CHUNK: usize = 1024;

/// A command's output: byte i is `(i % 251) as u8`, so a misplaced or duplicated chunk cannot pass.
fn output_byte(i: usize) -> u8 {
    (i % 251) as u8
}

/// OLD: returns what the client reassembles, and the (idx, len, more) of every datagram.
fn old_reply(offered: usize) -> (Vec<u8>, Vec<(u16, usize, bool)>) {
    const CAP_N: usize = 8192;
    let mut cap = vec![0u8; CAP_N];
    let mut len = 0usize;
    for i in 0..offered {
        if len < CAP_N {
            cap[len] = output_byte(i);
            len += 1;
        }
    }
    let total = len;
    let mut off = 0usize;
    let mut idx: u16 = 0;
    let (mut got, mut shape) = (Vec::new(), Vec::new());
    loop {
        let chunk = (total - off).min(CHUNK);
        got.extend_from_slice(&cap[off..off + chunk]);
        shape.push((idx, chunk, off + chunk < total));
        off += chunk;
        idx += 1;
        if off >= total {
            break;
        }
    }
    (got, shape)
}

/// NEW: the same capture through `CaptureCount::offer`, the reply through `plan` + `write_notice`.
fn new_reply(offered: usize) -> (Vec<u8>, Vec<ReplyChunk>, CaptureCount) {
    let mut cap = vec![0u8; CAPTURE_BYTES];
    let mut count = CaptureCount::default();
    for i in 0..offered {
        if let Some(slot) = count.offer(CAPTURE_BYTES) {
            cap[slot] = output_byte(i);
        }
    }
    let (mut got, mut chunks) = (Vec::new(), Vec::new());
    for c in capture::plan(count, CHUNK) {
        match c {
            ReplyChunk::Data { off, len, .. } => got.extend_from_slice(&cap[off..off + len]),
            ReplyChunk::Truncated { .. } => {
                let mut buf = [0u8; CHUNK];
                let n = capture::write_notice(count, &mut buf).expect("a truncated capture has a notice that fits a chunk");
                got.extend_from_slice(&buf[..n]);
            }
        }
        chunks.push(c);
    }
    (got, chunks, count)
}

#[test]
fn the_capture_is_the_kernels_8192_bytes_and_the_longest_notice_fits_one_reply_datagram() {
    assert_eq!(CAPTURE_BYTES, 8192);
    // A `const` block: both sides are constants, so the check belongs to the COMPILER -- a NOTICE_MAX that
    // outgrows CHUNK now fails the build of this test target instead of waiting for it to run.
    const { assert!(NOTICE_MAX <= CHUNK, "NOTICE_MAX does not fit one reply chunk") };
}

/// THE PAIR THE SUPERVISOR ASKED FOR. At 8,191 and 8,192 bytes nothing is dropped: old and new send the same datagrams.
/// At 8,193 and 20,000 the old reply is 8,192 bytes with NOTHING saying so; the new reply is the same 8,192 bytes plus a
/// notice a client parses back to exactly (captured 8192, offered N).
#[test]
fn at_8191_8192_8193_and_20000_bytes_old_is_silent_and_new_says_so() {
    for offered in [8191usize, 8192, 8193, 20_000] {
        let (old, old_shape) = old_reply(offered);
        let (new, chunks, count) = new_reply(offered);
        assert!(!capture::has_marker(&old), "{offered}: the OLD reply carries a marker?");
        assert_eq!(old.len(), offered.min(8192), "{offered}: OLD delivered a different byte count");
        assert_eq!(&new[..old.len()], &old[..], "{offered}: the captured data differs between OLD and NEW");
        assert_eq!(count, CaptureCount { captured: offered.min(8192), offered });
        if offered > 8192 {
            assert_eq!(capture::parse_notice(&new), Some(count), "{offered}: NEW did not flag the drop");
            assert!(matches!(chunks.last(), Some(ReplyChunk::Truncated { .. })), "{offered}: the notice is not last");
            let data: Vec<_> = chunks.iter().filter(|c| matches!(c, ReplyChunk::Data { .. })).collect();
            assert!(data.iter().all(|c| matches!(c, ReplyChunk::Data { more: true, .. })), "{offered}: a data chunk ended the reply before the notice");
            assert_eq!(new.len(), old.len() + capture::write_notice(count, &mut [0u8; CHUNK]).unwrap());
        } else {
            assert_eq!(capture::parse_notice(&new), None, "{offered}: NEW flagged a capture that dropped nothing");
            assert_eq!(new, old, "{offered}: nothing dropped, but the reply bytes changed");
            let new_shape: Vec<_> = chunks
                .iter()
                .map(|c| match *c {
                    ReplyChunk::Data { idx, len, more, .. } => (idx, len, more),
                    ReplyChunk::Truncated { .. } => panic!("{offered}: a notice with nothing dropped"),
                })
                .collect();
            assert_eq!(new_shape, old_shape, "{offered}: the datagram sequence changed");
        }
    }
}

#[test]
fn an_empty_capture_still_sends_exactly_one_final_zero_length_chunk_as_before() {
    let (old, old_shape) = old_reply(0);
    let (new, chunks, _) = new_reply(0);
    assert!(old.is_empty() && new.is_empty());
    assert_eq!(old_shape, vec![(0, 0, false)]);
    assert_eq!(chunks, vec![ReplyChunk::Data { idx: 0, off: 0, len: 0, more: false }]);
}

/// Over every size from 0 to three captures' worth, and odd chunk sizes: indices run 0, 1, 2 ... with no gap, exactly
/// the last chunk has `more == false`, data chunks tile [0, captured) in order, and a notice appears iff bytes dropped.
#[test]
fn every_reply_tiles_the_capture_in_order_and_exactly_its_last_chunk_ends_it() {
    for chunk in [1usize, 7, 1000, 1024, 8192, 9000] {
        for offered in (0..=3 * 8192).step_by(509).chain([8191, 8192, 8193]) {
            let mut count = CaptureCount::default();
            for _ in 0..offered {
                let _ = count.offer(CAPTURE_BYTES);
            }
            let chunks: Vec<_> = capture::plan(count, chunk).collect();
            let mut next_off = 0usize;
            for (i, c) in chunks.iter().enumerate() {
                let last = i + 1 == chunks.len();
                match *c {
                    ReplyChunk::Data { idx, off, len, more } => {
                        assert_eq!(idx as usize, i);
                        assert_eq!(off, next_off);
                        assert!(len <= chunk);
                        next_off += len;
                        assert_eq!(more, !last, "chunk {chunk} offered {offered}: `more` wrong at {i}");
                    }
                    ReplyChunk::Truncated { idx } => {
                        assert_eq!(idx as usize, i);
                        assert!(last, "chunk {chunk} offered {offered}: a notice that is not last");
                    }
                }
            }
            assert_eq!(next_off, count.captured, "chunk {chunk} offered {offered}: data does not tile the capture");
            assert_eq!(matches!(chunks.last(), Some(ReplyChunk::Truncated { .. })), count.truncated());
        }
    }
}

#[test]
fn the_offer_counter_keeps_counting_past_capacity_and_never_hands_out_an_index_out_of_bounds() {
    let mut count = CaptureCount::default();
    for i in 0..20_000usize {
        match count.offer(CAPTURE_BYTES) {
            Some(slot) => assert!(slot < CAPTURE_BYTES && slot == i),
            None => assert!(i >= CAPTURE_BYTES),
        }
    }
    assert_eq!(count, CaptureCount { captured: 8192, offered: 20_000 });
    let mut zero = CaptureCount::default();
    assert_eq!(zero.offer(0), None);
    assert!(zero.truncated());
}

#[test]
fn write_notice_says_nothing_for_an_untruncated_capture_and_never_writes_past_a_short_buffer() {
    let whole = CaptureCount { captured: 100, offered: 100 };
    assert_eq!(capture::write_notice(whole, &mut [0u8; CHUNK]), None);
    let cut = CaptureCount { captured: 8192, offered: usize::MAX };
    let mut exact = [0u8; NOTICE_MAX];
    let n = capture::write_notice(cut, &mut exact).expect("NOTICE_MAX holds the largest counts");
    assert!(exact[..n].starts_with(TRUNCATED_MARKER));
    assert_eq!(capture::parse_notice(&exact[..n]), Some(cut));
    let mut short = [0xEEu8; 30];
    assert_eq!(capture::write_notice(cut, &mut short), None);
    // A refusal may have written a prefix, but never a byte past the buffer -- the array's own length proves that.
    assert_eq!(short.len(), 30);
}

#[test]
fn a_mangled_notice_is_not_read_as_counts_but_its_marker_is_still_seen() {
    let mut buf = [0u8; CHUNK];
    let n = capture::write_notice(CaptureCount { captured: 8192, offered: 9000 }, &mut buf).unwrap();
    let mut mangled = buf[..n].to_vec();
    let last = mangled.len() - 3;
    mangled[last] = b'X';
    assert_eq!(capture::parse_notice(&mangled), None);
    assert!(capture::has_marker(&mangled), "a client must still treat a mangled notice as truncated");
}

#[test]
fn no_capture_size_can_overflow_the_u16_chunk_index() {
    let count = CaptureCount { captured: 10_000_000, offered: 10_000_001 };
    let chunks: Vec<_> = capture::plan(count, 1).collect();
    assert!(chunks.len() <= u16::MAX as usize + 1, "{} chunks", chunks.len());
    assert!(matches!(chunks.last(), Some(ReplyChunk::Truncated { .. })));
}
