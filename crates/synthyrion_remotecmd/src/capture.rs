// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **One command's output capture, counted -- and a reply that says when it is not the whole output.**
//!
//! # The defect this closes (2026-09-13, lane KERNEL5)
//!
//! `boot_legacy/kernel_legacy` mirrors everything a remote command prints into an 8,192-byte buffer and streams the captured
//! bytes back to the operator. Until this module, the capture dropped every byte past 8,192 IN SILENCE, and the reply's
//! `more` flag described only the chunks it had captured -- so a command whose output was longer reached the operator
//! CUT OFF with nothing saying so. A truncated answer and a complete short one were the same bytes on the wire. Both
//! reply paths had it: the ML-DSA `serve` channel and the `psk_legacy` channel.
//!
//! # What is here
//!
//! * [`CaptureCount`] counts every byte a command OFFERS beside the bytes the capture KEPT.
//! * [`plan`] lays out the reply: the kept bytes in chunks exactly as before, then -- only when bytes were dropped -- one
//!   final chunk carrying [`write_notice`]'s `[SYNTHYRION-REMOTE-OUTPUT-TRUNCATED captured=N offered=M]`.
//! * The notice begins with [`TRUNCATED_MARKER`], so a client CHECKS for it with [`parse_notice`] (`synthyrion_ctl` does, and
//!   exits non-zero). A client that does not know the marker still prints it: it is an ordinary output chunk.
//!
//! Pure integer logic, no allocation, no `core::fmt` (the decimals are written by hand); the buffer stays in the kernel.

/// Bytes one command's output capture keeps. The kernel's buffer is exactly this size.
pub const CAPTURE_BYTES: usize = 8192;

/// How the truncation notice begins -- the bytes a client searches the reply for.
pub const TRUNCATED_MARKER: &[u8] = b"\r\n[SYNT-REMOTE-OUTPUT-TRUNCATED captured=";
const OFFERED_TAG: &[u8] = b" offered=";
const CLOSE: &[u8] = b"]\r\n";
/// Digits in the longest `usize` on a 64-bit target.
const USIZE_DIGITS: usize = 20;

/// The longest notice [`write_notice`] can produce. A reply chunk must hold at least this many bytes.
pub const NOTICE_MAX: usize = TRUNCATED_MARKER.len() + USIZE_DIGITS + OFFERED_TAG.len() + USIZE_DIGITS + CLOSE.len();

/// What one command's capture saw.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CaptureCount {
    /// Bytes kept in the capture buffer.
    pub captured: usize,
    /// Bytes the command emitted while the capture was on, kept or not.
    pub offered: usize,
}

impl CaptureCount {
    /// Account one byte offered to a capture of `capacity` bytes: `Some(index)` to store it at, or `None` when the
    /// capture is full and the byte is dropped. `offered` counts it either way, so the drop is never silent.
    pub fn offer(&mut self, capacity: usize) -> Option<usize> {
        self.offered = self.offered.saturating_add(1);
        if self.captured < capacity {
            let index = self.captured;
            self.captured += 1;
            Some(index)
        } else {
            None
        }
    }

    /// Bytes were dropped.
    pub fn truncated(&self) -> bool {
        self.offered > self.captured
    }
}

/// One reply datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplyChunk {
    /// Captured bytes `[off, off + len)`. `more == false` only on the last chunk of the whole reply.
    Data { idx: u16, off: usize, len: usize, more: bool },
    /// The [`write_notice`] chunk. Present only when bytes were dropped, and always last (`more == false`).
    Truncated { idx: u16 },
}

/// The reply for `count`, at most `chunk` captured bytes per datagram. Always at least one chunk: an empty capture is one
/// zero-length final chunk, as the reply always was. The chunk size is raised if needed so every index fits a `u16`.
pub fn plan(count: CaptureCount, chunk: usize) -> ReplyPlan {
    let floor = count.captured.div_ceil(u16::MAX as usize);
    ReplyPlan { count, chunk: chunk.max(1).max(floor), off: 0, idx: 0, data_done: false, finished: false }
}

/// The iterator [`plan`] returns.
pub struct ReplyPlan {
    count: CaptureCount,
    chunk: usize,
    off: usize,
    idx: u16,
    data_done: bool,
    finished: bool,
}

impl Iterator for ReplyPlan {
    type Item = ReplyChunk;

    fn next(&mut self) -> Option<ReplyChunk> {
        if self.finished {
            return None;
        }
        let idx = self.idx;
        if self.data_done {
            self.finished = true;
            return Some(ReplyChunk::Truncated { idx });
        }
        let total = self.count.captured;
        let off = self.off;
        let len = total.saturating_sub(off).min(self.chunk);
        self.off = off + len;
        let last_data = self.off >= total;
        self.data_done = last_data;
        let more = !last_data || self.count.truncated();
        match self.idx.checked_add(1) {
            Some(next) => self.idx = next,
            // Unreachable: `plan` sized the chunks so data + notice fit in u16 indices. Ending is the safe answer.
            None => self.finished = true,
        }
        if !more {
            self.finished = true;
        }
        Some(ReplyChunk::Data { idx, off, len, more })
    }
}

struct Writer<'a> {
    out: &'a mut [u8],
    n: usize,
}

impl Writer<'_> {
    fn bytes(&mut self, b: &[u8]) -> Option<()> {
        let end = self.n.checked_add(b.len())?;
        // KERNEL-MATH-6 (2026-10-14): a zip copy instead of `copy_from_slice`: `get_mut(n..end)` is exactly `b.len()` long, so every byte of `b` lands.
        let dst = self.out.get_mut(self.n..end)?;
        for (d, s) in dst.iter_mut().zip(b.iter()) {
            *d = *s;
        }
        self.n = end;
        Some(())
    }

    fn decimal(&mut self, mut v: usize) -> Option<()> {
        let mut digits = [0u8; USIZE_DIGITS];
        let mut i = digits.len();
        loop {
            i -= 1;
            digits[i] = b'0' + (v % 10) as u8;
            v /= 10;
            if v == 0 {
                break;
            }
        }
        self.bytes(digits.get(i..)?)
    }
}

/// Write `\r\n[SYNTHYRION-REMOTE-OUTPUT-TRUNCATED captured=N offered=M]\r\n` into `out`; the length written. `None` when nothing
/// was dropped (there is nothing to say) or `out` is too short (nothing is written past its end).
pub fn write_notice(count: CaptureCount, out: &mut [u8]) -> Option<usize> {
    if !count.truncated() {
        return None;
    }
    let mut w = Writer { out, n: 0 };
    w.bytes(TRUNCATED_MARKER)?;
    w.decimal(count.captured)?;
    w.bytes(OFFERED_TAG)?;
    w.decimal(count.offered)?;
    w.bytes(CLOSE)?;
    Some(w.n)
}

fn parse_decimal(b: &[u8]) -> Option<(usize, usize)> {
    let digits = b.iter().take_while(|c| c.is_ascii_digit()).count();
    if digits == 0 || digits > USIZE_DIGITS {
        return None;
    }
    let mut v: usize = 0;
    for &c in b.iter().take(digits) {
        v = v.checked_mul(10)?.checked_add((c - b'0') as usize)?;
    }
    Some((v, digits))
}

/// Find a truncation notice anywhere in a reassembled reply and read its counts back. `None` if there is none or it is
/// malformed -- a client that finds the marker but cannot parse it should still treat the reply as truncated.
pub fn parse_notice(reply: &[u8]) -> Option<CaptureCount> {
    let at = find_marker(reply)?;
    let rest = reply.get(at.saturating_add(TRUNCATED_MARKER.len())..)?;
    let (captured, n) = parse_decimal(rest)?;
    let rest = rest.get(n..)?.strip_prefix(OFFERED_TAG)?;
    let (offered, n) = parse_decimal(rest)?;
    rest.get(n..)?.strip_prefix(CLOSE)?;
    Some(CaptureCount { captured, offered })
}

/// The reply contains the marker at all (well-formed or not).
pub fn has_marker(reply: &[u8]) -> bool {
    find_marker(reply).is_some()
}

/// The offset of the first occurrence of the truncation marker (`windows(len).position(..)` without `windows`, which panics on a zero
/// length and is a panic site the model checker cannot see past; the marker is a non-empty constant, so the results are identical).
fn find_marker(reply: &[u8]) -> Option<usize> {
    let n = TRUNCATED_MARKER.len();
    let mut i = 0usize;
    while let Some(w) = reply.get(i..i.saturating_add(n)) {
        if w == TRUNCATED_MARKER {
            return Some(i);
        }
        i = i.saturating_add(1);
    }
    None
}

/// KERNEL-MATH-6: the `get`/zip/loop forms equal the slice/windows forms they replaced.
#[cfg(test)]
mod kmath6_equivalence {
    use super::*;

    fn find_original(reply: &[u8]) -> Option<usize> {
        reply.windows(TRUNCATED_MARKER.len()).position(|w| w == TRUNCATED_MARKER)
    }

    #[test]
    fn marker_search_equals_windows_position_everywhere() {
        let m = TRUNCATED_MARKER;
        let mut cases: Vec<Vec<u8>> = vec![vec![], m.to_vec(), m[..m.len() - 1].to_vec()];
        for pre in [0usize, 1, 7, 100] {
            let mut v = vec![b'x'; pre];
            v.extend_from_slice(m);
            cases.push(v.clone());
            v.extend_from_slice(b" tail");
            cases.push(v);
        }
        let mut twice = m.to_vec();
        twice.extend_from_slice(m);
        cases.push(twice);
        for c in &cases {
            assert_eq!(find_marker(c), find_original(c), "{c:?}");
            assert_eq!(has_marker(c), find_original(c).is_some());
        }
        // V-576's target, driven by name at every offset the search is tested at: a REAL notice
        // (from `write_notice`) placed after `pre` bytes of noise must be read back by `parse_notice`
        // from wherever `find_marker` places it, and a bare marker with no counts must be refused.
        let count = CaptureCount { captured: 5, offered: 10 };
        let mut notice = [0u8; 160];
        let n = write_notice(count, &mut notice).expect("a truncating count writes a notice");
        for pre in [0usize, 1, 7, 100] {
            let mut v = vec![b'x'; pre];
            v.extend_from_slice(&notice[..n]);
            assert_eq!(parse_notice(&v), Some(count), "a notice after {pre} bytes of noise");
            assert_eq!(find_marker(&v), find_original(&v));
        }
        assert_eq!(parse_notice(m), None, "a marker with no counts is truncated-but-unreadable, never a count");
        assert_eq!(parse_notice(&[]), None);
    }

    #[test]
    fn notices_round_trip_and_short_buffers_refuse_as_before() {
        for (captured, offered) in [(0usize, 1usize), (5, 10), (4096, 9999), (usize::MAX, usize::MAX)] {
            let count = CaptureCount { captured, offered };
            let mut buf = [0u8; 160];
            if let Some(n) = write_notice(count, &mut buf) {
                assert_eq!(parse_notice(&buf[..n]), Some(count));
                for short in 0..n {
                    let mut small = vec![0u8; short];
                    assert_eq!(write_notice(count, &mut small), None, "a {short}-byte buffer cannot hold a {n}-byte notice");
                }
            }
        }
    }
}
