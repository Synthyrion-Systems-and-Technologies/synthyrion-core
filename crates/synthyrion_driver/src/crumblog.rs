// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The bounded text log behind the NV breadcrumbs (`boot_uefi/src/crumb.rs`), as a PURE function so it is host-tested.
//!
//! WHY THIS EXISTS: the test server has no serial cable, so a silicon run's only record can be a non-volatile variable. MEASURED 2026-10-20 (the batch window): the log was a fixed 3,500 bytes and a line that did
//! not fit was DROPPED -- so once it was full, every NEWEST line (the planted VCPU pass and the verdicts) was the one lost. Now a full log drops its OLDEST lines after a kept head, never the new one, and
//! says so once with a marker line.
//!
//! PLANT (never shipped): `plant_crumblog_dropnew` restores the old behaviour (the new line is dropped); `tests` must go RED on it.

/// The marker that replaces dropped lines.
pub const MARKER: &[u8] = b"[earlier lines dropped]\n";

/// Append `line` (truncated to `max_line` bytes, plus a newline) to the log `buf[..*len]`. When it does not fit, whole lines are dropped from just after the first `head_keep` bytes (the head -- boot
/// stages and the first findings -- stays) until it does, and `MARKER` stands in for them. Returns whether the line was stored: `false` only when even an empty log could not hold it.
pub fn append_bounded(buf: &mut [u8], len: &mut usize, line: &[u8], max_line: usize, head_keep: usize) -> bool {
    let cap = buf.len();
    let n = line.len().min(max_line);
    if n + 1 > cap {
        return false;
    }
    if *len + n + 1 > cap {
        #[cfg(feature = "plant_crumblog_dropnew")]
        {
            return false; // the plant: the NEW line is the one lost
        }
        #[cfg(not(feature = "plant_crumblog_dropnew"))]
        {
            let need = *len + n + 1 - cap + MARKER.len();
            // start = the first byte of the first whole line at or after the kept head
            let mut start = head_keep.min(*len);
            while start < *len && buf[start] != b'\n' {
                start += 1;
            }
            start = (start + 1).min(*len);
            // end = the end of the whole lines that cover `need` bytes
            let mut end = (start + need).min(*len);
            while end < *len && buf[end - 1] != b'\n' {
                end += 1;
            }
            if end <= start {
                // nothing droppable after the head: the head itself is too big for this line; drop from the very start
                start = 0;
                end = (need).min(*len);
                while end < *len && buf[end - 1] != b'\n' {
                    end += 1;
                }
            }
            let tail = *len - end;
            if start + MARKER.len() + tail + n + 1 > cap {
                return false;
            }
            buf.copy_within(end..*len, start + MARKER.len());
            buf[start..start + MARKER.len()].copy_from_slice(MARKER);
            *len = start + MARKER.len() + tail;
        }
    }
    buf[*len..*len + n].copy_from_slice(&line[..n]);
    buf[*len + n] = b'\n';
    *len += n + 1;
    true
}

/// The log with a PINNED area in front of it: `slots` fixed-width lines the caller rewrites IN PLACE (a verdict, a fault count, the latest counters), then the rolling log behind them.
///
/// WHY (MEASURED 2026-10-23, the first paired test server run): a long run's periodic status lines (~4 per 10 s) overflowed the 7,000-byte variable, and the lines that said what the run MEANT
/// (the VT-d fault count, the stack-online verdict) were either written only at the very end -- never reached when the machine was reset first -- or aged out of the middle of the log.
/// A pinned line is never aged out and never depends on when the run ends: it is overwritten with the newest value every period.
///
/// Layout of `buf`: `[slot 0][slot 1]...[slot n-1][log text]`, each slot exactly `width` bytes (text, space padded, last byte `\n`). The variable to write is `buf[..text_len()]`.
pub struct PinnedLog<'a> {
    pub buf: &'a mut [u8],
    pub len: &'a mut usize,
    pub slots: usize,
    pub width: usize,
    pub head_keep: usize,
}

impl PinnedLog<'_> {
    /// Bytes the pinned area takes.
    pub fn pin_bytes(&self) -> usize {
        self.slots * self.width
    }

    /// Empty every slot (`-`) and the log. Call once.
    pub fn init(&mut self) {
        *self.len = 0;
        for s in 0..self.slots {
            self.pin(s, b"-");
        }
    }

    /// Rewrite slot `slot` with `line` (cut to fit, space padded). A slot that does not exist is ignored (returns `false`).
    #[cfg_attr(feature = "plant_crumblog_nopin", allow(unreachable_code, unused_variables))]
    pub fn pin(&mut self, slot: usize, line: &[u8]) -> bool {
        #[cfg(feature = "plant_crumblog_nopin")]
        {
            let _ = (slot, line);
            return true; // the plant: a pinned line is never written
        }
        #[cfg(not(feature = "plant_crumblog_nopin"))]
        if slot >= self.slots || self.width < 2 || self.pin_bytes() > self.buf.len() {
            return false;
        }
        let w = self.width;
        let dst = &mut self.buf[slot * w..(slot + 1) * w];
        let n = line.len().min(w - 1);
        dst[..n].copy_from_slice(&line[..n]);
        for b in &mut dst[n..w - 1] {
            *b = b' ';
        }
        dst[w - 1] = b'\n';
        true
    }

    /// Append to the rolling log behind the pinned area (the rules of [`append_bounded`]); pinned lines are never touched.
    pub fn note(&mut self, line: &[u8], max_line: usize) -> bool {
        let p = self.pin_bytes();
        if p > self.buf.len() {
            return false;
        }
        append_bounded(&mut self.buf[p..], self.len, line, max_line, self.head_keep)
    }

    /// Length of the variable's contents: the pinned area plus the log.
    pub fn text_len(&self) -> usize {
        self.pin_bytes() + *self.len
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(buf: &[u8], len: usize) -> String {
        String::from_utf8_lossy(&buf[..len]).into_owned()
    }

    #[test]
    fn a_log_that_fits_is_stored_exactly() {
        let mut b = [0u8; 64];
        let mut len = 0;
        assert!(append_bounded(&mut b, &mut len, b"one", 160, 20));
        assert!(append_bounded(&mut b, &mut len, b"two", 160, 20));
        assert_eq!(text(&b, len), "one\ntwo\n");
    }

    /// **A log that overflows keeps the NEWEST lines** (and the head, and says what it dropped). Planted fault `plant_crumblog_dropnew`: the new line is dropped instead -> RED.
    #[test]
    fn a_log_that_overflows_keeps_the_newest_lines_and_the_head() {
        let mut b = [0u8; 200];
        let mut len = 0;
        for i in 0..60 {
            let line = format!("line-{i:02}");
            assert!(append_bounded(&mut b, &mut len, line.as_bytes(), 160, 50), "line {i} must be stored");
            assert!(len <= b.len(), "the log never exceeds its buffer");
        }
        let t = text(&b, len);
        assert!(t.starts_with("line-00\nline-01\n"), "the head stays: {t:?}");
        assert!(t.ends_with("line-58\nline-59\n"), "the newest lines are the ones kept: {t:?}");
        assert!(t.contains("[earlier lines dropped]\n"), "the drop is announced: {t:?}");
        // the lines that remain are in order, with no duplicates
        let nums: Vec<u32> = t.lines().filter_map(|l| l.strip_prefix("line-")).filter_map(|n| n.parse().ok()).collect();
        assert!(nums.windows(2).all(|w| w[0] < w[1]), "{nums:?}");
    }

    #[test]
    fn the_marker_is_not_repeated_and_the_last_line_always_lands() {
        let mut b = [0u8; 120];
        let mut len = 0;
        for i in 0..200 {
            let line = format!("n{i}");
            assert!(append_bounded(&mut b, &mut len, line.as_bytes(), 160, 30));
            assert!(text(&b, len).ends_with(&format!("n{i}\n")), "after line {i}");
        }
        assert_eq!(text(&b, len).matches("[earlier lines dropped]").count(), 1, "one marker, however often it overflowed");
    }

    #[test]
    fn a_line_longer_than_the_log_is_refused_and_changes_nothing() {
        let mut b = [0u8; 16];
        let mut len = 0;
        assert!(append_bounded(&mut b, &mut len, b"ok", 160, 4));
        let before = (b, len);
        assert!(!append_bounded(&mut b, &mut len, &[b'x'; 40], 160, 4), "40 bytes cannot fit in 16");
        assert_eq!((b, len), before);
    }

    #[test]
    fn a_long_line_is_truncated_to_max_line() {
        let mut b = [0u8; 64];
        let mut len = 0;
        assert!(append_bounded(&mut b, &mut len, &[b'a'; 50], 10, 4));
        assert_eq!(text(&b, len), "aaaaaaaaaa\n");
    }

    fn pinned<'a>(buf: &'a mut [u8], len: &'a mut usize) -> PinnedLog<'a> {
        PinnedLog { buf, len, slots: 4, width: 48, head_keep: 100 }
    }

    /// **THE ORDER'S TEST: the verdict lines survive a full-length run within the cap.** The numbers are the real ones: the variable is 7,000 bytes; a 200 s paired run at ~4 status lines of ~110 bytes
    /// every 10 s, plus the boot lines, is several times that. The pinned lines carry the NEWEST value of each fact however much log scrolled by -- and, written early, they are there even if the machine
    /// is reset before the run ends. Plant `plant_crumblog_nopin` (the pin write is a no-op): RED.
    #[test]
    fn pinned_verdict_lines_survive_a_full_length_run_within_the_cap() {
        let mut b = [0u8; 7000];
        let mut len = 0usize;
        let mut v = PinnedLog { buf: &mut b, len: &mut len, slots: 6, width: 96, head_keep: 2200 };
        v.init();
        v.note(b"DOM-GRANT nic PciFn 2:0.0 ok", 160);
        v.pin(0, b"DOM-NET-VERDICT stack-online=false");
        v.pin(1, b"DOM-VTD-FAULTS recorded=0 (so far)");
        for sec in (10..=200).step_by(10) {
            for k in 0..4 {
                let line = format!("DOM-NIC-STAT rx={sec:08x} nosl=00000000 tx=0000000a txfail=00000000 badmsg=00000000 badfree=00000000 restarts=0000000{k} padpadpadpadpad");
                assert!(v.note(line.as_bytes(), 160));
            }
            if sec >= 30 {
                v.pin(0, format!("DOM-NET-VERDICT stack-online=true ip=198.18.11.20 t={sec}s").as_bytes());
            }
            v.pin(1, format!("DOM-VTD-FAULTS recorded=0 (so far, t={sec}s)").as_bytes());
        }
        let n = v.text_len();
        drop(v);
        assert!(n <= 7000, "the variable never exceeds its cap: {n}");
        let t = String::from_utf8_lossy(&b[..n]).into_owned();
        assert!(t.starts_with("DOM-NET-VERDICT stack-online=true ip=198.18.11.20 t=200s"), "{t:?}");
        assert!(t.contains("DOM-VTD-FAULTS recorded=0 (so far, t=200s)"));
        assert!(t.contains("[earlier lines dropped]"), "the run really did overflow the log");
        assert!(t.contains("restarts=00000003"), "and the newest log lines are still the newest");
    }

    #[test]
    fn a_pinned_line_is_cut_to_its_slot_and_never_bleeds_into_the_next() {
        let mut b = [0u8; 400];
        let mut len = 0usize;
        let mut v = pinned(&mut b, &mut len);
        v.init();
        assert!(v.pin(1, &[b'x'; 500]));
        assert!(v.pin(2, b"next"));
        drop(v);
        let t = String::from_utf8_lossy(&b[..4 * 48]).into_owned();
        let lines: Vec<&str> = t.split('\n').collect();
        assert_eq!(lines[1].len(), 47);
        assert!(lines[1].chars().all(|c| c == 'x'));
        assert!(lines[2].starts_with("next"));
        assert!(lines[0].starts_with('-'));
    }

    #[test]
    fn a_slot_that_does_not_exist_is_ignored_and_the_log_never_overwrites_the_pins() {
        let mut b = [0u8; 600];
        let mut len = 0usize;
        let mut v = pinned(&mut b, &mut len);
        v.init();
        v.pin(0, b"KEEP-ME");
        assert!(!v.pin(9, b"nope"));
        for i in 0..500 {
            v.note(format!("log line {i}").as_bytes(), 160);
        }
        let n = v.text_len();
        drop(v);
        let t = String::from_utf8_lossy(&b[..n]).into_owned();
        assert!(t.starts_with("KEEP-ME"));
        assert!(t.ends_with("log line 499\n"));
    }
}
