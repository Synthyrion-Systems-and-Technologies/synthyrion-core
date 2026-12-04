// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Where did this box boot from? -- the positive evidence an in-place upgrade needs (lane SALVAGE-KERN, 2026-10-03).
//!
//! WHY THIS EXISTS. 2026-10-03 the old desktop was ARMED (`install upgrade 0 eraseandupgrade0`) against the AHCI
//! disk it had booted from, `install` having labelled that disk "source / boot device -- protected", and the push
//! then hung the box. Two defects, both read from the code:
//!
//!   1. The label was printed for ANY disk whose LBA 0 looks like an SYNTHYRION image. It was never a boot-device test.
//!   2. The only refusal (`carries_running_kernel`) is a CONTENT test: it refuses a disk only when its bytes hash
//!      equal to the running kernel. Content can prove "this IS the boot device"; it can never prove "this is NOT".
//!      A boot disk whose copy diverges from the running RAM image (a stale or half-written body, a different
//!      build) answers "running-kernel-not-on-disk", which the old code read as PERMITTED.
//!
//! THE RULE (owner/coordinator 2026-10-03, FAIL CLOSED). Stage-1 is loaded by the firmware to 0x7C00 from the boot
//! device and stays there; the kernel copies that sector at entry (`STASH`). A disk is the boot device when its
//! LBA 0 equals the stash. An upgrade is PERMITTED only when the boot source is POSITIVELY established and the
//! target is positively NOT it. Unknown -- no stash, an unreadable sector, two disks matching -- REFUSES. Content
//! identity stays as an extra refusal and is never the permit path.

/// The first 510 bytes are compared: boot code, disk signature, and the four partition entries. The 0x55AA marker is
/// part of what makes a stash valid, not of the comparison.
pub const CMP_LEN: usize = 510;

/// A stash is usable only if it really is an SYNTHYRION boot sector (firmware signature plus the stage-1 banner text). All
/// zeros -- memory the firmware never filled, or a kexec that cleared it -- is NOT a stash.
pub fn stash_valid(s: &[u8; 512]) -> bool {
    s[510] == 0x55 && s[511] == 0xAA && contains_synthyrion(s)
}

/// `s.windows(4).any(|w| w == b"SYNTHYRION")` without `windows`: the banner anywhere in the sector (KERNEL-MATH-6, 2026-10-14).
fn contains_synthyrion(s: &[u8; 512]) -> bool {
    let mut i = 0usize;
    while let Some(w) = s.get(i..i.saturating_add(4)) {
        if w == b"SYNT" {
            return true;
        }
        i = i.saturating_add(1);
    }
    false
}

/// Where the boot code ends and the disk signature / partition table begin (MBR: code 0..440, signature 440..446, table 446..510).
pub const CODE_LEN: usize = 440;

/// The address the firmware loads the boot sector at.
pub const LOAD_ADDR: usize = 0x7C00;

/// How many code bytes may differ before a sector is called a different boot sector. Only used for the NEAR class below.
pub const NEAR_MAX_CODE_DIFF: usize = 32;

/// The offset of the one byte stage-1 writes INTO ITS OWN IMAGE at run time, found from the code that writes it: stage-1 starts
/// with `mov [drive],dl` (`88 16 <addr16>`) to remember the firmware boot drive, so the copy in RAM is never byte-equal to the copy on
/// the disk (the first QEMU P5 run armed a lookalike disk because an exact compare never matched a really booted box).
/// Searches the first 64 bytes for the store and returns `addr - 0x7C00` when that lands inside the code area; `None` otherwise
/// (then NO difference is explained, and any difference is a near match at best).
#[must_use]
pub fn runtime_written_offset(sector: &[u8; 512]) -> Option<usize> {
    (0..62).find(|&i| sector[i] == 0x88 && sector[i + 1] == 0x16).and_then(|i| {
        let addr = usize::from(sector[i + 2]) | (usize::from(sector[i + 3]) << 8);
        addr.checked_sub(LOAD_ADDR).filter(|o| *o < CODE_LEN)
    })
}

/// How a disk's LBA 0 relates to the boot sector the firmware loaded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Match {
    /// Same signature and partition table, and the code differs ONLY at the byte stage-1 itself writes: this IS the boot source.
    Exact,
    /// Same signature and table, the code differs somewhere else or at more places (up to [`NEAR_MAX_CODE_DIFF`]): almost certainly
    /// the boot source with a stage-1 that writes where this rule does not know. Treated as the boot source (REFUSED) but under its
    /// own, loud reason, so a changed stage-1 is noticed instead of absorbed.
    Near,
    /// A different boot sector.
    No,
}

/// Compare the stash (the sector the firmware loaded) with a disk's LBA 0.
#[must_use]
pub fn compare(stash: &[u8; 512], s0: &[u8; 512]) -> Match {
    // KERNEL-MATH-6: `get` on the constant range (always `Some`, 440..510 of 512 bytes), not a range index.
    if stash.get(CODE_LEN..CMP_LEN) != s0.get(CODE_LEN..CMP_LEN) {
        return Match::No;
    }
    let known = runtime_written_offset(stash);
    let (mut diffs, mut unexplained) = (0usize, 0usize);
    for i in 0..CODE_LEN {
        if stash[i] != s0[i] {
            diffs += 1;
            if Some(i) != known {
                unexplained += 1;
            }
        }
    }
    if unexplained == 0 {
        Match::Exact
    } else if diffs <= NEAR_MAX_CODE_DIFF {
        Match::Near
    } else {
        Match::No
    }
}

/// Is a disk whose LBA 0 is `s0` (probably) the device the stash was loaded from? True for [`Match::Exact`] and [`Match::Near`].
#[must_use]
pub fn matches_stash(stash: &[u8; 512], s0: &[u8; 512]) -> bool {
    compare(stash, s0) != Match::No
}

/// The facts the verdict needs, all already measured by the caller.
pub struct Facts<'a> {
    /// The boot-sector copy taken at kernel entry; `None` when none was taken.
    pub stash: Option<&'a [u8; 512]>,
    /// LBA 0 of the target, `None` when it could not be read.
    pub target_s0: Option<&'a [u8; 512]>,
    /// How many enumerated SYNTHYRION disks have an LBA 0 equal to the stash (the target included).
    pub disks_matching_stash: usize,
    /// `carries_running_kernel` for the target: `Ok(lba)` it carries the running kernel; `Err(name)` otherwise.
    pub identity: Result<u64, &'static str>,
}

/// May an in-place upgrade write this target? `Ok(())` only on positive evidence it is not the boot device.
pub fn upgrade_target_verdict(f: &Facts) -> Result<(), &'static str> {
    // Content identity first: it only ever ADDS refusals.
    if f.identity.is_ok() {
        return Err("target-is-the-running-boot-device");
    }
    let Some(stash) = f.stash.filter(|s| stash_valid(s)) else {
        return Err("boot-source-unknown");
    };
    let Some(s0) = f.target_s0 else {
        return Err("target-sector0-unreadable");
    };
    match compare(stash, s0) {
        Match::Exact => return Err("target-is-the-boot-source-disk"),
        Match::Near => return Err("target-nearly-matches-the-boot-sector"),
        Match::No => {}
    }
    if f.disks_matching_stash > 1 {
        return Err("boot-source-ambiguous");
    }
    if f.identity != Err("running-kernel-not-on-disk") {
        return Err("cannot-prove-target-is-not-the-boot-device");
    }
    Ok(())
}

/// What `install` prints for an SYNTHYRION-image disk.
pub fn label(stash: Option<&[u8; 512]>, s0: &[u8; 512], identity_ok: bool) -> &'static str {
    if identity_ok {
        return "protected (boot device)";
    }
    match stash.filter(|s| stash_valid(s)) {
        None => "SYNTHYRION image (boot source unknown -- protected)",
        Some(st) if matches_stash(st, s0) => "protected (boot device)",
        Some(_) => "SYNTHYRION image (not the boot device)",
    }
}

/// KERNEL-MATH-6: the `windows` / range-index forms and the `get` forms agree.
#[cfg(test)]
mod kmath6_equivalence {
    use super::*;

    fn valid_original(s: &[u8; 512]) -> bool {
        s[510] == 0x55 && s[511] == 0xAA && s.windows(4).any(|w| w == b"SYNT")
    }

    #[test]
    fn stash_valid_equals_the_windows_form_at_every_banner_position() {
        for pos in (0..=508usize).chain([0, 1, 507, 508]) {
            for sig in [(0x55u8, 0xAAu8), (0, 0), (0x55, 0)] {
                let mut s = [0u8; 512];
                s[510] = sig.0;
                s[511] = sig.1;
                if pos + 4 <= 512 {
                    s[pos..pos + 4].copy_from_slice(b"SYNT");
                }
                assert_eq!(stash_valid(&s), valid_original(&s), "banner at {pos} sig {sig:?}");
            }
        }
        let none = [0xAAu8; 512];
        assert_eq!(stash_valid(&none), valid_original(&none));
    }

    #[test]
    fn compare_of_a_sector_with_itself_and_with_a_changed_table_byte() {
        let mut a = [0u8; 512];
        for (i, b) in a.iter_mut().enumerate() {
            *b = (i * 7) as u8;
        }
        let mut b = a;
        assert_eq!(compare(&a, &b), compare(&a, &a));
        b[CODE_LEN + 3] ^= 0xFF; // the partition table differs: a different disk
        assert_eq!(compare(&a, &b), Match::No);
    }
}
