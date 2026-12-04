// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! [`KmpReport`] — what one run of `harden_kernel_memory` changed and refused to change — and
//! [`SectionWalk`], the ONE reader of its three section counters.
//!
//! # Why this file exists (2026-09-13)
//!
//! `sections_declared`, `sections_readable` and `sections_outside_image` were added so that "a
//! TRUNCATED walk stops looking like a complete one" (the struct's own doc, below). Nothing ever read
//! them: `synthyrion_suitectl callers` reported all three as written-never-read, and the only consumer of the
//! report — the `kmp` serial line in `boot_uefi/src/main.rs` — printed `a.sections` alone. A walk that
//! stopped at the edge of the proved header page, or refused sections outside the image, printed
//! exactly what a complete walk printed. The counters existed; the distinction they were built to make
//! reached no one.
//!
//! [`KmpReport`] is moved here BYTE-IDENTICALLY from `lib.rs` (which is over regress R2's line ceiling
//! and must not grow). [`SectionWalk`] is a pure, `no_std`, `unsafe`-free value with a `Display`, so
//! the formatting and the verdict are host-tested here and the boot path only passes it to `writeln!`.

use core::fmt;

use crate::{RangeEdit, UsSweep};
// Doc-link targets only: the moved struct's doc text names them and is kept byte-identical.
#[cfg(all(doc, target_arch = "x86_64"))]
#[allow(unused_imports)]
use crate::harden_kernel_memory;
#[cfg(doc)]
#[allow(unused_imports)]
use crate::PeSection;

/// What one run of [`harden_kernel_memory`] changed and refused to change.
#[derive(Clone, Copy)]
pub struct KmpReport {
    /// The PE base this run protected, as FOUND — never as declared.
    pub image_base: u64,
    /// Sections VISITED by the phase-2 walk.
    ///
    /// It used to be documented as "sections in the header, all of which were visited", and nothing
    /// checked that. Compare it with the two fields below: they are the same number on a
    /// well-formed image and they are how a TRUNCATED walk stops looking like a complete one.
    pub sections: u32,
    /// `NumberOfSections`, as the header declares it.
    pub sections_declared: u32,
    /// How many of those section-table entries fit inside the header page that was proved present.
    ///
    /// Less than [`Self::sections_declared`] means the header's own section table runs off the page
    /// this code is allowed to read, and the sections past that point were never examined. Reading
    /// them anyway is what the pre-2026-09-10 code did.
    pub sections_readable: u32,
    /// Sections REFUSED because their `VirtualAddress`/`VirtualSize` fall outside the image's own
    /// `SizeOfImage`. Non-zero means a header asked this function to edit page-table entries over
    /// memory that is not this image, and it declined. See [`PeSection::in_image`].
    pub sections_outside_image: u32,
    /// EFER.NXE, read out of the MSR. Bit 63 is RESERVED when this is clear, so setting it would
    /// page-fault rather than mark a page No-Execute — the NX half is SKIPPED, not attempted, when
    /// this is false.
    pub nxe: bool,
    /// CR0.WP as found on entry…
    pub wp_before: bool,
    /// …and as read back on exit. W^X binds ring 0 only while this is true.
    pub wp_after: bool,
    /// The address-space-wide U/S sweep.
    pub sweep: UsSweep,
    /// Executable sections: W cleared, NX cleared.
    pub text: RangeEdit,
    /// Read-only non-executable sections (and the PE headers): W cleared, NX set.
    pub rodata: RangeEdit,
    /// Writable sections: W kept, NX set.
    pub data: RangeEdit,
}

impl KmpReport {
    /// The section walk this run performed, as the four counters that together say whether it was
    /// COMPLETE. The one reader of `sections_declared`, `sections_readable` and
    /// `sections_outside_image`.
    pub const fn section_walk(&self) -> SectionWalk {
        SectionWalk {
            visited: self.sections,
            readable: self.sections_readable,
            declared: self.sections_declared,
            outside_image: self.sections_outside_image,
        }
    }
}

/// The phase-2 section walk of one hardening run, reduced to what an operator must be able to see.
///
/// Its `Display` is the `kmp` serial line's `sections[...]` field:
/// `visited/readable/declared=V/R/D outside_image=O COMPLETE`, or `INCOMPLETE` followed by every
/// condition that holds — never only the first, because a header that both runs off its page and
/// points outside the image has two problems and a line naming one of them hides the other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionWalk {
    /// Section-table entries the walk actually examined.
    pub visited: u32,
    /// Entries that fit inside the proved header page.
    pub readable: u32,
    /// `NumberOfSections` as declared.
    pub declared: u32,
    /// Entries refused for lying outside `SizeOfImage`.
    pub outside_image: u32,
}

impl SectionWalk {
    /// The declared section table runs off the page this code is allowed to read.
    pub const fn table_runs_off_page(&self) -> bool {
        self.readable < self.declared
    }
    /// The walk examined fewer entries than it could read.
    pub const fn stopped_early(&self) -> bool {
        self.visited < self.readable
    }
    /// The walk claims more entries than were readable — impossible for a correct walk, so a counter
    /// defect, and named rather than folded into COMPLETE.
    pub const fn overran(&self) -> bool {
        self.visited > self.readable || self.readable > self.declared
    }
    /// At least one section was refused for lying outside the image.
    pub const fn refused_any(&self) -> bool {
        self.outside_image > 0
    }
    /// Every declared section was readable and visited, and none was refused.
    pub const fn is_complete(&self) -> bool {
        !self.table_runs_off_page() && !self.stopped_early() && !self.overran() && !self.refused_any()
    }
}

impl fmt::Display for SectionWalk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "visited/readable/declared={}/{}/{} outside_image={}",
            self.visited, self.readable, self.declared, self.outside_image
        )?;
        if self.is_complete() {
            return f.write_str(" COMPLETE");
        }
        f.write_str(" INCOMPLETE")?;
        if self.table_runs_off_page() {
            f.write_str(" table-runs-off-page")?;
        }
        if self.stopped_early() {
            f.write_str(" walk-stopped-early")?;
        }
        if self.overran() {
            f.write_str(" counter-overran")?;
        }
        if self.refused_any() {
            f.write_str(" sections-refused")?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "kmp_report_tests.rs"]
mod tests;
