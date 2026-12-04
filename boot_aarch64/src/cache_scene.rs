// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21-G2 scene: AArch64 cache maintenance on real memory (EL1 and EL2).** The plan comes from `synthyrion_vmm::cachemaint::flush_plan` (which bytes, never outside the frame); the sequences and line sizes from
//! `synthyrion_vmm::armcache`; the instructions are run by `synthyrion_hal::cachemaint_hw` (`DC CIVAC`, `DC CVAC`, `DC CVAU`, `IC IVAU`, `DSB ISH`, `ISB`).
//!   1. `CTR_EL0` decodes to power-of-two line sizes;
//!   2. a FLUSH of a whole 4 KiB frame issues exactly one `DC CIVAC` per hardware line, and a PARTIAL range (bytes 100..200, widened to whole lines) issues exactly the lines that cover it -- both counts are
//!      computed here, independently of the walk -- and the data is intact afterwards (a clean-and-invalidate writes back before it drops);
//!   3. a CLEAN (`DC CVAC`) issues one instruction per line and keeps the data;
//!   4. a UNIFY: two instructions (`mov w0, #42`, `ret`) are written as DATA into a read-write page, the unification sequence runs over them, the page is made read-only/executable, and a call returns 42;
//!   (Measured and dropped: a `DC CIVAC` at an UNMAPPED address does NOT fault under QEMU TCG -- its cache-maintenance register writes are no-ops -- so "the instruction is translated" is not provable here.)
//!
//! PLANT (cargo feature of this image, proofs only): `plant_a64_cache_walk_short` -- every walk stops one line early; step 2's independently computed count differs and the scene goes RED.
//!
//! **EVIDENCE STRENGTH, stated at the mechanism's granularity.** QEMU TCG (a VM, not silicon). TCG does NOT model data or instruction caches: a line never "stays" anywhere, so this scene proves the
//! instructions are ISSUED, over the RIGHT range, ONCE PER LINE, that they do not fault on mapped memory, and that no data is lost (TCG executes them as no-ops, so a fault on an unmapped address cannot be shown either). It does not show that a line left a
//! cache and it cannot show a stale instruction fetch; those facts are proved at ORDER-AND-COVERAGE strength by the host cache model in `synthyrion_vmm::armcache` (a data cache with dirty lines over memory and an
//! instruction cache that fills from memory; plants for a skipped `DC CVAU`, a clean-only flush and a wrong line size, each RED) and at silicon strength only by a test server-window run.
use crate::{check, mmu, put_dec, puts};
use synthyrion_hal::cachemaint_hw::{a64_run_sequence, ctr_el0, exec_plan};
use synthyrion_vmm::armcache::{clean_sequence, dline_bytes, flush_sequence, iline_bytes, unify_sequence, PLAN_LINE};
use synthyrion_vmm::cachemaint::flush_plan;

/// The bytes a walk over the plan's range must touch at hardware line `line`, computed from the byte range alone (not from `armcache::walk`): the lines from the one holding the first byte to the one holding the last.
fn expected_lines(first: u64, count: u64, line: u64) -> u64 {
    let last_byte = first + count * PLAN_LINE - 1;
    (last_byte / line) - (first / line) + 1
}

#[allow(unsafe_code)]
fn fill(base: u64, len: u64) {
    for i in 0..len {
        // SAFETY: the probe region's page 0 is mapped read-write in every image tree; `base + i` stays inside the page.
        unsafe { core::ptr::write_volatile((base + i) as *mut u8, (i % 251) as u8) }
    }
}

#[allow(unsafe_code)]
fn intact(base: u64, len: u64) -> bool {
    (0..len).all(|i| {
        // SAFETY: as `fill`.
        unsafe { core::ptr::read_volatile((base + i) as *const u8) == (i % 251) as u8 }
    })
}

/// Run the scene. `el2`: the regime is EL2 (the page-attribute change in step 4 is EL1-only and is skipped by name there).
pub fn run(el2: bool, fails: &mut u32) {
    let ctr = ctr_el0();
    let (d, i) = (dline_bytes(ctr), iline_bytes(ctr));
    puts("A64-CACHE dline=");
    put_dec(d);
    puts(" iline=");
    put_dec(i);
    puts("\n");
    check("A64-TEST cache-ctr-el0-line-sizes-are-powers-of-two", d.is_power_of_two() && i.is_power_of_two() && d >= 4 && i >= 4 && d <= 2048 && i <= 2048, fails);
    if !(d.is_power_of_two() && i.is_power_of_two() && d >= 4) {
        return;
    }
    let base = mmu::PAGE_RW;
    fill(base, 4096);

    // 2. a whole-frame flush: one DC CIVAC per hardware line
    let Ok(whole) = flush_plan(base, 4096, 0, 4096, PLAN_LINE) else {
        check("A64-TEST cache-flush-plan-for-the-frame", false, fails);
        return;
    };
    let issued = a64_run_sequence(flush_sequence(), whole.first, whole.count);
    check("A64-TEST cache-flush-issues-one-dc-civac-per-line-of-the-range", issued == expected_lines(whole.first, whole.count, d) && issued == 4096 / d, fails);
    check("A64-TEST cache-flush-loses-no-data", intact(base, 4096), fails);
    // a partial range: bytes 100..200 are widened to whole lines
    let Ok(part) = flush_plan(base, 4096, 100, 100, PLAN_LINE) else {
        check("A64-TEST cache-flush-plan-for-a-partial-range", false, fails);
        return;
    };
    let issued = a64_run_sequence(flush_sequence(), part.first, part.count);
    check("A64-TEST cache-partial-flush-issues-exactly-the-covering-lines", issued == expected_lines(part.first, part.count, d) && part.first == base + 64 && part.count == 3, fails);
    check("A64-TEST cache-exec-plan-flush-reports-the-plan-lines", exec_plan(whole.first, whole.count, false) == whole.count && intact(base, 4096), fails);

    // 3. a clean keeps the data and issues one DC CVAC per line
    let issued = a64_run_sequence(clean_sequence(), whole.first, whole.count);
    check("A64-TEST cache-clean-issues-one-dc-cvac-per-line", issued == 4096 / d && intact(base, 4096), fails);

    // 4. unify: code written as data becomes executable text
    if el2 {
        puts("A64-SKIP cache-unify-execute at EL2: the page-attribute change is the EL1 regime's\n");
    } else {
        mmu::probe_write(mmu::PAGE_NX, 0x5280_0540); // mov w0, #42
        mmu::probe_write(mmu::PAGE_NX + 4, 0xd65f_03c0); // ret
        let Ok(code) = flush_plan(mmu::PAGE_NX, 4096, 0, 8, PLAN_LINE) else { return };
        let want = expected_lines(code.first, code.count, d) + expected_lines(code.first, code.count, i);
        let issued = a64_run_sequence(unify_sequence(), code.first, code.count);
        check("A64-TEST cache-unify-issues-dc-cvau-then-ic-ivau-per-line", issued == want, fails);
        let flipped = mmu::probe_page_nx_set_exec(true);
        check("A64-TEST cache-unify-page-made-executable-not-writable", flipped, fails);
        if flipped {
            // SAFETY: the page holds exactly the two instructions written above, now read-only and executable.
            #[allow(unsafe_code)]
            let r = unsafe { core::mem::transmute::<usize, extern "C" fn() -> u32>(mmu::PAGE_NX as usize)() };
            check("A64-TEST cache-unify-written-code-runs-and-returns-42", r == 42, fails);
            check("A64-TEST cache-unify-page-restored-to-data", mmu::probe_page_nx_set_exec(false), fails);
        }
    }
}
