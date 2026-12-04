// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AArch64 MMU with 4 KiB pages and W^X (B17). Facts: Arm Architecture Reference Manual (translation tables, MAIR/TCR/SCTLR, abort syndromes); descriptor and attribute encodings
//! are `synthyrion_a64` (host-tested). Identity map of QEMU `virt`:
//!
//! * 0..1 GiB: Device (UART, GIC, virtio live there), one 1 GiB block;
//! * 1..2 GiB (RAM): 2 MiB blocks, read-write and NEVER executable, except
//!   - the first 2 MiB (the kernel image), split into 4 KiB pages: text read+execute, rodata read-only, data/bss/stack read-write no-execute;
//!   - the 2 MiB PROBE region at [`PROBE_BASE`], split into 4 KiB pages for the fault scenarios: page 0 read-write, page 1 read-only, page 2 read-write no-execute;
//! * 2..4 GiB: UNMAPPED (a touch is a translation fault at level 1).
//!
//! Nothing is both writable and executable. A fault taken while a probe is armed is RECORDED and resumed past; an unarmed fault is a kernel bug and halts with the syndrome.
use synthyrion_a64::abort::{decode_abort, Abort, Access, FaultStatus};
use synthyrion_a64::*;
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

#[repr(C, align(4096))]
pub struct Table(pub [u64; 512]);
static mut L0: Table = Table([0; 512]);
static mut L1: Table = Table([0; 512]);
static mut L2: Table = Table([0; 512]);
static mut L3_IMAGE: Table = Table([0; 512]);
static mut L3_PROBE: Table = Table([0; 512]);

/// The 2 MiB-aligned probe region inside the RAM of `-m 256`.
pub const PROBE_BASE: u64 = 0x4C00_0000;
/// Read-write probe page.
pub const PAGE_RW: u64 = PROBE_BASE;
/// Read-only probe page.
pub const PAGE_RO: u64 = PROBE_BASE + 0x1000;
/// Read-write, no-execute probe page (the target of the execute-from-data probe).
pub const PAGE_NX: u64 = PROBE_BASE + 0x2000;
/// An address no table maps (L1 entry 2 is invalid).
pub const UNMAPPED: u64 = 0x8000_0000;

extern "C" {
    static __text_start: u8;
    static __text_end: u8;
    static __rodata_start: u8;
    static __rodata_end: u8;
}

fn sym(p: *const u8) -> u64 {
    p as u64
}

/// Attributes for a RAM page: `w` writable, `x` executable (never both). Under the `plant_wx` proof feature every page is read-write-execute, as a build that skipped W^X would be.
fn ram_attrs(el2: bool, w: bool, x: bool) -> Attrs {
    // PLANT (`plant_user_sees_kernel`, proofs only): kernel RAM is mapped read-write for EL0 too, so a user task can write the kernel.
    if cfg!(feature = "plant_user_sees_kernel") && !el2 && w {
        return Attrs { ap: synthyrion_a64::Ap::AllRw, ..Attrs::NORMAL_RWX };
    }
    if cfg!(feature = "plant_wx") {
        return if el2 { Attrs::NORMAL_RWX_EL2 } else { Attrs::NORMAL_RWX };
    }
    synthyrion_a64::abort::normal(el2, w, x).unwrap_or(if el2 { Attrs::NORMAL_RWX_EL2 } else { Attrs::NORMAL_RWX }) // unreachable: callers never ask for W+X; if they did the page would be refused above, not silently widened
}

/// Build the tables and turn the MMU and both caches on at the current EL. `false` if a descriptor could not be built or the MMU did not come on.
#[allow(unsafe_code)]
pub fn enable(el2: bool) -> bool {
    let dev = if el2 { Attrs::DEVICE_EL2 } else { Attrs::DEVICE };
    let (ts, te, rs, re) = (sym(core::ptr::addr_of!(__text_start)), sym(core::ptr::addr_of!(__text_end)), sym(core::ptr::addr_of!(__rodata_start)), sym(core::ptr::addr_of!(__rodata_end)));
    // SAFETY: single core, MMU still off, the tables are this module's own statics; each is written before the MMU is enabled with them.
    unsafe {
        let l0 = &mut *core::ptr::addr_of_mut!(L0);
        let l1 = &mut *core::ptr::addr_of_mut!(L1);
        let l2 = &mut *core::ptr::addr_of_mut!(L2);
        let l3i = &mut *core::ptr::addr_of_mut!(L3_IMAGE);
        let l3p = &mut *core::ptr::addr_of_mut!(L3_PROBE);
        let (Ok(e0), Ok(d0), Ok(e1), Ok(t2i), Ok(t2p)) = (
            table_desc(core::ptr::addr_of!(L1) as u64),
            block_desc_l1(0, dev),
            table_desc(core::ptr::addr_of!(L2) as u64),
            table_desc(core::ptr::addr_of!(L3_IMAGE) as u64),
            table_desc(core::ptr::addr_of!(L3_PROBE) as u64),
        ) else {
            return false;
        };
        l0.0[0] = e0;
        l1.0[0] = d0;
        l1.0[1] = e1; // L1[2], L1[3] stay invalid: 2..4 GiB is unmapped
        for i in 0..512usize {
            let base = 0x4000_0000u64 + (i as u64) * 0x20_0000;
            l2.0[i] = if i == 0 {
                t2i
            } else if base == PROBE_BASE {
                t2p
            } else {
                match block_desc_l2(base, ram_attrs(el2, true, false)) {
                    Ok(d) => d,
                    Err(_) => return false,
                }
            };
        }
        for j in 0..512usize {
            let pa = 0x4000_0000u64 + (j as u64) * 0x1000;
            let a = if pa >= ts && pa < te {
                // text: read + execute, not writable (the plant maps everything RWX)
                ram_attrs(el2, false, true)
            } else if pa >= rs && pa < re {
                ram_attrs(el2, false, false)
            } else {
                ram_attrs(el2, true, false)
            };
            match page_desc_l3(pa, a) {
                Ok(d) => l3i.0[j] = d,
                Err(_) => return false,
            }
            let pp = PROBE_BASE + (j as u64) * 0x1000;
            // probe pages: 0 RW, 1 RO, 2 RW no-exec (under `plant_wx` the no-exec page is executable), rest RW no-exec
            let pa2 = if j == 1 { ram_attrs(el2, false, false) } else { ram_attrs(el2, true, false) };
            match page_desc_l3(pp, pa2) {
                Ok(d) => l3p.0[j] = d,
                Err(_) => return false,
            }
        }
        activate(el2)
    }
}

/// Program MAIR/TCR/TTBR0 for the (already built) tables and turn the MMU and both caches on at the current EL. Used by the boot core after it builds the tables and by every
/// secondary core when PSCI starts it (they share the one table set, so every core sees the same memory map).
#[allow(unsafe_code)]
pub fn activate(el2: bool) -> bool {
    // SAFETY: the tables are complete and never change shape afterwards (only the user-region L2 entry, flushed by `l2_set`); this follows the Arm ARM "enabling the MMU" order.
    unsafe {
        let ips = ips_from_parange(mrs_u64_id_aa64mmfr0());
        let root = core::ptr::addr_of!(L0) as u64;
        if el2 {
            asm!(
                "msr mair_el2, {mair}", "msr tcr_el2, {tcr}", "msr ttbr0_el2, {root}", "isb",
                "tlbi alle2", "dsb nsh", "isb",
                "mrs {t}, sctlr_el2", "orr {t}, {t}, {bits}", "msr sctlr_el2, {t}", "isb",
                mair = in(reg) MAIR_VALUE, tcr = in(reg) tcr_el2(ips), root = in(reg) root,
                bits = in(reg) SCTLR_M | SCTLR_C | SCTLR_I, t = out(reg) _, options(nostack)
            );
        } else {
            asm!(
                "msr mair_el1, {mair}", "msr tcr_el1, {tcr}", "msr ttbr0_el1, {root}", "isb",
                "tlbi vmalle1", "dsb nsh", "isb",
                "mrs {t}, sctlr_el1", "orr {t}, {t}, {bits}", "msr sctlr_el1, {t}", "isb",
                mair = in(reg) MAIR_VALUE, tcr = in(reg) tcr_el1(ips), root = in(reg) root,
                bits = in(reg) SCTLR_M | SCTLR_C | SCTLR_I, t = out(reg) _, options(nostack)
            );
        }
        let sctlr: u64;
        if el2 {
            asm!("mrs {s}, sctlr_el2", s = out(reg) sctlr, options(nomem, nostack));
        } else {
            asm!("mrs {s}, sctlr_el1", s = out(reg) sctlr, options(nomem, nostack));
        }
        sctlr & SCTLR_M != 0
    }
}

#[allow(unsafe_code)]
fn mrs_u64_id_aa64mmfr0() -> u64 {
    let v: u64;
    // SAFETY: reading an ID register has no side effects.
    unsafe {
        asm!("mrs {v}, id_aa64mmfr0_el1", v = out(reg) v, options(nomem, nostack, preserves_flags));
    }
    v
}

// ───────────────────────────── armed fault probes ─────────────────────────────

static ARMED: AtomicBool = AtomicBool::new(false);
static HAVE: AtomicBool = AtomicBool::new(false);
static F_ACCESS: AtomicU64 = AtomicU64::new(0);
static F_STATUS: AtomicU64 = AtomicU64::new(0);
static F_ADDR: AtomicU64 = AtomicU64::new(0);
static F_IP: AtomicU64 = AtomicU64::new(0);

/// One recorded abort.
#[derive(Clone, Copy, Debug)]
pub struct Rec {
    pub abort: Abort,
    pub addr: u64,
    pub ip: u64,
}

/// Arm (true) or disarm (false) the probe: while armed, a data or instruction abort is recorded and execution resumes past it; disarmed, it is a kernel bug.
pub fn arm(on: bool) {
    ARMED.store(on, Ordering::SeqCst);
}

/// The vector hook: returns `Some(new ELR)` when the abort was an armed probe (recorded), `None` when the exception is not ours to absorb.
pub fn on_abort(esr: u64, far: u64, elr: u64, lr: u64) -> Option<u64> {
    let a = decode_abort(esr)?;
    if !ARMED.load(Ordering::SeqCst) {
        return None;
    }
    let (acc, st) = (
        match a.access {
            Access::Read => 1,
            Access::Write => 2,
            Access::Exec => 3,
        },
        match a.status {
            FaultStatus::Translation { level } => 0x10 | u64::from(level),
            FaultStatus::AccessFlag { level } => 0x20 | u64::from(level),
            FaultStatus::Permission { level } => 0x30 | u64::from(level),
            FaultStatus::Other(c) => 0x40 | u64::from(c),
        },
    );
    F_ACCESS.store(acc, Ordering::SeqCst);
    F_STATUS.store(st, Ordering::SeqCst);
    F_ADDR.store(far, Ordering::SeqCst);
    F_IP.store(elr, Ordering::SeqCst);
    HAVE.store(true, Ordering::SeqCst);
    // a data abort resumes at the next instruction; an instruction abort resumes where the (indirect) call returns to
    Some(if a.access == Access::Exec { lr } else { elr + 4 })
}

/// Take the recorded abort, if any.
pub fn take() -> Option<Rec> {
    if !HAVE.swap(false, Ordering::SeqCst) {
        return None;
    }
    let access = match F_ACCESS.load(Ordering::SeqCst) {
        1 => Access::Read,
        2 => Access::Write,
        _ => Access::Exec,
    };
    let s = F_STATUS.load(Ordering::SeqCst);
    let level = (s & 3) as u8;
    let status = match s >> 4 {
        1 => FaultStatus::Translation { level },
        2 => FaultStatus::AccessFlag { level },
        3 => FaultStatus::Permission { level },
        _ => FaultStatus::Other((s & 0x3f) as u8),
    };
    Some(Rec { abort: Abort { access, status, from_lower_el: false }, addr: F_ADDR.load(Ordering::SeqCst), ip: F_IP.load(Ordering::SeqCst) })
}

// ───────────────────────────── the probes themselves ─────────────────────────────

/// Store a word through a raw address (the probe instruction; the fault, if any, is taken HERE).
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_write(addr: u64, v: u32) {
    // SAFETY: deliberately an access the page tables may refuse; with a probe armed the vector hook absorbs the fault and resumes after this store. An unarmed fault halts.
    unsafe { core::ptr::write_volatile(addr as *mut u32, v) }
}

/// Load a word through a raw address.
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_read(addr: u64) -> u32 {
    // SAFETY: as `probe_write`.
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

/// Call the code at `addr` (an indirect call, so the link register holds the resume point).
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_call(addr: u64) {
    // SAFETY: deliberately a fetch the page tables may refuse; the hook absorbs the instruction abort and resumes at the return address.
    unsafe {
        let f: extern "C" fn() = core::mem::transmute::<usize, extern "C" fn()>(addr as usize);
        f();
    }
}

/// Replace one level-2 entry (a 2 MiB slot of the RAM map) and flush the TLB: how the EL0 layer swaps the user region's page table at a task switch. EL1 only (the EL2 regime has no user region).
#[allow(unsafe_code)]
pub fn l2_set(index: usize, desc: u64) {
    // SAFETY: L2 is this module's own table, live in the MMU; the entry is written, then published with the barriers and the TLB invalidate the Arm ARM requires after a table update.
    unsafe {
        (*core::ptr::addr_of_mut!(L2)).0[index.min(511)] = desc;
        asm!("dsb ishst", "tlbi vmalle1", "dsb ish", "isb", options(nostack));
    }
}

/// Clean the data cache by VA over [base, base+len): what a core that starts with its caches and MMU off (a secondary, started by PSCI) will read must be in memory.
#[allow(unsafe_code)]
pub fn clean_range(base: u64, len: u64) {
    let ctr: u64;
    // SAFETY: CTR_EL0 is readable at every EL; `dc cvac` on RAM this image owns; barriers order it.
    unsafe {
        asm!("mrs {c}, ctr_el0", c = out(reg) ctr, options(nomem, nostack, preserves_flags));
        let line = 4u64 << ((ctr >> 16) & 0xf);
        let mut a = base & !(line - 1);
        while a < base + len {
            asm!("dc cvac, {a}", a = in(reg) a, options(nostack));
            a += line;
        }
        asm!("dsb ish", options(nostack));
    }
}

/// Clean the data cache over the whole kernel image (text, data, bss: the page tables, the secondary stacks and every static a secondary reads before it enables its caches).
pub fn clean_image() {
    extern "C" {
        static __text_start: u8;
        static __stack_bottom: u8;
    }
    let (a, b) = (core::ptr::addr_of!(__text_start) as u64, core::ptr::addr_of!(__stack_bottom) as u64);
    clean_range(a, b - a);
}

/// F21-G1: copy the live L0/L1/L2 into three other tables and re-point the copies at each other (L0[0] -> `l1`, L1[1] -> `l2`), so a second translation tree maps the whole machine exactly as the
/// live one does (the L3 tables are shared). The scene then changes ONE L2 slot of the copy. Returns false if a descriptor could not be built.
#[allow(unsafe_code)]
pub fn clone_tree(l0: &mut Table, l1: &mut Table, l2: &mut Table) -> bool {
    // SAFETY: reads this module's own live tables (single core at the scene; nothing writes them concurrently) into caller-owned tables.
    unsafe {
        l0.0 = (*core::ptr::addr_of!(L0)).0;
        l1.0 = (*core::ptr::addr_of!(L1)).0;
        l2.0 = (*core::ptr::addr_of!(L2)).0;
    }
    let (Ok(d0), Ok(d1)) = (table_desc(l1 as *const Table as u64), table_desc(l2 as *const Table as u64)) else {
        return false;
    };
    l0.0[0] = d0;
    l1.0[1] = d1;
    true
}

/// F21-G2: change the probe region's page 2 ([`PAGE_NX`]) between read-write/no-execute (`exec == false`, how the region boots) and read-only/EXECUTABLE (`exec == true`), the way a loader turns freshly
/// written code into text: W^X is kept (never both), and the stale translation is invalidated by VA. EL1 only (the EL2 regime would need `tlbi vae2is`; the caller does not call it there).
#[allow(unsafe_code)]
pub fn probe_page_nx_set_exec(exec: bool) -> bool {
    let Some(a) = synthyrion_a64::abort::normal(false, !exec, exec) else { return false };
    let Ok(d) = page_desc_l3(PAGE_NX, a) else { return false };
    // SAFETY: `L3_PROBE` is this module's own live leaf table; the entry is written, then published with the barriers and the by-VA invalidate the Arm ARM requires; no code runs from the page while it changes.
    unsafe {
        (*core::ptr::addr_of_mut!(L3_PROBE)).0[2] = d;
        asm!("dsb ishst", "lsr {v}, {v}, #12", "tlbi vae1is, {v}", "dsb ish", "isb", v = inout(reg) PAGE_NX => _, options(nostack));
    }
    true
}
