// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! AArch32 LPAE MMU with 4 KiB pages and W^X (B18). Facts: Arm Architecture Reference Manual ARMv7-A (long-descriptor translation tables, TTBCR/TTBR0/MAIR0/SCTLR, the LPAE fault status);
//! the descriptor and attribute encodings are `synthyrion_a32` (host-tested). The map is the identity map of QEMU `virt`, in three levels (level 1 has FOUR entries for the 4 GiB of a 32-bit VA):
//!
//! * 0..1 GiB: Device (UART, GIC, virtio live there), one 1 GiB block;
//! * 1..2 GiB (RAM): 2 MiB blocks, read-write and NEVER executable, except
//!   - the first 2 MiB (the kernel image), split into 4 KiB pages: text read+execute, rodata read-only, data/bss/stack read-write no-execute;
//!   - the 2 MiB PROBE region at [`PROBE_BASE`], split into 4 KiB pages for the fault scenarios: page 0 read-write, page 1 read-only, page 2 read-write no-execute;
//! * 2..4 GiB: UNMAPPED (a touch is a translation fault at level 1).
//!
//! Nothing is both writable and executable. A fault taken while a probe is armed is RECORDED and resumed past; an unarmed fault is a kernel bug and halts with the syndrome.
use synthyrion_a32::{block_desc_l1, block_desc_l2, decode_fsr, kernel_attrs, page_desc_l3, table_desc, Abort, Access, Attrs, FaultStatus};
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

#[repr(C, align(4096))]
pub struct Table(pub [u64; 512]);
/// Cores the per-core tables are sized for.
pub const MAXC: usize = 4;
/// Level 1: only entries 0..4 are used (T0SZ = 0); the table is 4 KiB aligned, more than the 32 bytes the architecture requires.
/// F25c SMP: EVERY core has its OWN level-1 and level-2 table (the boot core builds its pair, a secondary copies it), so a core can swap the user slot of ITS map without touching another core's;
/// the level-3 tables beneath (image, probe, and each user task's) are shared. Index = the core number (MPIDR Aff0).
static mut L1_C: [Table; MAXC] = [const { Table([0; 512]) }; MAXC];
static mut L2_C: [Table; MAXC] = [const { Table([0; 512]) }; MAXC];
/// The core that built the tables (the one that ran `enable`).
static BOOT_CORE: AtomicU32 = AtomicU32::new(0);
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
    p as usize as u64
}

/// Attributes for a RAM page: `w` writable, `x` executable (never both). Under the `plant_wx` proof feature every page is read-write-execute, as a build that skipped W^X would be.
fn ram_attrs(w: bool, x: bool) -> Attrs {
    // PLANT (`plant_user_sees_kernel`, proofs only): kernel RAM is mapped read-write for user mode too, so a user task can write the kernel.
    if cfg!(feature = "plant_user_sees_kernel") && w {
        return Attrs { attr_index: synthyrion_a32::ATTR_NORMAL, ap: synthyrion_a32::Ap::AllRw, sh: synthyrion_a32::Sh::Inner, pxn: true, uxn: true };
    }
    if cfg!(feature = "plant_wx") {
        return Attrs { attr_index: synthyrion_a32::ATTR_NORMAL, ap: synthyrion_a32::Ap::El1Rw, sh: synthyrion_a32::Sh::Inner, pxn: false, uxn: false };
    }
    kernel_attrs(w, x).unwrap_or(synthyrion_a32::DEVICE) // unreachable: callers never ask for W+X; if they did the page would be refused, not silently widened (DEVICE is never executable)
}

/// Build the tables and turn the MMU and both caches on. `false` if a descriptor could not be built or the MMU did not come on.
#[allow(unsafe_code)]
pub fn enable() -> bool {
    let (ts, te, rs, re) = (sym(core::ptr::addr_of!(__text_start)), sym(core::ptr::addr_of!(__text_end)), sym(core::ptr::addr_of!(__rodata_start)), sym(core::ptr::addr_of!(__rodata_end)));
    // SAFETY: single core, MMU still off, the tables are this module's own statics; each is written before the MMU is enabled with them.
    unsafe {
        let b = crate::irq::core_id();
        BOOT_CORE.store(b as u32, Ordering::SeqCst);
        let l1 = &mut (*core::ptr::addr_of_mut!(L1_C))[b];
        let l2 = &mut (*core::ptr::addr_of_mut!(L2_C))[b];
        let l3i = &mut *core::ptr::addr_of_mut!(L3_IMAGE);
        let l3p = &mut *core::ptr::addr_of_mut!(L3_PROBE);
        let (Ok(d0), Ok(e1), Ok(t2i), Ok(t2p)) = (
            block_desc_l1(0, synthyrion_a32::DEVICE),
            table_desc(core::ptr::addr_of!((*core::ptr::addr_of!(L2_C))[b]) as usize as u64),
            table_desc(core::ptr::addr_of!(L3_IMAGE) as usize as u64),
            table_desc(core::ptr::addr_of!(L3_PROBE) as usize as u64),
        ) else {
            return false;
        };
        l1.0[0] = d0;
        l1.0[1] = e1; // L1[2], L1[3] stay invalid: 2..4 GiB is unmapped
        for i in 0..512usize {
            let base = 0x4000_0000u64 + (i as u64) * 0x20_0000;
            l2.0[i] = if i == 0 {
                t2i
            } else if base == PROBE_BASE {
                t2p
            } else {
                match block_desc_l2(base, ram_attrs(true, false)) {
                    Ok(d) => d,
                    Err(_) => return false,
                }
            };
        }
        for j in 0..512usize {
            let pa = 0x4000_0000u64 + (j as u64) * 0x1000;
            let a = if pa >= ts && pa < te {
                // text: read + execute, not writable (the plant maps everything RWX)
                ram_attrs(false, true)
            } else if pa >= rs && pa < re {
                ram_attrs(false, false)
            } else {
                ram_attrs(true, false)
            };
            match page_desc_l3(pa, a) {
                Ok(d) => l3i.0[j] = d,
                Err(_) => return false,
            }
            let pp = PROBE_BASE + (j as u64) * 0x1000;
            // probe pages: 0 RW, 1 RO, 2 RW no-exec (under `plant_wx` the no-exec page is executable), rest RW no-exec
            let pa2 = if j == 1 { ram_attrs(false, false) } else { ram_attrs(true, false) };
            match page_desc_l3(pp, pa2) {
                Ok(d) => l3p.0[j] = d,
                Err(_) => return false,
            }
        }
        activate()
    }
}

/// Program MAIR0/TTBCR/TTBR0 for the (already built) tables and turn the MMU and both caches on. This follows the Arm ARM "enabling the MMU" order: tables, then the translation
/// control registers, a barrier, a TLB invalidate, then SCTLR.M|C|I.
#[allow(unsafe_code)]
pub fn activate() -> bool {
    let c = crate::irq::core_id();
    // SAFETY: the boot core's tables are complete (a secondary is started after `enable`; the start protocol publishes them) and never change shape afterwards (only the user-region L2 entry, flushed by `l2_set`);
    // a secondary first copies them into its own pair, which only that core touches.
    unsafe {
        let b = BOOT_CORE.load(Ordering::SeqCst) as usize;
        if c != b {
            let l1s = &mut *core::ptr::addr_of_mut!(L1_C);
            let l2s = &mut *core::ptr::addr_of_mut!(L2_C);
            l2s[c].0 = l2s[b].0;
            l1s[c].0 = l1s[b].0;
            if let Ok(t) = table_desc(core::ptr::addr_of!(l2s[c]) as usize as u64) {
                l1s[c].0[1] = t;
            }
        }
        let root = synthyrion_a32::ttbr0_value(core::ptr::addr_of!((*core::ptr::addr_of!(L1_C))[c]) as usize as u64, 0);
        let (lo, hi) = (root as u32, (root >> 32) as u32);
        asm!(
            "mcr p15, 0, {mair}, c10, c2, 0",   // MAIR0
            "mcr p15, 0, {tcr}, c2, c0, 2",     // TTBCR (EAE = 1: long-descriptor format)
            "mcrr p15, 0, {lo}, {hi}, c2",      // TTBR0 (64 bit)
            "isb",
            "mov {t}, #0",
            "mcr p15, 0, {t}, c8, c7, 0",       // TLBIALL
            "mcr p15, 0, {t}, c7, c5, 0",       // ICIALLU
            "mcr p15, 0, {t}, c7, c5, 6",       // BPIALL
            "dsb",
            "isb",
            "mrc p15, 0, {t}, c1, c0, 0",       // SCTLR
            "orr {t}, {t}, {bits}",
            "mcr p15, 0, {t}, c1, c0, 0",
            "isb",
            mair = in(reg) synthyrion_a32::MAIR0_VALUE, tcr = in(reg) synthyrion_a32::TTBCR_LPAE, lo = in(reg) lo, hi = in(reg) hi,
            bits = in(reg) synthyrion_a32::SCTLR_M | synthyrion_a32::SCTLR_C | synthyrion_a32::SCTLR_I, t = out(reg) _, options(nostack)
        );
        let sctlr: u32;
        asm!("mrc p15, 0, {s}, c1, c0, 0", s = out(reg) sctlr, options(nomem, nostack));
        sctlr & synthyrion_a32::SCTLR_M != 0
    }
}

/// Make code just written through the data side visible to instruction fetch: DSB, invalidate the instruction cache and branch predictor, DSB, ISB.
#[allow(unsafe_code)]
pub fn sync_icache() {
    // SAFETY: cache maintenance after writing code; no memory effect the compiler tracks.
    unsafe {
        asm!("dsb", "mov {t}, #0", "mcr p15, 0, {t}, c7, c5, 0", "mcr p15, 0, {t}, c7, c5, 6", "dsb", "isb", t = out(reg) _, options(nostack));
    }
}

// ───────────────────────────── armed fault probes ─────────────────────────────

static ARMED: AtomicBool = AtomicBool::new(false);
static HAVE: AtomicBool = AtomicBool::new(false);
static F_ACCESS: AtomicU32 = AtomicU32::new(0);
static F_STATUS: AtomicU32 = AtomicU32::new(0);
static F_ADDR: AtomicU32 = AtomicU32::new(0);
static F_IP: AtomicU32 = AtomicU32::new(0);
/// Where an instruction-fetch probe resumes: the address after the `blx` in `a32_probe_call` (written by it just before the call).
#[allow(unsafe_code)] // a symbol the assembly stub names
#[no_mangle]
static A32_PROBE_RET: AtomicU32 = AtomicU32::new(0);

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

/// The vector hook: returns `Some(new pc)` when the abort was an armed probe (recorded), `None` when the exception is not ours to absorb.
pub fn on_abort(is_inst: bool, fsr: u32, far: u32, pc: u32, from_user: bool) -> Option<u32> {
    let a = decode_fsr(fsr, is_inst, from_user)?;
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
            FaultStatus::Translation { level } => 0x10 | u32::from(level),
            FaultStatus::AccessFlag { level } => 0x20 | u32::from(level),
            FaultStatus::Permission { level } => 0x30 | u32::from(level),
            FaultStatus::Other(c) => 0x40 | u32::from(c),
        },
    );
    F_ACCESS.store(acc, Ordering::SeqCst);
    F_STATUS.store(st, Ordering::SeqCst);
    F_ADDR.store(far, Ordering::SeqCst);
    F_IP.store(pc, Ordering::SeqCst);
    HAVE.store(true, Ordering::SeqCst);
    // a data abort resumes at the next instruction (4 bytes in ARM state); an instruction abort resumes where the (indirect) call returns to
    Some(if a.access == Access::Exec { A32_PROBE_RET.load(Ordering::SeqCst) } else { pc.wrapping_add(4) })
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
    Some(Rec { abort: Abort { access, status, from_lower_el: false }, addr: u64::from(F_ADDR.load(Ordering::SeqCst)), ip: u64::from(F_IP.load(Ordering::SeqCst)) })
}

// ───────────────────────────── the probes themselves ─────────────────────────────

/// Store a word through a raw address (the probe instruction; the fault, if any, is taken HERE).
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_write(addr: u64, v: u32) {
    // SAFETY: deliberately an access the page tables may refuse; with a probe armed the vector hook absorbs the fault and resumes after this store. An unarmed fault halts.
    unsafe { core::ptr::write_volatile(addr as usize as *mut u32, v) }
}

/// Load a word through a raw address.
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_read(addr: u64) -> u32 {
    // SAFETY: as `probe_write`.
    unsafe { core::ptr::read_volatile(addr as usize as *const u32) }
}

#[allow(unsafe_code)]
mod probe_asm {
    core::arch::global_asm!(
        r#"
    .arm
    .text
    @ a32_probe_call(addr r0): note the address after the call in A32_PROBE_RET, then call `addr`. A fetch fault at `addr` resumes there.
    .global a32_probe_call
a32_probe_call:
    push    {{r4, lr}}
    movw    r4, #:lower16:A32_PROBE_RET
    movt    r4, #:upper16:A32_PROBE_RET
    adr     r1, 2f
    str     r1, [r4]
    blx     r0
2:  pop     {{r4, pc}}
    "#
    );
}

extern "C" {
    fn a32_probe_call(addr: u32);
}

/// Call the code at `addr` (an indirect call, so the resume point is known).
#[allow(unsafe_code)]
pub fn probe_call(addr: u64) {
    // SAFETY: deliberately a fetch the page tables may refuse; the hook absorbs the instruction abort and resumes after the call.
    unsafe { a32_probe_call(addr as u32) }
}

#[inline(never)]
extern "C" fn probe_target_ok() {}

/// The control for the execute probe: the same `a32_probe_call` path into a kernel TEXT page, armed, must raise nothing and must return.
pub fn probe_call_checked() -> bool {
    arm(true);
    probe_call(probe_target_ok as *const () as usize as u64);
    arm(false);
    take().is_none()
}

/// The BOOT core's level-1 and level-2 tables: the shared map a task's own root is derived from (F25c ASIDs, unit U1). Read while no other core changes them (the user layer prepares its tasks on the boot core,
/// before the other cores are released; the only entry that ever changes afterwards is the user slot, which a derived root replaces anyway).
#[allow(unsafe_code)]
pub fn boot_tables() -> (&'static [u64; 512], &'static [u64; 512]) {
    let b = BOOT_CORE.load(Ordering::SeqCst) as usize;
    // SAFETY: the statics are this module's own; the boot core built them before the MMU came on and only the user-slot entry of the level-2 table changes after that.
    unsafe {
        let l1 = &*core::ptr::addr_of!(L1_C);
        let l2 = &*core::ptr::addr_of!(L2_C);
        let (Some(a), Some(c)) = (l1.get(b), l2.get(b)) else { return (&l1[0].0, &l2[0].0) };
        (&a.0, &c.0)
    }
}

/// F25c ASIDs (unit U2): install a task's ROOT. TTBR0 is one 64-bit register that carries the root's address and the ASID (bits 55:48), so root and ASID change together in a single write;
/// no TLB flush is needed for a task switch (the TLB entries of the user pages are tagged with the ASID). The branch predictor is invalidated: this core's predictor is not documented as ASID-tagged.
#[allow(unsafe_code)]
pub fn set_root(root_pa: u64, asid: u8) {
    let v = synthyrion_a32::ttbr0_value(root_pa, asid);
    // SAFETY: TTBR0 is written with the address of a complete table (a task's own root, or this core's boot root) and the ASID the allocator gave; the write is followed by the barriers
    // the Arm ARM requires (ISB), and BPIALL has no effect on data.
    unsafe {
        // the instruction text is `synthyrion_a32::maint::SET_ROOT`, whose order the host checks against the Arm ARM (rules R1..R5)
        asm!(synthyrion_a32::seq_set_root!(), lo = in(reg) v as u32, hi = in(reg) (v >> 32) as u32, t = out(reg) _, options(nostack));
    }
}

/// Flush this core's whole TLB (TLBIALL): done once per core and ASID generation (a rollover), never at a task switch.
#[allow(unsafe_code)]
pub fn tlb_flush_all() {
    // SAFETY: TLBIALL changes no data; the barriers publish it.
    unsafe {
        asm!(synthyrion_a32::seq_tlbi_all!(), t = out(reg) _, options(nostack)); // `synthyrion_a32::maint::TLBI_ALL`
    }
}

/// Invalidate every entry of ONE ASID on every core of the inner-shareable domain (TLBIASIDIS): how a recycled address space is cleaned without touching the other tasks' entries.
#[allow(unsafe_code)]
pub fn tlb_flush_asid(asid: u8) {
    // SAFETY: TLBIASIDIS changes no data; the ASID is in bits 7:0 of the operand.
    unsafe {
        asm!(synthyrion_a32::seq_tlbi_asid_is!(), a = in(reg) u32::from(asid), options(nostack)); // `synthyrion_a32::maint::TLBI_ASID_IS`
    }
}

/// Physical address of THIS core's own level-1 table (the kernel's root, installed with ASID 0 when the user layer ends).
#[allow(unsafe_code)]
pub fn core_root_pa() -> u64 {
    let c = crate::irq::core_id();
    // SAFETY: only the address of this module's own static is taken.
    unsafe {
        let l1 = &*core::ptr::addr_of!(L1_C);
        l1.get(c).map_or(0, |t| core::ptr::addr_of!(*t) as usize as u64)
    }
}

/// Replace one level-2 entry (a 2 MiB slot of the RAM map) and flush the TLB: how the user layer swaps the user region's page table at a task switch.
#[allow(unsafe_code)]
#[allow(dead_code)] // superseded by `set_root` in unit U2 (a task has its own root now); kept, never deleted
pub fn l2_set(index: usize, desc: u64) {
    // SAFETY: L2 is this module's own table, live in the MMU; the entry is written, then published with the barriers and the TLB invalidate the Arm ARM requires after a table update.
    unsafe {
        core::ptr::write_volatile(core::ptr::addr_of_mut!((*core::ptr::addr_of_mut!(L2_C))[crate::irq::core_id()].0[index.min(511)]), desc);
        asm!("dsb ishst", "mov {t}, #0", "mcr p15, 0, {t}, c8, c7, 0", "dsb ish", "isb", t = out(reg) _, options(nostack));
    }
}

/// Clean the kernel image (text to the heap start) from the data cache to memory by address, so a core that starts with its caches OFF (a secondary brought up by PSCI) reads what
/// this core wrote. The line size is read from CTR (DminLine). UNDER QEMU TCG THIS CANNOT FAIL: TCG does not model caches, so it is written from the Arm ARM and is a silicon item.
/// The two addresses come from linker symbols named inside the assembly (no extern declaration).
#[allow(unsafe_code)]
pub fn clean_image() {
    // SAFETY: DCCMVAC (clean data cache line by MVA to the point of coherency) on addresses inside the image; it changes no data.
    unsafe {
        asm!(
            "movw {a}, #:lower16:__text_start",
            "movt {a}, #:upper16:__text_start",
            "movw {b}, #:lower16:__heap_start",
            "movt {b}, #:upper16:__heap_start",
            "mrc p15, 0, {c}, c0, c0, 1",       // CTR
            "ubfx {c}, {c}, #16, #4",           // DminLine: log2 of the line size in words
            "mov {d}, #4",
            "lsl {c}, {d}, {c}",                // line size in bytes
            "sub {d}, {c}, #1",
            "bic {a}, {a}, {d}",
            "2:",
            "mcr p15, 0, {a}, c7, c10, 1",      // DCCMVAC
            "add {a}, {a}, {c}",
            "cmp {a}, {b}",
            "blo 2b",
            "dsb",
            a = out(reg) _, b = out(reg) _, c = out(reg) _, d = out(reg) _, options(nostack)
        );
    }
}
