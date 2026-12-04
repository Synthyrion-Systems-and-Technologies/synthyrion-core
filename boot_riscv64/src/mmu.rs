// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Sv39 paging with W^X (F25d). Facts: RISC-V Privileged spec (Sv39 translation, PTE bits, `satp`, `sfence.vma`, page-fault causes); the entry encodings are `synthyrion_rv64`
//! (host-tested, W^X refused at construction). Identity map of QEMU `virt`:
//!
//! * 0..1 GiB: MMIO (ns16550, CLINT, PLIC, virtio), one 1 GiB read-write NO-EXECUTE gigapage;
//! * 0x8000_0000..0x8020_0000 (OpenSBI): UNMAPPED, the kernel has no business there (and PMP forbids it);
//! * 0x8020_0000.. (RAM): 2 MiB megapages, read-write and NEVER executable, except
//!   - the 2 MiB slots holding the kernel image, split into 4 KiB pages: text read+execute, rodata read-only, data/bss/stack read-write no-execute;
//!   - the 2 MiB PROBE region at [`PROBE_BASE`], split into 4 KiB pages for the fault scenarios: page 0 read-write, page 1 read-only, page 2 read-write no-execute;
//! * 0x9000_0000.. and 1 GiB..2 GiB below RAM: UNMAPPED (a touch is a page fault).
//!
//! Nothing is both writable and executable. A fault taken while a probe is armed is RECORDED and resumed past; an unarmed fault is a kernel bug and halts with the cause.
use synthyrion_rv64::asid::{AsidPool, Grant};
use synthyrion_rv64::*;
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

#[repr(C, align(4096))]
pub struct Table(pub [u64; 512]);
/// Harts the per-hart tables are sized for (the same bound as `irq::MAX_HARTS`).
pub const MAXH: usize = 8;
/// F25d (b): EVERY hart has its OWN root and its OWN level-1 table (a copy of the boot hart's), so a hart can swap the user slot of ITS map without touching another hart's. The level-0 tables
/// below them (image, probe, and each user task's) are shared. Index = the hart id (`irq::hart_id`).
static mut ROOT_H: [Table; MAXH] = [const { Table([0; 512]) }; MAXH];
static mut L1_H: [Table; MAXH] = [const { Table([0; 512]) }; MAXH];
fn hart() -> usize {
    crate::irq::hart_id()
}
const IMG_TABLES: usize = 4;
static mut L0_IMAGE: [Table; IMG_TABLES] = [const { Table([0; 512]) }; IMG_TABLES];
static mut L0_PROBE: Table = Table([0; 512]);

pub const RAM_BASE: u64 = 0x8000_0000;
/// RAM mapped: 0x8000_0000..0x9000_0000 (QEMU `-m 256`).
const RAM_SLOTS: usize = 128;
/// The 2 MiB-aligned probe region inside the RAM of `-m 256`.
pub const PROBE_BASE: u64 = 0x8C00_0000;
/// Read-write probe page.
pub const PAGE_RW: u64 = PROBE_BASE;
/// Read-only probe page.
pub const PAGE_RO: u64 = PROBE_BASE + 0x1000;
/// Read-write, no-execute probe page (the target of the execute-from-data probe).
pub const PAGE_NX: u64 = PROBE_BASE + 0x2000;
/// An address no table maps (root entry 3 is invalid).
pub const UNMAPPED: u64 = 0xC000_0000;

extern "C" {
    static __text_start: u8;
    static __text_end: u8;
    static __rodata_start: u8;
    static __rodata_end: u8;
    static __data_end: u8;
}

fn sym(p: *const u8) -> u64 {
    p as u64
}

/// Permissions for a RAM page: `w` writable, `x` executable (never both). Under the `plant_wx` proof feature every page is read-write-execute, as a build that skipped W^X would be.
fn ram_perms(w: bool, x: bool) -> Perms {
    if cfg!(feature = "plant_wx") {
        return Perms { r: true, w: true, x: true, user: false };
    }
    Perms { r: true, w, x, user: false }
}

/// Build the tables and turn paging on. `false` if an entry could not be built or `satp` did not take the mode.
#[allow(unsafe_code)]
pub fn enable() -> bool {
    // SAFETY: single hart at this point (secondary harts are stopped), so the tables are not touched concurrently; they are statics owned by this module.
    unsafe {
        let b = hart();
        let root = &mut (*core::ptr::addr_of_mut!(ROOT_H))[b];
        let l1 = &mut (*core::ptr::addr_of_mut!(L1_H))[b];
        let l0i = &mut *core::ptr::addr_of_mut!(L0_IMAGE);
        let l0p = &mut *core::ptr::addr_of_mut!(L0_PROBE);
        // MMIO: one gigapage, read-write, never executable
        let Ok(mmio) = leaf_pte(0, Perms::KERN_RW, PAGE_1G) else { return false };
        root.0[0] = mmio;
        let Ok(t) = table_pte(core::ptr::addr_of!(*l1) as u64) else { return false };
        root.0[2] = t;
        let (text0, text1) = (sym(core::ptr::addr_of!(__text_start)), sym(core::ptr::addr_of!(__text_end)));
        let (ro0, ro1) = (sym(core::ptr::addr_of!(__rodata_start)), sym(core::ptr::addr_of!(__rodata_end)));
        let data_end = sym(core::ptr::addr_of!(__data_end));
        let mut used = 0usize;
        for k in 1..RAM_SLOTS {
            let base = RAM_BASE + (k as u64) * PAGE_2M;
            let in_image = base < data_end && base + PAGE_2M > text0;
            l1.0[k] = if base == PROBE_BASE {
                // page 0 read-write, page 1 read-only, page 2 read-write no-execute, the rest read-write no-execute
                for i in 0..512usize {
                    let pa = base + (i as u64) * PAGE_4K;
                    let p = if i == 1 { Perms::KERN_RO } else { ram_perms(true, false) };
                    let Ok(e) = leaf_pte(pa, p, PAGE_4K) else { return false };
                    l0p.0[i] = e;
                }
                let Ok(t) = table_pte(core::ptr::addr_of!(*l0p) as u64) else { return false };
                t
            } else if in_image {
                if used >= IMG_TABLES {
                    return false;
                }
                let tab = &mut l0i[used];
                used += 1;
                for i in 0..512usize {
                    let pa = base + (i as u64) * PAGE_4K;
                    let p = if pa >= text0 && pa < text1 {
                        ram_perms(false, true)
                    } else if pa >= ro0 && pa < ro1 {
                        Perms::KERN_RO
                    } else {
                        ram_perms(true, false)
                    };
                    let Ok(e) = leaf_pte(pa, p, PAGE_4K) else { return false };
                    tab.0[i] = e;
                }
                let Ok(t) = table_pte(core::ptr::addr_of!(*tab) as u64) else { return false };
                t
            } else {
                // PLANT (`plant_user_sees_kernel`, proofs only): the 2 MiB megapage holding the kernel sentinel word is user-accessible, so a user task can write kernel memory.
                let mut p = ram_perms(true, false);
                if cfg!(feature = "plant_user_sees_kernel") && base == 0x8F80_0000 {
                    p.user = true;
                }
                let Ok(e) = leaf_pte(base, p, PAGE_2M) else { return false };
                e
            };
        }
        let satp = satp_sv39(core::ptr::addr_of!(*root) as u64, 0);
        asm!("sfence.vma", "csrw satp, {s}", "sfence.vma", s = in(reg) satp, options(nostack));
        csrr_satp() >> 60 == SATP_MODE_SV39
    }
}

#[allow(unsafe_code)]
fn csrr_satp() -> u64 {
    crate::csrr!("satp")
}

/// Enter Sv39 on a secondary hart: it gets its OWN root and level-1 table, copied from the boot hart's (which the boot hart finished before it started this hart), with the root's gigapage
/// pointer aimed at the copy. The level-0 tables beneath are shared. Each hart keeps its own TLB.
#[allow(unsafe_code)]
pub fn activate() {
    let h = hart();
    // SAFETY: the boot hart's tables are complete and not being written (this hart was started after `enable`; the start protocol publishes them with a fence); this hart's own tables are touched by this hart only until it runs on them.
    unsafe {
        let b = (crate::RV_BOOT_HART.load(Ordering::SeqCst) as usize).min(MAXH - 1);
        if h != b {
            let roots = &mut *core::ptr::addr_of_mut!(ROOT_H);
            let l1s = &mut *core::ptr::addr_of_mut!(L1_H);
            l1s[h].0 = l1s[b].0;
            roots[h].0 = roots[b].0;
            if let Ok(t) = table_pte(core::ptr::addr_of!(l1s[h]) as u64) {
                roots[h].0[2] = t;
            }
        }
        let satp = satp_for(h, 0);
        asm!("sfence.vma", "csrw satp, {s}", "sfence.vma", s = in(reg) satp, options(nostack));
    }
}

/// `satp` for hart `h`'s own root with `asid`.
fn satp_for(h: usize, asid: u16) -> u64 {
    #[allow(unsafe_code)]
    // SAFETY: only the address of the hart's own static root is taken.
    let root = unsafe { core::ptr::addr_of!((*core::ptr::addr_of!(ROOT_H))[h]) as u64 };
    satp_sv39(root, asid)
}

/// Walk every table this module built and count the valid entries; also count the entries that grant both write and execute (W^X violations). Returns (entries, violations).
#[allow(unsafe_code)]
pub fn audit_wx() -> (usize, usize) {
    audit_wx_hart(hart())
}

/// The same audit over hart `h`'s own root and level-1 table plus the shared level-0 tables (F25d b: the per-hart copies must hold no W+X either).
#[allow(unsafe_code)]
pub fn audit_wx_hart(h: usize) -> (usize, usize) {
    let (mut n, mut bad) = (0usize, 0usize);
    let h = h.min(MAXH - 1);
    // SAFETY: read-only walk over this module's own tables; called with no hart writing them (before the SMP run, or from the boot hart while the others only read).
    unsafe {
        let mut tabs: [&[u64; 512]; 3 + IMG_TABLES] = [&(*core::ptr::addr_of!(ROOT_H))[h].0; 3 + IMG_TABLES];
        tabs[1] = &(*core::ptr::addr_of!(L1_H))[h].0;
        tabs[2] = &(*core::ptr::addr_of!(L0_PROBE)).0;
        for i in 0..IMG_TABLES {
            tabs[3 + i] = &(*core::ptr::addr_of!(L0_IMAGE))[i].0;
        }
        for t in tabs {
            for &e in t.iter() {
                if pte_valid(e) {
                    n += 1;
                    if pte_violates_wx(e) {
                        bad += 1;
                    }
                }
            }
        }
    }
    (n, bad)
}

// ───────────────────────────── address-space identifiers (F25d d) ─────────────────────────────
//
// WHY. `satp.ASID` tags every TLB entry with an address-space identifier, so a context switch can load the incoming task's identifier and leave the OUTGOING task's translations in the TLB
// (no global flush). The cost moves to the one moment a number is handed to a NEW owner: entries the old owner left under it may still sit in the TLB of EVERY hart that ever ran it, so the
// number must be flushed (`sfence.vma x0, asid`) on each of those harts before the new owner runs. Locally that is the instruction; on another hart it is the SBI RFENCE extension
// (`remote_sfence_vma_asid`), which makes OpenSBI interrupt the hart in M-mode and run the fence there, even while that hart spins in S-mode with `sstatus.SIE` clear.
//
// THE INVARIANT that makes a switch without a fence sound: under a given ASID the user slot of the level-1 table always names the SAME level-0 table (that of the task owning the ASID).
// `user_switch` writes the slot and then `satp`, so by the time translations are looked up under the new ASID the slot already names the new owner's table; entries cached under it were
// made while it named that table. The invariant breaks only when the NUMBER changes owner, which is exactly the recycle path (`asid_acquire` -> `asid_flush_everywhere`).
//
// ALL fences the kernel executes after boot go through the two functions below, which count them, so a check can read what a context switch really did.
//
// STATED LIMIT (measured, see `tlb_model`): QEMU's TCG TLB does not tag by ASID. It flushes everything on every `satp` write and on every `sfence.vma` whatever its ASID operand, so in the
// VM an entry surviving a switch cannot be OBSERVED. What the VM can show, and the checks do, is the kernel's own behaviour (which ASID it writes, which fences it runs, which harts it
// reaches) and the stale-entry semantics of a fence-less table update followed by the fence. Silicon with tagged TLBs is the place the retention itself shows.

static FENCE_GLOBAL: AtomicU64 = AtomicU64::new(0);
static FENCE_ASID: AtomicU64 = AtomicU64::new(0);
static RECYCLES: AtomicU64 = AtomicU64::new(0);
static SHOOTDOWNS: AtomicU64 = AtomicU64::new(0);
static REMOTE_FAILS: AtomicU64 = AtomicU64::new(0);

/// A global `sfence.vma` on this hart (every address space). Counted.
#[allow(unsafe_code)]
pub fn fence_global() {
    FENCE_GLOBAL.fetch_add(1, Ordering::SeqCst);
    // SAFETY: sfence.vma only orders and drops this hart's cached translations.
    unsafe {
        asm!("sfence.vma", options(nostack));
    }
}

/// `sfence.vma x0, asid` on this hart: drops the translations of ONE address space. Counted.
#[allow(unsafe_code)]
pub fn fence_asid(asid: u16) {
    FENCE_ASID.fetch_add(1, Ordering::SeqCst);
    // SAFETY: as `fence_global`.
    unsafe {
        asm!("sfence.vma zero, {a}", a = in(reg) u64::from(asid), options(nostack));
    }
}

/// Global fences executed so far.
pub fn global_fences() -> u64 {
    FENCE_GLOBAL.load(Ordering::SeqCst)
}

/// (global fences, per-ASID fences, ASID recycles, shootdowns issued, remote-fence calls that failed).
pub fn asid_counters() -> (u64, u64, u64, u64, u64) {
    (FENCE_GLOBAL.load(Ordering::SeqCst), FENCE_ASID.load(Ordering::SeqCst), RECYCLES.load(Ordering::SeqCst), SHOOTDOWNS.load(Ordering::SeqCst), REMOTE_FAILS.load(Ordering::SeqCst))
}

/// The ASID width this hart implements: write all ones into `satp.ASID`, read back what stuck (WARL: the unimplemented high bits read zero), restore. 0 = no ASIDs at all.
#[allow(unsafe_code)]
pub fn asid_bits() -> u32 {
    let h = hart();
    // SAFETY: satp is rewritten with the same root and a different ASID for three instructions, then restored; no translation is changed, only the tag looked up under.
    let rb = unsafe {
        let old = csrr_satp();
        asm!("csrw satp, {s}", s = in(reg) satp_for(h, 0xFFFF), options(nostack));
        let rb = csrr_satp();
        asm!("csrw satp, {s}", s = in(reg) old, options(nostack));
        rb
    };
    ((rb >> 44) & 0xFFFF).count_ones()
}

/// How many ASIDs the kernel hands out. SMALL ON PURPOSE in this bring-up image (a task count above it makes the run recycle numbers, which is the path that needs the shootdown); the width the
/// hardware reports (`asid_bits`) allows up to 65,535 on QEMU. It must exceed the hart count (a running task's number is pinned).
pub const ASID_POOL: usize = 6;

struct Domain {
    pool: AsidPool,
    /// `ran[a]` bit h = hart h has loaded ASID `a` into `satp` since that ASID was last flushed everywhere.
    ran: [u64; synthyrion_rv64::asid::POOL_MAX + 1],
}
static mut DOM: Domain = Domain { pool: AsidPool::new(ASID_POOL), ran: [0; synthyrion_rv64::asid::POOL_MAX + 1] };

#[allow(unsafe_code)]
fn dom() -> &'static mut Domain {
    // SAFETY: every caller holds the big kernel lock (the user layer takes it on every entry), so the domain has one accessor at a time.
    unsafe { &mut *core::ptr::addr_of_mut!(DOM) }
}

/// Flush `asid` on this hart and on every hart in `mask` (bit n = hart n), and return once they have. The one function the recycle path and the probe use.
pub fn asid_flush_everywhere(asid: u16, mask: u64) {
    // PLANT (`plant_asid_no_shootdown`, proofs only): a recycled number is handed over with no flush at all, on any hart.
    if cfg!(feature = "plant_asid_no_shootdown") {
        return;
    }
    SHOOTDOWNS.fetch_add(1, Ordering::SeqCst);
    fence_asid(asid);
    // PLANT (`plant_asid_local_only`, proofs only): only this hart is flushed; the other harts that cached the number keep stale entries.
    if cfg!(feature = "plant_asid_local_only") {
        return;
    }
    let remote = mask & !(1u64 << hart());
    if remote != 0 {
        let (e, _) = crate::sbi_call5(sbi::EID_RFENCE, sbi::RFENCE_SFENCE_VMA_ASID, remote, 0, 0, u64::MAX, u64::from(asid));
        if e != sbi::SUCCESS {
            REMOTE_FAILS.fetch_add(1, Ordering::SeqCst);
        }
    }
}

/// An ASID for `owner` (a non-zero token), pinned while it runs. A number that changes hands is shot down on every hart that ran it BEFORE this returns. `None` if every number is pinned.
/// Call with the big kernel lock held.
pub fn asid_acquire(owner: u64) -> Option<u16> {
    let d = dom();
    match d.pool.acquire(owner) {
        Grant::Held(a) | Grant::Clean(a) => {
            d.pool.pin(a);
            Some(a)
        }
        Grant::Recycled { asid, .. } => {
            RECYCLES.fetch_add(1, Ordering::SeqCst);
            let mask = d.ran[asid as usize];
            d.ran[asid as usize] = 0;
            asid_flush_everywhere(asid, mask);
            d.pool.pin(asid);
            Some(asid)
        }
        Grant::Exhausted => None,
    }
}

/// The owner's task is leaving its hart: its number may be taken (it stays the owner's until then).
pub fn asid_unpin(asid: u16) {
    dom().pool.unpin(asid);
}

/// The owner is gone: its number is free (and counts as used).
pub fn asid_release(owner: u64) {
    dom().pool.release(owner);
}

/// Hart `h` has loaded `asid` into `satp`: a later recycle must reach it.
pub fn asid_note_run(asid: u16, h: usize) {
    if (asid as usize) < dom().ran.len() {
        dom().ran[asid as usize] |= 1u64 << (h & 63);
    }
}

/// The user-task switch: point the user slot of THIS hart's level-1 table at the incoming task's level-0 table, then load the incoming ASID into `satp`. No fence (see the invariant above).
/// Returns the ASID the CSR holds afterwards, so the caller can compare it with what it meant to load.
#[allow(unsafe_code)]
pub fn user_switch(slot: usize, entry: u64, asid: u16) -> u16 {
    let h = hart();
    // PLANT (`plant_user_asid_zero`, proofs only): every task is loaded under ASID 0, as a kernel that never used ASIDs would.
    let asid = if cfg!(feature = "plant_user_asid_zero") { 0 } else { asid };
    // SAFETY: this hart's own level-1 table, live in this hart's MMU; the entry is stored, then `satp` is written (the compiler keeps the order: the asm is not `nomem`).
    unsafe {
        core::ptr::write_volatile(core::ptr::addr_of_mut!((*core::ptr::addr_of_mut!(L1_H))[h].0[slot.min(511)]), entry);
        asm!("csrw satp, {s}", s = in(reg) satp_for(h, asid), options(nostack));
    }
    // PLANT (`plant_switch_global_fence`, proofs only): the switch flushes the whole TLB, as the single-ASID kernel did.
    if cfg!(feature = "plant_switch_global_fence") {
        fence_global();
    }
    ((csrr_satp() >> 44) & 0xFFFF) as u16
}

/// Leave the user layer on this hart: the slot goes back to the kernel's own megapage, `satp` back to ASID 0, and the TLB is flushed.
pub fn user_leave(slot: usize, entry: u64) {
    l1_set(slot, entry);
    #[allow(unsafe_code)]
    // SAFETY: writes the same root with ASID 0.
    unsafe {
        asm!("csrw satp, {s}", s = in(reg) satp_for(hart(), 0), options(nostack));
    }
    fence_global();
}

/// Replace one level-1 entry (a 2 MiB slot of the RAM map) of THIS hart's table and flush the TLB.
#[allow(unsafe_code)]
pub fn l1_set(index: usize, entry: u64) {
    // SAFETY: this hart's own level-1 table, live in its MMU; the entry is written, then published with the fence the spec requires after a table update.
    unsafe {
        core::ptr::write_volatile(core::ptr::addr_of_mut!((*core::ptr::addr_of_mut!(L1_H))[hart()].0[index.min(511)]), entry);
    }
    fence_global();
}

// ───────────────────────────── the ASID probes ─────────────────────────────

static mut PROBE_L0: Table = Table([0; 512]);
/// The level-1 slot and virtual address the ASID probes map their one page at (VA 0x8E20_0000; the slot is the next one after the user region's).
pub const ASID_PROBE_SLOT: usize = 113;
pub const ASID_PROBE_VA: u64 = RAM_BASE + (ASID_PROBE_SLOT as u64) * PAGE_2M;
/// The two physical pages the probe's single mapping points at, before and after it is retargeted (inside kernel RAM, between the task pages and the sentinel).
pub const PROBE_OLD_PA: u64 = 0x8F40_0000;
pub const PROBE_NEW_PA: u64 = 0x8F40_1000;
pub const PROBE_OLD_VAL: u64 = 0x01D0_01D0_A51D_0001;
pub const PROBE_NEW_VAL: u64 = 0x0E70_0E70_A51D_0002;

fn probe_l0() -> &'static mut Table {
    #[allow(unsafe_code)]
    // SAFETY: the probe table is written by the boot hart only, between the barriers of the probe protocol (smp.rs); other harts only walk it.
    unsafe {
        &mut *core::ptr::addr_of_mut!(PROBE_L0)
    }
}

/// Boot hart: fill the two pages and aim the probe's mapping at the OLD one.
#[allow(unsafe_code)]
pub fn asid_probe_setup() {
    // SAFETY: two words of kernel RAM inside the identity map, owned by this probe.
    unsafe {
        core::ptr::write_volatile(PROBE_OLD_PA as *mut u64, PROBE_OLD_VAL);
        core::ptr::write_volatile(PROBE_NEW_PA as *mut u64, PROBE_NEW_VAL);
    }
    if let Ok(e) = leaf_pte(PROBE_OLD_PA, Perms::KERN_RW, PAGE_4K) {
        probe_l0().0[0] = e;
    }
}

/// Boot hart: aim the probe's mapping at the NEW page. A plain store to a shared table: NO fence, so any hart that cached the old translation still holds it.
pub fn asid_probe_retarget() {
    if let Ok(e) = leaf_pte(PROBE_NEW_PA, Perms::KERN_RW, PAGE_4K) {
        probe_l0().0[0] = e;
    }
    #[allow(unsafe_code)]
    // SAFETY: a full fence publishes the table store to the other harts' walkers.
    unsafe {
        asm!("fence rw, rw", options(nostack));
    }
}

/// Any hart: map the probe page in this hart's own level-1 slot, run under `asid` (one global fence to start clean), and read the word the mapping gives.
pub fn asid_probe_enter(asid: u16) -> u64 {
    let h = hart();
    if let Ok(t) = table_pte(core::ptr::addr_of!(PROBE_L0) as u64) {
        #[allow(unsafe_code)]
        // SAFETY: this hart's own level-1 table; the slot is restored by `asid_probe_leave`.
        unsafe {
            core::ptr::write_volatile(core::ptr::addr_of_mut!((*core::ptr::addr_of_mut!(L1_H))[h].0[ASID_PROBE_SLOT]), t);
            asm!("csrw satp, {s}", s = in(reg) satp_for(h, asid), options(nostack));
        }
    }
    fence_global();
    asid_probe_read()
}

/// Read the word at the probe's virtual address under whatever the TLB holds (a cached translation is used without a walk).
#[allow(unsafe_code)]
pub fn asid_probe_read() -> u64 {
    // SAFETY: the probe slot maps one readable kernel page at this address while a probe is entered.
    unsafe { core::ptr::read_volatile(ASID_PROBE_VA as *const u64) }
}

/// Any hart: put the slot back to the kernel's own megapage and `satp` to ASID 0.
pub fn asid_probe_leave() {
    if let Ok(e) = leaf_pte(ASID_PROBE_VA, Perms::KERN_RW, PAGE_2M) {
        user_leave(ASID_PROBE_SLOT, e);
    }
}

/// What the machine's TLB does with ASIDs, MEASURED (not assumed): fill an entry under ASID 1, retarget the mapping without a fence, then (a) switch to ASID 2 and back, (b) run
/// `sfence.vma x0, 2`. Returns (the entry survived the ASID switch, the entry survived a fence of ANOTHER asid). On silicon with ASID-tagged TLBs both may be true (a TLB may also drop entries at will);
/// QEMU TCG flushes on both, so both are false there. A report, not a pass/fail check.
pub fn tlb_model() -> (bool, bool) {
    let h = hart();
    asid_probe_setup();
    let fill = asid_probe_enter(1);
    asid_probe_retarget();
    // (a) switch away and back without any fence
    #[allow(unsafe_code)]
    // SAFETY: satp rewritten with the same root, two different tags.
    unsafe {
        asm!("csrw satp, {s}", s = in(reg) satp_for(h, 2), options(nostack));
        asm!("csrw satp, {s}", s = in(reg) satp_for(h, 1), options(nostack));
    }
    let after_switch = asid_probe_read();
    let survived_switch = fill == PROBE_OLD_VAL && after_switch == PROBE_OLD_VAL;
    // (b) refill, retarget, fence ANOTHER asid
    asid_probe_setup();
    fence_global();
    let _ = asid_probe_read();
    asid_probe_retarget();
    fence_asid(2);
    let after_foreign_fence = asid_probe_read();
    let survived_foreign = after_foreign_fence == PROBE_OLD_VAL;
    asid_probe_leave();
    (survived_switch, survived_foreign)
}

/// F25d (f): PMP, said exactly. The physical-memory-protection CSRs (`pmpcfg`, `pmpaddr`) are MACHINE-mode registers: no S-mode kernel can read or write them, and SYNTHYRION runs in S-mode under
/// OpenSBI, which configures PMP to protect its own memory. What SYNTHYRION CAN do, and now does, is VERIFY THE EFFECT: map OpenSBI's first megapage read-only for the length of one probe,
/// load from its first word, and require a load ACCESS fault (scause 5, a PMP denial) rather than a page fault or a value. The mapping is removed again at once: in steady state the
/// kernel maps nothing of OpenSBI. PLANT (`plant_pmp_probe_wrong`): the probe aims at an ordinary mapped RAM page instead, so no fault arrives and the check must go RED.
pub fn probe_firmware_load() -> Option<Rec> {
    let addr = if cfg!(feature = "plant_pmp_probe_wrong") { PAGE_RW } else { RAM_BASE };
    let Ok(e) = leaf_pte(RAM_BASE, Perms::KERN_RO, PAGE_2M) else { return None };
    l1_set(0, e);
    arm(true);
    let _ = probe_read(addr);
    arm(false);
    let r = take();
    l1_set(0, 0);
    r
}

/// Order instruction fetches after stores (code written, then called).
#[allow(unsafe_code)]
pub fn fence_i() {
    // SAFETY: fence.i has no memory effect the compiler tracks.
    unsafe {
        asm!("fence.i", options(nostack));
    }
}

// ───────────────────────────── armed fault probes ─────────────────────────────

static ARMED: AtomicBool = AtomicBool::new(false);
static HAVE: AtomicBool = AtomicBool::new(false);
static F_SCAUSE: AtomicU64 = AtomicU64::new(0);
static F_ADDR: AtomicU64 = AtomicU64::new(0);
static F_IP: AtomicU64 = AtomicU64::new(0);

/// One recorded fault.
#[derive(Clone, Copy, Debug)]
pub struct Rec {
    pub fault: MemFault,
    pub addr: u64,
    pub ip: u64,
}

/// Arm (true) or disarm (false) the probe: while armed, a memory fault is recorded and execution resumes past it; disarmed, it is a kernel bug.
pub fn arm(on: bool) {
    ARMED.store(on, Ordering::SeqCst);
}

/// The trap hook: returns `Some(new sepc)` when the fault was an armed probe (recorded), `None` when the trap is not ours to absorb.
pub fn on_fault(scause: u64, stval: u64, sepc: u64, ra: u64) -> Option<u64> {
    let m = mem_fault(scause)?;
    if !ARMED.load(Ordering::SeqCst) {
        return None;
    }
    F_SCAUSE.store(scause, Ordering::SeqCst);
    F_ADDR.store(stval, Ordering::SeqCst);
    F_IP.store(sepc, Ordering::SeqCst);
    HAVE.store(true, Ordering::SeqCst);
    // a data fault resumes at the next instruction; an instruction fault resumes where the (indirect) call returns to
    Some(if m.access == Access::Exec { ra } else { sepc + crate::insn_len(sepc) })
}

/// Take the recorded fault, if any.
pub fn take() -> Option<Rec> {
    if !HAVE.swap(false, Ordering::SeqCst) {
        return None;
    }
    let fault = mem_fault(F_SCAUSE.load(Ordering::SeqCst))?;
    Some(Rec { fault, addr: F_ADDR.load(Ordering::SeqCst), ip: F_IP.load(Ordering::SeqCst) })
}

// ───────────────────────────── the probes themselves ─────────────────────────────

/// Store a word through a raw address (the probe instruction; the fault, if any, is taken HERE).
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_write(addr: u64, v: u32) {
    // SAFETY: deliberately an access the page tables may refuse; with a probe armed the trap hook absorbs the fault and resumes after this store. An unarmed fault halts.
    unsafe { core::ptr::write_volatile(addr as *mut u32, v) }
}

/// Load a word through a raw address.
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_read(addr: u64) -> u32 {
    // SAFETY: as `probe_write`.
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

/// Call the code at `addr` (an indirect call, so the return-address register holds the resume point).
#[allow(unsafe_code)]
#[inline(never)]
pub fn probe_call(addr: u64) {
    // SAFETY: deliberately a fetch the page tables may refuse; the hook absorbs the instruction page fault and resumes at the return address.
    unsafe {
        let f: extern "C" fn() = core::mem::transmute::<usize, extern "C" fn()>(addr as usize);
        f();
    }
}
