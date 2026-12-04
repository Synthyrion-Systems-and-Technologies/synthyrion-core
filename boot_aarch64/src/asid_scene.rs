// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21-G1 scene: AArch64 ASIDs and TLB invalidation on real translation tables (EL1).** Two translation trees map the whole machine identically (`mmu::clone_tree`) and differ in ONE 4 KiB page, the
//! same virtual address `SCENE_VA`: space A maps it to frame A, space B to frame B. Each space gets an ASID from `synthyrion_vmm::armasid` and is entered by writing `TTBR0_EL1` with the ASID in 63:48
//! (TCR_EL1.A1 = 0, TCR_EL1.AS = 0: 8-bit ASIDs). The scene
//!   1. enters A: the pool says `TLBI ASIDE1IS` (a fresh identifier), executed; a load of `SCENE_VA` returns A's word;
//!   2. enters B: a different ASID, executed; the same load returns B's word;
//!   3. enters A again: the pool says NO TLBI (the ASID is live), none is executed, and the load returns A's word;
//!   4. REMAPS the page in A to frame C and asks the pool for the invalidation: `TLBI VAE1IS` for (A's ASID, `SCENE_VA`) with the operand from `armasid`, executed; the load returns C's word;
//!   5. enters B once more: still B's word (the remap of A did not touch B).
//!
//! PLANTS (cargo features of this image, proofs only): `plant_asid_skip_tlbi` (step 4's invalidation is not executed: the load returns A's stale word), `plant_arm_tlbi_va_unshifted` (the operand's
//! address field is the unshifted VA, so a different page is invalidated: stale), `plant_arm_ttbr_asid_low` (the ASID is placed at bit 32 of the register: the scene's own read-back of
//! `TTBR0_EL1[63:48]` convicts it).
//!
//! **EVIDENCE STRENGTH, stated at the mechanism's granularity.** QEMU TCG (a VM, not silicon). TCG implements the TLBI instructions and a software TLB that does hold a stale entry after a table store
//! (so step 4's stale read is real and the first two plants are convicted by it). It does NOT keep translations of two ASIDs alive side by side: its `TTBR0_EL1` write flushes the regime when the ASID
//! field changes, and its `TLBI VAE1IS` ignores the ASID field. So step 3 shows the kernel's DECISION (no invalidation ordered for a live ASID) and the correctness of the loads, not that a hardware TLB
//! kept A's entry across B; a wrong ASID in a TLBI operand is covered by the host model (`armasid` tests decode the operand) and is invisible here. Silicon is a test server-window item.
use crate::{check, mmu::Table, put_hex, puts};
use synthyrion_a64::{page_desc_l3, table_desc};
use synthyrion_hal::armtlb_hw;
use synthyrion_vmm::armasid::{self, IdWidth, TlbOp};
use synthyrion_vmm::asid::SpaceAsid;
use core::arch::asm;

/// The virtual address both spaces use for their one differing page: the first page of the 2 MiB RAM block at 0x4A00_0000 (L2 index 80; nothing else of the image lives there).
pub const SCENE_VA: u64 = 0x4A00_0000;
const L2_INDEX: usize = ((SCENE_VA - 0x4000_0000) / 0x20_0000) as usize;
const FRAME_A: u64 = 0x4B00_0000;
const FRAME_B: u64 = 0x4B00_1000;
const FRAME_C: u64 = 0x4B00_2000;
const WORD_A: u32 = 0xAAAA_0001;
const WORD_B: u32 = 0xBBBB_0002;
const WORD_C: u32 = 0xCCCC_0003;

static mut A_L0: Table = Table([0; 512]);
static mut A_L1: Table = Table([0; 512]);
static mut A_L2: Table = Table([0; 512]);
static mut A_L3: Table = Table([0; 512]);
static mut B_L0: Table = Table([0; 512]);
static mut B_L1: Table = Table([0; 512]);
static mut B_L2: Table = Table([0; 512]);
static mut B_L3: Table = Table([0; 512]);

#[allow(unsafe_code)]
fn read_ttbr0() -> u64 {
    let v: u64;
    // SAFETY: reading a system register has no side effects.
    unsafe { asm!("mrs {v}, ttbr0_el1", v = out(reg) v, options(nomem, nostack, preserves_flags)) }
    v
}

#[allow(unsafe_code)]
fn load_va() -> u32 {
    // SAFETY: `SCENE_VA` is mapped read-write (kernel, no-execute) in every tree this scene enters.
    unsafe { core::ptr::read_volatile(SCENE_VA as *const u32) }
}

#[allow(unsafe_code)]
fn store_frame(pa: u64, v: u32) {
    // SAFETY: the three frames are RAM of the identity-mapped 2 MiB block at 0x4B00_0000, read-write in the live tables; nothing else of the image uses that block.
    unsafe { core::ptr::write_volatile(pa as *mut u32, v) }
}

/// A leaf table of 512 identity pages for the block at `SCENE_VA`, except page 0 which maps `frame`.
#[allow(unsafe_code)]
fn fill_l3(l3: *mut Table, frame: u64) -> bool {
    let Some(a) = synthyrion_a64::abort::normal(false, true, false) else { return false };
    for j in 0..512usize {
        let pa = if j == 0 { frame } else { SCENE_VA + (j as u64) * 0x1000 };
        let Ok(d) = page_desc_l3(pa, a) else { return false };
        // SAFETY: `l3` is one of this module's own statics, not live in any MMU yet.
        unsafe { (*l3).0[j] = d };
    }
    true
}

/// Enter a space: run the invalidation the pool ordered (if any), then write `TTBR0_EL1`.
fn enter(sw: &armasid::ArmSwitch) {
    if let Some(op) = sw.tlbi {
        armtlb_hw::tlbi(op);
    }
    armtlb_hw::write_ttbr0_el1(sw.ttbr);
}

/// Run the scene (EL1 only; the caller checks). Reports through `check`.
#[allow(unsafe_code)]
pub fn run(fails: &mut u32) {
    let id_mmfr0: u64 = {
        let v: u64;
        // SAFETY: reading an ID register has no side effects.
        unsafe { asm!("mrs {v}, id_aa64mmfr0_el1", v = out(reg) v, options(nomem, nostack, preserves_flags)) }
        v
    };
    let cpu_width = armasid::asid_width(id_mmfr0);
    puts("A64-ASID cpu ASIDBits=");
    match cpu_width {
        Ok(IdWidth::Bits8) => puts("8"),
        Ok(IdWidth::Bits16) => puts("16"),
        Err(_) => puts("reserved"),
    }
    puts("\n");
    check("A64-TEST asid-width-read-from-ID_AA64MMFR0_EL1-is-defined", cpu_width.is_ok(), fails);
    // TCR_EL1.AS is 0 in this image: the hardware uses 8 ASID bits whatever the CPU implements, so the scene's pool is 8-bit.
    let width = IdWidth::Bits8;

    let (a0, a1, a2, a3, b0, b1, b2, b3);
    // Taking the raw address of a `static mut` is safe (no reference to it is formed), so no `unsafe` block here (rustc `unused_unsafe`, 1.96). Single core; these statics are only touched by this
    // scene, before the trees are entered; the dereferences below stay inside their own SAFETY-commented `unsafe` blocks.
    a0 = core::ptr::addr_of_mut!(A_L0);
    a1 = core::ptr::addr_of_mut!(A_L1);
    a2 = core::ptr::addr_of_mut!(A_L2);
    a3 = core::ptr::addr_of_mut!(A_L3);
    b0 = core::ptr::addr_of_mut!(B_L0);
    b1 = core::ptr::addr_of_mut!(B_L1);
    b2 = core::ptr::addr_of_mut!(B_L2);
    b3 = core::ptr::addr_of_mut!(B_L3);
    // SAFETY: as above; the references live only for these calls and the trees are not live yet.
    let built = unsafe { crate::mmu::clone_tree(&mut *a0, &mut *a1, &mut *a2) && crate::mmu::clone_tree(&mut *b0, &mut *b1, &mut *b2) && fill_l3(a3, FRAME_A) && fill_l3(b3, FRAME_B) };
    let (Ok(da), Ok(db)) = (table_desc(a3 as u64), table_desc(b3 as u64)) else {
        check("A64-TEST asid-scene-trees-built", false, fails);
        return;
    };
    // SAFETY: the L2 copies are not live yet.
    unsafe {
        (*a2).0[L2_INDEX] = da;
        (*b2).0[L2_INDEX] = db;
    }
    check("A64-TEST asid-scene-trees-built", built, fails);
    if !built {
        return;
    }
    store_frame(FRAME_A, WORD_A);
    store_frame(FRAME_B, WORD_B);
    store_frame(FRAME_C, WORD_C);
    // the table stores and the frames must be in memory before a tree is entered
    crate::mmu::clean_range(a0 as u64, 4096);
    crate::mmu::clean_range(a1 as u64, 4096);
    crate::mmu::clean_range(a2 as u64, 4096);
    crate::mmu::clean_range(a3 as u64, 4096);
    crate::mmu::clean_range(b0 as u64, 4096);
    crate::mmu::clean_range(b1 as u64, 4096);
    crate::mmu::clean_range(b2 as u64, 4096);
    crate::mmu::clean_range(b3 as u64, 4096);
    crate::mmu::clean_range(FRAME_A, 0x3000);

    let orig = read_ttbr0();
    let (root_a, root_b) = (a0 as u64, b0 as u64);
    let mut pool = armasid::pool_for(width);
    let (mut sa, mut sb) = (SpaceAsid::default(), SpaceAsid::default());

    // 1. enter A
    let Ok(sw_a) = armasid::switch(&mut pool, &mut sa, root_a, width) else {
        check("A64-TEST asid-switch-decided", false, fails);
        return;
    };
    check("A64-TEST asid-first-entry-of-a-space-orders-tlbi-aside1is", sw_a.tlbi == Some(TlbOp::AsidE1Is { asid: sa.asid }) && sa.asid != 0, fails);
    // the register value is checked BEFORE it is written: a value with a wrong base would fault the very next fetch and the image would halt without naming the cause
    let value_ok = sw_a.ttbr >> 48 == u64::from(sa.asid) && sw_a.ttbr & 0x0000_FFFF_FFFF_F000 == root_a;
    check("A64-TEST asid-ttbr0-value-carries-the-asid-in-63-48-and-the-base-in-47-12", value_ok, fails);
    if !value_ok {
        return;
    }
    enter(&sw_a);
    let back = read_ttbr0();
    check("A64-TEST asid-ttbr0-read-back-carries-the-asid-in-63-48", back >> 48 == u64::from(sa.asid) && back & 0x0000_FFFF_FFFF_F000 == root_a, fails);
    check("A64-TEST asid-space-a-reads-its-own-frame", load_va() == WORD_A, fails);

    // 2. enter B
    let Ok(sw_b) = armasid::switch(&mut pool, &mut sb, root_b, width) else {
        armtlb_hw::write_ttbr0_el1(orig);
        return;
    };
    check("A64-TEST asid-spaces-have-different-asids", sa.asid != sb.asid && sb.asid != 0, fails);
    enter(&sw_b);
    check("A64-TEST asid-space-b-reads-its-own-frame-at-the-same-va", load_va() == WORD_B, fails);

    // 3. back to A: the ASID is live, no invalidation is ordered
    let Ok(sw_a2) = armasid::switch(&mut pool, &mut sa, root_a, width) else {
        armtlb_hw::write_ttbr0_el1(orig);
        return;
    };
    check("A64-TEST asid-live-space-switch-orders-no-tlbi", sw_a2.tlbi.is_none(), fails);
    enter(&sw_a2);
    check("A64-TEST asid-space-a-again-reads-its-own-frame", load_va() == WORD_A, fails);

    // 4. remap in A, invalidate the page by (ASID, VA)
    if let (Some(attrs), true) = (synthyrion_a64::abort::normal(false, true, false), true) {
        if let Ok(newd) = page_desc_l3(FRAME_C, attrs) {
            // SAFETY: `A_L3` is live in the MMU as space A's leaf table; a descriptor store, cleaned, then the barriers + TLBI of `armtlb_hw::tlbi` is the Arm ARM sequence for changing a page whose old and new frames are both RW kernel data.
            unsafe { (*a3).0[0] = newd };
            crate::mmu::clean_range(a3 as u64, 4096);
        }
    }
    let op = armasid::unmap_op(&pool, &sa, SCENE_VA);
    check("A64-TEST asid-remap-in-a-live-space-orders-tlbi-vae1is", op == Some(TlbOp::VaE1Is { asid: sa.asid, va: SCENE_VA }), fails);
    puts("A64-ASID remap operand=");
    put_hex(op.map(|o| o.operand()).unwrap_or(0));
    puts("\n");
    #[cfg(not(feature = "plant_asid_skip_tlbi"))]
    if let Some(op) = op {
        armtlb_hw::tlbi(op);
    }
    check("A64-TEST asid-remap-then-tlbi-vae1is-reads-the-new-frame", load_va() == WORD_C, fails);

    // 5. B is untouched
    if let Ok(sw_b2) = armasid::switch(&mut pool, &mut sb, root_b, width) {
        enter(&sw_b2);
        check("A64-TEST asid-other-space-unchanged-by-the-remap", load_va() == WORD_B, fails);
    }

    // back to the live tree (ASID 0) and drop everything the scene cached
    armtlb_hw::write_ttbr0_el1(orig);
    armtlb_hw::tlbi(TlbOp::VmallE1Is);
    check("A64-TEST asid-scene-restored-the-live-tree", read_ttbr0() == orig, fails);
}
