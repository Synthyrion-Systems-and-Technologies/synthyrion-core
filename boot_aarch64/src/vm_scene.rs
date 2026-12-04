// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22b / F22c (ARM) scene: AN EL1 GUEST UNDER THE KERNEL AT EL2 -- stage-2 translation from a capability object, and a virtual interrupt injected by capability.**
//!
//! What runs (QEMU `virt,virtualization=on`, GICv2, EL2 only -- at EL1 the scene is skipped BY NAME):
//!   * the scene's own `microkernel::Kernel`, the hypervisor authority, ONE stage-2 space made by `retype_ept_on(.., Backend::Arm)` out of a root untyped region, six retyped frames
//!     (code, data, read-only data, a page left unmapped, the GIC virtual CPU interface, a frame declared protected) and an ARM VCPU object made by `retype` and bound to a task;
//!   * the guest's address space is exactly the frames `ept_map` was given a capability for. The HARDWARE stage-2 tables (`hypervisor::stage2`, `VTCR_EL2` / `VTTBR_EL2`) are built
//!     from the kernel's model of that space and rebuilt whenever the VMM changes it;
//!   * the guest (EL1, stage-1 MMU off) reads and writes its RW page, reads the RO page, WRITES the RO page (a stage-2 PERMISSION fault: the VMM refuses, skips the instruction, the frame
//!     stays unchanged), touches the unmapped page (a stage-2 TRANSLATION fault: the VMM maps a frame it holds a capability for, the SAME instruction is retried), enables its virtual
//!     CPU interface (`GICV` is mapped through stage 2 onto the physical virtual-CPU-interface page), unmasks IRQ and waits: with nothing injected NOTHING arrives; the VMM then injects
//!     INTID 42 BY CAPABILITY (`vcpu_inject_virq`, the kernel's pending set, `vcpu_virq_take`, a GICH list register), the guest takes the virtual IRQ, acknowledges it through `GICV_IAR`
//!     and ends it through `GICV_EOIR`; two interrupts injected together (45 at a higher priority than 77) arrive in priority order;
//!   * every guest exit goes through `Kernel::vcpu_exited_arm` and, when it is a fault message, to the VMM's `receive` / `reply`;
//!   * the refusals: a read-only VCPU capability cannot inject, an SGI INTID cannot be injected, an execute-only page is refused on an ARM space, a protected frame cannot be mapped;
//!   * finally the root untyped region is revoked: the space, its mappings and the VCPU die with it.
//!
//! EVIDENCE STRENGTH: QEMU TCG, a VM. Not silicon. TCG does not model caches, so no cache maintenance is exercised for the guest's code page or for the data the host reads back; a real
//! board needs the unify / clean sequences of `cache_scene` around both. One VCPU on one core: the EL1 system registers are not saved and restored per guest (a second guest would need it).
//! The GICV page is mapped through a retyped frame the scene redirects to the device address; a device-untyped retype is not built. The guest's registers x15..x30 are not in the kernel's
//! register file (it holds x0..x14, ELR, SP_EL1, SPSR); the rest is this file's context.
//!
//! PLANTS (cargo features of this image, proofs only): `plant_s2_hw_ro_writable` (the hardware leaf of the read-only page is made writable), `plant_s2_no_lr_write` (the VMM takes the
//! interrupt from the kernel and never writes the list register), `plant_s2_gich_off` (`GICH_HCR.En` stays clear), `plant_hv_virq_noauth` and `plant_hv_arm_anyperm` (the kernel's own
//! plants, enabled in this image: the refusal checks go RED).
use crate::{check, put_dec, put_hex, puts};
use alloc::vec::Vec;
use synthyrion_caps::Rights;
use core::arch::asm;
use hypervisor::stage2::VTCR_EL2_VALUE;
use hypervisor::vgic::{assign_lrs, lr_count, BATCH_CAP, GICH_ELRSR0, GICH_HCR, GICH_HCR_EN, GICH_LR0, GICH_VTR};
use hypervisor::Perms;
use microkernel::{Backend, ExitDisposition, HvError, Kernel, Received, RetypeKind, RevokeStep, VcpuPoll, VcpuRegs, VcpuState};

// ── the QEMU `virt` addresses (hw/arm/virt.c): GIC distributor 0x0800_0000, CPU interface 0x0801_0000, hypervisor control (GICH) 0x0803_0000, virtual CPU interface (GICV) 0x0804_0000 ──
const GICH_BASE: usize = 0x0803_0000;
const GICV_PHYS: u64 = 0x0804_0000;

// ── the guest's intermediate-physical layout ──
const GPA_CODE: u64 = 0x4000_0000;
const GPA_DATA: u64 = 0x4000_1000;
const GPA_RO: u64 = 0x4000_2000;
const GPA_LATE: u64 = 0x4000_3000;
/// Where the guest sees its GIC CPU interface (the address a guest written for QEMU `virt` expects).
const GPA_GICV: u64 = 0x0801_0000;
const GPA_EXEC_ONLY: u64 = 0x4010_0000;

const MAGIC: u32 = 0xA5A5_5A5A;
const RO_SENTINEL: u32 = 0x524F_5321;
const INTID_A: u32 = 42;
const INTID_HI: u32 = 45;
const INTID_LO: u32 = 77;

/// The guest's saved context (layout fixed by the assembly below): x0..x30, SP_EL1, ELR_EL2, SPSR_EL2.
#[repr(C)]
struct GuestCtx {
    x: [u64; 31],
    sp_el1: u64,
    elr: u64,
    spsr: u64,
}

/// What the exit path records: ESR_EL2, FAR_EL2, HPFAR_EL2 and the vector kind (0 sync, 1 IRQ, 2 FIQ, 3 SError).
#[repr(C)]
struct ExitRec {
    esr: u64,
    far: u64,
    hpfar: u64,
    kind: u64,
}

#[repr(C, align(4096))]
struct Pg([u8; 4096]);
const ZPG: Pg = Pg([0; 4096]);
/// HEAP-1 E4b (ARM): each scene's kernel is built over REAL memory (its own static, below): the guest's frames, the stage-2 root and every table are frames the kernel retypes, and the CPU walks
/// those very words (`VTTBR_EL2` = `Kernel::ept_table_pointer`). No hardware table is built from a model any more.
const KFRAMES: usize = 200 + microkernel::EPOCH_TABLE_FRAMES; // EPOCHS-WIRE-1: the kernel reserves the epoch table's frames too (was 200)
/// HEAPROW-INBOX-1c: the tasks each scene makes before the hand-off (its own measured count): the VMM and the guest task (scene 1), the VMM and one guest task per guest (two guests), the VMM and one guest (timer, blocks, maint).
pub(crate) const VM1_BOOT_TASKS: usize = 2;
pub(crate) const VM2_BOOT_TASKS: usize = 3;
pub(crate) const VM3_BOOT_TASKS: usize = 2;
pub(crate) const VM4_BOOT_TASKS: usize = 2;
pub(crate) const VM5_BOOT_TASKS: usize = 2;
/// A scene's region: the frames the scene uses plus the boot-task reserve the kernel carves from the same region.
const fn region_frames(scene_frames: usize, boot_tasks: usize) -> usize {
    scene_frames + microkernel::boot_reserve_frames(boot_tasks)
}
const KFRAMES1: usize = region_frames(KFRAMES, VM1_BOOT_TASKS);
const KFRAMES2: usize = region_frames(KFRAMES, VM2_BOOT_TASKS);
const KFRAMES3: usize = region_frames(KFRAMES, VM3_BOOT_TASKS);
const KFRAMES5: usize = region_frames(KFRAMES, VM5_BOOT_TASKS);
#[allow(unsafe_code)]
static mut KMEM1: [Pg; KFRAMES1] = [ZPG; KFRAMES1];
#[allow(unsafe_code)]
static mut KMEM2: [Pg; KFRAMES2] = [ZPG; KFRAMES2];
#[allow(unsafe_code)]
static mut KMEM3: [Pg; KFRAMES3] = [ZPG; KFRAMES3];
#[allow(unsafe_code)]
static mut KMEM5: [Pg; KFRAMES5] = [ZPG; KFRAMES5];
/// The block scene's memory: 2 MiB aligned (a 2 MiB frame is naturally aligned in the REAL address, which holds when the region's start is), room for two 2 MiB frames, the alignment padding and the tables.
const KBIG_FRAMES: usize = 1800 + microkernel::EPOCH_TABLE_FRAMES + microkernel::boot_reserve_frames(VM4_BOOT_TASKS); // EPOCHS-WIRE-1 (was 1800 + the reserve)
#[repr(C, align(2097152))]
struct KBig([u8; KBIG_FRAMES * 4096]);
#[allow(unsafe_code)]
static mut KMEM4: KBig = KBig([0; KBIG_FRAMES * 4096]);

/// The window the kernel keeps object state through: the scene's kernel memory, identity-mapped at EL2. Every access is bounds-checked against the span.
struct RealMem {
    lo: u64,
    hi: u64,
}

impl microkernel::PhysMem for RealMem {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa & 7 != 0 || pa < self.lo || pa.checked_add(8).is_none_or(|e| e > self.hi) {
            return None;
        }
        // SAFETY: `pa` is 8-aligned and inside the scene's kernel memory (checked above), identity-mapped at EL2.
        #[allow(unsafe_code)]
        Some(unsafe { core::ptr::read_volatile(pa as *const u64) })
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        if pa < self.lo || pa.checked_add(out.len() as u64).is_none_or(|e| e > self.hi) {
            return false;
        }
        // SAFETY: the range is inside the scene's kernel memory (checked above).
        #[allow(unsafe_code)]
        unsafe {
            core::ptr::copy_nonoverlapping(pa as *const u8, out.as_mut_ptr(), out.len());
        }
        true
    }
    /// EPOCHS-WIRE-1: a STATELESS VIEW of physical memory, so a second view reaches the same words: the capability authority's epoch table is read and written through it (no new `unsafe`: it is a copy of this struct).
    fn sub_window(&self, _lo: u64, _len: u64) -> Option<alloc::boxed::Box<dyn microkernel::PhysMem>> {
        Some(alloc::boxed::Box::new(RealMem { lo: self.lo, hi: self.hi }))
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if pa < self.lo || pa.checked_add(data.len() as u64).is_none_or(|e| e > self.hi) {
            return false;
        }
        // SAFETY: the range is inside the scene's kernel memory (checked above).
        #[allow(unsafe_code)]
        unsafe {
            core::ptr::copy_nonoverlapping(data.as_ptr(), pa as *mut u8, data.len());
        }
        true
    }
}

/// Zero `frames` frames at `base`, build the kernel into `slot` OVER them and attach the window. `None`: the kernel did not take the region (reported by the caller's check).
#[allow(unsafe_code)]
fn real_kernel(slot: &'static mut Option<Kernel>, secret: [u8; 64], base: u64, frames: usize, boot_tasks: usize) -> Option<&'static mut Kernel> {
    // SAFETY: the scene's own static, 4 KiB aligned, nothing else holds a reference; zeroed so a re-run starts clean.
    unsafe { core::ptr::write_bytes(base as *mut u8, 0, frames * 4096) };
    let (k, why) = Kernel::init_in_with_memory_or_model_reserve(slot, secret, &[(base, frames as u64)], &[], boot_tasks);
    if let Some(e) = &why {
        // MODEL-FALLBACK-LOUD-1: a refused layout is named, never a silent model kernel
        puts(microkernel::MODEL_FALLBACK_TAG);
        puts(" vm_scene: ");
        puts(e.reason());
        puts("
");
    }
    if why.is_some() || k.attach_object_memory(alloc::boxed::Box::new(RealMem { lo: base, hi: base + (frames as u64) * 4096 })).is_err() {
        return None;
    }
    Some(k)
}
#[allow(unsafe_code)]
static mut SLOT: Option<Kernel> = None;
/// The two-guest scene's own kernel, guest memory (two pages per guest: code, data), table pages (four per guest), contexts and exit record.
#[allow(unsafe_code)]
static mut SLOT2: Option<Kernel> = None;
#[allow(unsafe_code)]
static mut SLOT4: Option<Kernel> = None;
#[allow(unsafe_code)]
static mut SLOT5: Option<Kernel> = None;
const GPA_BIGA: u64 = 0x4020_0000;
const GPA_BIGB: u64 = 0x4040_0000;
const BIG_BYTES: u64 = 2 << 20;
#[allow(unsafe_code)]
static mut CTX2: [GuestCtx; 2] = [GuestCtx { x: [0; 31], sp_el1: 0, elr: 0, spsr: 0 }, GuestCtx { x: [0; 31], sp_el1: 0, elr: 0, spsr: 0 }];
#[allow(unsafe_code)]
static mut CTX: GuestCtx = GuestCtx { x: [0; 31], sp_el1: 0, elr: 0, spsr: 0 };
#[allow(unsafe_code)]
static mut EXIT: ExitRec = ExitRec { esr: 0, far: 0, hpfar: 0, kind: 0 };

#[allow(unsafe_code)] // the world switch and the guest program can only be written in assembly
mod vm_asm {
    core::arch::global_asm!(
        r#"
    .section .text.vmrun, "ax"
    .global a64_vm_run
// u64 a64_vm_run(GuestCtx *ctx /*x0*/, ExitRec *out /*x1*/): enter the guest at EL1, return the vector kind when it exits.
a64_vm_run:
    sub     sp, sp, #112
    stp     x19, x20, [sp, #0]
    stp     x21, x22, [sp, #16]
    stp     x23, x24, [sp, #32]
    stp     x25, x26, [sp, #48]
    stp     x27, x28, [sp, #64]
    stp     x29, x30, [sp, #80]
    stp     x0, x1, [sp, #96]
    ldr     x2, [x0, #248]
    msr     sp_el1, x2
    ldr     x2, [x0, #256]
    msr     elr_el2, x2
    ldr     x2, [x0, #264]
    msr     spsr_el2, x2
    ldp     x2, x3, [x0, #16]
    ldp     x4, x5, [x0, #32]
    ldp     x6, x7, [x0, #48]
    ldp     x8, x9, [x0, #64]
    ldp     x10, x11, [x0, #80]
    ldp     x12, x13, [x0, #96]
    ldp     x14, x15, [x0, #112]
    ldp     x16, x17, [x0, #128]
    ldp     x18, x19, [x0, #144]
    ldp     x20, x21, [x0, #160]
    ldp     x22, x23, [x0, #176]
    ldp     x24, x25, [x0, #192]
    ldp     x26, x27, [x0, #208]
    ldp     x28, x29, [x0, #224]
    ldr     x30, [x0, #240]
    ldr     x1, [x0, #8]
    ldr     x0, [x0, #0]
    eret

    .macro FWD off
    .balign 0x80
    b       a64_vectors + \off
    .endm

    .balign 2048
    .global a64_vm_vectors
a64_vm_vectors:
    FWD 0x000
    FWD 0x080
    FWD 0x100
    FWD 0x180
    FWD 0x200
    FWD 0x280
    FWD 0x300
    FWD 0x380
    // lower EL, AArch64: sync, IRQ, FIQ, SError
    .balign 0x80
    stp     x0, x1, [sp, #-16]!
    mov     x1, #0
    b       a64_vm_exit
    .balign 0x80
    stp     x0, x1, [sp, #-16]!
    mov     x1, #1
    b       a64_vm_exit
    .balign 0x80
    stp     x0, x1, [sp, #-16]!
    mov     x1, #2
    b       a64_vm_exit
    .balign 0x80
    stp     x0, x1, [sp, #-16]!
    mov     x1, #3
    b       a64_vm_exit
    FWD 0x600
    FWD 0x680
    FWD 0x700
    FWD 0x780

    .balign 4
a64_vm_exit:
    ldr     x0, [sp, #112]          // ctx: the run frame sits above the 16 bytes just pushed (96 + 16)
    stp     x2, x3, [x0, #16]
    stp     x4, x5, [x0, #32]
    stp     x6, x7, [x0, #48]
    stp     x8, x9, [x0, #64]
    stp     x10, x11, [x0, #80]
    stp     x12, x13, [x0, #96]
    stp     x14, x15, [x0, #112]
    stp     x16, x17, [x0, #128]
    stp     x18, x19, [x0, #144]
    stp     x20, x21, [x0, #160]
    stp     x22, x23, [x0, #176]
    stp     x24, x25, [x0, #192]
    stp     x26, x27, [x0, #208]
    stp     x28, x29, [x0, #224]
    str     x30, [x0, #240]
    ldp     x2, x3, [sp], #16       // the guest's x0, x1
    stp     x2, x3, [x0, #0]
    mrs     x2, sp_el1
    str     x2, [x0, #248]
    mrs     x2, elr_el2
    str     x2, [x0, #256]
    mrs     x2, spsr_el2
    str     x2, [x0, #264]
    ldr     x4, [sp, #104]          // out
    mrs     x2, esr_el2
    str     x2, [x4, #0]
    mrs     x2, far_el2
    str     x2, [x4, #8]
    mrs     x2, hpfar_el2
    str     x2, [x4, #16]
    str     x1, [x4, #24]
    mov     x0, x1
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x24, [sp, #32]
    ldp     x25, x26, [sp, #48]
    ldp     x27, x28, [sp, #64]
    ldp     x29, x30, [sp, #80]
    add     sp, sp, #112
    ret

    // ───────────── the guest program (EL1, stage-1 MMU off, runs at IPA 0x4000_0000; vectors at +0x800) ─────────────
    .macro LI reg, val
    movz    \reg, #(((\val) >> 16) & 0xffff), lsl #16
    movk    \reg, #((\val) & 0xffff)
    .endm

    .section .rodata.vmguest, "a"
    .balign 4096
    .global a64_vm_guest_start
a64_vm_guest_start:
    cbnz    x0, a64_vm_multi        // the two-guest scene starts its guests with x0 = 1 / 2; the single-guest scene starts with x0 = 0
    LI      x0, 0x40000800
    msr     vbar_el1, x0
    isb
    LI      x1, 0x40001f00
    mov     sp, x1
    // 1. the RW page: store, load back
    LI      x2, 0x40001000
    LI      x3, 0xa5a55a5a
    str     w3, [x2]
    ldr     w0, [x2]
    hvc     #1
    // 2. the RO page: read the sentinel
    LI      x2, 0x40002000
    ldr     w0, [x2]
    hvc     #1
    // 3. WRITE the RO page: a stage-2 permission fault; the VMM skips this instruction
    str     w3, [x2]
    ldr     w0, [x2]
    hvc     #1
    // 4. the page nobody mapped: a stage-2 translation fault; the VMM maps it and the SAME store is retried
    LI      x2, 0x40003000
    str     w3, [x2]
    ldr     w0, [x2]
    hvc     #1
    // 5. the virtual CPU interface: enable it, priority mask open
    LI      x2, 0x08010000
    mov     w4, #1
    str     w4, [x2, #0]
    mov     w4, #0xff
    str     w4, [x2, #4]
    hvc     #3
    // 6. IRQs unmasked, nothing injected: wait, the flag must stay 0
    LI      x6, 0x40001000
    msr     daifclr, #2
    LI      x5, 300000
1:  ldr     w0, [x6, #0x100]
    cbnz    w0, 2f
    subs    x5, x5, #1
    b.ne    1b
2:  ldr     w0, [x6, #0x100]
    hvc     #1
    // 7. the VMM injects INTID 42; wait for the handler to set the flag
    hvc     #2
    LI      x5, 3000000
3:  ldr     w0, [x6, #0x100]
    cbnz    w0, 4f
    subs    x5, x5, #1
    b.ne    3b
4:  ldr     w0, [x6, #0x100]
    hvc     #1
    // 8. the VMM injects two at once (45 at a higher priority than 77); wait for three handled in all
    hvc     #4
    LI      x5, 3000000
5:  ldr     w0, [x6, #0x108]
    cmp     w0, #3
    b.ge    6f
    subs    x5, x5, #1
    b.ne    5b
6:  ldr     w0, [x6, #0x208]
    hvc     #1
    ldr     w0, [x6, #0x210]
    hvc     #1
    hvc     #0
7:  wfi
    b       7b

    // ───── the two-guest program (x0 = guest id 1 or 2): write a value of its own into every EL1 register the VMM must keep per guest, yield, and on return check them all ─────
    // value of register k in round r for guest id: (id << 20) | (r << 12) | (k << 4)   (low four bits zero: TTBR0_EL1 bit 0 is CnP, RES0 here)
a64_vm_multi:
    cmp     x0, #3
    b.eq    a64_vm_timer            // the timer scene starts its guest with x0 = 3
    cmp     x0, #4
    b.eq    a64_vm_blocks           // the block scene starts its guest with x0 = 4
    cmp     x0, #5
    b.eq    a64_vm_maint            // the maintenance-interrupt scene starts its guest with x0 = 5
    mov     x9, x0
    lsl     x9, x9, #20             // id << 20
    LI      x1, 0x40001f00
    mov     sp, x1
    mov     x8, #0                  // round
10: lsl     x10, x8, #12
    orr     x5, x9, x10             // (id << 20) | (round << 12)
    // VBAR_EL1: 0x4000_0800 + ((id - 1) << 11), distinct per guest and 2 KiB aligned
    lsr     x12, x9, #20
    sub     x12, x12, #1
    lsl     x12, x12, #11
    LI      x11, 0x40000800
    add     x11, x11, x12
    msr     vbar_el1, x11
    msr     tpidr_el1, x5
    orr     x6, x5, #0x10
    msr     contextidr_el1, x6
    orr     x6, x5, #0x20
    msr     tpidr_el0, x6
    orr     x6, x5, #0x30
    msr     ttbr0_el1, x6
    orr     x6, x5, #0x40
    msr     tpidrro_el0, x6
    mov     x14, #0x50
    orr     x6, x5, x14
    msr     mair_el1, x6
    // SCTLR_EL1: the architectural reset value, plus the alignment-check bit (A, bit 1) for guest 2 only
    LI      x13, 0x00c50838
    lsr     x12, x9, #20
    cmp     x12, #2
    b.ne    11f
    orr     x13, x13, #2
11: msr     sctlr_el1, x13
    isb
    hvc     #5                      // yield: the VMM saves this guest's EL1 state and enters the other guest
    // back: every register must still hold what THIS guest wrote
    mov     x7, #0
    mrs     x2, tpidr_el1
    cmp     x2, x5
    b.eq    12f
    orr     x7, x7, #1
12: mrs     x2, contextidr_el1
    orr     x6, x5, #0x10
    cmp     x2, x6
    b.eq    13f
    orr     x7, x7, #2
13: mrs     x2, tpidr_el0
    orr     x6, x5, #0x20
    cmp     x2, x6
    b.eq    14f
    orr     x7, x7, #4
14: mrs     x2, ttbr0_el1
    orr     x6, x5, #0x30
    cmp     x2, x6
    b.eq    15f
    orr     x7, x7, #8
15: mrs     x2, tpidrro_el0
    orr     x6, x5, #0x40
    cmp     x2, x6
    b.eq    16f
    orr     x7, x7, #16
16: mrs     x2, mair_el1
    mov     x14, #0x50
    orr     x6, x5, x14
    cmp     x2, x6
    b.eq    17f
    orr     x7, x7, #32
17: mrs     x2, vbar_el1
    cmp     x2, x11
    b.eq    18f
    orr     x7, x7, #64
18: mrs     x2, sctlr_el1
    cmp     x2, x13
    b.eq    19f
    orr     x7, x7, #128
19: mov     x0, x7
    hvc     #1                      // report the mismatch mask (0 = every register intact)
    add     x8, x8, #1
    cmp     x8, #3
    b.lt    10b
    hvc     #0
20: wfi
    b       20b

    // ───── the timer program (x0 = 3): arm the VIRTUAL timer three times, take each tick as a virtual interrupt (the IRQ handler below logs the INTID it reads from GICV_IAR) ─────
a64_vm_timer:
    LI      x0, 0x40000800
    msr     vbar_el1, x0
    isb
    LI      x1, 0x40001f00
    mov     sp, x1
    LI      x2, 0x08010000
    mov     w4, #1
    str     w4, [x2, #0]            // GICV_CTLR: enable
    mov     w4, #0xff
    str     w4, [x2, #4]            // GICV_PMR: open
    LI      x6, 0x40001000
    mov     x8, #0                  // round
30: mrs     x5, cntfrq_el0
    lsr     x5, x5, #10             // about 1 ms of ticks
    msr     cntv_tval_el0, x5
    mov     x4, #1
    msr     cntv_ctl_el0, x4        // ENABLE, unmasked
    isb
    msr     daifclr, #2
    LI      x7, 20000000
    add     x9, x8, #1
31: ldr     w0, [x6, #0x108]        // ticks handled so far
    cmp     w0, w9
    b.ge    32f
    subs    x7, x7, #1
    b.ne    31b
32: msr     cntv_ctl_el0, xzr       // the guest disables its timer (this also clears the mask the hypervisor set)
    isb
    add     x8, x8, #1
    cmp     x8, #3
    b.lt    30b
    ldr     w0, [x6, #0x108]
    hvc     #1                      // report: ticks handled
    ldr     w0, [x6, #0x200]
    hvc     #1                      // report: INTID of tick 1
    ldr     w0, [x6, #0x208]
    hvc     #1                      // report: INTID of tick 2
    ldr     w0, [x6, #0x210]
    hvc     #1                      // report: INTID of tick 3
    mrs     x0, cntvct_el0
    hvc     #1                      // report: the guest's virtual count (offset by CNTVOFF_EL2)
    hvc     #0
33: wfi
    b       33b

    // ───── the block program (x0 = 4): a 2 MiB read-write stage-2 block (start, middle, last word), then a 2 MiB READ-ONLY block (read, then a store that takes a level-2 permission fault) ─────
a64_vm_blocks:
    LI      x0, 0x40000800
    msr     vbar_el1, x0
    isb
    LI      x1, 0x40001f00
    mov     sp, x1
    LI      x2, 0x40200000
    LI      x3, 0x11112222
    str     w3, [x2]                // block A, offset 0
    LI      x4, 0x40300000
    LI      x5, 0x33334444
    str     w5, [x4]                // block A, offset 1 MiB
    LI      x6, 0x403ffff8
    LI      x7, 0x55556666
    str     w7, [x6]                // block A, the last word
    ldr     w0, [x2]
    hvc     #1
    ldr     w0, [x4]
    hvc     #1
    ldr     w0, [x6]
    hvc     #1
    LI      x8, 0x40400000
    ldr     w0, [x8]                // block B (read-only), first word
    hvc     #1
    LI      x9, 0x405ffff8
    ldr     w0, [x9]                // block B, last word
    hvc     #1
    str     w3, [x8]                // a store to the read-only block: a stage-2 permission fault at level 2; the VMM skips it
    ldr     w0, [x8]                // still the sentinel
    hvc     #1
    hvc     #0
40: wfi
    b       40b

    // ───── the maintenance program (x0 = 5): enable the virtual CPU interface, unmask IRQs, wait until SIX virtual interrupts were taken (the VMM raised six with only four list registers) ─────
a64_vm_maint:
    LI      x0, 0x40000800
    msr     vbar_el1, x0
    isb
    LI      x1, 0x40001f00
    mov     sp, x1
    LI      x2, 0x08010000
    mov     w4, #1
    str     w4, [x2, #0]            // GICV_CTLR: enable
    mov     w4, #0xff
    str     w4, [x2, #4]            // GICV_PMR: open
    LI      x6, 0x40001000
    msr     daifclr, #2
    LI      x7, 30000000
50: ldr     w0, [x6, #0x108]        // interrupts handled so far
    cmp     w0, #6
    b.ge    51f
    subs    x7, x7, #1
    b.ne    50b
51: ldr     w0, [x6, #0x108]
    hvc     #1                      // report: how many were taken
    ldr     w0, [x6, #0x200]
    hvc     #1                      // INTID 1
    ldr     w0, [x6, #0x208]
    hvc     #1
    ldr     w0, [x6, #0x210]
    hvc     #1
    ldr     w0, [x6, #0x218]
    hvc     #1
    ldr     w0, [x6, #0x220]
    hvc     #1
    ldr     w0, [x6, #0x228]
    hvc     #1                      // INTID 6
    hvc     #0
52: wfi
    b       52b

    // the guest's vectors: 2 KiB aligned from the start of the page; every slot but IRQ-from-current-EL-SPx reports and stops
    .balign 2048
    .global a64_vm_guest_vectors
a64_vm_guest_vectors:
    .rept 5
    .balign 0x80
    hvc     #0xfe
    .endr
    .balign 0x80
    // 0x280: IRQ, current EL with SP_ELx
    sub     sp, sp, #48
    stp     x0, x1, [sp, #0]
    stp     x2, x3, [sp, #16]
    stp     x4, x5, [sp, #32]
    LI      x2, 0x08010000
    ldr     w0, [x2, #0xc]          // GICV_IAR
    mov     w1, #1020
    cmp     w0, w1
    b.hs    8f                      // a spurious INTID: nothing to end
    LI      x3, 0x40001000
    ldr     w1, [x3, #0x108]        // count
    lsl     x4, x1, #3
    add     x4, x4, x3
    str     w0, [x4, #0x200]        // log[count] = INTID
    add     w1, w1, #1
    str     w1, [x3, #0x108]
    str     w0, [x3, #0x100]        // the flag: the last INTID taken
    str     w0, [x2, #0x10]         // GICV_EOIR
8:  ldp     x0, x1, [sp, #0]
    ldp     x2, x3, [sp, #16]
    ldp     x4, x5, [sp, #32]
    add     sp, sp, #48
    eret
    .rept 10
    .balign 0x80
    hvc     #0xfe
    .endr
    .global a64_vm_guest_end
a64_vm_guest_end:
    "#
    );
}

extern "C" {
    fn a64_vm_run(ctx: *mut GuestCtx, out: *mut ExitRec) -> u64;
    static a64_vm_vectors: u8;
    static a64_vm_guest_start: u8;
    static a64_vm_guest_end: u8;
    static a64_vm_guest_vectors: u8;
    static a64_vectors: u8;
}

#[allow(unsafe_code)]
fn msr_hcr(v: u64) {
    // SAFETY: HCR_EL2 is written at EL2 only (the scene runs only there); the value is a documented configuration.
    unsafe { asm!("msr hcr_el2, {}", "isb", in(reg) v, options(nostack)) }
}
#[allow(unsafe_code)]
fn mrs_hcr() -> u64 {
    let v: u64;
    // SAFETY: reading HCR_EL2 at EL2.
    unsafe { asm!("mrs {}, hcr_el2", out(reg) v, options(nomem, nostack)) };
    v
}
#[allow(unsafe_code)]
fn gich_read(off: usize) -> u32 {
    // SAFETY: GICH_BASE is the QEMU virt hypervisor control interface, Device memory in the EL2 identity map; offsets are the documented registers.
    unsafe { core::ptr::read_volatile((GICH_BASE + off) as *const u32) }
}
#[allow(unsafe_code)]
fn gich_write(off: usize, v: u32) {
    // SAFETY: as `gich_read`.
    unsafe { core::ptr::write_volatile((GICH_BASE + off) as *mut u32, v) }
}
#[allow(unsafe_code)]
fn guest_word(real: u64) -> u32 {
    // SAFETY: `real` is inside the scene's kernel memory (the callers pass the real address the kernel named for a frame); the guest is not running when the host reads.
    unsafe { core::ptr::read_volatile(real as *const u32) }
}

/// Point `VTTBR_EL2` at the kernel's own tables of space `ept_id` (VMID `vmid`) and invalidate: the CPU walks the words the kernel keeps. Returns `(VTTBR, block descriptors)`; the block count is read
/// from the leaf WORDS of the two 2 MiB test addresses (bits 1:0 = 01), not from the kernel's bookkeeping.
#[allow(unsafe_code)]
fn activate(k: &Kernel, ept_id: u64, vmid: u8) -> Option<(u64, usize)> {
    let vttbr = k.ept_table_pointer(ept_id, vmid)?;
    // SAFETY: EL2 system registers; the tables are the kernel's own words, written and visible (dsb) before VTTBR_EL2 points at them; the guest is not running.
    unsafe {
        asm!(
            "msr vtcr_el2, {vtcr}",
            "msr vttbr_el2, {vttbr}",
            "dsb ishst",
            "isb",
            "tlbi vmalls12e1is",
            "dsb ish",
            "isb",
            vtcr = in(reg) VTCR_EL2_VALUE,
            vttbr = in(reg) vttbr,
            options(nostack)
        );
    }
    let blocks = [GPA_BIGA, GPA_BIGB].iter().filter(|g| k.ept_leaf_entry_phys(ept_id, **g).is_some_and(|pa| mmio_r64(pa) & 3 == 1)).count();
    Some((vttbr, blocks))
}

/// The tables changed in place (the VMM mapped a page): drop the guest's cached translations.
#[allow(unsafe_code)]
fn s2_flush() {
    // SAFETY: EL2 TLB maintenance, the guest is not running.
    unsafe { asm!("dsb ishst", "tlbi vmalls12e1is", "dsb ish", "isb", options(nostack)) };
}

#[allow(unsafe_code)]
fn mmio_r64(addr: u64) -> u64 {
    // SAFETY: `addr` is a table word inside the scene's kernel memory (the callers pass an address the kernel named).
    unsafe { core::ptr::read_volatile(addr as *const u64) }
}

/// PLANT (`plant_s2_hw_ro_writable`): the WRITE bit (S2AP[1]) is set in the very word the CPU walks for the read-only page -- the kernel's table IS the hardware table now.
#[cfg(feature = "plant_s2_hw_ro_writable")]
#[allow(unsafe_code)]
fn patch_leaf_writable(k: &Kernel, ept_id: u64, ipa: u64) {
    if let Some(pa) = k.ept_leaf_entry_phys(ept_id, ipa) {
        // SAFETY: the leaf word of the guest's page table inside the scene's kernel memory.
        unsafe { core::ptr::write_volatile(pa as *mut u64, core::ptr::read_volatile(pa as *const u64) | hypervisor::stage2::S2AP_WRITE) };
    }
}

/// Everything one run of the guest observed.
struct Run {
    reports: Vec<u32>,
    exits: u32,
    hvc: u32,
    aborts: u32,
    perm_refused: u32,
    late_mapped: bool,
    injected: u32,
    lrs_written: u32,
    unexpected: Option<u64>,
    finished: bool,
}

pub fn run(fails: &mut u32) {
    puts("A64-VM begin: an EL1 guest under the kernel at EL2 (stage-2 space and virtual IRQ injection by capability)\n");
    // SAFETY: single core, boot time; the kernel is built INTO this static (a Kernel is about 51 KB: never a local).
    #[allow(unsafe_code)]
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT) };
    let Some(k) = real_kernel(slot, crate::authority::authority512(b"synt.aarch64.f22.vm.scene.00001"), core::ptr::addr_of_mut!(KMEM1) as u64, KFRAMES1, VM1_BOOT_TASKS) else {
        check("A64-TEST vm-the-kernel-is-built-over-real-memory", false, fails);
        return;
    };
    body(k, fails);
}

#[allow(unsafe_code)]
#[inline(never)]
fn body(k: &mut Kernel, fails: &mut u32) {
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Some(ut) = k.create_root_untyped(32) else {
        check("A64-TEST vm-a-root-untyped-region-exists", false, fails);
        return;
    };
    let free0 = k.untyped_free_frames(&ut).unwrap_or(0);
    let Ok(ept) = k.retype_ept_on(&ut, &hv, Backend::Arm) else {
        check("A64-TEST vm-stage2-space-is-retyped-from-an-untyped-region", false, fails);
        return;
    };
    let ept_id = ept.object();
    let one_frame = k.untyped_free_frames(&ut) == Some(free0.wrapping_sub(1));
    // a retyped stage-2 space has ONLY its root (HEAP-1 E2/E3): the levels below it are retyped out of the holder's region and installed before a mapping lands. Without this every `ept_map`
    // below was `MissingLevel` and the scene could not build its guest (the four EL2 check FAILs on main): the RAM span and the GIC span
    if k.ept_provision(&ept, &ut, GPA_CODE, false).is_err() || k.ept_provision(&ept, &ut, GPA_GICV, false).is_err() {
        check("A64-TEST vm-the-page-tables-of-the-guest-space-are-retyped-and-installed", false, fails);
        return;
    }
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 7) else {
        check("A64-TEST vm-frames-retype", false, fails);
        return;
    };
    let phys: Vec<u64> = frames.iter().filter_map(|f| k.retyped_frame_phys(f)).collect();
    if phys.len() != 7 || phys.windows(2).any(|w| w[1] != w[0] + 4096) {
        check("A64-TEST vm-the-retyped-frames-are-contiguous", false, fails);
        return;
    }
    // the guest's RAM IS these frames (their real addresses, consecutive); the GIC virtual CPU interface is a frame of a DEVICE region (DEVICE-FRAME-1): Device memory in stage-2, never RAM
    let Some(real0) = k.frame_real_phys(&frames[0]) else {
        check("A64-TEST vm-the-first-guest-frame-has-a-real-address", false, fails);
        return;
    };
    if (0..4usize).any(|i| k.frame_real_phys(&frames[i]) != Some(real0 + (i as u64) * 4096)) {
        check("A64-TEST vm-the-retyped-frames-are-contiguous-in-real-memory", false, fails);
        return;
    }
    let real_of = |gpa_frame: usize| real0 + (gpa_frame as u64) * 4096;
    let gicv_frame = k.create_device_untyped(GICV_PHYS, 1).ok().and_then(|d| k.retype(&d, RetypeKind::Frame, 1).ok()).and_then(|mut f| if f.is_empty() { None } else { Some(f.remove(0)) });
    let Some(gicv_frame) = gicv_frame.filter(|f| k.frame_is_device(f)) else {
        check("A64-TEST vm-the-gic-virtual-cpu-interface-is-a-device-frame", false, fails);
        return;
    };

    // the kernel's refusals on an ARM space (by name, nothing mapped)
    let _ = k.hv_protect(&hv, phys[5], 4096);
    let protected_refused = k.ept_map(&ept, 0x4020_0000, &frames[5], Perms::ro()) == Err(HvError::HitsProtected);
    let x_only = Perms { read: false, write: false, execute: true };
    let xonly_refused = k.ept_map(&ept, GPA_EXEC_ONLY, &frames[6], x_only) == Err(HvError::Invalid);
    check(
        "A64-TEST vm-stage2-space-is-a-capability-object (retyped from an untyped region, one frame charged, empty, protected frame refused, execute-only refused)",
        one_frame && k.ept_mapped_pages(&ept) == Some(0) && protected_refused && xonly_refused,
        fails,
    );

    // the guest's address space: every page through ept_map against a frame capability the scene holds
    // (frame 3, the late page, stays unmapped)
    let layout: [(u64, &synthyrion_capauth::SealedCap, Perms); 4] = [(GPA_CODE, &frames[0], Perms::rx()), (GPA_DATA, &frames[1], Perms::rw()), (GPA_RO, &frames[2], Perms::ro()), (GPA_GICV, &gicv_frame, Perms::rw())];
    let mut mapped_ok = true;
    for (gpa, fr, perms) in layout {
        if k.ept_map(&ept, gpa, fr, perms).is_err() {
            mapped_ok = false;
        }
    }
    if !mapped_ok {
        check("A64-TEST vm-guest-memory-is-mapped-by-capability", false, fails);
        return;
    }
    // the guest's contents: its program into the code page, the sentinel into the RO page
    let (gs, ge) = (core::ptr::addr_of!(a64_vm_guest_start) as u64, core::ptr::addr_of!(a64_vm_guest_end) as u64);
    let code_len = (ge - gs) as usize;
    if code_len > 4096 || (core::ptr::addr_of!(a64_vm_guest_vectors) as u64) - gs != 0x800 {
        check("A64-TEST vm-the-guest-program-fits-its-page", false, fails);
        return;
    }
    // SAFETY: [gs, ge) is the guest code the assembler emitted into this image's read-only data; the destinations are the first two pages of GUEST_MEM.
    unsafe {
        core::ptr::copy_nonoverlapping(gs as *const u8, real_of(0) as *mut u8, code_len);
        core::ptr::write_volatile(real_of(2) as *mut u32, RO_SENTINEL);
        // the guest executes what the host just wrote: clean the data cache to the point of unification and invalidate the instruction cache (a no-op under TCG, required on a real core)
        asm!("dsb ish", "ic ialluis", "dsb ish", "isb", options(nostack));
    }
    puts("A64-VM guest: ");
    put_dec(code_len as u64);
    puts(" bytes of code at IPA ");
    put_hex(GPA_CODE);
    puts(", vectors at +0x800\n");

    // the VMM task and the guest's task; the ARM VCPU is made by retype and BOUND
    #[allow(deprecated)]
    let (vmm, gtask) = (k.spawn(), k.spawn());
    check("A64-TEST vm-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the VMM and the guest task)", k.task_rows_by_home().0 == 0, fails);
    let _ = k.set_fault_handler(&k.sealed_task_cap(gtask, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE));
    let Ok(vo) = k.retype(&ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1) else {
        check("A64-TEST vm-vcpu-retype", false, fails);
        return;
    };
    let Some(vcpu) = vo.first().and_then(|o| k.vcpu_cap(o)) else {
        check("A64-TEST vm-vcpu-cap", false, fails);
        return;
    };
    let vid = vcpu.object();
    let bound = k.vcpu_bind(&vcpu, &k.sealed_task_cap(gtask, Rights::WRITE), &ept).is_ok();
    let regs0 = VcpuRegs { rip: GPA_CODE, rsp: 0, rflags: 0x3C5, gp: [0; 15] };
    let started = k.vcpu_set_regs(&vcpu, regs0).is_ok() && k.vcpu_start(&vcpu).is_ok();
    check("A64-TEST vm-arm-vcpu-is-retyped-bound-to-its-stage2-space-and-started", bound && started && k.vcpu_backend(&vcpu) == Some(Backend::Arm), fails);

    // ── the refusals on injection, before the guest runs ──
    let ro_cap = vcpu.attenuate(Rights::READ);
    let ro_refused = k.vcpu_inject_virq(&ro_cap, INTID_A, 0x40) == Err(HvError::Denied);
    let sgi_refused = k.vcpu_inject_virq(&vcpu, 3, 0x40) == Err(HvError::Invalid) && k.vcpu_inject_virq(&vcpu, 1023, 0x40) == Err(HvError::Invalid);
    check(
        "A64-TEST vm-injection-needs-write-on-the-vcpu-and-an-injectable-intid (read-only capability refused, SGI and special INTIDs refused, nothing pending)",
        ro_refused && sgi_refused && k.vcpu_pending_virqs(&vcpu) == Some(0),
        fails,
    );

    // ── the machine state the guest needs ──
    let saved_hcr = mrs_hcr();
    let saved_daif: u64;
    // SAFETY: reading DAIF; then masking every exception for the duration of the scene (a physical interrupt would exit the guest).
    unsafe {
        asm!("mrs {}, daif", out(reg) saved_daif, options(nomem, nostack));
        asm!("msr daifset, #0xf", options(nomem, nostack));
    }
    #[cfg(feature = "plant_s2_hw_ro_writable")]
    patch_leaf_writable(k, ept_id, GPA_RO);
    if activate(k, ept_id, 1).is_none() {
        check("A64-TEST vm-the-cpu-walks-the-kernels-own-stage2-tables", false, fails);
        return;
    }
    // SAFETY: EL2 configuration for an AArch64 EL1 guest (HCR_EL2.RW, IMO routes physical IRQs to EL2 and enables virtual IRQs for EL1, VM enables stage 2); the identification registers the guest reads;
    // the guest's SCTLR_EL1 = the architectural reset value with the MMU and caches off; the physical timer is disabled so no physical interrupt is pending.
    unsafe {
        let midr: u64;
        let mpidr: u64;
        asm!("mrs {}, midr_el1", out(reg) midr, options(nomem, nostack));
        asm!("mrs {}, mpidr_el1", out(reg) mpidr, options(nomem, nostack));
        asm!(
            "msr vpidr_el2, {midr}",
            "msr vmpidr_el2, {mpidr}",
            "msr sctlr_el1, {sctlr}",
            "msr cptr_el2, {cptr}",
            "msr cntp_ctl_el0, xzr",
            "isb",
            midr = in(reg) midr,
            mpidr = in(reg) mpidr,
            sctlr = in(reg) 0x00C5_0838u64,
            cptr = in(reg) 0x33FFu64,
            options(nostack)
        );
    }
    msr_hcr((1 << 31) | (1 << 4) | 1);
    // PLANT (`plant_s2_gich_off`): the virtual interface is never enabled.
    #[cfg(not(feature = "plant_s2_gich_off"))]
    gich_write(GICH_HCR, GICH_HCR_EN);
    #[cfg(feature = "plant_s2_gich_off")]
    gich_write(GICH_HCR, 0);
    let nlr = lr_count(gich_read(GICH_VTR));
    puts("A64-VM gich: list registers=");
    put_dec(nlr as u64);
    puts("\n");
    // empty every list register (the firmware may have left entries)
    for i in 0..nlr.min(64) {
        gich_write(GICH_LR0 + 4 * i, 0);
    }

    // SAFETY: the vector table is the 2 KiB-aligned one above; restored after the run.
    unsafe {
        let v = core::ptr::addr_of!(a64_vm_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
    }

    let mut run = Run { reports: Vec::new(), exits: 0, hvc: 0, aborts: 0, perm_refused: 0, late_mapped: false, injected: 0, lrs_written: 0, unexpected: None, finished: false };
    let ro_real = real_of(2);
    let hpfar_ipa = |hpfar: u64| hypervisor::stage2::hpfar_ipa_page(hpfar);
    let mut entry = k.vcpu_enter(vid);
    // SAFETY: CTX / EXIT are the scene's own statics, used by this single core only.
    let (ctx, out) = unsafe { (&mut *core::ptr::addr_of_mut!(CTX), &mut *core::ptr::addr_of_mut!(EXIT)) };
    ctx.elr = GPA_CODE;
    ctx.spsr = 0x3C5;
    ctx.sp_el1 = 0;
    let mut steps = 0u32;
    while let Some(e) = entry.take() {
        steps += 1;
        if steps > 200 {
            run.unexpected = Some(0xFFFF_0000);
            break;
        }
        ctx.elr = e.regs.rip;
        // F22c: the kernel hands over the pending virtual interrupts that fit the EMPTY list registers; the arch layer writes them
        let elrsr = gich_read(GICH_ELRSR0);
        let free = (0..nlr.min(32)).filter(|r| (elrsr >> r) & 1 != 0).count();
        let batch = k.vcpu_virq_take(vid, free);
        let mut placed = [(0u8, 0u32); BATCH_CAP];
        let n = assign_lrs(elrsr, nlr, &batch, &mut placed);
        // PLANT (`plant_s2_no_lr_write`): the interrupt left the kernel's pending set and the list register is never written.
        #[cfg(not(feature = "plant_s2_no_lr_write"))]
        for (reg, val) in placed.iter().take(n) {
            gich_write(GICH_LR0 + 4 * (*reg as usize), *val);
            run.lrs_written += 1;
        }
        #[cfg(feature = "plant_s2_no_lr_write")]
        let _ = (n, &placed);
        // SAFETY: the guest context is set up; this returns when the guest exits to EL2.
        let kind = unsafe { a64_vm_run(ctx, out) };
        run.exits += 1;
        let (esr, far, hpfar) = (out.esr, out.far, out.hpfar);
        let vregs = VcpuRegs {
            rip: ctx.elr,
            rsp: ctx.sp_el1,
            rflags: ctx.spsr,
            gp: [ctx.x[0], ctx.x[1], ctx.x[2], ctx.x[3], ctx.x[4], ctx.x[5], ctx.x[6], ctx.x[7], ctx.x[8], ctx.x[9], ctx.x[10], ctx.x[11], ctx.x[12], ctx.x[13], ctx.x[14]],
        };
        if kind != 0 {
            run.unexpected = Some(0x1000 | kind);
            break;
        }
        let ec = (esr >> 26) & 0x3F;
        let disp = k.vcpu_exited_arm(vid, esr, hpfar, far, vregs);
        match disp {
            ExitDisposition::Resume => {}
            ExitDisposition::Delivered { handler } => {
                // ── the VMM: it holds capabilities and answers one message ──
                let rx = k.receive(handler, &k.sealed_endpoint_cap(handler, Rights::READ));
                let Ok(Received::Fault { reply, .. }) = rx else {
                    run.unexpected = Some(0xFFFF_0001);
                    break;
                };
                let mut r = k.vcpu_regs(&vcpu).unwrap_or(vregs);
                let mut answer = 0u64;
                if ec == 0x16 {
                    run.hvc += 1;
                    match esr & 0xFFFF {
                        0 => {
                            run.finished = true;
                            answer = 1;
                        }
                        1 => run.reports.push(ctx.x[0] as u32),
                        2 => {
                            if k.vcpu_inject_virq(&vcpu, INTID_A, 0x40).is_ok() {
                                run.injected += 1;
                            }
                        }
                        3 => {}
                        4 => {
                            if k.vcpu_inject_virq(&vcpu, INTID_LO, 0x80).is_ok() {
                                run.injected += 1;
                            }
                            if k.vcpu_inject_virq(&vcpu, INTID_HI, 0x10).is_ok() {
                                run.injected += 1;
                            }
                        }
                        other => {
                            run.unexpected = Some(0x2000 | other);
                            answer = 1;
                        }
                    }
                } else if ec == 0x24 {
                    run.aborts += 1;
                    let page = hpfar_ipa(hpfar);
                    let fsc = esr & 0x3F;
                    if page == GPA_LATE && fsc >> 2 == 0b0001 {
                        // the guest touched a page it was never given: the VMM gives it one -- a frame it holds a capability for -- and the tables (the kernel's own words) change in place; the guest's cached translations are dropped
                        if k.ept_map(&ept, GPA_LATE, &frames[3], Perms::rw()).is_ok() && {
                            s2_flush();
                            true
                        } {
                            run.late_mapped = true;
                        } else {
                            answer = 1;
                        }
                    } else if page == GPA_RO && fsc >> 2 == 0b0011 && esr & (1 << 6) != 0 {
                        // a write to the read-only page: REFUSED. The VMM skips the instruction (the guest goes on and reads the page back).
                        run.perm_refused += 1;
                        r.rip = r.rip.wrapping_add(4);
                    } else {
                        run.unexpected = Some(0x3000 | fsc);
                        answer = 1;
                    }
                } else {
                    run.unexpected = Some(0x4000 | ec);
                    answer = 1;
                }
                let _ = k.vcpu_set_regs(&vcpu, r);
                let _ = k.reply(handler, &reply, answer, &[]);
                if k.vcpu_poll(vid) != VcpuPoll::Runnable {
                    break;
                }
            }
            ExitDisposition::Dead | ExitDisposition::NotRunning => {
                run.unexpected = Some(0x5000);
                break;
            }
        }
        if run.unexpected.is_some() {
            break;
        }
        entry = k.vcpu_enter(vid);
    }
    // SAFETY: restore the image's own vectors, HCR_EL2 and the interrupt mask.
    unsafe {
        let v = core::ptr::addr_of!(a64_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
        asm!("msr vttbr_el2, xzr", "isb", options(nostack));
    }
    msr_hcr(saved_hcr);
    gich_write(GICH_HCR, 0);
    // SAFETY: restoring the mask captured above.
    unsafe { asm!("msr daif, {}", in(reg) saved_daif, options(nomem, nostack)) };

    puts("A64-VM run: exits=");
    put_dec(run.exits as u64);
    puts(" hvc=");
    put_dec(run.hvc as u64);
    puts(" aborts=");
    put_dec(run.aborts as u64);
    puts(" injected=");
    put_dec(run.injected as u64);
    puts(" list-registers-written=");
    put_dec(run.lrs_written as u64);
    puts(" reports=[");
    for r in &run.reports {
        put_hex(*r as u64);
        puts(" ");
    }
    puts("]");
    if let Some(u) = run.unexpected {
        puts(" UNEXPECTED=");
        put_hex(u);
    }
    puts("\n");

    // ── the verdict ──
    let rep = |i: usize| run.reports.get(i).copied();
    let data_real = real_of(1);
    let count = guest_word(data_real + 0x108);
    let log1 = guest_word(data_real + 0x208);
    let log2 = guest_word(data_real + 0x210);
    let ro_now = guest_word(ro_real);
    let late_now = guest_word(real_of(3));
    check("A64-TEST vm-the-guest-ran-to-its-end-through-the-kernels-exit-path (every exit via vcpu_exited_arm)", run.finished && run.unexpected.is_none() && run.exits >= 12 && run.reports.len() == 8, fails);
    check("A64-TEST vm-guest-reads-and-writes-through-stage2 (RW page round trip, RO page reads its sentinel)", rep(0) == Some(MAGIC) && rep(1) == Some(RO_SENTINEL), fails);
    check(
        "A64-TEST vm-stage2-permission-fault-refuses-a-write-to-the-read-only-page (the VMM saw the fault, the frame is unchanged)",
        run.perm_refused == 1 && rep(2) == Some(RO_SENTINEL) && ro_now == RO_SENTINEL,
        fails,
    );
    check(
        "A64-TEST vm-stage2-translation-fault-is-answered-by-ept_map (the page is mapped by capability, the same store is retried and reads back)",
        run.late_mapped && rep(3) == Some(MAGIC) && late_now == MAGIC && k.ept_mapped_pages(&ept) == Some(5),
        fails,
    );
    check("A64-TEST vm-no-virtual-interrupt-arrives-without-an-injection (IRQs unmasked, the flag stays 0)", rep(4) == Some(0), fails);
    check(
        "A64-TEST vm-injected-virtual-irq-is-taken-by-the-guest (INTID 42 through a list register, read from GICV_IAR, ended through GICV_EOIR)",
        rep(5) == Some(INTID_A) && run.lrs_written >= 1,
        fails,
    );
    check(
        "A64-TEST vm-two-injected-virtual-irqs-arrive-highest-priority-first (45 then 77, three handled in all)",
        count == 3 && log1 == INTID_HI && log2 == INTID_LO && rep(6) == Some(INTID_HI) && rep(7) == Some(INTID_LO),
        fails,
    );
    check("A64-TEST vm-the-kernels-pending-set-is-drained-nothing-is-lost", k.vcpu_pending_virqs(&vcpu) == Some(0) && run.injected == 3, fails);

    // ── destroy on revoke ──
    let model_before = k.ept_exists(ept_id);
    let mut rounds = 0;
    loop {
        rounds += 1;
        match k.revoke_untyped_step(&ut, 8) {
            Ok(RevokeStep::Done { .. }) => break,
            // F29B: a frame's death scans the guest trees in slices of EPT_SCAN_UNITS = 64 positions (one slice a revoke step), so a region whose frames are mapped in a stage-2 tree takes
            // many steps; the cap only guards against a revoke that never ends (the check below needs the space, its mappings and the vcpu gone)
            Ok(RevokeStep::More { .. }) if rounds < 4096 => {}
            _ => break,
        }
    }
    check(
        "A64-TEST vm-revoking-the-untyped-region-destroys-the-stage2-space-its-mappings-and-the-vcpu",
        model_before && !k.ept_exists(ept_id) && k.vcpu_state(&vcpu).is_none() && k.vcpu_state(&vcpu) != Some(VcpuState::Runnable),
        fails,
    );
}

// ═══════════════════════════════════════════ F22b/F22c: TWO GUESTS ON ONE CORE, EL1 STATE SAVED AND RESTORED PER GUEST ═══════════════════════════════════════════

/// The real EL1 register file: `MRS` / `MSR` by the register's `_EL1` name.
struct RealEl1;

macro_rules! el1_rd {
    ($n:literal) => {{
        let v: u64;
        // SAFETY: reading an EL1 system register from EL2 has no side effect.
        #[allow(unsafe_code)]
        unsafe {
            asm!(concat!("mrs {}, ", $n), out(reg) v, options(nomem, nostack, preserves_flags));
        }
        v
    }};
}
macro_rules! el1_wr {
    ($n:literal, $v:expr) => {{
        // SAFETY: writing an EL1 system register from EL2 while no guest runs; the value is one this scene or the previous guest wrote.
        #[allow(unsafe_code)]
        unsafe {
            asm!(concat!("msr ", $n, ", {}"), in(reg) $v, options(nomem, nostack, preserves_flags));
        }
    }};
}

impl hypervisor::el1state::El1Regs for RealEl1 {
    fn read(&mut self, r: hypervisor::el1state::El1Reg) -> u64 {
        use hypervisor::el1state::El1Reg as R;
        match r {
            R::Sctlr => el1_rd!("sctlr_el1"),
            R::Ttbr0 => el1_rd!("ttbr0_el1"),
            R::Ttbr1 => el1_rd!("ttbr1_el1"),
            R::Tcr => el1_rd!("tcr_el1"),
            R::Mair => el1_rd!("mair_el1"),
            R::Amair => el1_rd!("amair_el1"),
            R::Vbar => el1_rd!("vbar_el1"),
            R::Cpacr => el1_rd!("cpacr_el1"),
            R::Contextidr => el1_rd!("contextidr_el1"),
            R::TpidrEl0 => el1_rd!("tpidr_el0"),
            R::TpidrroEl0 => el1_rd!("tpidrro_el0"),
            R::TpidrEl1 => el1_rd!("tpidr_el1"),
            R::Esr => el1_rd!("esr_el1"),
            R::Far => el1_rd!("far_el1"),
            R::Afsr0 => el1_rd!("afsr0_el1"),
            R::Afsr1 => el1_rd!("afsr1_el1"),
            R::ElrEl1 => el1_rd!("elr_el1"),
            R::SpsrEl1 => el1_rd!("spsr_el1"),
            R::SpEl0 => el1_rd!("sp_el0"),
            R::Par => el1_rd!("par_el1"),
            R::Csselr => el1_rd!("csselr_el1"),
            R::Cntkctl => el1_rd!("cntkctl_el1"),
            R::CntvCval => el1_rd!("cntv_cval_el0"),
            R::CntvCtl => el1_rd!("cntv_ctl_el0"),
        }
    }
    fn write(&mut self, r: hypervisor::el1state::El1Reg, v: u64) {
        use hypervisor::el1state::El1Reg as R;
        match r {
            R::Sctlr => el1_wr!("sctlr_el1", v),
            R::Ttbr0 => el1_wr!("ttbr0_el1", v),
            R::Ttbr1 => el1_wr!("ttbr1_el1", v),
            R::Tcr => el1_wr!("tcr_el1", v),
            R::Mair => el1_wr!("mair_el1", v),
            R::Amair => el1_wr!("amair_el1", v),
            R::Vbar => el1_wr!("vbar_el1", v),
            R::Cpacr => el1_wr!("cpacr_el1", v),
            R::Contextidr => el1_wr!("contextidr_el1", v),
            R::TpidrEl0 => el1_wr!("tpidr_el0", v),
            R::TpidrroEl0 => el1_wr!("tpidrro_el0", v),
            R::TpidrEl1 => el1_wr!("tpidr_el1", v),
            R::Esr => el1_wr!("esr_el1", v),
            R::Far => el1_wr!("far_el1", v),
            R::Afsr0 => el1_wr!("afsr0_el1", v),
            R::Afsr1 => el1_wr!("afsr1_el1", v),
            R::ElrEl1 => el1_wr!("elr_el1", v),
            R::SpsrEl1 => el1_wr!("spsr_el1", v),
            R::SpEl0 => el1_wr!("sp_el0", v),
            R::Par => el1_wr!("par_el1", v),
            R::Csselr => el1_wr!("csselr_el1", v),
            R::Cntkctl => el1_wr!("cntkctl_el1", v),
            R::CntvCval => el1_wr!("cntv_cval_el0", v),
            R::CntvCtl => el1_wr!("cntv_ctl_el0", v),
        }
    }
}

#[allow(unsafe_code)]
fn set_vttbr(v: u64) {
    // SAFETY: EL2 system register; the guest is not running; the new VMID's tables are written and visible.
    unsafe { asm!("msr vttbr_el2, {}", "isb", in(reg) v, options(nostack)) }
}

/// One guest made by `make_guest`: its VCPU and space capabilities, its `VTTBR_EL2` value, the block descriptors its tables carry, the real address of its first (code) frame (data is the next page),
/// and the real addresses of its two 2 MiB frames (zero when it has none).
struct Guest {
    vcpu: synthyrion_capauth::SealedCap,
    ept: synthyrion_capauth::SealedCap,
    vttbr: u64,
    blocks: usize,
    real0: u64,
    big_real: [u64; 2],
}

/// One guest: its own stage-2 space (retyped), code and data frames mapped by capability, the guest program copied into its code page, the space's tables retyped and installed (the CPU walks
/// them: VMID `slot + 1`), and a VCPU bound to a task whose faults go to `vmm`, started with `x0 = gid`. With `gicv` the guest's GIC virtual CPU interface is a frame of a DEVICE region.
#[allow(unsafe_code)]
fn make_guest(k: &mut Kernel, ut: &synthyrion_capauth::SealedCap, hv: &synthyrion_capauth::SealedCap, vmm: u64, slot: usize, gid: u64, gicv: bool, big: bool) -> Option<Guest> {
    let (gs, ge) = (core::ptr::addr_of!(a64_vm_guest_start) as u64, core::ptr::addr_of!(a64_vm_guest_end) as u64);
    let code_len = (ge - gs) as usize;
    let ept = k.retype_ept_on(ut, hv, Backend::Arm).ok()?;
    // the tables below the root, retyped and installed by the holder (see `body`)
    k.ept_provision(&ept, ut, GPA_CODE, false).ok()?;
    if gicv {
        k.ept_provision(&ept, ut, GPA_GICV, false).ok()?;
    }
    if big {
        // the two 2 MiB frames are leaves of the level that holds the page directory: it is installed, the page table under it is not needed
        k.ept_provision(&ept, ut, GPA_BIGA, true).ok()?;
    }
    let frames = k.retype(ut, RetypeKind::Frame, 2).ok()?;
    let real0 = k.frame_real_phys(&frames[0])?;
    if k.frame_real_phys(&frames[1])? != real0.checked_add(4096)? || code_len > 4096 {
        return None;
    }
    // SAFETY: [gs, ge) is the guest code in this image's read-only data; the destination is this guest's code frame in the scene's kernel memory.
    unsafe {
        core::ptr::copy_nonoverlapping(gs as *const u8, real0 as *mut u8, code_len);
        asm!("dsb ish", "ic ialluis", "dsb ish", "isb", options(nostack));
    }
    if k.ept_map(&ept, GPA_CODE, &frames[0], Perms::rx()).is_err() || k.ept_map(&ept, GPA_DATA, &frames[1], Perms::rw()).is_err() {
        return None;
    }
    // the guest's GIC virtual CPU interface (timer scene): a frame of a DEVICE region (DEVICE-FRAME-1), mapped Device memory
    if gicv {
        let dev = k.create_device_untyped(GICV_PHYS, 1).ok()?;
        let gf = k.retype(&dev, RetypeKind::Frame, 1).ok()?;
        if !k.frame_is_device(&gf[0]) || k.ept_map(&ept, GPA_GICV, &gf[0], Perms::rw()).is_err() {
            return None;
        }
    }
    // two 2 MiB frames (F22 unit 3): block A read-write, block B read-only, naturally aligned in REAL memory
    let mut big_real = [0u64; 2];
    if big {
        let bf = k.retype(ut, RetypeKind::Frame2M, 2).ok()?;
        big_real = [k.frame_real_base(&bf[0])?, k.frame_real_base(&bf[1])?];
        if k.ept_map(&ept, GPA_BIGA, &bf[0], Perms::rw()).is_err() || k.ept_map(&ept, GPA_BIGB, &bf[1], Perms::ro()).is_err() {
            return None;
        }
    }
    let (vttbr, blocks) = activate(k, ept.object(), (slot + 1) as u8)?;
    #[allow(deprecated)]
    let gtask = k.spawn();
    let _ = k.set_fault_handler(&k.sealed_task_cap(gtask, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE));
    let vo = k.retype(ut, RetypeKind::Vcpu { backend: Backend::Arm }, 1).ok()?;
    let vcpu = vo.first().and_then(|o| k.vcpu_cap(o))?;
    let ok = k.vcpu_bind(&vcpu, &k.sealed_task_cap(gtask, Rights::WRITE), &ept).is_ok()
        && k.vcpu_set_regs(&vcpu, VcpuRegs { rip: GPA_CODE, rsp: 0, rflags: 0x3C5, gp: [gid, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }).is_ok()
        && k.vcpu_start(&vcpu).is_ok();
    if ok {
        Some(Guest { vcpu, ept, vttbr, blocks, real0, big_real })
    } else {
        None
    }
}

/// The EL2 machine state for a guest run; returns the HCR_EL2 and DAIF values to give back to `machine_leave`. `imo` routes physical IRQs to EL2 and enables virtual IRQs.
#[allow(unsafe_code)]
fn machine_enter(imo: bool) -> (u64, u64) {
    let saved_hcr = mrs_hcr();
    let saved_daif: u64;
    // SAFETY: reading DAIF; masking every exception for the duration of the scene; the identification registers the guest reads; the physical timer is disabled.
    unsafe {
        asm!("mrs {}, daif", out(reg) saved_daif, options(nomem, nostack));
        asm!("msr daifset, #0xf", options(nomem, nostack));
        let midr: u64;
        let mpidr: u64;
        asm!("mrs {}, midr_el1", out(reg) midr, options(nomem, nostack));
        asm!("mrs {}, mpidr_el1", out(reg) mpidr, options(nomem, nostack));
        asm!(
            "msr vpidr_el2, {midr}",
            "msr vmpidr_el2, {mpidr}",
            "msr cptr_el2, {cptr}",
            "msr cntp_ctl_el0, xzr",
            "isb",
            midr = in(reg) midr,
            mpidr = in(reg) mpidr,
            cptr = in(reg) 0x33FFu64,
            options(nostack)
        );
    }
    msr_hcr((1 << 31) | 1 | if imo { 1 << 4 } else { 0 }); // RW + VM (+ IMO)
    // SAFETY: the vector table is the 2 KiB-aligned one above; restored by `machine_leave`.
    unsafe {
        let v = core::ptr::addr_of!(a64_vm_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
    }
    (saved_hcr, saved_daif)
}

#[allow(unsafe_code)]
fn machine_leave(saved_hcr: u64, saved_daif: u64) {
    // SAFETY: restore the image's own vectors, HCR_EL2, VTTBR and the interrupt mask.
    unsafe {
        let v = core::ptr::addr_of!(a64_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
        asm!("msr vttbr_el2, xzr", "isb", options(nostack));
    }
    msr_hcr(saved_hcr);
    // SAFETY: restoring the mask captured by `machine_enter`.
    unsafe { asm!("msr daif, {}", in(reg) saved_daif, options(nomem, nostack)) };
}

/// Two guests, each in its own stage-2 space and VMID, alternate on this one core. At every yield the VMM saves the running guest's EL1 registers (the list in
/// `hypervisor::el1state`), restores the other's, switches `VTTBR_EL2` and enters it. Each guest writes values of its own into those registers, yields, and on return checks them all.
pub fn run_two(fails: &mut u32) {
    puts("A64-VM2 begin: two EL1 guests alternating on one core (EL1 system registers saved and restored per guest)\n");
    // SAFETY: single core, boot time; the kernel is built INTO this static.
    #[allow(unsafe_code)]
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT2) };
    let Some(k) = real_kernel(slot, crate::authority::authority512(b"synt.aarch64.f22.vm.two.00000001"), core::ptr::addr_of_mut!(KMEM2) as u64, KFRAMES2, VM2_BOOT_TASKS) else {
        check("A64-TEST vm2-the-kernel-is-built-over-real-memory", false, fails);
        return;
    };
    two_body(k, fails);
}

#[allow(unsafe_code)]
#[inline(never)]
fn two_body(k: &mut Kernel, fails: &mut u32) {
    use hypervisor::el1state::{restore, save, El1Reg, El1State};
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Some(ut) = k.create_root_untyped(32) else {
        check("A64-TEST vm2-a-root-untyped-region-exists", false, fails);
        return;
    };
    #[allow(deprecated)]
    let vmm = k.spawn();
    let mut vcpus = alloc::vec::Vec::new();
    let mut epts: alloc::vec::Vec<synthyrion_capauth::SealedCap> = alloc::vec::Vec::new();
    let mut vttbrs = [0u64; 2];
    for g in 0..2usize {
        let Some(guest) = make_guest(k, &ut, &hv, vmm, g, (g + 1) as u64, false, false) else {
            check("A64-TEST vm2-guest-created (stage-2 space, frames, tables retyped and installed, VCPU bound and started)", false, fails);
            return;
        };
        vttbrs[g] = guest.vttbr;
        epts.push(guest.ept);
        vcpus.push(guest.vcpu);
    }
    check("A64-TEST vm2-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the VMM and both guest tasks)", k.task_rows_by_home().0 == 0, fails);
    let vids = [vcpus[0].object(), vcpus[1].object()];

    // the machine state (as the single-guest scene)
    let saved_hcr = mrs_hcr();
    let saved_daif: u64;
    // SAFETY: reading DAIF; masking every exception for the duration of the scene.
    unsafe {
        asm!("mrs {}, daif", out(reg) saved_daif, options(nomem, nostack));
        asm!("msr daifset, #0xf", options(nomem, nostack));
        let midr: u64;
        let mpidr: u64;
        asm!("mrs {}, midr_el1", out(reg) midr, options(nomem, nostack));
        asm!("mrs {}, mpidr_el1", out(reg) mpidr, options(nomem, nostack));
        asm!(
            "msr vpidr_el2, {midr}",
            "msr vmpidr_el2, {mpidr}",
            "msr cptr_el2, {cptr}",
            "msr cntp_ctl_el0, xzr",
            "isb",
            midr = in(reg) midr,
            mpidr = in(reg) mpidr,
            cptr = in(reg) 0x33FFu64,
            options(nostack)
        );
    }
    msr_hcr((1 << 31) | 1); // RW + VM (no interrupts in this scene)
    // SAFETY: the vector table is the 2 KiB-aligned one above; restored after the run.
    unsafe {
        let v = core::ptr::addr_of!(a64_vm_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
    }

    let mut hw = RealEl1;
    let mut el1 = [El1State::fresh(), El1State::fresh()];
    // SAFETY: CTX2 / EXIT are the scene's own statics, used by this single core only.
    let (ctxs, out) = unsafe { (&mut *core::ptr::addr_of_mut!(CTX2), &mut *core::ptr::addr_of_mut!(EXIT)) };
    for (g, c) in ctxs.iter_mut().enumerate() {
        c.elr = GPA_CODE;
        c.spsr = 0x3C5;
        c.sp_el1 = 0;
        c.x = [0; 31];
        c.x[0] = (g + 1) as u64;
    }
    let mut cur = 0usize;
    restore(&mut hw, &el1[cur]);
    set_vttbr(vttbrs[cur]);
    let mut reports: [alloc::vec::Vec<u32>; 2] = [alloc::vec::Vec::new(), alloc::vec::Vec::new()];
    let mut done = [false, false];
    let (mut switches, mut exits, mut unexpected) = (0u32, 0u32, 0u64);
    let mut steps = 0u32;
    loop {
        steps += 1;
        if steps > 100 {
            unexpected = 0xFFFF_0000;
            break;
        }
        let Some(e) = k.vcpu_enter(vids[cur]) else {
            unexpected = 0xFFFF_0002;
            break;
        };
        ctxs[cur].elr = e.regs.rip;
        // SAFETY: the guest context is set up; this returns when the guest exits to EL2.
        let kind = unsafe { a64_vm_run(&mut ctxs[cur], out) };
        exits += 1;
        let (esr, far, hpfar) = (out.esr, out.far, out.hpfar);
        let c = &ctxs[cur];
        let vregs = VcpuRegs { rip: c.elr, rsp: c.sp_el1, rflags: c.spsr, gp: [c.x[0], c.x[1], c.x[2], c.x[3], c.x[4], c.x[5], c.x[6], c.x[7], c.x[8], c.x[9], c.x[10], c.x[11], c.x[12], c.x[13], c.x[14]] };
        if kind != 0 {
            unexpected = 0x1000 | kind;
            break;
        }
        let ec = (esr >> 26) & 0x3F;
        let mut action = 0u8; // 0 resume the same guest, 1 yield to the other, 2 done
        match k.vcpu_exited_arm(vids[cur], esr, hpfar, far, vregs) {
            ExitDisposition::Resume => {}
            ExitDisposition::Delivered { handler } => {
                let rx = k.receive(handler, &k.sealed_endpoint_cap(handler, Rights::READ));
                let Ok(Received::Fault { reply, .. }) = rx else {
                    unexpected = 0xFFFF_0001;
                    break;
                };
                let r = k.vcpu_regs(&vcpus[cur]).unwrap_or(vregs);
                let mut answer = 0u64;
                if ec == 0x16 {
                    match esr & 0xFFFF {
                        0 => {
                            done[cur] = true;
                            action = 2;
                        }
                        1 => reports[cur].push(ctxs[cur].x[0] as u32),
                        5 => action = 1,
                        other => {
                            unexpected = 0x2000 | other;
                            answer = 1;
                        }
                    }
                } else {
                    unexpected = 0x4000 | (ec << 8) | (esr & 0xFF);
                    answer = 1;
                }
                let _ = k.vcpu_set_regs(&vcpus[cur], r);
                let _ = k.reply(handler, &reply, answer, &[]);
                if k.vcpu_poll(vids[cur]) != VcpuPoll::Runnable && !done[cur] {
                    break;
                }
            }
            ExitDisposition::Dead | ExitDisposition::NotRunning => {
                unexpected = 0x5000;
                break;
            }
        }
        if unexpected != 0 {
            break;
        }
        if action == 2 && done[0] && done[1] {
            break;
        }
        if action >= 1 {
            // the switch: save this guest's EL1 registers, restore the other's, switch the stage-2 space (its own VMID), enter it
            let other = 1 - cur;
            if action == 2 && done[other] {
                break;
            }
            save(&mut hw, &mut el1[cur]);
            restore(&mut hw, &el1[other]);
            set_vttbr(vttbrs[other]);
            cur = other;
            switches += 1;
        }
    }
    // SAFETY: restore the image's own vectors, HCR_EL2, VTTBR and the interrupt mask.
    unsafe {
        let v = core::ptr::addr_of!(a64_vectors) as u64;
        asm!("msr vbar_el2, {}", "isb", in(reg) v, options(nostack));
        asm!("msr vttbr_el2, xzr", "isb", options(nostack));
    }
    msr_hcr(saved_hcr);
    // SAFETY: restoring the mask captured above.
    unsafe { asm!("msr daif, {}", in(reg) saved_daif, options(nomem, nostack)) };

    puts("A64-VM2 run: exits=");
    put_dec(exits as u64);
    puts(" switches=");
    put_dec(switches as u64);
    puts(" masks=[");
    for g in 0..2 {
        puts("g");
        put_dec((g + 1) as u64);
        puts(":");
        for r in &reports[g] {
            put_hex(*r as u64);
            puts(" ");
        }
    }
    puts("]");
    if unexpected != 0 {
        puts(" UNEXPECTED=");
        put_hex(unexpected);
    }
    puts("\n");

    check(
        "A64-TEST vm2-two-guests-alternate-on-one-core-and-finish (each in its own stage-2 space and VMID, every exit through the kernel's exit path)",
        done == [true, true] && unexpected == 0 && switches >= 5,
        fails,
    );
    check(
        "A64-TEST vm2-each-guest-reads-back-its-own-el1-registers-after-the-other-ran (SCTLR TTBR0 VBAR TPIDR_EL0 TPIDR_EL1 TPIDRRO CONTEXTIDR MAIR, 3 rounds)",
        reports[0] == [0, 0, 0] && reports[1] == [0, 0, 0],
        fails,
    );
    // the saved state of each guest holds the last values it wrote (round 2: (id << 20) | (2 << 12) | k << 4)
    let want = |g: u64, k: u64| (g << 20) | (2u64 << 12) | (k << 4);
    let saved_ok = (0..2usize).all(|g| {
        let id = (g + 1) as u64;
        el1[g].get(El1Reg::TpidrEl1) == Some(want(id, 0))
            && el1[g].get(El1Reg::Contextidr) == Some(want(id, 1))
            && el1[g].get(El1Reg::TpidrEl0) == Some(want(id, 2))
            && el1[g].get(El1Reg::Ttbr0) == Some(want(id, 3))
            && el1[g].get(El1Reg::Mair) == Some(want(id, 5))
            && el1[g].get(El1Reg::Vbar) == Some(0x4000_0800 + ((id - 1) << 11))
    });
    check("A64-TEST vm2-the-saved-el1-state-of-each-guest-holds-its-own-last-values", saved_ok, fails);
}

// ═══════════════════════════════════════════ F22c: THE GUEST'S VIRTUAL TIMER, DELIVERED THROUGH THE VGIC ═══════════════════════════════════════════

#[allow(unsafe_code)]
static mut SLOT3: Option<Kernel> = None;

const GICD_BASE: usize = 0x0800_0000;
const GICC_BASE: usize = 0x0801_0000;

#[allow(unsafe_code)]
fn mmio_w32(addr: usize, v: u32) {
    // SAFETY: the QEMU virt GIC distributor / CPU interface, Device memory in the EL2 identity map; offsets are the documented registers.
    unsafe { core::ptr::write_volatile(addr as *mut u32, v) }
}
#[allow(unsafe_code)]
fn mmio_r32(addr: usize) -> u32 {
    // SAFETY: as `mmio_w32`.
    unsafe { core::ptr::read_volatile(addr as *const u32) }
}

/// One guest arms its VIRTUAL timer three times. Each time the timer's physical interrupt (PPI 27) is taken at EL2, the hypervisor masks the timer, ends the physical interrupt and injects a
/// virtual INTID 27 by capability; the guest's handler reads 27 from `GICV_IAR`. The hypervisor must take EXACTLY one physical interrupt per tick (a timer left unmasked storms).
pub fn run_timer(fails: &mut u32) {
    puts("A64-VM3 begin: a guest's virtual timer delivered as a virtual interrupt through the VGIC\n");
    // SAFETY: single core, boot time; the kernel is built INTO this static.
    #[allow(unsafe_code)]
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT3) };
    let Some(k) = real_kernel(slot, crate::authority::authority512(b"synt.aarch64.f22.vm.tmr.00000001"), core::ptr::addr_of_mut!(KMEM3) as u64, KFRAMES3, VM3_BOOT_TASKS) else {
        check("A64-TEST vm3-the-kernel-is-built-over-real-memory", false, fails);
        return;
    };
    timer_body(k, fails);
}

#[allow(unsafe_code)]
#[inline(never)]
fn timer_body(k: &mut Kernel, fails: &mut u32) {
    use hypervisor::el1state::{restore, save, El1State};
    use hypervisor::vtimer::{masked, on_physical_ppi, Action, VTIMER_INTID, VTIMER_PRIORITY};
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Some(ut) = k.create_root_untyped(32) else {
        check("A64-TEST vm3-a-root-untyped-region-exists", false, fails);
        return;
    };
    #[allow(deprecated)]
    let vmm = k.spawn();
    let Some(guest) = make_guest(k, &ut, &hv, vmm, 0, 3, true, false) else {
        check("A64-TEST vm3-guest-created (stage-2 space, frames, tables retyped and installed, the GIC interface a device frame, VCPU bound and started)", false, fails);
        return;
    };
    check("A64-TEST vm3-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the VMM and the guest task)", k.task_rows_by_home().0 == 0, fails);
    let (vcpu, vttbr) = (guest.vcpu, guest.vttbr);
    let vid = vcpu.object();
    let data_real = guest.real0 + 4096;

    // the physical interrupt side: PPI 27 enabled at the distributor, the CPU interface open
    mmio_w32(GICD_BASE + 0x000, 1); // GICD_CTLR: enable
    mmio_w32(GICD_BASE + 0x400 + 24, 0x8080_8080 & 0xFFFF_FFFF); // GICD_IPRIORITYR[24..27]: priority 0x80 for INTID 24..27
    mmio_w32(GICD_BASE + 0x100, mmio_r32(GICD_BASE + 0x100) | (1 << 27)); // GICD_ISENABLER0: INTID 27
    mmio_w32(GICC_BASE + 0x004, 0xFF); // GICC_PMR
    mmio_w32(GICC_BASE + 0x000, 1); // GICC_CTLR: enable

    let (saved_hcr, saved_daif) = machine_enter(true);
    // the guest's virtual time starts at 0 when it is created: CNTVOFF_EL2 = the physical count now
    let freq: u64;
    // SAFETY: EL2 registers; the guest is not running.
    unsafe {
        let pct: u64;
        asm!("mrs {}, cntpct_el0", out(reg) pct, options(nomem, nostack));
        asm!("msr cntvoff_el2, {}", in(reg) pct, options(nomem, nostack));
        asm!("mrs {}, cntfrq_el0", out(reg) freq, options(nomem, nostack));
    }
    set_vttbr(vttbr);

    let mut hw = RealEl1;
    let mut state = El1State::fresh();
    restore(&mut hw, &state);
    // SAFETY: CTX2 / EXIT are the scene's own statics, used by this single core only.
    let (ctxs, out) = unsafe { (&mut *core::ptr::addr_of_mut!(CTX2), &mut *core::ptr::addr_of_mut!(EXIT)) };
    let ctx = &mut ctxs[0];
    ctx.x = [0; 31];
    ctx.x[0] = 3;
    ctx.elr = GPA_CODE;
    ctx.spsr = 0x3C5;
    ctx.sp_el1 = 0;
    // the virtual interrupt interface
    gich_write(GICH_HCR, GICH_HCR_EN);
    let nlr = lr_count(gich_read(GICH_VTR));
    for i in 0..nlr.min(64) {
        gich_write(GICH_LR0 + 4 * i, 0);
    }
    let mut reports: alloc::vec::Vec<u64> = alloc::vec::Vec::new();
    let (mut phys_fires, mut injected, mut exits, mut unexpected, mut finished) = (0u32, 0u32, 0u32, 0u64, false);
    let mut steps = 0u32;
    while !finished {
        steps += 1;
        if steps > 60 {
            unexpected = 0xFFFF_0000;
            break;
        }
        let Some(e) = k.vcpu_enter(vid) else {
            unexpected = 0xFFFF_0002;
            break;
        };
        ctx.elr = e.regs.rip;
        // hand the pending virtual interrupts to the free list registers
        let elrsr = gich_read(GICH_ELRSR0);
        let free = (0..nlr.min(32)).filter(|r| (elrsr >> r) & 1 != 0).count();
        let batch = k.vcpu_virq_take(vid, free);
        let mut placed = [(0u8, 0u32); BATCH_CAP];
        let n = assign_lrs(elrsr, nlr, &batch, &mut placed);
        for (reg, val) in placed.iter().take(n) {
            gich_write(GICH_LR0 + 4 * (*reg as usize), *val);
        }
        // SAFETY: the guest context is set up; this returns when the guest exits to EL2.
        let kind = unsafe { a64_vm_run(ctx, out) };
        exits += 1;
        let (esr, far, hpfar) = (out.esr, out.far, out.hpfar);
        let vregs = VcpuRegs { rip: ctx.elr, rsp: ctx.sp_el1, rflags: ctx.spsr, gp: [ctx.x[0], ctx.x[1], ctx.x[2], ctx.x[3], ctx.x[4], ctx.x[5], ctx.x[6], ctx.x[7], ctx.x[8], ctx.x[9], ctx.x[10], ctx.x[11], ctx.x[12], ctx.x[13], ctx.x[14]] };
        if kind == 1 {
            // a PHYSICAL interrupt: the guest's virtual timer. The kernel records it as an external-interrupt exit (a stale one resumes, the rest is a message the VMM answers).
            let iar = mmio_r32(GICC_BASE + 0x00C);
            let intid = iar & 0x3FF;
            let _ = k.vcpu_exited(vid, microkernel::ExitInfo { reason: hypervisor::svm::NEUTRAL_EXTERNAL_INTERRUPT, qualification: 0, gpa: 0, rip: vregs.rip, instr_len: 0 }, vregs);
            if let Some(Received::Fault { reply, .. }) = k.receive(vmm, &k.sealed_endpoint_cap(vmm, Rights::READ)).ok() {
                if intid == VTIMER_INTID {
                    let ctl: u64;
                    // SAFETY: reading the guest timer's live control register at EL2.
                    unsafe { asm!("mrs {}, cntv_ctl_el0", out(reg) ctl, options(nomem, nostack)) };
                    if on_physical_ppi(ctl) == Action::MaskAndInject {
                        let m = masked(ctl);
                        // SAFETY: masking the guest timer so its level output deasserts.
                        unsafe { asm!("msr cntv_ctl_el0, {}", "isb", in(reg) m, options(nomem, nostack)) };
                        if k.vcpu_inject_virq(&vcpu, VTIMER_INTID, VTIMER_PRIORITY).is_ok() {
                            injected += 1;
                        }
                    }
                    phys_fires += 1;
                }
                let _ = k.reply(vmm, &reply, 0, &[]);
                let _ = k.vcpu_poll(vid);
            } else {
                unexpected = 0xFFFF_0003;
            }
            if intid < 1020 {
                mmio_w32(GICC_BASE + 0x010, iar); // GICC_EOIR
            }
            if unexpected != 0 {
                break;
            }
            continue;
        }
        if kind != 0 {
            unexpected = 0x1000 | kind;
            break;
        }
        let ec = (esr >> 26) & 0x3F;
        match k.vcpu_exited_arm(vid, esr, hpfar, far, vregs) {
            ExitDisposition::Resume => {}
            ExitDisposition::Delivered { handler } => {
                let rx = k.receive(handler, &k.sealed_endpoint_cap(handler, Rights::READ));
                let Ok(Received::Fault { reply, .. }) = rx else {
                    unexpected = 0xFFFF_0001;
                    break;
                };
                let r = k.vcpu_regs(&vcpu).unwrap_or(vregs);
                let mut answer = 0u64;
                if ec == 0x16 {
                    match esr & 0xFFFF {
                        0 => {
                            finished = true;
                            answer = 1;
                        }
                        1 => reports.push(ctx.x[0]),
                        other => {
                            unexpected = 0x2000 | other;
                            answer = 1;
                        }
                    }
                } else {
                    unexpected = 0x4000 | (ec << 8) | (esr & 0xFF);
                    answer = 1;
                }
                let _ = k.vcpu_set_regs(&vcpu, r);
                let _ = k.reply(handler, &reply, answer, &[]);
                if k.vcpu_poll(vid) != VcpuPoll::Runnable && !finished {
                    break;
                }
            }
            ExitDisposition::Dead | ExitDisposition::NotRunning => {
                unexpected = 0x5000;
                break;
            }
        }
        if unexpected != 0 {
            break;
        }
    }
    save(&mut hw, &mut state);
    gich_write(GICH_HCR, 0);
    // SAFETY: back to the image's own state; the guest timer is left disabled.
    unsafe { asm!("msr cntv_ctl_el0, xzr", "msr cntvoff_el2, xzr", "isb", options(nomem, nostack)) };
    machine_leave(saved_hcr, saved_daif);
    let count = guest_word(data_real + 0x108);
    let log = [guest_word(data_real + 0x200), guest_word(data_real + 0x208), guest_word(data_real + 0x210)];

    puts("A64-VM3 run: exits=");
    put_dec(exits as u64);
    puts(" physical-fires=");
    put_dec(phys_fires as u64);
    puts(" injected=");
    put_dec(injected as u64);
    puts(" reports=[");
    for r in &reports {
        put_hex(*r);
        puts(" ");
    }
    puts("]");
    if unexpected != 0 {
        puts(" UNEXPECTED=");
        put_hex(unexpected);
    }
    puts("\n");

    check("A64-TEST vm3-the-timer-guest-ran-to-its-end-through-the-kernels-exit-path", finished && unexpected == 0 && reports.len() == 5, fails);
    check(
        "A64-TEST vm3-three-guest-timer-ticks-arrive-through-the-vgic (INTID 27 read from GICV_IAR each time)",
        count == 3 && log == [VTIMER_INTID; 3] && reports.first() == Some(&3),
        fails,
    );
    check("A64-TEST vm3-the-hypervisor-takes-exactly-one-physical-timer-interrupt-per-tick (masked after each, no storm)", phys_fires == 3 && injected == 3, fails);
    // the guest's virtual count starts at its own zero (CNTVOFF_EL2 = the physical count at creation): after three 1 ms ticks it reads well under one second of ticks
    let vct = reports.get(4).copied().unwrap_or(u64::MAX);
    check("A64-TEST vm3-the-guest-sees-virtual-time-from-its-own-offset (CNTVCT_EL0 small, CNTVOFF_EL2 set per guest)", vct > 0 && vct < freq, fails);
}

// ═══════════════════════════════════════════ F22b: 2 MiB STAGE-2 BLOCK DESCRIPTORS, FROM THE KERNEL'S MODEL, IN QEMU ═══════════════════════════════════════════

const SENT_B0: u32 = 0x424C_4B30;
const SENT_B1: u32 = 0x424C_4B31;

/// A guest over two 2 MiB frames (one read-write, one read-only), mapped by capability; the hardware tables carry TWO BLOCK descriptors (no level-3 table for them). The guest writes the start,
/// the middle and the last word of the read-write block and the host finds them at the same offsets in the real 2 MiB region; a store to the read-only block takes a LEVEL-2 permission fault.
pub fn run_blocks(fails: &mut u32) {
    puts("A64-VM4 begin: a guest over 2 MiB stage-2 block descriptors\n");
    // SAFETY: single core, boot time; the kernel is built INTO this static.
    #[allow(unsafe_code)]
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT4) };
    let Some(k) = real_kernel(slot, crate::authority::authority512(b"synt.aarch64.f22.vm.blk.00000001"), core::ptr::addr_of_mut!(KMEM4) as u64, KBIG_FRAMES, VM4_BOOT_TASKS) else {
        check("A64-TEST vm4-the-kernel-is-built-over-real-memory", false, fails);
        return;
    };
    blocks_body(k, fails);
}

#[allow(unsafe_code)]
#[inline(never)]
fn blocks_body(k: &mut Kernel, fails: &mut u32) {
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Some(ut) = k.create_root_untyped(1700) else {
        check("A64-TEST vm4-a-root-untyped-region-exists", false, fails);
        return;
    };
    #[allow(deprecated)]
    let vmm = k.spawn();
    let Some(guest) = make_guest(k, &ut, &hv, vmm, 0, 4, false, true) else {
        check("A64-TEST vm4-guest-created (stage-2 space, two 2 MiB frames mapped by capability, tables retyped and installed, VCPU bound and started)", false, fails);
        return;
    };
    check("A64-TEST vm4-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the VMM and the guest task)", k.task_rows_by_home().0 == 0, fails);
    let (vcpu, vttbr, blocks) = (guest.vcpu, guest.vttbr, guest.blocks);
    let [a_real, b_real] = guest.big_real;
    // SAFETY: the two 2 MiB frames are the kernel's own (inside KMEM4); B holds a sentinel at its first and last word.
    unsafe {
        core::ptr::write_volatile(b_real as *mut u32, SENT_B0);
        core::ptr::write_volatile((b_real + BIG_BYTES - 8) as *mut u32, SENT_B1);
    }
    let vid = vcpu.object();
    let (saved_hcr, saved_daif) = machine_enter(false);
    set_vttbr(vttbr);
    // SAFETY: CTX2 / EXIT are the scene's own statics, used by this single core only.
    let (ctxs, out) = unsafe { (&mut *core::ptr::addr_of_mut!(CTX2), &mut *core::ptr::addr_of_mut!(EXIT)) };
    let ctx = &mut ctxs[0];
    ctx.x = [0; 31];
    ctx.x[0] = 4;
    ctx.elr = GPA_CODE;
    ctx.spsr = 0x3C5;
    ctx.sp_el1 = 0;
    let mut reports: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    let (mut perm_l2, mut unexpected, mut finished, mut exits) = (0u32, 0u64, false, 0u32);
    let mut steps = 0u32;
    while !finished {
        steps += 1;
        if steps > 40 {
            unexpected = 0xFFFF_0000;
            break;
        }
        let Some(e) = k.vcpu_enter(vid) else {
            unexpected = 0xFFFF_0002;
            break;
        };
        ctx.elr = e.regs.rip;
        // SAFETY: the guest context is set up; this returns when the guest exits to EL2.
        let kind = unsafe { a64_vm_run(ctx, out) };
        exits += 1;
        let (esr, far, hpfar) = (out.esr, out.far, out.hpfar);
        let vregs = VcpuRegs { rip: ctx.elr, rsp: ctx.sp_el1, rflags: ctx.spsr, gp: [ctx.x[0], ctx.x[1], ctx.x[2], ctx.x[3], ctx.x[4], ctx.x[5], ctx.x[6], ctx.x[7], ctx.x[8], ctx.x[9], ctx.x[10], ctx.x[11], ctx.x[12], ctx.x[13], ctx.x[14]] };
        if kind != 0 {
            unexpected = 0x1000 | kind;
            break;
        }
        let ec = (esr >> 26) & 0x3F;
        match k.vcpu_exited_arm(vid, esr, hpfar, far, vregs) {
            ExitDisposition::Resume => {}
            ExitDisposition::Delivered { handler } => {
                let rx = k.receive(handler, &k.sealed_endpoint_cap(handler, Rights::READ));
                let Ok(Received::Fault { reply, .. }) = rx else {
                    unexpected = 0xFFFF_0001;
                    break;
                };
                let mut r = k.vcpu_regs(&vcpu).unwrap_or(vregs);
                let mut answer = 0u64;
                if ec == 0x16 {
                    match esr & 0xFFFF {
                        0 => {
                            finished = true;
                            answer = 1;
                        }
                        1 => reports.push(ctx.x[0] as u32),
                        other => {
                            unexpected = 0x2000 | other;
                            answer = 1;
                        }
                    }
                } else if ec == 0x24 {
                    let page = hypervisor::stage2::hpfar_ipa_page(hpfar);
                    let fsc = esr & 0x3F;
                    // a store to the read-only 2 MiB block: a PERMISSION fault at LEVEL 2 (DFSC 0b001110); the VMM refuses and skips the instruction
                    if page >= GPA_BIGB && page < GPA_BIGB + BIG_BYTES && fsc == 0b00_1110 && esr & (1 << 6) != 0 {
                        perm_l2 += 1;
                        r.rip = r.rip.wrapping_add(4);
                    } else {
                        unexpected = 0x3000 | fsc;
                        answer = 1;
                    }
                } else {
                    unexpected = 0x4000 | (ec << 8) | (esr & 0xFF);
                    answer = 1;
                }
                let _ = k.vcpu_set_regs(&vcpu, r);
                let _ = k.reply(handler, &reply, answer, &[]);
                if k.vcpu_poll(vid) != VcpuPoll::Runnable && !finished {
                    break;
                }
            }
            ExitDisposition::Dead | ExitDisposition::NotRunning => {
                unexpected = 0x5000;
                break;
            }
        }
        if unexpected != 0 {
            break;
        }
    }
    machine_leave(saved_hcr, saved_daif);
    // SAFETY: the guest is not running; both regions are the scene's own statics.
    let (a0, a1, a2, b0, b1) = unsafe {
        (
            core::ptr::read_volatile(a_real as *const u32),
            core::ptr::read_volatile((a_real + 0x10_0000) as *const u32),
            core::ptr::read_volatile((a_real + BIG_BYTES - 8) as *const u32),
            core::ptr::read_volatile(b_real as *const u32),
            core::ptr::read_volatile((b_real + BIG_BYTES - 8) as *const u32),
        )
    };
    puts("A64-VM4 run: exits=");
    put_dec(exits as u64);
    puts(" block-descriptors=");
    put_dec(blocks as u64);
    puts(" level2-permission-faults=");
    put_dec(perm_l2 as u64);
    puts(" reports=[");
    for r in &reports {
        put_hex(*r as u64);
        puts(" ");
    }
    puts("]");
    if unexpected != 0 {
        puts(" UNEXPECTED=");
        put_hex(unexpected);
    }
    puts("\n");
    check("A64-TEST vm4-the-block-guest-ran-to-its-end-through-the-kernels-exit-path", finished && unexpected == 0 && reports.len() == 6, fails);
    check(
        "A64-TEST vm4-a-2mib-stage2-block-round-trips-its-first-middle-and-last-word-and-the-host-memory-holds-them-at-the-same-offsets",
        reports.get(..3) == Some(&[0x1111_2222, 0x3333_4444, 0x5555_6666][..]) && (a0, a1, a2) == (0x1111_2222, 0x3333_4444, 0x5555_6666),
        fails,
    );
    check(
        "A64-TEST vm4-a-store-to-the-read-only-2mib-block-is-a-level-2-permission-fault-and-the-block-is-unchanged",
        perm_l2 == 1 && reports.get(3..) == Some(&[SENT_B0, SENT_B1, SENT_B0][..]) && (b0, b1) == (SENT_B0, SENT_B1),
        fails,
    );
    check("A64-TEST vm4-the-hardware-tables-carry-two-block-descriptors-for-the-two-2mib-frames", blocks == 2, fails);
}

// ═══════════════════════════════════════════ F22c: THE GICv2 MAINTENANCE INTERRUPT REFILLS THE LIST REGISTERS ═══════════════════════════════════════════

/// The VMM raises SIX virtual interrupts (INTIDs 50..=55, priorities in INTID order) for a guest with FOUR list registers. The first entry places four and requests the underflow maintenance interrupt
/// (`hypervisor::maint::hcr_for`); the guest drains its registers, the PHYSICAL maintenance interrupt (PPI 25) is taken at EL2, the hypervisor reads `GICH_MISR`, decides (`on_maintenance`), refills the
/// two that waited, and clears UIE. The guest sees all six in priority order and the hypervisor took exactly ONE maintenance interrupt (no storm, nothing lost).
pub fn run_maint(fails: &mut u32) {
    puts("A64-VM5 begin: the GICv2 maintenance interrupt refills the list registers (6 pending over 4 registers)\n");
    // SAFETY: single core, boot time; the kernel is built INTO this static.
    #[allow(unsafe_code)]
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT5) };
    let Some(k) = real_kernel(slot, crate::authority::authority512(b"synt.aarch64.f22.vm.mnt.00000001"), core::ptr::addr_of_mut!(KMEM5) as u64, KFRAMES5, VM5_BOOT_TASKS) else {
        check("A64-TEST vm5-the-kernel-is-built-over-real-memory", false, fails);
        return;
    };
    maint_body(k, fails);
}

#[allow(unsafe_code)]
#[inline(never)]
fn maint_body(k: &mut Kernel, fails: &mut u32) {
    use hypervisor::maint::{hcr_after, hcr_for, on_maintenance, MaintAction, MAINT_INTID};
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Some(ut) = k.create_root_untyped(32) else {
        check("A64-TEST vm5-a-root-untyped-region-exists", false, fails);
        return;
    };
    #[allow(deprecated)]
    let vmm = k.spawn();
    let Some(guest) = make_guest(k, &ut, &hv, vmm, 0, 5, true, false) else {
        check("A64-TEST vm5-guest-created (stage-2 space, GIC page mapped, VCPU bound and started)", false, fails);
        return;
    };
    check("A64-TEST vm5-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve holds the VMM and the guest task)", k.task_rows_by_home().0 == 0, fails);
    let (vcpu, vttbr) = (guest.vcpu, guest.vttbr);
    let vid = vcpu.object();
    let data_real = guest.real0 + 4096;
    // the physical side: the maintenance PPI (25) enabled at the distributor, the CPU interface open
    mmio_w32(GICD_BASE + 0x000, 1);
    mmio_w32(GICD_BASE + 0x400 + 24, 0x8080_8080);
    mmio_w32(GICD_BASE + 0x100, mmio_r32(GICD_BASE + 0x100) | (1 << MAINT_INTID));
    mmio_w32(GICC_BASE + 0x004, 0xFF);
    mmio_w32(GICC_BASE + 0x000, 1);
    let (saved_hcr, saved_daif) = machine_enter(true);
    set_vttbr(vttbr);
    // SAFETY: CTX2 / EXIT are the scene's own statics, used by this single core only.
    let (ctxs, out) = unsafe { (&mut *core::ptr::addr_of_mut!(CTX2), &mut *core::ptr::addr_of_mut!(EXIT)) };
    let ctx = &mut ctxs[0];
    ctx.x = [0; 31];
    ctx.x[0] = 5;
    ctx.elr = GPA_CODE;
    ctx.spsr = 0x3C5;
    ctx.sp_el1 = 0;
    let nlr = lr_count(gich_read(GICH_VTR));
    for i in 0..nlr.min(64) {
        gich_write(GICH_LR0 + 4 * i, 0);
    }
    // six interrupts, priority in INTID order (a lower value is more urgent)
    let mut raised = 0u32;
    for n in 0..6u32 {
        if k.vcpu_inject_virq(&vcpu, 50 + n, (0x10 * (n + 1)) as u8).is_ok() {
            raised += 1;
        }
    }
    let mut reports: alloc::vec::Vec<u64> = alloc::vec::Vec::new();
    let (mut maint_taken, mut refills, mut max_lr_used, mut unexpected, mut finished, mut exits) = (0u32, 0u32, 0usize, 0u64, false, 0u32);
    let mut steps = 0u32;
    while !finished {
        steps += 1;
        if steps > 60 {
            unexpected = 0xFFFF_0000;
            break;
        }
        let Some(e) = k.vcpu_enter(vid) else {
            unexpected = 0xFFFF_0002;
            break;
        };
        ctx.elr = e.regs.rip;
        // fill the EMPTY list registers from the kernel's pending set, then request an underflow maintenance interrupt iff a surplus remains
        let elrsr = gich_read(GICH_ELRSR0);
        let free = (0..nlr.min(32)).filter(|r| (elrsr >> r) & 1 != 0).count();
        let batch = k.vcpu_virq_take(vid, free);
        let mut placed = [(0u8, 0u32); BATCH_CAP];
        let n = assign_lrs(elrsr, nlr, &batch, &mut placed);
        // PLANT (`plant_s2_maint_no_refill`): the surplus is never handed over after the first entry -- the hypervisor takes the maintenance interrupt and does nothing with it.
        #[cfg(feature = "plant_s2_maint_no_refill")]
        let n = if refills > 0 { 0 } else { n };
        for (reg, val) in placed.iter().take(n) {
            gich_write(GICH_LR0 + 4 * (*reg as usize), *val);
        }
        max_lr_used = max_lr_used.max(n);
        let left = k.vcpu_pending_virqs(&vcpu).unwrap_or(0);
        gich_write(GICH_HCR, hcr_for(left));
        // SAFETY: the guest context is set up; this returns when the guest exits to EL2.
        let kind = unsafe { a64_vm_run(ctx, out) };
        exits += 1;
        let (esr, far, hpfar) = (out.esr, out.far, out.hpfar);
        let vregs = VcpuRegs { rip: ctx.elr, rsp: ctx.sp_el1, rflags: ctx.spsr, gp: [ctx.x[0], ctx.x[1], ctx.x[2], ctx.x[3], ctx.x[4], ctx.x[5], ctx.x[6], ctx.x[7], ctx.x[8], ctx.x[9], ctx.x[10], ctx.x[11], ctx.x[12], ctx.x[13], ctx.x[14]] };
        if kind == 1 {
            // a PHYSICAL interrupt: expected to be the maintenance interrupt
            let iar = mmio_r32(GICC_BASE + 0x00C);
            let intid = iar & 0x3FF;
            let _ = k.vcpu_exited(vid, microkernel::ExitInfo { reason: hypervisor::svm::NEUTRAL_EXTERNAL_INTERRUPT, qualification: 0, gpa: 0, rip: vregs.rip, instr_len: 0 }, vregs);
            if let Some(Received::Fault { reply, .. }) = k.receive(vmm, &k.sealed_endpoint_cap(vmm, Rights::READ)).ok() {
                if intid == MAINT_INTID {
                    maint_taken += 1;
                    let misr = gich_read(hypervisor::vgic::GICH_MISR);
                    let left_now = k.vcpu_pending_virqs(&vcpu).unwrap_or(0);
                    let action = on_maintenance(misr, left_now);
                    if action == MaintAction::Refill {
                        refills += 1;
                    }
                    // silence the level interrupt NOW (UIE cleared when nothing is left) so it cannot re-assert while we return to the loop head, which refills and re-requests as needed
                    gich_write(GICH_HCR, hcr_after(action, 0));
                } else {
                    unexpected = 0x6000 | intid as u64;
                }
                let _ = k.reply(vmm, &reply, 0, &[]);
                let _ = k.vcpu_poll(vid);
            } else {
                unexpected = 0xFFFF_0003;
            }
            if intid < 1020 {
                mmio_w32(GICC_BASE + 0x010, iar);
            }
            if unexpected != 0 {
                break;
            }
            if maint_taken > 6 {
                unexpected = 0xFFFF_0004; // a storm
                break;
            }
            continue;
        }
        if kind != 0 {
            unexpected = 0x1000 | kind;
            break;
        }
        let ec = (esr >> 26) & 0x3F;
        match k.vcpu_exited_arm(vid, esr, hpfar, far, vregs) {
            ExitDisposition::Resume => {}
            ExitDisposition::Delivered { handler } => {
                let rx = k.receive(handler, &k.sealed_endpoint_cap(handler, Rights::READ));
                let Ok(Received::Fault { reply, .. }) = rx else {
                    unexpected = 0xFFFF_0001;
                    break;
                };
                let r = k.vcpu_regs(&vcpu).unwrap_or(vregs);
                let mut answer = 0u64;
                if ec == 0x16 {
                    match esr & 0xFFFF {
                        0 => {
                            finished = true;
                            answer = 1;
                        }
                        1 => reports.push(ctx.x[0]),
                        other => {
                            unexpected = 0x2000 | other;
                            answer = 1;
                        }
                    }
                } else {
                    unexpected = 0x4000 | (ec << 8) | (esr & 0xFF);
                    answer = 1;
                }
                let _ = k.vcpu_set_regs(&vcpu, r);
                let _ = k.reply(handler, &reply, answer, &[]);
                if k.vcpu_poll(vid) != VcpuPoll::Runnable && !finished {
                    break;
                }
            }
            ExitDisposition::Dead | ExitDisposition::NotRunning => {
                unexpected = 0x5000;
                break;
            }
        }
        if unexpected != 0 {
            break;
        }
    }
    gich_write(GICH_HCR, 0);
    machine_leave(saved_hcr, saved_daif);
    let count = guest_word(data_real + 0x108);
    puts("A64-VM5 run: exits=");
    put_dec(exits as u64);
    puts(" raised=");
    put_dec(raised as u64);
    puts(" list-registers=");
    put_dec(nlr as u64);
    puts(" maintenance-interrupts=");
    put_dec(maint_taken as u64);
    puts(" refills=");
    put_dec(refills as u64);
    puts(" reports=[");
    for r in &reports {
        put_hex(*r);
        puts(" ");
    }
    puts("]");
    if unexpected != 0 {
        puts(" UNEXPECTED=");
        put_hex(unexpected);
    }
    puts("\n");
    let want = [50u64, 51, 52, 53, 54, 55];
    check("A64-TEST vm5-the-maintenance-guest-ran-to-its-end-through-the-kernels-exit-path", finished && unexpected == 0 && reports.len() == 7 && nlr == 4 && raised == 6, fails);
    check(
        "A64-TEST vm5-all-six-virtual-interrupts-arrive-in-priority-order-though-only-four-list-registers-exist",
        count == 6 && reports.first() == Some(&6) && reports.get(1..) == Some(&want[..]) && max_lr_used <= nlr,
        fails,
    );
    check("A64-TEST vm5-the-surplus-took-exactly-one-maintenance-interrupt-and-one-refill-and-no-storm", maint_taken == 1 && refills == 1, fails);
    check("A64-TEST vm5-the-kernels-pending-set-is-drained-nothing-is-lost", k.vcpu_pending_virqs(&vcpu) == Some(0), fails);
}
