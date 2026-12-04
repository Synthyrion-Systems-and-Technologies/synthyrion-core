// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22 on RISC-V, the QEMU scene: the RV64 VCPU kernel object (`microkernel::vcpu::rv`) driven by a minimal VMM loop that serves ONE exit kind, the guest's SBI `ecall`.**
//!
//! The roles, each as in the x86 scene: this file is the ARCH LAYER (it turns the kernel's G-stage model into a hardware Sv39x4 table, writes `hgatp`, `hideleg` and `hvip`, `sret`s into the
//! guest with its registers and reports the trap) and the VMM (a loop that `receive`s the fault message the kernel raised for the guest's exit, reads the SBI arguments out of the VCPU's
//! register file through its capability, writes the result and the next pc, and replies). The kernel object, the capabilities and the fault message are the portable part.
//!
//! The guest, written in assembly below: it enables its own software interrupt, and a virtual supervisor software interrupt injected through `hvip` (`rvcpu_inject`) is taken by ITS handler,
//! which prints `I` through the SBI legacy console call; then the guest asks the SBI base extension for the specification version (`a1` must come back as 2), prints `O`, `K` and a newline,
//! and shuts down. Every SBI call is an `ecall` from VS-mode (`scause` 10): an exit, a fault message, a reply. The VMM's console collects `IOK\n`; the shutdown call stops the VCPU (reply word 1).
//!
//! LIMITS, stated: the guest's `sp`, `gp` and `tp` are not virtualised (the kernel's trap stub and compiled code run on the kernel's own; the register-carrying entry does not load `x2..x4` and reports them as zero); one hart;
//! the `hvip` line is cleared by the VMM right after the entry that carried it (a software interrupt the guest handles at once); VM strength (QEMU TCG), not silicon.
//!
//! PLANTS (cargo features, never shipped; each forwards to a `microkernel` plant): `plant_rv_unbound_start` (a VCPU can be started without being bound) and `plant_rv_inject_noauth`
//! (a READ-only capability injects through `hvip`). Each turns a NAMED check below RED.
#![allow(deprecated)] // `Kernel::spawn` is the retained first-party boot spawn the sibling scenes use
use crate::hext::{self, enter_with_regs, guest_regs, last_observed, trapped};
use crate::{check, puts};
use alloc::string::String;
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use synthyrion_rv64::hext::{g_leaf, gpa_index, g_table, GPerms};
use hypervisor::Perms;
use synthyrion_capauth::SealedCap;
use microkernel::{ExitDisposition, HvError, Kernel, Received, RetypeKind, RvExit, RvRegs, RvVirq, VcpuPoll, VcpuState, RV_EXIT_VS_ECALL, RV_VSEIP, RV_VSSIP, RV_VSTIP};

#[allow(unsafe_code)] // the guest program can only be written in assembly
mod rvm_asm {
    core::arch::global_asm!(
        r#"
    .section .text, "ax"
    .option push
    .option norvc
    .balign 4
    .global rv_rvm_guest_start
rv_rvm_guest_start:
    li      t0, 6
    beq     a5, t0, rv_sp0_main     // a5 == 6: the sp = 0 guest below (F25d)
    li      t0, 5
    beq     a5, t0, rv_spin_main    // a5 == 5: the spinning guest below (F25d)
    li      t0, 4
    beq     a5, t0, rv_sptp_main    // a5 == 4: the sp/gp/tp guest below (F25d)
    li      t0, 3
    beq     a5, t0, rv_stc_main     // a5 == 3: the Sstc timer guest below (F25d)
    li      t0, 2
    beq     a5, t0, rv_virq_main    // a5 == 2: the virtual timer / external interrupt guest below (F25d)
    bnez    a5, rv_vs_main          // a5 != 0: the VS-CSR guest below (F25d); the VMM loads a5 = 0 for the guest that follows
    la      t0, rv_rvm_handler
    csrw    stvec, t0               // the guest's own vstvec
    li      t0, 2
    csrs    sie, t0                 // vsie.SSIE
    csrsi   sstatus, 2              // vsstatus.SIE: a pending, delegated VSSIP is taken here
    nop
    li      a7, 0x10                // SBI base extension
    li      a6, 0                   // get_spec_version
    ecall
    li      t0, 2
    bne     a1, t0, 7f              // the VMM must answer 2
    li      a7, 1                   // legacy console putchar
    li      a0, 0x4f                // 'O'
    ecall
    li      a0, 0x4b                // 'K'
    ecall
    li      a0, 10                  // newline
    ecall
    li      a7, 8                   // legacy shutdown
    ecall
1:  j       1b
7:  li      a7, 1
    li      a0, 0x58                // 'X': the VMM answered the version wrongly
    ecall
    li      a7, 8
    ecall
    j       1b
    .balign 4
rv_rvm_handler:
    li      a7, 1
    li      a0, 0x49                // 'I'
    ecall
    li      t5, 2
    csrc    sip, t5                 // clear SSIP (the alias of hvip.VSSIP)
    sret
    // F25d: the VS-CSR guest. a0 is its identity (a letter). It writes it into ITS vsscratch (`sscratch` seen from VS-mode), prints it through the SBI legacy console, reads vsscratch back and prints
    // what it finds, then shuts down. If the hart's VS CSRs are switched per VCPU, the second letter is its own identity again; if another guest ran in between and nothing switched them, it is
    // the other guest's.
    .balign 4
rv_vs_main:
    csrw    sscratch, a0
    li      a7, 1
    ecall
    csrr    a0, sscratch
    li      a7, 1
    ecall
    li      a7, 8
    ecall
2:  j       2b
    // F25d: the virtual TIMER / EXTERNAL interrupt guest. It points its own vstvec at a handler, enables STIE and SEIE in its vsie and SIE in its vsstatus, prints `R` (the VMM raises a line NOW, through
    // the capability, in the hvip image of THIS VCPU only), spins a few instructions so a pending delegated line is taken, prints `Z` and shuts down. The handler prints `T` for a supervisor timer
    // interrupt (scause code 5) and `E` for an external one (code 9) -- the guest's OWN handler is the evidence -- and returns.
    .balign 4
rv_virq_main:
    la      t0, rv_virq_handler
    csrw    stvec, t0
    li      t0, 0x220               // vsie.STIE (bit 5) | vsie.SEIE (bit 9)
    csrs    sie, t0
    csrsi   sstatus, 2              // vsstatus.SIE
    li      a7, 1
    li      a0, 0x52                // 'R'
    ecall
    nop
    nop
    nop
    nop
    li      a7, 1
    li      a0, 0x5a                // 'Z'
    ecall
    li      a7, 8
    ecall
3:  j       3b
    .balign 4
rv_virq_handler:
    csrr    t1, scause
    andi    t1, t1, 0xff
    li      t2, 5
    li      a7, 1
    li      a0, 0x54                // 'T': a supervisor timer interrupt
    beq     t1, t2, 4f
    li      a0, 0x45                // 'E': anything else that arrives here (the external line)
4:  ecall
    sret
    // F25d: the Sstc timer guest. The VMM never writes hvip for it: a timer interrupt reaches it ONLY because its own `stimecmp` (= vstimecmp) is in the past. a0 = 1 (guest A) arms the timer at
    // time + 1; a0 = 2 (guest B) sets it to the maximum (never). SIE stays clear until after the `R` call, so the timer cannot fire before the guest has exited once; on its next entry A sets SIE and the
    // timer, already expired, is taken at once (its handler prints `T` and quiets the timer); B spins and never takes one. Both then print `Z`.
    .balign 4
rv_stc_main:
    la      t0, rv_stc_handler
    csrw    stvec, t0
    li      t0, 0x20
    csrs    sie, t0                 // vsie.STIE
    li      t0, -1
    li      t1, 1
    bne     a0, t1, 5f
    rdtime  t0
    addi    t0, t0, 1
5:  csrw    0x14d, t0               // stimecmp (vstimecmp from VS-mode)
    li      a7, 1
    li      a0, 0x52                // 'R'
    ecall
    csrsi   sstatus, 2              // vsstatus.SIE: an expired timer is taken now
    li      t3, 200000
6:  addi    t3, t3, -1
    bnez    t3, 6b                  // a bounded spin: B waits for a timer that must not come
    li      a7, 1
    li      a0, 0x5a                // 'Z'
    ecall
    li      a7, 8
    ecall
8:  j       8b
    .balign 4
rv_stc_handler:
    li      t0, -1
    csrw    0x14d, t0               // quiet the timer
    li      a7, 1
    li      a0, 0x54                // 'T'
    ecall
    sret
    // F25d: the sp/gp/tp guest. a0 is its identity letter. It sets sp (a stack of its own in the data page: 0x2800 + 0x100 * (a0 & 1)), gp = a0 + 0x20 and tp = a0, stores its letter through sp, prints
    // `R`, and after the other VCPU has run reads back and prints gp, tp and the word it stored through sp. The kernel's own sp, gp and tp would be none of these.
    .balign 4
rv_sptp_main:
    andi    t0, a0, 1
    slli    t0, t0, 8
    li      sp, 0x2800
    add     sp, sp, t0
    addi    gp, a0, 0x20
    mv      tp, a0
    sd      a0, 0(sp)
    li      a7, 1
    li      a0, 0x52                // 'R'
    ecall
    li      a7, 1
    mv      a0, gp
    ecall                           // gp: the lower-case letter
    li      a7, 1
    mv      a0, tp
    ecall                           // tp: the letter
    li      a7, 1
    ld      a0, 0(sp)
    ecall                           // the word stored through sp: the letter
    li      a7, 8
    ecall
9:  j       9b
    // F25d: the SPINNING guest. It counts in the data page (0x2000) and never stops on its own -- except that the count is bounded at 3,000,000 so a host that fails to take the hart back (the planted
    // fault) ends the run with a named FAIL instead of a hang. Under a correct host the timer preempts it long before.
    .balign 4
rv_spin_main:
    li      t2, 0x2000
    li      t3, 3000000
7:  ld      t1, 0(t2)
    addi    t1, t1, 1
    sd      t1, 0(t2)
    addi    t3, t3, -1
    bnez    t3, 7b
    li      a7, 1
    li      a0, 0x58                // 'X': the bound was reached WITHOUT being preempted
    ecall
    li      a7, 8
    ecall
8:  j       8b
    // F25d: the sp = 0 guest. It sets sp to ZERO, exits (`S`), and after the resume prints what sp holds, as a digit: `0` when the zero survived the trap and the resume, `1` when something loaded 1.
    .balign 4
rv_sp0_main:
    mv      sp, zero
    li      a7, 1
    li      a0, 0x53                // 'S'
    ecall
    addi    a0, sp, 0x30            // '0' + sp
    li      a7, 1
    ecall
    li      a7, 8
    ecall
8:  j       8b
    .global rv_rvm_guest_end
rv_rvm_guest_end:
    .option pop
"#
    );
}

extern "C" {
    fn rv_rvm_guest_start();
    fn rv_rvm_guest_end();
}

/// BOOT-SAFETY (12z): the scene kernel is built INTO this static (`Kernel::init_in`), never held in a local (a `Kernel` is about 51 KB).
static mut RVM_KERNEL: Option<Kernel> = None;

/// HEAPROW-INBOX-1c: the tasks a VM scene makes before the hand-off: the VMM and up to two guest tasks (the measured maximum of the seven scenes, which share this builder).
pub(crate) const RVM_BOOT_TASKS: usize = 3;
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the rvm scenes (frames, reserve not counted); the arena is derived from it.
// measured use 24 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const RVM_USED_FRAMES: usize = 106;
pub(crate) const RVM_ARENA_FRAMES: usize = crate::arena::arena_frames(RVM_USED_FRAMES, RVM_BOOT_TASKS);

#[allow(unsafe_code)]
fn kernel() -> &'static mut Kernel {
    // SAFETY: one hart, this scene runs once and strictly sequentially: the borrow handed out here is the only one.
    unsafe {
        let slot = &mut *core::ptr::addr_of_mut!(RVM_KERNEL);
        crate::arena::close(slot.as_ref(), "rvm", RVM_BOOT_TASKS);
        Kernel::init_in_with_arena_reserve(slot, crate::authority::authority512(b"synt.riscv64.rvcpu.scene.0001"), RVM_ARENA_FRAMES, RVM_BOOT_TASKS)
    }
}

/// Where the guest's pages live on the host: the arena pages `hext.rs` owns, and the frame each is made from.
struct HostPage {
    frame_base: u64,
    host_pa: u64,
}

/// The arch layer's half of the G-stage: turn the kernel's EPT model (guest page -> host frame, with permissions) into the Sv39x4 table behind `hgatp`, translating each host frame to the
/// arena page standing in for it. Returns false when a mapping cannot be expressed (the call would have been refused by the checked constructors).
fn build_gstage(k: &Kernel, ept: &synthyrion_capauth::SealedCap, pages: &[HostPage]) -> bool {
    let base = hext::arena_base();
    let (root, l1, l0) = (base + hext::ROOT_OFF as u64, base + hext::L1_OFF as u64, base + hext::L0_OFF as u64);
    for i in 0..512usize {
        hext::put64(l0, i, 0);
        hext::put64(l1, i, 0);
    }
    for i in 0..2048usize {
        hext::put64(root, i, 0);
    }
    // The kernel keeps no EPT model since HEAP-1 E1 (0498a496d: an EPT is paging structures in retyped frames; `Kernel::ept_model` went with the model). The arch layer walks the leaves
    // instead, as the x86 scene does (`ept_id_of`, then `ept_leaf_from` from 0, passing each leaf's end back): one call a mapping, in guest-address order. The walk is counted: every leaf
    // moves `from` forward by at least a page, and a guest address that cannot move forward ends it.
    let Some(eid) = k.ept_id_of(ept) else { return false };
    let ok = (|| -> Result<(), synthyrion_rv64::hext::HextError> {
        hext::put64(root, gpa_index(2, 0)?, g_table(l1)?);
        hext::put64(l1, gpa_index(1, 0)?, g_table(l0)?);
        let mut from = 0u64;
        while let Some((gpa, hpa, len, perms)) = k.ept_leaf_from(eid, from) {
            if len != 4096 {
                return Err(synthyrion_rv64::hext::HextError::Misaligned(len));
            }
            let Some(p) = pages.iter().find(|p| p.frame_base == hpa) else { return Err(synthyrion_rv64::hext::HextError::Misaligned(hpa)) };
            hext::put64(l0, gpa_index(0, gpa)?, g_leaf(p.host_pa, GPerms { r: perms.read, w: perms.write, x: perms.execute })?);
            from = match gpa.checked_add(len) {
                Some(next) => next,
                None => break,
            };
        }
        Ok(())
    })();
    ok.is_ok()
}

fn rx(k: &mut Kernel, who: u64) -> Result<Received, SysResult> {
    let cap = k.sealed_endpoint_cap(who, Rights::READ);
    k.receive(who, &cap)
}

pub(crate) fn run(fails: &mut u32) {
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);

    // ── the refusals the planted faults aim at (these run without a hart: they are the capability model, here in the boot image) ──
    let unbound = k.rvcpu_new_unbound(&hv);
    let unbound_refused = matches!(&unbound, Ok(c) if k.rvcpu_start(c) == Err(HvError::Invalid));
    check("RV64-TEST rvm-a-vcpu-started-unbound-is-refused (born unbound, rvcpu_start is Invalid until bound)", unbound_refused, fails);

    let ept = match k.ept_create(&hv) {
        Ok(e) => e,
        Err(_) => {
            check("RV64-TEST rvm-g-stage-root-created", false, fails);
            return;
        }
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check("RV64-TEST rvm-untyped-region", false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check("RV64-TEST rvm-frames", false, fails);
        return;
    };
    let (vmm, task) = (k.spawn(), k.spawn());
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 1: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    let handler_ok = k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
    let vcpu = match k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) {
        Ok(v) => v,
        Err(_) => {
            check("RV64-TEST rvm-vcpu-created", false, fails);
            return;
        }
    };
    let vid = vcpu.object();
    let ro = vcpu.attenuate(Rights::READ);
    let inject_refused = k.rvcpu_inject(&ro, RvVirq::Software) == Err(HvError::Denied) && k.rvcpu_pending_hvip(&vcpu) == Some(0);
    check("RV64-TEST rvm-an-injection-without-write-authority-is-refused (a READ-only capability, nothing queued)", inject_refused, fails);

    // ── the guest's memory: one code page (read + execute) and one data page, made from two frames the VMM holds ──
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check("RV64-TEST rvm-frame-bases", false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let mut regs = RvRegs::default();
    regs.pc = 0x1000;
    let setup = handler_ok && mapped && n > 0 && n < 4096 && k.rvcpu_set_regs(&vcpu, regs).is_ok() && k.rvcpu_inject(&vcpu, RvVirq::Software).is_ok() && k.rvcpu_start(&vcpu).is_ok();
    check("RV64-TEST rvm-vcpu-bound-mapped-injected-and-started (code RX and data RW from retyped frames, VSSIP raised through the capability)", setup, fails);
    if !setup {
        return;
    }

    // ── the VMM loop: enter, report the trap, serve the SBI ecall, reply ──
    hext::reset_vs_state();
    let mut console = String::new();
    let mut served = 0u32;
    let mut protocol_ok = true;
    let mut stopped_by_vmm = false;
    for _ in 0..32 {
        let Some(entry) = k.rvcpu_enter(vid) else { break };
        if !build_gstage(k, &ept, &pages) {
            protocol_ok = false;
            break;
        }
        let hg = match synthyrion_rv64::hext::hgatp(synthyrion_rv64::hext::HGATP_MODE_SV39X4, 1, base + hext::ROOT_OFF as u64) {
            Ok(v) => v,
            Err(_) => {
                protocol_ok = false;
                break;
            }
        };
        hext::csrw!("0x680", hg);
        hext::csrw!("0x603", RV_VSSIP | RV_VSTIP | RV_VSEIP);
        hext::csrw!("0x645", entry.hvip);
        hext::hfence_gvma();
        puts("RV64-RVM entering pc=");
        crate::put_hex(entry.regs.pc);
        puts(" hvip=");
        crate::put_hex(entry.hvip);
        puts("
");
        enter_with_regs(entry.regs.pc, &entry.regs.x);
        puts("RV64-RVM back
");
        hext::csrw!("0x645", 0);
        // the software interrupt was carried by this entry and the guest handles it at once: the VMM clears the line (a timer or external line stays until the VMM clears it)
        if entry.hvip & RV_VSSIP != 0 {
            let _ = k.rvcpu_clear(&vcpu, RvVirq::Software);
        }
        if !trapped() {
            protocol_ok = false;
            break;
        }
        let o = last_observed();
        let mut x = guest_regs();
        puts("RV64-RVM exit scause=");
        crate::put_hex(o.scause);
        puts(" sepc=");
        crate::put_hex(o.sepc);
        puts(" a7=");
        crate::put_hex(x[17]);
        puts(" a0=");
        crate::put_hex(x[10]);
        puts("
");
        x[0] = 0;
        let exit = RvExit { scause: o.scause, htval: o.htval, stval: o.stval, htinst: 0 };
        let disp = k.rvcpu_exited(vid, exit, RvRegs { pc: o.sepc, x });
        let ExitDisposition::Delivered { handler } = disp else {
            protocol_ok = false;
            break;
        };
        if handler != vmm {
            protocol_ok = false;
            break;
        }
        // ── the VMM: receive the fault message and serve it ──
        let Ok(Received::Fault { task: t, fault, reply }) = rx(k, vmm) else {
            protocol_ok = false;
            break;
        };
        if t != task || fault.addr != RV_EXIT_VS_ECALL {
            protocol_ok = false; // the one exit kind this VMM serves is the SBI ecall
            break;
        }
        let Some(mut r) = k.rvcpu_regs(&vcpu) else {
            protocol_ok = false;
            break;
        };
        let (eid, fid) = (r.x[17], r.x[16]);
        let mut word = 0u64;
        match (eid, fid) {
            (0x10, 0) => {
                r.x[10] = 0; // SBI_SUCCESS
                r.x[11] = 2; // specification version 0.2
            }
            (1, _) => {
                console.push(r.x[10] as u8 as char); // legacy console putchar
                r.x[10] = 0;
            }
            (8, _) => word = 1, // legacy shutdown: stop the VCPU
            _ => r.x[10] = u64::MAX - 1, // SBI_ERR_NOT_SUPPORTED (-2)
        }
        r.pc += 4; // past the ecall
        if k.rvcpu_set_regs(&vcpu, r).is_err() || k.reply(vmm, &reply, word, &[]) != SysResult::Ok(0) {
            protocol_ok = false;
            break;
        }
        served += 1;
        match k.rvcpu_poll(vid) {
            VcpuPoll::Runnable => {}
            VcpuPoll::Stopped => {
                stopped_by_vmm = word == 1;
                break;
            }
            _ => {
                protocol_ok = false;
                break;
            }
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM console=");
    for c in console.chars() {
        if c == '\n' {
            puts("\\n");
        } else {
            let mut b = [0u8; 4];
            puts(c.encode_utf8(&mut b));
        }
    }
    puts(" served=");
    crate::put_dec(u64::from(served));
    puts("\n");
    check(
        "RV64-TEST rvm-guest-sbi-ecalls-are-fault-messages-served-by-the-vmm (console IOK, base spec version 2, shutdown stops the VCPU)",
        protocol_ok && console == "IOK\n" && served == 6 && stopped_by_vmm && k.rvcpu_state(&vcpu) == Some(VcpuState::Stopped) && k.rvcpu_exit_count(&vcpu) == Some(6),
        fails,
    );
    check("RV64-TEST rvm-hvip-injection-reached-the-guest-handler (the first character is the handler's I)", console.starts_with('I'), fails);
}

/// One VMM step of one VCPU: enter it (loading ITS VS-level CSR image into the hart), take its trap, save the hart's VS CSRs back into the VCPU, serve the SBI call it made (legacy putchar
/// to `console`, legacy shutdown stops it) and reply. `false` when the protocol broke.
fn vs_step(k: &mut Kernel, vcpu: &SealedCap, vmm: u64, ept: &SealedCap, pages: &[HostPage], console: &mut String) -> bool {
    let vid = vcpu.object();
    let Some(entry) = k.rvcpu_enter(vid) else { return false };
    if !build_gstage(k, ept, pages) {
        return false;
    }
    let Ok(hg) = synthyrion_rv64::hext::hgatp(synthyrion_rv64::hext::HGATP_MODE_SV39X4, 1, hext::arena_base() + hext::ROOT_OFF as u64) else { return false };
    hext::csrw!("0x680", hg);
    hext::csrw!("0x603", RV_VSSIP | RV_VSTIP | RV_VSEIP);
    hext::csrw!("0x645", entry.hvip);
    hext::hfence_gvma();
    hext::load_vs(&entry.vs);
    enter_with_regs(entry.regs.pc, &entry.regs.x);
    hext::csrw!("0x645", 0);
    if !trapped() {
        return false;
    }
    // what this guest left in the hart's VS CSRs belongs to THIS VCPU
    let vs = hext::read_vs();
    let o = last_observed();
    let mut x = guest_regs();
    x[0] = 0;
    let _ = k.rvcpu_save_vs(vid, vs);
    let exit = RvExit { scause: o.scause, htval: o.htval, stval: o.stval, htinst: 0 };
    let ExitDisposition::Delivered { handler } = k.rvcpu_exited(vid, exit, RvRegs { pc: o.sepc, x }) else { return false };
    if handler != vmm {
        return false;
    }
    let Ok(Received::Fault { fault, reply, .. }) = rx(k, vmm) else { return false };
    if fault.addr != RV_EXIT_VS_ECALL {
        return false;
    }
    let Some(mut r) = k.rvcpu_regs(vcpu) else { return false };
    let mut word = 0u64;
    match r.x[17] {
        1 => console.push(r.x[10] as u8 as char),
        8 => word = 1,
        _ => return false,
    }
    r.x[10] = 0;
    r.pc += 4;
    if k.rvcpu_set_regs(vcpu, r).is_err() || k.reply(vmm, &reply, word, &[]) != SysResult::Ok(0) {
        return false;
    }
    matches!(k.rvcpu_poll(vid), VcpuPoll::Runnable | VcpuPoll::Stopped)
}

/// **F25d: the VS-level CSRs are per VCPU.** Two VCPUs run the same guest program (a0 = `A` or `B`), interleaved A, B, A, B, A, B: each writes its letter into ITS `vsscratch`, prints it, runs
/// the OTHER guest in between, reads its `vsscratch` back and prints what it finds. With the image switched per VCPU the console is `ABAB`; with the hart's registers shared (planted:
/// `plant_rv_vs_hart`) the second `A` reads `B`'s value and the console is `ABBB`.
pub(crate) fn run_vs(fails: &mut u32) {
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Ok(ept) = k.ept_create(&hv) else {
        check("RV64-TEST rvm-vs-csrs-are-per-vcpu (setup: G-stage)", false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check("RV64-TEST rvm-vs-csrs-are-per-vcpu (setup: untyped)", false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check("RV64-TEST rvm-vs-csrs-are-per-vcpu (setup: frames)", false, fails);
        return;
    };
    let vmm = k.spawn();
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check("RV64-TEST rvm-vs-csrs-are-per-vcpu (setup: frame bases)", false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    // two VCPUs, each bound to its own task whose faults go to the VMM; a5 = 1 selects the VS-CSR guest, a0 is its identity
    let mut vcpus: alloc::vec::Vec<SealedCap> = alloc::vec::Vec::new();
    let mut setup = mapped && n > 0 && n < 4096;
    for letter in [b'A', b'B'] {
        let task = k.spawn();
        setup = setup && k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
        match k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) {
            Ok(c) => {
                let mut r = RvRegs::default();
                r.pc = 0x1000;
                r.x[15] = 1;
                r.x[10] = u64::from(letter);
                setup = setup && k.rvcpu_set_regs(&c, r).is_ok() && k.rvcpu_start(&c).is_ok();
                vcpus.push(c);
            }
            Err(_) => setup = false,
        }
    }
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 2: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    if !setup || vcpus.len() != 2 {
        check("RV64-TEST rvm-vs-csrs-are-per-vcpu (setup: two VCPUs started on the VS-CSR guest)", false, fails);
        return;
    }
    hext::reset_vs_state();
    let mut console = String::new();
    let mut ok = true;
    for step in [0usize, 1, 0, 1, 0, 1] {
        let c = vcpus[step].clone();
        if !vs_step(k, &c, vmm, &ept, &pages, &mut console) {
            ok = false;
            break;
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-VS console=");
    puts(&console);
    puts("\n");
    check("RV64-TEST rvm-vs-csrs-are-per-vcpu (two VCPUs interleaved A,B,A,B: each reads back ITS OWN vsscratch after the other ran, console ABAB)", ok && console == "ABAB", fails);
}

/// **F25d: the virtual TIMER and EXTERNAL interrupt lines reach the right guest's own handler.** Two VCPUs run the interrupt guest interleaved. Each prints `R` and the VMM raises a line in ITS hvip image
/// only: a TIMER line (VSTIP) in A's, an EXTERNAL line (VSEIP) in B's. A's own handler must print `T`, B's own `E`; neither may see the other's line, and both then print `Z`. Console `RRTEZZ`.
/// Planted: `plant_rv_virq_no_vstip` (the timer line is never raised: A has no `T`), `plant_rv_virq_wrong_vcpu` (an entry carries the previous entry's lines: the handlers fire on the wrong VCPUs).
pub(crate) fn run_virq(fails: &mut u32) {
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let name = "RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers";
    let Ok(ept) = k.ept_create(&hv) else {
        check("RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers (setup: G-stage)", false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check("RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers (setup: untyped)", false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check("RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers (setup: frames)", false, fails);
        return;
    };
    let vmm = k.spawn();
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check("RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers (setup: frame bases)", false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let mut vcpus: alloc::vec::Vec<SealedCap> = alloc::vec::Vec::new();
    let mut setup = mapped && n > 0 && n < 4096;
    for _ in 0..2 {
        let task = k.spawn();
        setup = setup && k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
        match k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) {
            Ok(c) => {
                let mut r = RvRegs::default();
                r.pc = 0x1000;
                r.x[15] = 2; // a5 = 2: the interrupt guest
                setup = setup && k.rvcpu_set_regs(&c, r).is_ok() && k.rvcpu_start(&c).is_ok();
                vcpus.push(c);
            }
            Err(_) => setup = false,
        }
    }
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 3: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    if !setup || vcpus.len() != 2 {
        check("RV64-TEST rvm-vs-timer-and-external-interrupts-reach-their-own-vcpus-handlers (setup: two VCPUs started on the interrupt guest)", false, fails);
        return;
    }
    hext::reset_vs_state();
    let mut console = String::new();
    let mut ok = true;
    // 0 = A, 1 = B. After each VCPU's FIRST step (its `R`) the VMM raises that VCPU's line; after a VCPU's handler printed, the VMM clears the line it served.
    for (i, step) in [0usize, 1, 0, 1, 0, 1].into_iter().enumerate() {
        let c = vcpus[step].clone();
        let before = console.len();
        if !vs_step(k, &c, vmm, &ept, &pages, &mut console) {
            ok = false;
            break;
        }
        let printed = console.as_bytes().get(before).copied();
        match (i, printed) {
            (0, Some(b'R')) => ok &= k.rvcpu_inject(&c, RvVirq::Timer).is_ok(),
            (1, Some(b'R')) => ok &= k.rvcpu_inject(&c, RvVirq::External).is_ok(),
            (2, Some(b'T')) => ok &= k.rvcpu_clear(&c, RvVirq::Timer).is_ok(),
            (3, Some(b'E')) => ok &= k.rvcpu_clear(&c, RvVirq::External).is_ok(),
            _ => {}
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-VIRQ console=");
    puts(&console);
    puts("\n");
    check(
        &alloc::format!("{name} (A is raised a TIMER line and B an EXTERNAL line: A's own handler prints T, B's prints E, neither sees the other's, console RRTEZZ)"),
        ok && console == "RRTEZZ",
        fails,
    );
}

/// **F25d: the Sstc timer fires ON ITS OWN, per VCPU, with no `hvip` write.** Two VCPUs run the Sstc guest interleaved A, B, A, B, A, B. A arms its `stimecmp` at `time + 1`, B at the maximum; each prints `R`
/// with its timer disabled in SIE. The VMM raises NO line (it asserts the `hvip` image it hands each entry is zero). A resumes: its timer is already expired and its own handler prints `T`; B resumes and
/// never takes one. Console `RRTZZ`. Planted: `plant_rv_vstimecmp_hart` (vstimecmp is not switched per VCPU: B's maximum is what A finds in the hart, A's timer never fires, console `RRZZ`).
pub(crate) fn run_stc(fails: &mut u32) {
    let name = "RV64-TEST rvm-sstc-timer-fires-on-its-own-per-vcpu";
    if !hext::sstc_present() {
        puts("RV64-SKIP rvm-sstc (this hart has no Sstc: run QEMU with -cpu rv64,h=true,sstc=true)\n");
        check(&alloc::format!("{name} (this hart has no Sstc, so the check cannot run: a FAIL, not a skip, when the harness asked for Sstc)"), false, fails);
        return;
    }
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Ok(ept) = k.ept_create(&hv) else {
        check(&alloc::format!("{name} (setup: G-stage)"), false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check(&alloc::format!("{name} (setup: untyped)"), false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check(&alloc::format!("{name} (setup: frames)"), false, fails);
        return;
    };
    let vmm = k.spawn();
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check(&alloc::format!("{name} (setup: frame bases)"), false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let mut vcpus: alloc::vec::Vec<SealedCap> = alloc::vec::Vec::new();
    let mut setup = mapped && n > 0 && n < 4096;
    for role in [1u64, 2] {
        let task = k.spawn();
        setup = setup && k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
        match k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) {
            Ok(c) => {
                let mut r = RvRegs::default();
                r.pc = 0x1000;
                r.x[15] = 3; // a5 = 3: the Sstc guest
                r.x[10] = role;
                setup = setup && k.rvcpu_set_regs(&c, r).is_ok() && k.rvcpu_start(&c).is_ok();
                vcpus.push(c);
            }
            Err(_) => setup = false,
        }
    }
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 4: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    if !setup || vcpus.len() != 2 {
        check(&alloc::format!("{name} (setup: two VCPUs started on the Sstc guest)"), false, fails);
        return;
    }
    hext::reset_vs_state();
    hext::sstc_enable_for_guest();
    let mut console = String::new();
    let mut ok = true;
    for step in [0usize, 1, 0, 1, 0, 1] {
        let c = vcpus[step].clone();
        // no virtual interrupt line is ever raised by the VMM in this scene
        ok &= k.rvcpu_pending_hvip(&c) == Some(0);
        if !vs_step(k, &c, vmm, &ept, &pages, &mut console) {
            ok = false;
            break;
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-STC console=");
    puts(&console);
    puts("\n");
    check(
        &alloc::format!("{name} (A's vstimecmp is in the past and B's is the maximum, the VMM raises no line: A's own handler prints T, B takes none, vstimecmp survives the other VCPU running, console RRTZZ)"),
        ok && console == "RRTZZ",
        fails,
    );
}

/// **F25d: the guest's own sp, gp and tp.** Two VCPUs run the sp/gp/tp guest interleaved A, B, A, B, A, B, A, B. Each sets its OWN sp (a stack of its own in the data page), gp (its letter + 0x20) and tp (its letter),
/// stores its letter through sp, prints `R`; after the other VCPU has run it reads back and prints gp, tp and the stored word. Console `RR` then `ab` `AB` `AB`: `RRabABAB`. The VMM also asserts, through the
/// capability, that the register file the kernel holds for each VCPU carries ITS gp and tp (not the kernel's). Planted: `plant_rv_sptp_not_loaded` (the guest is given zeros: its stack store faults, console differs).
pub(crate) fn run_sptp(fails: &mut u32) {
    let name = "RV64-TEST rvm-guest-sp-gp-tp-are-its-own-and-survive-the-other-vcpu";
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Ok(ept) = k.ept_create(&hv) else {
        check(&alloc::format!("{name} (setup: G-stage)"), false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check(&alloc::format!("{name} (setup: untyped)"), false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check(&alloc::format!("{name} (setup: frames)"), false, fails);
        return;
    };
    let vmm = k.spawn();
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check(&alloc::format!("{name} (setup: frame bases)"), false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let mut vcpus: alloc::vec::Vec<SealedCap> = alloc::vec::Vec::new();
    let mut setup = mapped && n > 0 && n < 4096;
    for letter in [b'A', b'B'] {
        let task = k.spawn();
        setup = setup && k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
        match k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) {
            Ok(c) => {
                let mut r = RvRegs::default();
                r.pc = 0x1000;
                r.x[15] = 4; // a5 = 4: the sp/gp/tp guest
                r.x[10] = u64::from(letter);
                setup = setup && k.rvcpu_set_regs(&c, r).is_ok() && k.rvcpu_start(&c).is_ok();
                vcpus.push(c);
            }
            Err(_) => setup = false,
        }
    }
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 5: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    if !setup || vcpus.len() != 2 {
        check(&alloc::format!("{name} (setup: two VCPUs started on the sp/gp/tp guest)"), false, fails);
        return;
    }
    hext::reset_vs_state();
    let mut console = String::new();
    let mut ok = true;
    let mut regs_ok = true;
    for (i, step) in [0usize, 1, 0, 1, 0, 1, 0, 1].into_iter().enumerate() {
        let c = vcpus[step].clone();
        if !vs_step(k, &c, vmm, &ept, &pages, &mut console) {
            ok = false;
            break;
        }
        // after each VCPU's first exit the kernel's register file for it holds ITS gp and tp
        if i < 2 {
            let letter = if step == 0 { u64::from(b'A') } else { u64::from(b'B') };
            let r = k.rvcpu_regs(&c);
            regs_ok &= r.is_some_and(|r| r.x[3] == letter + 0x20 && r.x[4] == letter && r.x[2] == 0x2800 + 0x100 * (letter & 1));
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-SPTP console=");
    puts(&console);
    puts(" regs_ok=");
    puts(if regs_ok { "true" } else { "false" });
    puts("\n");
    check(
        &alloc::format!("{name} (two VCPUs interleaved: each sets its own sp, gp and tp, stores through sp, and reads all three back after the other ran; the kernel's register file holds them; console RRabABAB)"),
        ok && regs_ok && console == "RRabABAB",
        fails,
    );
}

/// **F25d: a spinning guest is PREEMPTED by the host timer.** One VCPU runs the spinning guest (it counts in its data page and never stops on its own). The host timer is armed at 1 ms; HS interrupts stay
/// ENABLED while the guest runs, so each tick takes the hart from it: the VMM regains control (`enter_once` returns 2), counts the preemption, checks the guest's counter GREW (it ran, and its registers survived),
/// lets the kernel take the tick and resumes the guest where it was. After three preemptions the VMM stops it. Planted: `plant_rv_hs_irq_masked` (HS interrupts masked for the run: the guest keeps the hart until its
/// safety bound and exits with `X`, preempted zero times).
pub(crate) fn run_preempt(fails: &mut u32, freq: u64) {
    let name = "RV64-TEST rvm-a-spinning-guest-is-preempted-by-the-host-timer";
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Ok(ept) = k.ept_create(&hv) else {
        check(&alloc::format!("{name} (setup: G-stage)"), false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check(&alloc::format!("{name} (setup: untyped)"), false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check(&alloc::format!("{name} (setup: frames)"), false, fails);
        return;
    };
    let vmm = k.spawn();
    let task = k.spawn();
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 6: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check(&alloc::format!("{name} (setup: frame bases)"), false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let handler = k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
    let Ok(vcpu) = k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) else {
        check(&alloc::format!("{name} (setup: VCPU)"), false, fails);
        return;
    };
    let mut r = RvRegs::default();
    r.pc = 0x1000;
    r.x[15] = 5; // a5 = 5: the spinning guest
    if !(mapped && handler && n > 0 && n < 4096 && k.rvcpu_set_regs(&vcpu, r).is_ok() && k.rvcpu_start(&vcpu).is_ok()) {
        check(&alloc::format!("{name} (setup: guest started)"), false, fails);
        return;
    }
    hext::reset_vs_state();
    hext::write_u64(data_host, 0); // the guest's counter
    let vid = vcpu.object();
    let Some(entry) = k.rvcpu_enter(vid) else {
        check(&alloc::format!("{name} (setup: entry)"), false, fails);
        return;
    };
    let mut ok = build_gstage(k, &ept, &pages);
    let hg = synthyrion_rv64::hext::hgatp(synthyrion_rv64::hext::HGATP_MODE_SV39X4, 1, base + hext::ROOT_OFF as u64).unwrap_or(0);
    hext::csrw!("0x680", hg);
    hext::csrw!("0x603", RV_VSSIP | RV_VSTIP | RV_VSEIP);
    hext::csrw!("0x645", 0);
    hext::hfence_gvma();
    crate::irq::timer_start(freq, 1); // (it resets this hart's tick count: the baseline is read AFTER it)
    let ticks0 = crate::irq::ticks();
    let (mut pc, mut x) = (entry.regs.pc, entry.regs.x);
    let (mut preempts, mut last, mut grew, mut exited_by_itself) = (0u32, 0u64, true, false);
    while preempts < 3 {
        let code = hext::enter_once(pc, &x);
        if code != 2 {
            exited_by_itself = true; // the guest came back on its own: nothing took the hart from it
            break;
        }
        preempts += 1;
        let c = hext::read_u64(data_host);
        grew &= c > last;
        last = c;
        pc = hext::last_observed().sepc;
        x = hext::guest_regs();
        hext::host_irq_window(); // the kernel takes the tick that preempted the guest
    }
    crate::irq::timer_stop();
    let host_ticks = crate::irq::ticks().saturating_sub(ticks0);
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-PREEMPT preempts=");
    crate::put_dec(u64::from(preempts));
    puts(" guest_count=");
    crate::put_dec(last);
    puts(" host_ticks=");
    crate::put_dec(host_ticks);
    puts(if exited_by_itself { " exited_by_itself=true\n" } else { " exited_by_itself=false\n" });
    ok &= !exited_by_itself && preempts == 3 && grew && host_ticks >= 3;
    let _ = k.rvcpu_destroy(&vcpu);
    check(
        &alloc::format!("{name} (the guest spins and keeps counting; the 1 ms host timer takes the hart from it 3 times, the VMM regains control each time with the guest's counter grown, and the kernel takes every tick)"),
        ok,
        fails,
    );
}

/// **F25d: a guest sp of 0 round-trips as 0.** The guest sets sp = 0, exits (`S`), and after the resume prints `sp + '0'`. The register file the kernel holds for it carries sp = 0 at the exit and the guest reads 0 after
/// the resume (console `S0`). Planted: `plant_rv_sp_clamped` (a zero sp is loaded as 1): the kernel's file or the guest's reading says 1.
pub(crate) fn run_sp0(fails: &mut u32) {
    let name = "RV64-TEST rvm-guest-sp-zero-round-trips-as-zero";
    let k = kernel();
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let Ok(ept) = k.ept_create(&hv) else {
        check(&alloc::format!("{name} (setup: G-stage)"), false, fails);
        return;
    };
    let Some(ut) = k.create_root_untyped(8) else {
        check(&alloc::format!("{name} (setup: untyped)"), false, fails);
        return;
    };
    let Ok(frames) = k.retype(&ut, RetypeKind::Frame, 2) else {
        check(&alloc::format!("{name} (setup: frames)"), false, fails);
        return;
    };
    let vmm = k.spawn();
    let task = k.spawn();
    check("RV64-TEST rvm-boot-tasks-are-frame-rows-not-heap-rows (scene 7: the boot-task reserve holds the VMM and its guest tasks)", k.task_rows_by_home().0 == 0, fails);
    let base = hext::arena_base();
    let (code_host, data_host) = (base + hext::CODE_OFF as u64, base + hext::DATA_OFF as u64);
    let (Some(f0), Some(f1)) = (k.frame_base(&frames[0]), k.frame_base(&frames[1])) else {
        check(&alloc::format!("{name} (setup: frame bases)"), false, fails);
        return;
    };
    let pages = [HostPage { frame_base: f0, host_pa: code_host }, HostPage { frame_base: f1, host_pa: data_host }];
    let mapped = k.ept_map(&ept, 0x1000, &frames[0], Perms::rx()).is_ok() && k.ept_map(&ept, 0x2000, &frames[1], Perms::rw()).is_ok();
    let n = hext::copy_guest(code_host, rv_rvm_guest_start as *const () as usize, rv_rvm_guest_end as *const () as usize);
    hext::mmu_fence_i();
    let handler = k.set_fault_handler(&k.sealed_task_cap(task, Rights::WRITE), &k.sealed_endpoint_cap(vmm, Rights::WRITE)) == SysResult::Ok(0);
    let Ok(vcpu) = k.rvcpu_create(&hv, &ept, &k.sealed_task_cap(task, Rights::WRITE)) else {
        check(&alloc::format!("{name} (setup: VCPU)"), false, fails);
        return;
    };
    let mut r = RvRegs::default();
    r.pc = 0x1000;
    r.x[15] = 6; // a5 = 6: the sp = 0 guest
    r.x[2] = 0x7777; // the guest overwrites it with 0
    if !(mapped && handler && n > 0 && n < 4096 && k.rvcpu_set_regs(&vcpu, r).is_ok() && k.rvcpu_start(&vcpu).is_ok()) {
        check(&alloc::format!("{name} (setup: guest started)"), false, fails);
        return;
    }
    hext::reset_vs_state();
    let mut console = String::new();
    let mut ok = true;
    let mut sp_at_exit = u64::MAX;
    for i in 0..2 {
        if !vs_step(k, &vcpu, vmm, &ept, &pages, &mut console) {
            ok = false;
            break;
        }
        if i == 0 {
            sp_at_exit = k.rvcpu_regs(&vcpu).map_or(u64::MAX, |r| r.x[2]);
        }
    }
    hext::csrw!("0x680", 0);
    hext::csrw!("0x603", 0);
    hext::hfence_gvma();
    puts("RV64-RVM-SP0 console=");
    puts(&console);
    puts(" sp_at_exit=");
    crate::put_hex(sp_at_exit);
    puts("\n");
    check(
        &alloc::format!("{name} (the guest sets sp = 0 and exits; the kernel's register file holds sp = 0 and the guest reads 0 after the resume, console S0)"),
        ok && sp_at_exit == 0 && console == "S0",
        fails,
    );
    // ARCH-ARENA-1: building the next (idle) kernel closes the LAST VM scene: its use is checked against half of the arena.
    let _ = kernel();
}
