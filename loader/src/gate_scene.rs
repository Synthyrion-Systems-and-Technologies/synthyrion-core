// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 (3b/3c): a RING-3 program calls the KERNEL GATE on a booted image** (feature `gate_scene`; planted faults `gate_plant_nowalk`, `gate_plant_wrongarm`).
//!
//! Until this scene the gate (`Kernel::kernel_gate`) had no caller outside host tests: the booted image's `syscall` entry (`synthyrion_syscall_stub_r3`) carried one number and one argument and
//! performed one fixed Send. Here `synthyrion_hal::run_ring3_gate` wires `syscall` to `synthyrion_gate_stub` (ABI 2.0: rax selector, rdi cptr, r9 depth, rsi/rdx/r10/r8 arguments; result rax status, rdx
//! value), the hook below builds the caller's memory window by WALKING ITS PAGE TABLES (`microkernel::UserSpace` over the identity-mapped physical window) and calls `kernel_gate`, and a CPL-3
//! program (`user_prog`) issues a fixed sequence of calls against the root task's real boot capabilities. Every call is logged by the hook; after the program exits the scene compares the log with
//! the table of EXPECTED answers and prints one `GATE PASS|FAIL <check>` line per row.
//!
//! What this scene exercises: yield, exit, signal (notification WRITE, a badge), retype (two notifications out of the boot untyped), cnode_mint / cnode_delete / cnode_lookup /
//! cnode_revoke_step, refusals (a right the capability lacks, a kernel pointer, depth 0 and 257, an unwired selector). What it does NOT: send / recv / call / map_memory / unmap, which need an endpoint
//! capability or a mapped memory object the boot capabilities do not include (they are proven by the host tests of `microkernel/tests/gate.rs`), and any task switch (`yield` resumes the same caller).
//!
//! Single core: the program runs on the BSP; the other cores are parked, so `-smp N` only changes what the firmware and the kernel boot around it (the matrix is the proof the boot survives each N).
use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

use synthyrion_hal::{GateOut, GateRegs};
use microkernel::{After, GateCall, PhysMem};

/// Test-only selectors handled by the hook BEFORE the gate (they are no kernel-gate rows): the first free slot of the root CNode, and the program's own report word.
const SEL_INFO: u64 = 0xFFFF_FFF1;
const SEL_REPORT: u64 = 0xFFFF_FFF2;
/// Test-only: the hook answers whether the kernel's own translation holds a page at `args[0]` for the root task (the program cannot see the kernel's tables, so the kernel says).
const SEL_XLATE: u64 = 0xFFFF_FFF3;
/// Test-only: task B counts one tick (B calls it), and the program asks for the count.
const SEL_BTICK: u64 = 0xFFFF_FFF4;
const SEL_BQUERY: u64 = 0xFFFF_FFF5;
/// Test-only: task B reports the word of the call it received.
const SEL_BSEEN: u64 = 0xFFFF_FFF6;
/// Test-only: task B reports what its received call's capability did (four words).
const SEL_BXFER: u64 = 0xFFFF_FFF7;
/// Test-only: task B's signal flag (args[0] == 1 sets it); the value is the flag before the call.
const SEL_BSIG: u64 = 0xFFFF_FFF8;
/// Test-only (F14): route the gate's call and reply through the SLOW path (`args[0]` != 0) or the fast path (0), so the scene can measure both on the same image.
const SEL_FORCESLOW: u64 = 0xFFFF_FFF9;
/// Test-only (F14): the program reports whether the fast-route call and the forced-slow call both resumed with B's answer (bit 0 and bit 1 of `args[0]`).
const SEL_F14: u64 = 0xFFFF_FFFA;
/// Test-only (CTX-FPU-1): what each task found in the XMM file across the task switch. The root reports (own lanes, task B's lanes) after its first yield;
/// task B reports (zero lanes, the root's lanes) at its first instruction.
const SEL_XMMA: u64 = 0xFFFF_FFFB;
const SEL_XMMB: u64 = 0xFFFF_FFFC;
/// The two tasks' XMM markers (CTX-FPU-1).
const XMM_A: u64 = 0x00AA_0000_C0DE_000A;
const XMM_B: u64 = 0x00BB_0000_C0DE_000B;
/// What the two tasks reported through `SEL_XMMA` / `SEL_XMMB` (`u64::MAX` = never reported).
static XMM_REPORT: [AtomicU64; 4] = [const { AtomicU64::new(u64::MAX) }; 4];

const MAX_LOG: usize = 64;
static LOG_SEL: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_STATUS: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_VALUE: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_CPTR: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_ARG0: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_ARGS: [AtomicU64; MAX_LOG * 3] = [const { AtomicU64::new(0) }; MAX_LOG * 3];
static LOG_N: AtomicU64 = AtomicU64::new(0);
static ROOT: AtomicU64 = AtomicU64::new(0);
/// The second task (a Task object the root made out of its own untyped memory and admitted with the spawn authority): its id, how often it ticked, how many times the stub switched tasks.
static TASK_B: AtomicU64 = AtomicU64::new(0);
static B_COUNT: AtomicU64 = AtomicU64::new(0);
static B_EXITED: AtomicU64 = AtomicU64::new(0);
/// The word task B received in the call it served (B reports it through `SEL_BSEEN`: the kernel checks it, not the program).
static B_SEEN: AtomicU64 = AtomicU64::new(0);
/// Set by task B right before it signals the notification the root task is blocked on.
static B_SIG: AtomicU64 = AtomicU64::new(0);
/// What task B reports about the capability its received call carried: (installed, sent, signal through the installed slot, signal through the next, EMPTY slot).
static B_XFER: [AtomicU64; 4] = [const { AtomicU64::new(u64::MAX) }; 4];
static SWITCHES: AtomicU64 = AtomicU64::new(0);
/// F14: the TSC cycles one gate `call` (34) and one gate `reply` (35) took in the kernel on each route: [call fast, reply fast, call slow, reply slow].
/// TSC cycles under QEMU/TCG are INDICATIVE ONLY (they count emulated work, not silicon): the silicon figure belongs to the testing phase.
static CYCLES: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static F14_REPORT: AtomicU64 = AtomicU64::new(0);
/// Per-task saved user context (index 0 = the root task, 1 = B), nine words each (`synthyrion_hal::GateFrame`), and whether the task has run yet.
static FRAMES: [AtomicU64; 18] = [const { AtomicU64::new(0) }; 18];
static STARTED: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];

/// A page-aligned user stack for each task (they are marked user-accessible; nothing else lives in their pages).
#[repr(C, align(4096))]
struct UStack([u8; 8192]);
static STACK_A: UStack = UStack([0; 8192]);
static STACK_B: UStack = UStack([0; 8192]);

fn stack_top(st: &UStack) -> u64 {
    // entry convention of an `extern "C"` function: rsp = 8 modulo 16 (as just after a call)
    (st as *const UStack as u64) + 8192 - 8
}
static FIRST_FREE: AtomicU64 = AtomicU64::new(0);
static REPORT: AtomicU64 = AtomicU64::new(u64::MAX);

/// A page of kernel memory the program is asked to write into through `cnode_lookup`'s out pointer. It owns its page (never shared with the program's code), so it is NOT user-accessible; a
/// kernel pointer must be refused and this page must stay zero.
#[repr(C, align(4096))]
struct Probe([AtomicU64; 512]);
static PROBE: Probe = Probe([const { AtomicU64::new(0) }; 512]);

/// The identity-mapped physical window the page walk and the transfers go through.
pub(crate) struct Identity;

impl PhysMem for Identity {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa & 7 != 0 || pa >> 46 != 0 {
            return None;
        }
        // SAFETY: CLASS 3 (identity window): UEFI maps physical memory 1:1 for the whole boot; `pa` is the address of a page-table entry reached from the live CR3 and was checked 8-aligned and below 2^46.
        #[allow(unsafe_code)]
        Some(unsafe { core::ptr::read_volatile(pa as *const u64) })
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        if pa >> 46 != 0 || pa.checked_add(out.len() as u64).is_none_or(|e| e >> 46 != 0) {
            return false;
        }
        // SAFETY: CLASS 3 (identity window): the range was checked below 2^46 and was reached by a page walk that found it mapped USER for the caller.
        #[allow(unsafe_code)]
        unsafe {
            core::ptr::copy_nonoverlapping(pa as *const u8, out.as_mut_ptr(), out.len());
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if pa >> 46 != 0 || pa.checked_add(data.len() as u64).is_none_or(|e| e >> 46 != 0) {
            return false;
        }
        // SAFETY: CLASS 3 (identity window): as `read`, for a page the walk found mapped USER and WRITABLE for the caller.
        #[allow(unsafe_code)]
        unsafe {
            core::ptr::copy_nonoverlapping(data.as_ptr(), pa as *mut u8, data.len());
        }
        true
    }
}

/// The kernel lock every gate hook of the boot image takes FIRST (ARC-KERN-031 6b, `microkernel::WindowLock`): the kernel borrow, the page walk, the copy and any record write of one kernel
/// entry run with every other kernel entry excluded. One lock for all the gate scenes (they share the one boot kernel slot).
pub(crate) static GATE_BKL: microkernel::WindowLock = microkernel::WindowLock::new();

/// The first-entry frame of a task: `rcx` = the entry RIP, `r11` = RFLAGS (IF set, as `synthyrion_enter_ring3` makes it), `user_rsp` = its stack, everything else zero.
fn first_frame(entry: u64, rsp: u64) -> synthyrion_hal::GateFrame {
    synthyrion_hal::GateFrame { r11: 0x202, rcx: entry, user_rsp: rsp, ..Default::default() }
}

fn idx_of(task: u64) -> usize {
    if task == ROOT.load(SeqCst) { 0 } else { 1 }
}

fn entry_of(task: u64) -> (u64, u64) {
    if idx_of(task) == 0 { (prog_a as *const () as usize as u64, stack_top(&STACK_A)) } else { (prog_b as *const () as usize as u64, stack_top(&STACK_B)) }
}

fn save_frame(task: u64, f: &synthyrion_hal::GateFrame) {
    let i = idx_of(task) * 9;
    for (j, w) in [f.r15, f.r14, f.r13, f.r12, f.rbp, f.rbx, f.r11, f.rcx, f.user_rsp].iter().enumerate() {
        FRAMES[i + j].store(*w, SeqCst);
    }
}

fn load_frame(task: u64) -> synthyrion_hal::GateFrame {
    let i = idx_of(task) * 9;
    let g = |j: usize| FRAMES[i + j].load(SeqCst);
    synthyrion_hal::GateFrame { r15: g(0), r14: g(1), r13: g(2), r12: g(3), rbp: g(4), rbx: g(5), r11: g(6), rcx: g(7), user_rsp: g(8) }
}

/// Switch from `from` (whose context is saved unless it is gone) to `to`: the stub resumes `to` instead of returning to `from`.
fn switch_to(k: &mut microkernel::Kernel, from: Option<u64>, regs: &GateRegs, to: u64) {
    if let Some(f) = from {
        save_frame(f, &synthyrion_hal::gate_current_frame(regs));
        // CTX-FPU-1: the outgoing task's x87/SSE file is part of its context (ring-0 Rust is soft-float: the registers still hold exactly what that task left)
        TASK_FX.save(idx_of(f));
    }
    let i = idx_of(to);
    let (frame, status, value) = if STARTED[i].load(SeqCst) == 0 {
        STARTED[i].store(1, SeqCst);
        TASK_FX.reset(i); // a first entry runs on a CLEAN file
        let (rip, rsp) = entry_of(to);
        (first_frame(rip, rsp), microkernel::gate_st::OK, 0)
    } else {
        // a task resumed after a blocking `call` gets the reply word (and BOUNCED if the callee exited); any other resumed task gets (OK, 0)
        let (st, val) = k.gate_resume_value(to);
        (load_frame(to), st, val)
    };
    SWITCHES.fetch_add(1, SeqCst);
    // CTX-FPU-1: the incoming task's own file is live before the stub's `sysretq` resumes it (nothing between here and there touches it)
    TASK_FX.load(i);
    synthyrion_hal::gate_resume(&frame, status, value);
}

/// CTX-FPU-1: each task's x87/SSE file (index 0 = the root task, 1 = B), saved and loaded at every switch the hook makes.
static TASK_FX: crate::fpuctx::FxTable<2> = crate::fpuctx::FxTable::new();

/// The gate hook `synthyrion_gate_stub` calls: the test services, then the kernel gate with the caller's page-walked memory, then the scheduler (yield / block / exit may switch tasks).
fn hook(r: &GateRegs) -> GateOut {
    // ARC-KERN-031 6b: the kernel lock FIRST; the kernel borrow and the caller's memory window exist only while it is held
    let held = crate::gate_scene::GATE_BKL.enter();
    if r.selector == SEL_INFO {
        return GateOut { status: 0, value: FIRST_FREE.load(SeqCst) };
    }
    if r.selector == SEL_XLATE {
        let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
        let (page, health) = k.translate(ROOT.load(SeqCst), r.args[0]);
        k.apply_read_health(ROOT.load(SeqCst), health); // BYROOT-OBSERVERS-1: this caller holds `&mut`, so what the walk observed is applied to the tree
        return GateOut { status: 0, value: page.is_some() as u64 };
    }
    if r.selector == SEL_REPORT {
        REPORT.store(r.args[0], SeqCst);
        return GateOut { status: 0, value: 0 };
    }
    if r.selector == SEL_BTICK {
        return GateOut { status: 0, value: B_COUNT.fetch_add(1, SeqCst) + 1 };
    }
    if r.selector == SEL_BSIG {
        let before = B_SIG.load(SeqCst);
        if r.args[0] == 1 {
            B_SIG.store(1, SeqCst);
        }
        return GateOut { status: 0, value: before };
    }
    if r.selector == SEL_BXFER {
        for (i, a) in B_XFER.iter().enumerate() {
            a.store(r.args[i], SeqCst);
        }
        return GateOut { status: 0, value: 0 };
    }
    if r.selector == SEL_BSEEN {
        B_SEEN.store(r.args[0], SeqCst);
        return GateOut { status: 0, value: 0 };
    }
    if r.selector == SEL_BQUERY {
        return GateOut { status: 0, value: B_COUNT.load(SeqCst) };
    }
    if r.selector == SEL_XMMA || r.selector == SEL_XMMB {
        let at = if r.selector == SEL_XMMA { 0 } else { 2 };
        XMM_REPORT[at].store(r.args[0], SeqCst);
        XMM_REPORT[at + 1].store(r.args[1], SeqCst);
        return GateOut { status: 0, value: 0 };
    }
    if r.selector == SEL_F14 {
        F14_REPORT.store(r.args[0] | 4, SeqCst);
        return GateOut { status: 0, value: 0 };
    }
    if r.selector == SEL_FORCESLOW {
        let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
        k.set_gate_force_slow(r.args[0] != 0);
        return GateOut { status: 0, value: 0 };
    }
    let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
    // the caller is the task the per-core current slot says is running (never a number from the register image)
    let Some(caller) = k.core_current(0) else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
    let mut ident = Identity;
    let mut mem = held.window(synthyrion_hal::read_cr3(), &mut ident);
    // the plant `gate_plant_forceslow`: the gate's call and reply take the SLOW route for the whole run
    #[cfg(feature = "gate_plant_forceslow")]
    k.set_gate_force_slow(true);
    let taken0 = k.fast_path_stats().0;
    let t0 = synthyrion_hal::tsc();
    let g = k.kernel_gate(caller, GateCall { selector: r.selector, cptr: r.cptr, depth: r.depth, args: r.args }, &mut mem);
    let spent = synthyrion_hal::tsc().wrapping_sub(t0);
    // the first call and the first reply on each route, told by what the kernel DID (the fast-route counter moved) and not by what the scene asked for (a later one would measure a warmer cache, not the route)
    let slot = (r.selector == 35) as usize + if k.fast_path_stats().0 > taken0 { 0 } else { 2 };
    // args[2] is the length of the carried-cptr list of a call or a reply: only word messages are the fast route's subject
    if (r.selector == 34 || r.selector == 35) && r.args[2] == 0 && CYCLES[slot].load(SeqCst) == 0 {
        CYCLES[slot].store(spent.max(1), SeqCst);
    }
    if caller == ROOT.load(SeqCst) {
        let n = LOG_N.load(SeqCst) as usize;
        if n < MAX_LOG {
            LOG_SEL[n].store(r.selector, SeqCst);
            LOG_CPTR[n].store(r.cptr, SeqCst);
            LOG_ARG0[n].store(r.args[0], SeqCst);
            for j in 0..3 {
                LOG_ARGS[n * 3 + j].store(r.args[j + 1], SeqCst);
            }
            LOG_STATUS[n].store(g.status, SeqCst);
            LOG_VALUE[n].store(g.value, SeqCst);
            LOG_N.store(n as u64 + 1, SeqCst);
        }
    } else if matches!(g.after, After::Exit(_)) {
        B_EXITED.store(1, SeqCst);
    }
    match g.after {
        After::Return => {}
        After::Yield => {
            // the plant `gate_plant_noswitch`: the ROOT task's yields change nothing at all (the scheduler never gets to switch). The kernel's idea of the running task must not drift from the stub's: a
            // yield that moved the kernel's current task while the stub kept running the caller would have its next calls attributed to the other task and wreck the run instead of convicting the stub.
            #[cfg(feature = "gate_plant_noswitch")]
            let skip = caller == ROOT.load(SeqCst);
            #[cfg(not(feature = "gate_plant_noswitch"))]
            let skip = false;
            if !skip {
                // the task goes back to the run queue and the core dispatches the next one (possibly the same)
                let _ = k.yield_core(0);
                let _ = k.dispatch_core(0);
                if let Some(next) = k.core_current(0) {
                    if next != caller {
                        switch_to(k, Some(caller), r, next);
                    }
                }
            }
        }
        After::Block => {
            let _ = k.block_core(0);
            let _ = k.dispatch_core(0);
            // the plant `gate_plant_noblockswitch`: a blocked caller ends the harness instead of running the task that can answer it
            #[cfg(feature = "gate_plant_noblockswitch")]
            synthyrion_hal::gate_request_exit();
            #[cfg(not(feature = "gate_plant_noblockswitch"))]
            match k.core_current(0) {
                Some(next) => switch_to(k, Some(caller), r, next),
                None => synthyrion_hal::gate_request_exit(), // nothing is runnable: the harness ends
            }
        }
        // F19: the kernel allowed an I/O port access; the arch layer (this stub) performs it. An `in` returns the word read in `rdx`.
        After::Port(a) => {
            let word = port_io(a.port, a.width, a.write);
            return GateOut { status: g.status, value: if a.write.is_none() { u64::from(word) } else { 0 } };
        }
        After::Exit(_) => {
            // the kernel retired the caller (its core slot is clear): the next task runs, or nothing is left and the harness ends
            let _ = k.dispatch_core(0);
            match k.core_current(0) {
                Some(next) => switch_to(k, None, r, next),
                None => synthyrion_hal::gate_request_exit(),
            }
        }
    }
    GateOut { status: g.status, value: g.value }
}

/// An I/O port access the KERNEL allowed (`After::Port`): the arch layer performs it. Ring 0.
#[allow(unsafe_code)]
fn port_io(port: u16, width: u8, write: Option<u32>) -> u32 {
    // SAFETY: CLASS 2 (port I/O): `Kernel::cs_ioport_in` / `cs_ioport_out` just judged this exact access against a live IOPort capability (and the never-grantable list); ring 0.
    unsafe {
        match (width, write) {
            (1, None) => {
                let v: u8;
                core::arch::asm!("in al, dx", in("dx") port, out("al") v, options(nomem, nostack, preserves_flags));
                u32::from(v)
            }
            (2, None) => {
                let v: u16;
                core::arch::asm!("in ax, dx", in("dx") port, out("ax") v, options(nomem, nostack, preserves_flags));
                u32::from(v)
            }
            (_, None) => {
                let v: u32;
                core::arch::asm!("in eax, dx", in("dx") port, out("eax") v, options(nomem, nostack, preserves_flags));
                v
            }
            (1, Some(x)) => {
                core::arch::asm!("out dx, al", in("dx") port, in("al") x as u8, options(nomem, nostack, preserves_flags));
                0
            }
            (2, Some(x)) => {
                core::arch::asm!("out dx, ax", in("dx") port, in("ax") x as u16, options(nomem, nostack, preserves_flags));
                0
            }
            (_, Some(x)) => {
                core::arch::asm!("out dx, eax", in("dx") port, in("eax") x, options(nomem, nostack, preserves_flags));
                0
            }
        }
    }
}

/// One `syscall` through the gate: `(status, value)`.
macro_rules! sc {
    ($sel:expr, $cptr:expr, $depth:expr, $a0:expr, $a1:expr, $a2:expr, $a3:expr) => {{
        let st: u64;
        let val: u64;
        // SAFETY: CLASS 1 (asm): the ring-3 syscall sequence; every register the kernel may clobber is declared (rcx and r11 by the instruction itself).
        #[allow(unsafe_code)]
        unsafe {
            // every argument register is declared CLOBBERED (the gate scrubs them before `sysretq`): an `in` operand would let the compiler assume it still holds its value for the next call
            core::arch::asm!("syscall", inlateout("rax") ($sel as u64) => st, inlateout("rdi") ($cptr as u64) => _, inlateout("r9") ($depth as u64) => _, inlateout("rsi") ($a0 as u64) => _,
                inlateout("rdx") ($a1 as u64) => val, inlateout("r10") ($a2 as u64) => _, inlateout("r8") ($a3 as u64) => _, lateout("rcx") _, lateout("r11") _, options(nostack));
        }
        (st, val)
    }};
}

/// CTX-FPU-1: store xmm0..xmm15 (32 lanes of 64 bits) into the `[u64; 32]` at `$buf`, then fill every lane with `$v`. Inline in the program (it may call nothing).
macro_rules! xmm_exchange {
    ($buf:expr, $v:expr) => {{
        // SAFETY: CLASS 1 (asm): writes exactly the 256 bytes of the program's own stack array `$buf` and the sixteen XMM registers, which this soft-float image never
        // uses otherwise; CPL-3 SSE is available (CR4.OSFXSR set, CR0.EM clear: `synthyrion_hal::fpu_enable` / the firmware).
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!(
                "movdqu [{p}], xmm0", "movdqu [{p} + 16], xmm1", "movdqu [{p} + 32], xmm2", "movdqu [{p} + 48], xmm3",
                "movdqu [{p} + 64], xmm4", "movdqu [{p} + 80], xmm5", "movdqu [{p} + 96], xmm6", "movdqu [{p} + 112], xmm7",
                "movdqu [{p} + 128], xmm8", "movdqu [{p} + 144], xmm9", "movdqu [{p} + 160], xmm10", "movdqu [{p} + 176], xmm11",
                "movdqu [{p} + 192], xmm12", "movdqu [{p} + 208], xmm13", "movdqu [{p} + 224], xmm14", "movdqu [{p} + 240], xmm15",
                "movq xmm0, {v}", "punpcklqdq xmm0, xmm0",
                "movdqa xmm1, xmm0", "movdqa xmm2, xmm0", "movdqa xmm3, xmm0", "movdqa xmm4, xmm0", "movdqa xmm5, xmm0",
                "movdqa xmm6, xmm0", "movdqa xmm7, xmm0", "movdqa xmm8, xmm0", "movdqa xmm9, xmm0", "movdqa xmm10, xmm0",
                "movdqa xmm11, xmm0", "movdqa xmm12, xmm0", "movdqa xmm13, xmm0", "movdqa xmm14, xmm0", "movdqa xmm15, xmm0",
                p = in(reg) ($buf).as_mut_ptr(),
                v = in(reg) ($v as u64),
                options(nostack, preserves_flags),
            );
        }
    }};
}

/// How many of the 32 lanes equal `$v` (inline: the program may call nothing).
macro_rules! lanes_eq {
    ($buf:expr, $v:expr) => {{
        let mut n = 0u64;
        let mut i = 0usize;
        while i < 32 {
            n += (($buf)[i] == $v) as u64;
            i += 1;
        }
        n
    }};
}

const D: u64 = 6; // the root CNode has 1 << 6 slots
/// The virtual addresses the program maps (anonymous memory in the root task's address-space model).
const MAP_VA1: u64 = 0x0000_0040_0000_0000;
const MAP_VA2: u64 = 0x0000_0040_0010_0000;
const S_CNODE: u64 = microkernel::SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = microkernel::SLOT_FIRST_UNTYPED as u64;
const WRITE: u64 = synthyrion_caps::Rights::WRITE.bits() as u64;
const READ: u64 = synthyrion_caps::Rights::READ.bits() as u64;

/// The CPL-3 program. No statics, no calls, no panics: only `syscall`s and stack arithmetic, so it needs no page but its own code and its stack.
#[inline(never)]
extern "C" fn prog_a() -> ! {
    let probe = &PROBE as *const Probe as u64;
    let mut buf = [0u64; 8];
    let bp = buf.as_mut_ptr() as u64;
    let mut bits = 0u64;
    let (_, f) = sc!(SEL_INFO, 0, 0, 0, 0, 0, 0);
    // CTX-FPU-1: the root's marker in every XMM lane before the first switch; after it, the root must find its own 32 lanes and none of task B's
    let mut xl = [0u64; 32];
    xmm_exchange!(xl, XMM_A);
    let _ = sc!(0u64, 0, 0, 0, 0, 0, 0); // yield: the second task runs once and yields back
    xmm_exchange!(xl, XMM_A);
    let _ = sc!(SEL_XMMA, 0, 0, lanes_eq!(xl, XMM_A), lanes_eq!(xl, XMM_B), 0, 0);
    let (_, c1) = sc!(SEL_BQUERY, 0, 0, 0, 0, 0, 0);
    let _ = sc!(0u64, 0, 0, 0, 0, 0, 0); // yield again
    let (_, c2) = sc!(SEL_BQUERY, 0, 0, 0, 0, 0, 0);
    bits |= ((c1 == 1 && c2 == 2) as u64) << 7;
    let _ = sc!(67u64, S_CNODE, D, bp, 0, 0, 0); // lookup the root CNode capability
    bits |= ((buf[0] == 0 && buf[1] == 1) as u64) << 0;
    let _ = sc!(48u64, S_UNTYPED, D, synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG, 2, S_CNODE, f); // retype two notifications into f, f+1
    let _ = sc!(67u64, f, D, bp, 0, 0, 0);
    bits |= ((buf[0] == 0 && buf[1] == 6) as u64) << 1;
    let _ = sc!(62u64, f + 2, D, f, WRITE, 7, 0); // mint WRITE, badge 7, into f+2
    let _ = sc!(67u64, f + 2, D, bp, 0, 0, 0);
    bits |= ((buf[4] == 7 && buf[3] == WRITE) as u64) << 2;
    let _ = sc!(38u64, f, D, 0, 0, 0, 0); // signal through the UNBADGED capability -> DENIED
    let _ = sc!(38u64, f + 2, D, 0, 0, 0, 0); // signal through the badged WRITE capability -> OK
    let _ = sc!(62u64, f + 3, D, f, READ, 9, 0); // a READ-only badged copy in f+3
    let _ = sc!(38u64, f + 3, D, 0, 0, 0, 0); // signal needs WRITE -> DENIED
    let _ = sc!(65u64, f + 3, D, 0, 0, 0, 0); // delete it
    let _ = sc!(67u64, f + 3, D, bp, 0, 0, 0);
    bits |= ((buf[0] == 1) as u64) << 3;
    let _ = sc!(66u64, S_UNTYPED, D, 100, 0, 0, 0); // revoke everything made from the untyped
    let _ = sc!(66u64, S_UNTYPED, D, 100, 0, 0, 0); // and again: nothing remains
    let _ = sc!(67u64, f, D, bp, 0, 0, 0);
    bits |= ((buf[0] == 1) as u64) << 4;
    // ---- DISPATCH-1 3f: IPC through the endpoint in the boot capabilities, and map / unmap ----
    let e = f - 2; // the endpoint slot the scene installed (the root's own endpoint)
    let _ = sc!(1u64, e, D, 0xC0DEu64, 0, 0, 0); // send through the endpoint (WRITE)
    let (_, got) = sc!(2u64, e, D, 0, 0, 0, 0); // recv on the caller's own endpoint (READ)
    bits |= ((got == 0xC0DE) as u64) << 5;
    let _ = sc!(2u64, e, D, 0, 0, 0, 0); // recv again: nothing queued -> WOULD_BLOCK
    let _ = sc!(61u64, f + 4, D, e, READ, 0, 0); // a READ-only copy of the endpoint
    let _ = sc!(1u64, f + 4, D, 1, 0, 0, 0); // send through it -> DENIED (no WRITE)
    let _ = sc!(61u64, f + 5, D, e, WRITE, 0, 0); // a WRITE-only copy
    let _ = sc!(2u64, f + 5, D, 0, 0, 0, 0); // recv through it -> DENIED (no READ)
    let _ = sc!(3u64, S_UNTYPED, D, MAP_VA1, 8192u64, 0, 0); // map_memory: two pages anonymous at VA1 (the boot untyped: a Memory capability with MAP; the root CNode capability carries READ and WRITE only)
    let _ = sc!(3u64, S_UNTYPED, D, MAP_VA1, 8192u64, 0, 0); // the same range again -> refused
    let _ = sc!(4u64, S_UNTYPED, D, MAP_VA1, 8192u64, 0, 0); // unmap it
    let _ = sc!(4u64, S_UNTYPED, D, MAP_VA1, 8192u64, 0, 0); // unmap what is no longer mapped -> INVALID
    let _ = sc!(3u64, S_UNTYPED, D, MAP_VA2, 4096u64, 0, 0); // map one page at VA2 and LEAVE it mapped: the scene checks the kernel's translation afterwards
    // ---- DISPATCH-1 2b: receive / reply by cptr, and a CALL that blocks the caller until task B has served it ----
    let _ = sc!(1u64, e, D, 0x5151u64, 0, 0, 0); // send a word to the own endpoint
    let (_, kind1) = sc!(37u64, e, D, bp, 0, 0, 0); // receive: kind 1 (Msg) with the word
    bits |= ((kind1 == 1 && buf[2] == 0x5151) as u64) << 9;
    let _ = sc!(37u64, e, D, bp, 0, 0, 0); // receive again: kind 0 (Empty)
    let _ = sc!(35u64, 0, 0, 0, 0, 0, 0); // reply with nothing pending -> INVALID
    let eb = f - 1; // the capability for B's endpoint (WRITE | GRANT)
    // ---- DISPATCH-1 cap transfer: the call carries a notification capability to B ----
    let _ = sc!(48u64, S_UNTYPED, D, synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG, 1, S_CNODE, f); // a fresh notification into slot f (the earlier ones were revoked)
    let _ = sc!(62u64, f + 1, D, f, WRITE, 11, 0); // mint a WRITE capability with badge 11 into slot f+1: THIS is what travels
    let xl = [f + 1];
    let _ = sc!(36u64, e, D, 0x1u64, xl.as_ptr() as u64, 1, 0); // send_caps through the root's OWN endpoint (no GRANT): DENIED, nothing queued
    let (cst, creply) = sc!(34u64, eb, D, 0xABCDu64, xl.as_ptr() as u64, 1, (S_CNODE << 16) | (f + 2)); // call B carrying the capability, naming slot f+2 of the own CNode for what the REPLY carries: blocks until B replies; resumes with B's answer
    let _ = sc!(38u64, f + 2, D, 0, 0, 0, 0); // USE the capability B's reply carried back: signal through slot f+2
    // ---- DISPATCH-1 notifications from ring 3: wait (39), bind (40), unbind (41) ----
    let _ = sc!(39u64, f, D, 0, 0, 0, 0); // wait on slot f: both signals so far left badge 11 pending, returned at once
    let _ = sc!(40u64, 1u64, D, f, 0, 0, 0); // bind the notification at f to this task (the Task capability in boot slot 1)
    let _ = sc!(40u64, 1u64, D, f, 0, 0, 0); // a second bind: one each way -> INVALID
    let _ = sc!(38u64, f + 2, D, 0, 0, 0, 0); // signal again: the bound task's receive now returns the word first
    let _ = sc!(37u64, e, D, bp, 0, 0, 0); // receive on the own endpoint: kind 4 (Signal)
    let _ = sc!(41u64, 1u64, D, 0, 0, 0, 0); // unbind
    let _ = sc!(41u64, 1u64, D, 0, 0, 0, 0); // nothing bound -> INVALID
    let (_, pre) = sc!(SEL_BSIG, 0, 0, 0, 0, 0, 0); // B has NOT signalled yet
    // nothing is pending: the wait BLOCKS; B runs, sets its flag, signals; this resumes with the word B's signal handed it. (Only when B has not signalled yet: if B already has -- a scheduler that
    // never switched -- a wait could never be answered and would end the run before its verdicts; the report bit below then stays clear, which is what convicts it.)
    let (wst, wval) = if pre == 0 { sc!(39u64, f, D, 0, 0, 0, 0) } else { (u64::MAX, 0) };
    let (_, post) = sc!(SEL_BSIG, 0, 0, 0, 0, 0, 0); // B has signalled now
    bits |= ((wst == 0 && wval == 11 && pre == 0) as u64) << 10;
    bits |= ((post == 1) as u64) << 11;
    bits |= ((cst == 0 && creply == 0xABCE) as u64) << 8;
    // ---- F14: a WORD call and its reply on the straight-line route, then the same on the slow route (forced); both must say the same (B answers word + 1) ----
    let (cst1, creply1) = sc!(34u64, eb, D, 0xABD0u64, 0, 0, 0);
    let _ = sc!(SEL_FORCESLOW, 0, 0, 1, 0, 0, 0); // the gate's call and reply take the SLOW route from here
    let (cst2, creply2) = sc!(34u64, eb, D, 0xABDDu64, 0, 0, 0);
    let _ = sc!(SEL_FORCESLOW, 0, 0, 0, 0, 0, 0); // and back to the fast route
    let _ = sc!(SEL_F14, 0, 0, ((cst1 == 0 && creply1 == 0xABD1) as u64) | (((cst2 == 0 && creply2 == 0xABDE) as u64) << 1), 0, 0, 0);
    let (_, m2) = sc!(SEL_XLATE, 0, 0, MAP_VA2, 0, 0, 0); // the kernel's own translation: the page left mapped is there
    let (_, m1) = sc!(SEL_XLATE, 0, 0, MAP_VA1, 0, 0, 0); // and the range that was unmapped is not
    bits |= ((m2 == 1 && m1 == 0) as u64) << 6;
    let _ = sc!(67u64, S_CNODE, D, probe, 0, 0, 0); // a KERNEL pointer as the out pointer -> INVALID
    let _ = sc!(67u64, S_CNODE, 0u64, bp, 0, 0, 0); // depth 0 -> INVALID
    let _ = sc!(67u64, S_CNODE, 257u64, bp, 0, 0, 0); // depth 257 (wraps to 1 if narrowed) -> INVALID
    let _ = sc!(49u64, S_UNTYPED, D, 0, 0, 0, 0); // a Defined row nobody serves -> NOT_WIRED
    let _ = sc!(SEL_REPORT, 0, 0, bits, 0, 0, 0);
    let _ = sc!(6u64, 0, 0, 0, 0, 0, 0); // exit
    loop {}
}

/// The second task's program: three ticks, each followed by a yield, then exit. It runs only when the root task yields (and once more after the root task has exited).
#[inline(never)]
extern "C" fn prog_b() -> ! {
    // CTX-FPU-1: the XMM file task B is ENTERED with must be clean (32 zero lanes), never the root task's marker
    let mut xl = [0u64; 32];
    xmm_exchange!(xl, XMM_B);
    let _ = sc!(SEL_XMMB, 0, 0, lanes_eq!(xl, 0u64), lanes_eq!(xl, XMM_A), 0, 0);
    let mut i = 0u64;
    while i < 3 {
        let _ = sc!(SEL_BTICK, 0, 0, 0, 0, 0, 0);
        let _ = sc!(0u64, 0, 0, 0, 0, 0, 0); // yield
        i += 1;
    }
    // serve ONE call: receive on the own endpoint (slot 1, depth 3), answer with word + 1, then exit; an empty queue yields and tries again
    let mut rec = [0u64; 7];
    let rp = rec.as_mut_ptr() as u64;
    let mut served = 0u64;
    let mut spins = 0u64;
    while served < 3 && spins < 1000 {
        // receive into slots 3.. of the CNode at slot 2 (this task's own CNode): the capability the call carried lands in slot 3
        let (_, kind) = sc!(37u64, 1u64, 3u64, rp, 2, 3, 0);
        if kind == 2 && served == 0 {
            let msg = rec[2];
            let _ = sc!(SEL_BSEEN, 0, 0, msg, 0, 0, 0);
            let (sig_ok, _) = sc!(38u64, 3u64, 3u64, 0, 0, 0, 0); // USE the carried capability from ring 3: signal through slot 3
            let (sig_empty, _) = sc!(38u64, 4u64, 3u64, 0, 0, 0, 0); // and through the next slot, which holds nothing
            let _ = sc!(SEL_BXFER, 0, 0, rec[4], rec[6], sig_ok, sig_empty);
            let back = [3u64]; // the capability this call carried, sent BACK in the reply (a copy: a child of B's, itself a child of the root's)
            let _ = sc!(35u64, 0, 3u64, msg + 1, back.as_ptr() as u64, 1, 0);
            let _ = sc!(0u64, 0, 0, 0, 0, 0, 0); // yield: the root task runs on and blocks in its wait
            let _ = sc!(0u64, 0, 0, 0, 0, 0, 0);
            let _ = sc!(SEL_BSIG, 0, 0, 1, 0, 0, 0); // raise the flag, then signal through the capability the call carried: wakes the root task
            let _ = sc!(38u64, 3u64, 3u64, 0, 0, 0, 0);
            served = 1;
        } else if kind == 2 {
            // F14: the next two calls are WORD calls (nothing carried): answer with word + 1; the first is served on the fast route, the second with the slow route forced
            let _ = sc!(35u64, 0, 0, rec[2] + 1, 0, 0, 0);
            served += 1;
        } else {
            let _ = sc!(0u64, 0, 0, 0, 0, 0, 0); // yield
        }
        spins += 1;
    }
    let _ = sc!(6u64, 0, 0, 0, 0, 0, 0); // exit
    loop {}
}

/// `(selector, expected status, expected value or None for "any")` of each logged call of the ROOT task, in order.
const EXPECT: [(u64, u64, Option<u64>); 52] = [
    (0, 0, Some(0)),
    (0, 0, Some(0)),
    (67, 0, Some(0)),
    (48, 0, Some(2)),
    (67, 0, Some(0)),
    (62, 0, Some(0)),
    (67, 0, Some(0)),
    (38, 1, Some(0)),
    (38, 0, Some(0)),
    (62, 0, Some(0)),
    (38, 1, Some(0)),
    (65, 0, Some(0)),
    (67, 0, Some(0)),
    (66, 0, None),
    (66, 0, Some(0)),
    (67, 0, Some(0)),
    (1, 0, Some(0)),
    (2, 0, Some(0xC0DE)),
    (2, 3, Some(0)),
    (61, 0, Some(0)),
    (1, 1, Some(0)),
    (61, 0, Some(0)),
    (2, 1, Some(0)),
    // RELEASE-SEAL-FINDING-1: the kernel is SEALED before ring 3, so `map_memory` (anonymous frames from the allocator, nothing charged) is DENIED (it answered OK before). The pages the unmap and the
    // translation checks need were mapped by the loader from the first untyped region (`map_anonymous_from`, the charged path) before the seal.
    (3, EXPECT_SEALED, None),
    (3, EXPECT_SEALED, None),
    (4, 0, None),
    (4, 2, Some(0)),
    (3, EXPECT_SEALED, None),
    (1, 0, Some(0)),
    (37, 0, Some(1)),
    (37, 0, Some(0)),
    (35, 2, Some(0)),
    (48, 0, Some(1)),
    (62, 0, Some(0)),
    (36, 1, Some(0)),
    (34, 0, Some(0)),
    (38, 0, Some(0)),
    (39, 0, Some(11)),
    (40, 0, Some(0)),
    (40, microkernel::gate_st::INVALID, Some(0)),
    (38, 0, Some(0)),
    (37, 0, Some(4)),
    (41, 0, Some(0)),
    (41, microkernel::gate_st::INVALID, Some(0)),
    (39, 0, Some(0)),
    (34, 0, Some(0)),
    (34, 0, Some(0)),
    (67, 2, Some(0)),
    (67, 2, Some(0)),
    (67, 2, Some(0)),
    (49, 17, Some(0)),
    (6, 0, Some(0)),
];

/// A sealed kernel's answer to `map_memory` anonymous mode: DENIED (`space.rs` `map_anonymous`: `creation_sealed`).
const EXPECT_SEALED: u64 = 1;

const NAMES: [&str; 52] = [
    "yield returns OK (after the second task ran)",
    "a second yield returns OK (the second task ran again)",
    "cnode_lookup of the root CNode capability",
    "retype two Notification objects out of the boot untyped",
    "cnode_lookup shows a Notification capability in the new slot",
    "cnode_mint stamps badge 7 with WRITE only",
    "cnode_lookup shows badge 7 and WRITE",
    "signal through the UNBADGED capability is DENIED",
    "signal through the badged WRITE capability is OK",
    "cnode_mint of a READ-only badged copy",
    "signal through the READ-only copy is DENIED (the right the capability lacks)",
    "cnode_delete empties the copy's slot",
    "cnode_lookup shows the slot empty",
    "cnode_revoke_step on the untyped (any remaining count)",
    "a second revoke step finds nothing remaining",
    "the slots derived from the untyped are empty after the revoke",
    "send through the endpoint in the boot capabilities (WRITE) is OK",
    "recv on the caller's own endpoint returns the message",
    "a second recv finds nothing: WOULD_BLOCK",
    "cnode_copy of the endpoint with READ only",
    "send through the READ-only copy is DENIED",
    "cnode_copy of the endpoint with WRITE only",
    "recv through the WRITE-only copy is DENIED",
    "map_memory of two anonymous pages through the Memory capability with MAP is DENIED (SEALED: the allocator path is closed)",
    "mapping the same range again is refused (SEALED)",
    "unmap of the range the loader mapped from a region (the charged path)",
    "unmap of what is no longer mapped is INVALID",
    "map_memory of one page, left mapped: DENIED (SEALED), the page the loader mapped stays mapped",
    "send a word to the own endpoint",
    "receive by cptr returns kind 1 (Msg)",
    "receive by cptr on the empty queue returns kind 0 (Empty)",
    "reply with no reply pending is INVALID",
    "retype a fresh Notification for the capability to carry",
    "mint the WRITE capability with badge 11 that will travel",
    "send_caps through the root's OWN endpoint (no GRANT) is DENIED and queues nothing",
    "call on the endpoint of task B (WRITE | GRANT) carrying the capability blocks the caller (it resumes with B's answer)",
    "signal through the capability B's REPLY carried back (installed in the slot the call named) is OK",
    "wait on the notification returns the pending word (11) at once",
    "bind_notification: the Task capability and the notification capability bind",
    "a second bind_notification is INVALID (one binding each way)",
    "signal through the carried copy while bound is OK",
    "receive on the own endpoint returns the bound notification's word (kind 4, Signal)",
    "unbind_notification releases the binding",
    "a second unbind_notification is INVALID (nothing bound)",
    "wait with nothing pending BLOCKS the caller (status OK at the block; the resume value is checked in the report)",
    "F14: a word call on the endpoint of task B blocks the caller (the fast route)",
    "the same word call with the gate forced onto the SLOW route blocks the caller and resumes with B's answer (word + 1)",
    "a KERNEL pointer as the out pointer is INVALID",
    "depth 0 is INVALID",
    "depth 257 (would wrap to 1 if narrowed) is INVALID",
    "an unserved selector is NOT_WIRED",
    "exit retires the caller",
];

fn check(com1: &mut dyn Write, ok: &mut bool, name: &str, pass: bool, detail: &str) {
    let _ = writeln!(com1, "GATE {} {}{}{}", if pass { "PASS" } else { "FAIL" }, name, if detail.is_empty() { "" } else { "  -- " }, detail);
    *ok &= pass;
}

/// Run the scene; `true` when every check passed. `#[inline(never)]`: the scene's frame belongs to this call, not to `efi_main` for the whole boot.
#[inline(never)]
pub(crate) fn run(com1: &mut synthyrion_hal::Serial, secret: [u8; 64]) -> bool {
    let mut ok = true;
    let _ = writeln!(com1, "GATE begin: a ring-3 program calls the kernel gate (VM, not bare metal when under QEMU)");
    // F6/F7 gap U4b: the scene's kernel is built over REAL, charged-frame object memory (as the live kernel is), never on the model arena
    let Some(k) = crate::scene_mem::kernel_over_real_memory(secret, 1) else {
        crate::scene_mem::report_fallback(com1, "GATE");
        check(com1, &mut ok, "the root task boots", false, "no real-memory kernel (the object-memory window was not attached)");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    };
    // the root's region holds the second task's Task object, B's CNode and the three premapped pages: 16 frames when a task object was 5; a task object is now TASK_OBJECT_FRAMES
    // (its row, reply slot and inbox ring live in its frames: HEAP-1 unit 1b), so the region grows by exactly that difference.
    let Ok(rt) = k.boot_root_task(&[11 + microkernel::TASK_OBJECT_FRAMES], &[], D as u8) else {
        check(com1, &mut ok, "the root task boots", false, "boot_root_task refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    };
    // the root task resolves capability addresses in its own CNode: the boot hands over the CNode capability and the schedule authority, and installing the root is the schedule authority's call
    if k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).is_err() {
        check(com1, &mut ok, "the root task's CSpace root is installed", false, "set_task_cspace refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    ROOT.store(rt.info.root_task, SeqCst);
    // an ENDPOINT in the boot capabilities: the root task's own endpoint, READ + WRITE, in the first free slot (the boot protocol names no endpoint, so the scene adds one through the schedule
    // authority the boot handed over, exactly as a root task's own bring-up code would). The program's free slots start after it.
    let ep_slot = rt.info.first_free;
    if k.cnode_install_initial(&rt.schedule, &rt.cnode, ep_slot, synthyrion_caps::ObjKind::Endpoint, rt.info.root_task, synthyrion_caps::Rights::READ.union(synthyrion_caps::Rights::WRITE), 0).is_err() {
        check(com1, &mut ok, "the endpoint is installed in the root CNode", false, "cnode_install_initial refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    // and a WRITE capability for the SECOND task's endpoint (its object is the task id) in the next slot
    FIRST_FREE.store(ep_slot as u64 + 2, SeqCst);
    LOG_N.store(0, SeqCst);
    REPORT.store(u64::MAX, SeqCst);
    let _ = writeln!(com1, "GATE info: root task {} first_free {}", rt.info.root_task, rt.info.first_free);
    // the second task: a Task object the root makes out of its first untyped region, admitted with the spawn authority (as `live_boot_root_task` does)
    let second = rt.untyped.first().and_then(|ut| k.retype(ut, microkernel::RetypeKind::Task, 1).ok()).and_then(|v| v.first().and_then(|c| k.retyped_task_id(c)));
    let Some(second) = second else {
        check(com1, &mut ok, "the root task makes a second task", false, "retype of a Task refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    };
    if k.admit_task_object(&rt.spawn, second, false).is_err() {
        check(com1, &mut ok, "the second task is admitted with the spawn authority", false, "admit_task_object refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    // the root installs the capability for B's endpoint (WRITE) next to its own, and B gets a CSpace of its own with ONE capability: its own endpoint, READ, in slot 1 (depth 3)
    let b_cnode = rt.untyped.first().and_then(|ut| k.retype(ut, microkernel::RetypeKind::CNode { bits: 3 }, 1).ok()).and_then(|v| v.into_iter().next());
    let wired = k.cnode_install_initial(&rt.schedule, &rt.cnode, ep_slot + 1, synthyrion_caps::ObjKind::Endpoint, second, synthyrion_caps::Rights::WRITE.union(synthyrion_caps::Rights::GRANT), 0).is_ok()
        && b_cnode.as_ref().is_some_and(|c| {
            k.cnode_install_initial(&rt.schedule, c, 1, synthyrion_caps::ObjKind::Endpoint, second, synthyrion_caps::Rights::READ, 0).is_ok()
                // slot 2: the receive CNode (a Memory capability for B's own CNode with READ|WRITE): where a call's capabilities are installed
                && k.cnode_install_initial(&rt.schedule, c, 2, synthyrion_caps::ObjKind::Memory, c.object(), synthyrion_caps::Rights::READ.union(synthyrion_caps::Rights::WRITE), 0).is_ok()
                && k.set_task_cspace(&rt.schedule, second, c).is_ok()
        });
    if !wired {
        check(com1, &mut ok, "task B holds an endpoint and a CSpace; the root holds a capability to B's endpoint", false, "the wiring was refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    // the pages the program unmaps and the kernel translates: mapped from the first untyped region (the charged path) BEFORE the seal, since `map_memory` anonymous is closed after it
    let premapped = rt.untyped.first().is_some_and(|ut| k.map_anonymous_from(rt.info.root_task, ut, MAP_VA1, 8192).is_ok() && k.map_anonymous_from(rt.info.root_task, ut, MAP_VA2, 4096).is_ok());
    if !premapped {
        check(com1, &mut ok, "the loader maps the program's pages from a region", false, "map_anonymous_from refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    // RELEASE-SEAL-FINDING-1: object creation is SEALED before any ring-3 code runs (the legacy heap creators are closed, as in the full loader at main.rs `live_boot_root_task`).
    if k.seal_object_creation(&rt.spawn).is_err() || !k.object_creation_sealed() {
        check(com1, &mut ok, "object creation is sealed before ring 3", false, "seal_object_creation refused");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    }
    TASK_B.store(second, SeqCst);
    B_SEEN.store(0, SeqCst);
    B_SIG.store(0, SeqCst);
    for a in &B_XFER {
        a.store(u64::MAX, SeqCst);
    }
    for t in &STARTED {
        t.store(0, SeqCst);
    }
    B_COUNT.store(0, SeqCst);
    B_EXITED.store(0, SeqCst);
    SWITCHES.store(0, SeqCst);
    for a in &XMM_REPORT {
        a.store(u64::MAX, SeqCst);
    }
    TASK_FX.reset(0);
    TASK_FX.reset(1);
    // one core: dispatch until the ROOT task is the one running (the program's expectations start from it)
    let mut first = None;
    for _ in 0..4 {
        let _ = k.dispatch_core(0);
        match k.core_current(0) {
            Some(t) if t == rt.info.root_task => {
                first = Some(t);
                break;
            }
            Some(_) => {
                let _ = k.yield_core(0);
            }
            None => {}
        }
    }
    let Some(first) = first else {
        check(com1, &mut ok, "the scheduler dispatches the root task on core 0", false, "it never did");
        let _ = writeln!(com1, "GATE FAILED");
        return false;
    };
    STARTED[0].store(1, SeqCst);
    synthyrion_hal::set_gate_hook(hook);
    // the GDT, the kernel stack and the syscall MSRs (the same sequence `efi_main` runs for the other ring-3 demos)
    synthyrion_hal::demo_own_gdt(com1);
    crate::gatestack::install(); // the hook builds kernels: the 2 KiB stack `demo_own_gdt` leaves is too small
    let page = (prog_a as *const () as usize as u64).min(prog_b as *const () as usize as u64) & !0xFFF;
    let (sa, sb) = (&STACK_A as *const UStack as u64, &STACK_B as *const UStack as u64);
    let (entry, rsp) = entry_of(first);
    // A page of kernel memory that shares PROBE's 2 MiB leaf is marked user-accessible TOO (the program never touches it): with 4 KiB granularity PROBE stays refused; if the leaf were opened whole
    // (plant `gate_plant_nosplit`) the walk would accept PROBE. The neighbour is the page above or below PROBE, whichever lies in the same leaf.
    let pr = &PROBE as *const Probe as u64;
    let neighbour = if (pr + 0x1000) >> 21 == pr >> 21 { pr + 0x1000 } else { pr - 0x1000 };
    synthyrion_hal::run_ring3_gate(com1, entry, rsp, &[page, page + 0x1000, page + 0x2000, page + 0x3000, sa, sa + 0x1000, sb, sb + 0x1000, neighbour]);
    let (guard_ok, guard_detail) = crate::gate_kstack::verdict();
    check(com1, &mut ok, "the gate's kernel stack holds the deepest kernel write with its margin", guard_ok, &guard_detail);

    let n = LOG_N.load(SeqCst) as usize;
    check(com1, &mut ok, "the program made every call and exited", n == EXPECT.len(), &alloc::format!("{n} calls logged, {} expected", EXPECT.len()));
    for (i, (sel, status, value)) in EXPECT.iter().enumerate() {
        if i >= n {
            break;
        }
        let (gs, gst, gv) = (LOG_SEL[i].load(SeqCst), LOG_STATUS[i].load(SeqCst), LOG_VALUE[i].load(SeqCst));
        let pass = gs == *sel && gst == *status && value.is_none_or(|v| v == gv);
        check(com1, &mut ok, NAMES[i], pass, &alloc::format!("selector {gs} cptr {} arg0 {:#x} args1-3 {} {} {}, status {gst} value {gv}; expected selector {sel} status {status}", LOG_CPTR[i].load(SeqCst), LOG_ARG0[i].load(SeqCst), LOG_ARGS[i * 3].load(SeqCst), LOG_ARGS[i * 3 + 1].load(SeqCst), LOG_ARGS[i * 3 + 2].load(SeqCst)));
    }
    check(com1, &mut ok, "the program's own reads of the lookup records and of the received word agree (kinds, badge, rights, empty slots, 0xC0DE, and the kernel's translation of the mapped / unmapped pages)", REPORT.load(SeqCst) == 0b111111111111, &alloc::format!("report {:#x}", REPORT.load(SeqCst)));
    {
        let (ins, sent, sig, sig_empty) = (B_XFER[0].load(SeqCst), B_XFER[1].load(SeqCst), B_XFER[2].load(SeqCst), B_XFER[3].load(SeqCst));
        check(com1, &mut ok, "CAP TRANSFER: task B's receive installed the carried capability (1 of 1 sent) and B USED it from ring 3: signal through it OK, through the next EMPTY slot LOOKUP",
            (ins, sent, sig, sig_empty) == (1, 1, 0, microkernel::gate_st::LOOKUP), &alloc::format!("installed {ins}, sent {sent}, signal via the installed slot {sig}, via the empty slot {sig_empty}"));
        // the kernel's own view of B's slot 3: a notification capability, WRITE only, badge 11, and a CHILD of the root's capability in the derivation tree
        // B has EXITED by now, and its retirement cleared its CSpace root (RETIRE-TASK-CLEANUP-1: a task id that is ever reused must not inherit a CSpace), so a lookup THROUGH B's root finds
        // nothing. The CNode itself outlives the task (as a TCB's death does not destroy its CNode in seL4): the scene looks at slot 3 through the CNode capability the root task holds for it.
        // Plant `gate_plant_retiredroot`: look through B's (cleared) root, as the scene did before retirement forgot it -> this check FAILS.
        #[cfg(not(feature = "gate_plant_retiredroot"))]
        let view = b_cnode.as_ref().and_then(|c| crate::boot_kernel_slot().as_mut().and_then(|kk| kk.cnode_lookup(c, 3).ok().flatten()));
        #[cfg(feature = "gate_plant_retiredroot")]
        let view = crate::boot_kernel_slot().as_mut().and_then(|kk| kk.cs_lookup(TASK_B.load(SeqCst), 3, 3).ok().flatten());
        let good = view.as_ref().is_some_and(|v| v.kind == synthyrion_caps::ObjKind::Notification && v.rights == synthyrion_caps::Rights::WRITE && v.badge == 11 && v.parent.is_some());
        check(com1, &mut ok, "CAP TRANSFER: the kernel shows B's slot 3 as a Notification capability, WRITE only, badge 11, and a CHILD of the root task's capability (revoking that capability would revoke it)", good, &alloc::format!("{view:?}"));
    }
    check(com1, &mut ok, "TASK SWITCH: the second task ran its three ticks, interleaved with the root task by yield, and served the root's call before it exited", B_COUNT.load(SeqCst) == 3 && B_EXITED.load(SeqCst) == 1 && REPORT.load(SeqCst) & 0x80 != 0, &alloc::format!("ticks {}, exited {}, the root task saw the count rise 1 then 2 across its two yields: {}", B_COUNT.load(SeqCst), B_EXITED.load(SeqCst), REPORT.load(SeqCst) & 0x80 != 0));
    check(com1, &mut ok, "CALL: task B (a different task, in its own CSpace) received the root task's call word 0xABCD and the root resumed with B's reply 0xABCE", B_SEEN.load(SeqCst) == 0xABCD && REPORT.load(SeqCst) & 0x100 != 0, &alloc::format!("B saw {:#x}, the root saw the reply: {}", B_SEEN.load(SeqCst), REPORT.load(SeqCst) & 0x100 != 0));
    check(com1, &mut ok, "the stub switched tasks at least six times (root to B, B to root, root to B, B to root, root-blocks to B, B-exit to root)", SWITCHES.load(SeqCst) >= 6, &alloc::format!("{} switches", SWITCHES.load(SeqCst)));
    {
        let x = |i: usize| XMM_REPORT[i].load(SeqCst);
        check(com1, &mut ok, "CTX-FPU: task B's first entry finds a CLEAN XMM file (32 of 32 lanes zero), not one lane of the root task's marker", x(2) == 32 && x(3) == 0,
            &alloc::format!("zero lanes {}, root-marker lanes {}", x(2), x(3)));
        check(com1, &mut ok, "CTX-FPU: the root task resumes after the switch with its OWN 32 XMM lanes and none of task B's", x(0) == 32 && x(1) == 0,
            &alloc::format!("own lanes {}, task-B-marker lanes {}", x(0), x(1)));
    }
    check(com1, &mut ok, "the kernel page the kernel pointer named was NOT written", PROBE.0.iter().all(|w| w.load(SeqCst) == 0), "");
    // F14 at the arch level: the first call and its reply took the straight-line route on this image, the forced-slow pair did not (the counters count only the fast kernel's route)
    let (taken, fell_back) = crate::boot_kernel_slot().as_ref().map_or((0, 0), |k| k.fast_path_stats());
    check(com1, &mut ok, "F14: the gate's first call and its reply took the straight-line route (2 taken, 0 handed to the slow path); the forced-slow pair is the specification and says the same", taken == 2 && fell_back == 0 && F14_REPORT.load(SeqCst) == 7, &alloc::format!("fast route taken {taken}, handed to the slow path {fell_back}"));
    let c = |i: usize| CYCLES[i].load(SeqCst);
    let _ = writeln!(com1, "GATE-CYCLES call fast {} slow {}; reply fast {} slow {} (TSC cycles of the FIRST gate call and reply on each route, cold caches, VM/TCG: INDICATIVE ONLY, not comparable between routes, not silicon)", c(0), c(2), c(1), c(3));
    check(com1, &mut ok, "F14: both routes were measured (a non-zero TSC delta for the fast and the slow call and reply)", (0..4).all(|i| c(i) != 0), "");
    let (census_clean, census_detail) = crate::scene_mem::heap_table_census();
    check(com1, &mut ok, "F7 census over the real-memory kernel: no table page of any address space is on the kernel heap", census_clean, &census_detail);
    let _ = writeln!(com1, "{}", if ok { "GATE ALL PASS" } else { "GATE FAILED" });
    ok
}
