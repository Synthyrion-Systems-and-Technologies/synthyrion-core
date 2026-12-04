// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ASYNC-RING unit 4: a RING-3 program drives the SUBMISSION/COMPLETION RING on a booted image** (feature `ring_scene`; planted faults `ring_plant_nowalk`, `ring_plant_budget`, `ring_plant_lost`).
//!
//! The ring (`microkernel::ring`, `synthyrion_ring`) was proved on the host against the dispatcher it shares with the trap path. This scene closes the loop on the booted image: the `syscall` entry is wired to
//! the kernel gate (`synthyrion_hal::run_ring3_gate`, DISPATCH-1 3b..3f), the hook walks the caller's page tables (`microkernel::UserSpace`) and calls `Kernel::kernel_gate`, and a CPL-3 program creates a ring
//! in memory it owns, writes submissions into it with plain stores, calls `ring_enter`, and the scene reads the completions back from that SAME memory after the program exits, independently of anything the
//! program reports.
//!
//! What runs, in order (every trap is logged by the hook; the batch entries are invisible to the hook, which is the point of a ring):
//! * three `ring_create` refusals/successes: bad geometry (INVALID), a KERNEL page as the ring memory (INVALID: the walk refuses a page the caller does not hold), then a real ring (sq = cq = 64 entries);
//! * `ring_enter` through a capability that is not a ring (INVALID);
//! * batch A, 8 entries with LINK chains: retype two notifications out of the boot untyped, mint a badged capability, signal through it, look it up (the kernel writes five words INTO THE RING PAGE), signal through an
//!   unbadged capability (DENIED), `yield` (NOT_RINGABLE: it would resume the caller), a `cnode_delete` that the failed LINK cancels (CANCELED, and the slot stays full), and a lookup that proves it;
//! * batch B, 40 signals: one `ring_enter` serves 32 (the budget) and says 8 are pending, the next serves 8, the next serves 0.
//!
//! Single core, like the gate scene: `-smp N` only changes the machine the image boots on. VM (QEMU TCG), not bare metal.
use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

use synthyrion_hal::{GateOut, GateRegs};
use microkernel::{After, GateCall};

/// Test-only selector handled by the hook BEFORE the gate: the first free slot of the root CNode.
const SEL_INFO: u64 = 0xFFFF_FFF1;

const MAX_LOG: usize = 16;
static LOG_SEL: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_STATUS: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_VALUE: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_N: AtomicU64 = AtomicU64::new(0);
static LOG_CPTR: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static LOG_ARG0: [AtomicU64; MAX_LOG] = [const { AtomicU64::new(0) }; MAX_LOG];
static ROOT: AtomicU64 = AtomicU64::new(0);
static FIRST_FREE: AtomicU64 = AtomicU64::new(0);

/// Candidate pages of kernel memory the program offers as "ring memory" (16 pages, so that the handful the image marks user-accessible for the program's code, stack and ring cannot cover them all).
/// The hook hands the program the first candidate the page walk REFUSES (a page the caller does not hold); the scene checks afterwards that this page stayed zero.
#[repr(C, align(4096))]
struct Probe([AtomicU64; 512 * 16]);
static PROBE: Probe = Probe([const { AtomicU64::new(0) }; 512 * 16]);
static PROBE_AT: AtomicU64 = AtomicU64::new(0);
/// The program's own stack (two pages), written by ring 3, so interior-mutable (it lives in .bss, never in read-only data).
#[repr(C, align(4096))]
struct UStack([AtomicU64; 1024]);
static USTACK: UStack = UStack([const { AtomicU64::new(0) }; 1024]);
/// Test-only selector handled by the hook: the address of the kernel probe page.
const SEL_PROBE: u64 = 0xFFFF_FFF4;

/// The ring memory the program owns: header (8 words), 64 submission entries (8 words each), 64 completion entries (4 words each), then an out buffer for `cnode_lookup` records. Three pages, all marked user-accessible.
#[repr(C, align(4096))]
struct RingMem([AtomicU64; 1536]);
static RING: RingMem = RingMem([const { AtomicU64::new(0) }; 1536]);

const W_SQ_TAIL: usize = 4; // header word 4 (byte offset 32): written by USER code
const W_SQ: usize = 8; // first word of the submission queue (byte offset 64)
const W_CQ: usize = 8 + 64 * 8; // first word of the completion queue (byte offset 4160)
const W_OUT: usize = 1024; // the lookup out buffer (byte offset 8192)

fn hook(r: &GateRegs) -> GateOut {
    // ARC-KERN-031 6b: the kernel lock FIRST; the kernel borrow and the caller's memory window exist only while it is held
    let held = crate::gate_scene::GATE_BKL.enter();
    if r.selector == SEL_INFO {
        return GateOut { status: 0, value: FIRST_FREE.load(SeqCst) };
    }
    let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
    if r.selector == SEL_PROBE {
        let mut ident = crate::gate_scene::Identity;
        let mut mem = held.window(synthyrion_hal::read_cr3(), &mut ident);
        let base = &PROBE as *const Probe as u64;
        let mut pick = base;
        for i in 0..16u64 {
            let a = base + i * 4096;
            let mut b = [0u8; 8];
            if !microkernel::UserMem::read(&mem, a, &mut b) {
                pick = a;
                break;
            }
        }
        let _ = &mut mem;
        PROBE_AT.store(pick, SeqCst);
        return GateOut { status: 0, value: pick };
    }
    let mut ident = crate::gate_scene::Identity;
    let mut mem = held.window(synthyrion_hal::read_cr3(), &mut ident);
    let g = k.kernel_gate(ROOT.load(SeqCst), GateCall { selector: r.selector, cptr: r.cptr, depth: r.depth, args: r.args }, &mut mem);
    let n = LOG_N.load(SeqCst) as usize;
    if n < MAX_LOG {
        LOG_SEL[n].store(r.selector, SeqCst);
        LOG_STATUS[n].store(g.status, SeqCst);
        LOG_VALUE[n].store(g.value, SeqCst);
        LOG_CPTR[n].store(r.cptr, SeqCst);
        LOG_ARG0[n].store(r.args[0], SeqCst);
        LOG_N.store(n as u64 + 1, SeqCst);
    }
    if matches!(g.after, After::Exit(_) | After::Block) {
        synthyrion_hal::gate_request_exit();
    }
    GateOut { status: g.status, value: g.value }
}

/// One `syscall` through the gate: `(status, value)`.
macro_rules! sc {
    ($sel:expr, $cptr:expr, $depth:expr, $a0:expr, $a1:expr, $a2:expr, $a3:expr) => {{
        let st: u64;
        let val: u64;
        // SAFETY: CLASS 1 (asm): the ring-3 syscall sequence; every register the kernel may clobber is declared (rcx and r11 by the instruction itself).
        #[allow(unsafe_code)]
        unsafe {
            // every argument register is declared CLOBBERED (the gate scrubs them before `sysretq`)
            core::arch::asm!("syscall", inlateout("rax") ($sel as u64) => st, inlateout("rdi") ($cptr as u64) => _, inlateout("r9") ($depth as u64) => _, inlateout("rsi") ($a0 as u64) => _,
                inlateout("rdx") ($a1 as u64) => val, inlateout("r10") ($a2 as u64) => _, inlateout("r8") ($a3 as u64) => _, lateout("rcx") _, lateout("r11") _, options(nostack));
        }
        (st, val)
    }};
}

/// Write one submission entry (8 words) at index `i` and publish it by advancing `sq_tail` to `i + 1`. Plain stores into the program's own ring memory; no calls.
macro_rules! sqe {
    ($i:expr, $ud:expr, $sel:expr, $flags:expr, $cptr:expr, $a0:expr, $a1:expr, $a2:expr, $a3:expr) => {{
        let base = W_SQ + (($i as usize) & 63) * 8;
        RING.0[base].store($ud as u64, SeqCst);
        RING.0[base + 1].store(($sel as u64) | (($flags as u64) << 32), SeqCst);
        RING.0[base + 2].store($cptr as u64, SeqCst);
        RING.0[base + 3].store(D, SeqCst);
        RING.0[base + 4].store($a0 as u64, SeqCst);
        RING.0[base + 5].store($a1 as u64, SeqCst);
        RING.0[base + 6].store($a2 as u64, SeqCst);
        RING.0[base + 7].store($a3 as u64, SeqCst);
        RING.0[W_SQ_TAIL].store(($i as u64) + 1, SeqCst);
    }};
}

const D: u64 = 6; // the root CNode has 1 << 6 slots
const S_CNODE: u64 = microkernel::SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = microkernel::SLOT_FIRST_UNTYPED as u64;
const WRITE: u64 = synthyrion_caps::Rights::WRITE.bits() as u64;
const LINK: u64 = 1;
const GEOMETRY: u64 = 6 | (6 << 8); // sq_bits 6, cq_bits 6: 64 entries each

/// The CPL-3 program. No calls, no panics: syscalls, atomic stores to its own ring memory, and stack arithmetic.
#[inline(never)]
extern "C" fn user_prog() -> ! {
    let rb = &RING as *const RingMem as u64;
    let out = rb + (W_OUT as u64) * 8;
    let (_, f) = sc!(SEL_INFO, 0, 0, 0, 0, 0, 0);
    let (_, probe) = sc!(SEL_PROBE, 0, 0, 0, 0, 0, 0);
    let _ = sc!(120u64, S_UNTYPED, D, 0x0300u64, rb, S_CNODE, f); // sq_bits 0: bad geometry -> INVALID
    let _ = sc!(120u64, S_UNTYPED, D, GEOMETRY, probe, S_CNODE, f); // a KERNEL page as ring memory -> INVALID
    let _ = sc!(120u64, S_UNTYPED, D, GEOMETRY, rb, S_CNODE, f); // the real ring, capability in slot f
    let _ = sc!(121u64, S_CNODE, D, 8u64, 0, 0, 0); // ring_enter through a CNode capability, not a ring -> INVALID
    // batch A: eight entries; user_data = 100 + index
    sqe!(0, 100, 48, LINK, S_UNTYPED, synthyrion_abi::def::RETYPE_KIND_NOTIFICATION_FLAG, 2, S_CNODE, f + 1); // retype two notifications into f+1, f+2
    sqe!(1, 101, 62, LINK, f + 3, f + 1, WRITE, 7, 0); // mint WRITE, badge 7, into f+3
    sqe!(2, 102, 38, 0, f + 3, 0, 0, 0, 0); // signal through the badged capability
    sqe!(3, 103, 67, 0, f + 3, out, 0, 0, 0); // lookup it: five words land IN THE RING PAGE
    sqe!(4, 104, 38, 0, f + 1, 0, 0, 0, 0); // signal through the UNBADGED capability -> DENIED
    sqe!(5, 105, 0, LINK, 0, 0, 0, 0, 0); // yield: NOT_RINGABLE, and it fails its chain
    sqe!(6, 106, 65, 0, f + 3, 0, 0, 0, 0); // cnode_delete: cancelled by the failed LINK
    sqe!(7, 107, 67, 0, f + 3, out + 64, 0, 0, 0); // lookup again: the slot is still full
    let _ = sc!(121u64, f, D, 8u64, 0, 0, 0);
    // batch B: forty signals, entries 8..47
    let mut i = 8u64;
    while i < 48 {
        sqe!(i, 100 + i, 38, 0, f + 3, 0, 0, 0, 0);
        i += 1;
    }
    let _ = sc!(121u64, f, D, 64u64, 0, 0, 0); // serves 32 (the budget), 8 pending
    let _ = sc!(121u64, f, D, 64u64, 0, 0, 0); // serves the remaining 8
    let _ = sc!(121u64, f, D, 64u64, 0, 0, 0); // nothing pending
    let _ = sc!(6u64, 0, 0, 0, 0, 0, 0); // exit
    loop {}
}

/// `(selector, expected status, expected value)` of each logged trap, in order. `ring_enter` returns `consumed | pending << 32`.
const EXPECT: [(u64, u64, u64); 9] = [
    (120, 2, 0),
    (120, 2, 0),
    (120, 0, 0),
    (121, 2, 0),
    (121, 0, 8),
    (121, 0, 32 | (8 << 32)),
    (121, 0, 8),
    (121, 0, 0),
    (6, 0, 0),
];

const NAMES: [&str; 9] = [
    "ring_create with sq_bits 0 is INVALID",
    "ring_create over a KERNEL page is INVALID (the walk refuses memory the caller does not hold)",
    "ring_create over the program's own memory is OK",
    "ring_enter through a capability that is not a ring is INVALID",
    "batch A: ring_enter serves all 8 entries",
    "batch B: ring_enter serves the budget of 32 and reports 8 pending",
    "batch B: the next ring_enter serves the remaining 8",
    "ring_enter with nothing pending serves 0",
    "exit retires the caller",
];

fn check(com1: &mut dyn Write, ok: &mut bool, name: &str, pass: bool, detail: &str) {
    let _ = writeln!(com1, "RING {} {}{}{}", if pass { "PASS" } else { "FAIL" }, name, if detail.is_empty() { "" } else { "  -- " }, detail);
    *ok &= pass;
}

/// The completion `i` the KERNEL wrote into the program's ring memory: `[user_data, status, value, seq]`.
fn cqe(i: usize) -> [u64; 4] {
    let o = W_CQ + (i & 63) * 4;
    [RING.0[o].load(SeqCst), RING.0[o + 1].load(SeqCst), RING.0[o + 2].load(SeqCst), RING.0[o + 3].load(SeqCst)]
}

/// Run the scene; `true` when every check passed. `#[inline(never)]`: the scene's frame belongs to this call, not to `efi_main` for the whole boot.
#[inline(never)]
pub(crate) fn run(com1: &mut synthyrion_hal::Serial, secret: [u8; 64]) -> bool {
    let mut ok = true;
    let _ = writeln!(com1, "RING begin: a ring-3 program drives the submission/completion ring (VM, not bare metal when under QEMU)");
    // F6/F7 gap U4b: the scene's kernel is built over REAL, charged-frame object memory (as the live kernel is), never on the model arena
    let Some(k) = crate::scene_mem::kernel_over_real_memory(secret, 1) else {
        crate::scene_mem::report_fallback(com1, "RING");
        check(com1, &mut ok, "the root task boots", false, "no real-memory kernel (the object-memory window was not attached)");
        let _ = writeln!(com1, "RING FAILED");
        return false;
    };
    let Ok(rt) = k.boot_root_task(&[8], &[], D as u8) else {
        check(com1, &mut ok, "the root task boots", false, "boot_root_task refused");
        let _ = writeln!(com1, "RING FAILED");
        return false;
    };
    if k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).is_err() {
        check(com1, &mut ok, "the root task's CSpace root is installed", false, "set_task_cspace refused");
        let _ = writeln!(com1, "RING FAILED");
        return false;
    }
    // RELEASE-SEAL-FINDING-1: object creation is SEALED before any ring-3 code runs (the legacy heap creators are closed, as in the full loader at main.rs `live_boot_root_task`).
    if k.seal_object_creation(&rt.spawn).is_err() || !k.object_creation_sealed() {
        check(com1, &mut ok, "object creation is sealed before ring 3", false, "seal_object_creation refused");
        let _ = writeln!(com1, "RING FAILED");
        return false;
    }
    ROOT.store(rt.info.root_task, SeqCst);
    FIRST_FREE.store(rt.info.first_free as u64, SeqCst);
    LOG_N.store(0, SeqCst);
    let _ = writeln!(com1, "RING info: root task {} first_free {}", rt.info.root_task, rt.info.first_free);
    synthyrion_hal::set_gate_hook(hook);
    synthyrion_hal::demo_own_gdt(com1);
    crate::gatestack::install(); // the hook builds kernels: the 2 KiB stack `demo_own_gdt` leaves is too small
    let page = (user_prog as *const () as usize as u64) & !0xFFF;
    let ring = &RING as *const RingMem as u64;
    // `run_ring3_gate` splits every page it marks user-accessible to 4 KiB first (DISPATCH-1 3g), so marking the program's code, the ring and the stack opens exactly those pages and the probe candidates stay
    // supervisor-only: the hook hands the program the first one the walk refuses. (This scene used to split by itself; with the HAL doing it, splitting twice would only be a second copy of the same edit.)
    let stack = &USTACK as *const UStack as u64;
    synthyrion_hal::run_ring3_gate(com1, user_prog as *const () as usize as u64, (stack + 8192 - 64) & !0xF, &[page, page + 0x1000, page + 0x2000, ring, ring + 0x1000, ring + 0x2000, stack, stack + 0x1000]);
    let (guard_ok, guard_detail) = crate::gate_kstack::verdict();
    check(com1, &mut ok, "the gate's kernel stack holds the deepest kernel write with its margin", guard_ok, &guard_detail);

    let n = LOG_N.load(SeqCst) as usize;
    check(com1, &mut ok, "the program made every call and exited", n == EXPECT.len(), &alloc::format!("{n} calls logged, {} expected", EXPECT.len()));
    for (i, (sel, status, value)) in EXPECT.iter().enumerate() {
        if i >= n {
            break;
        }
        let (gs, gst, gv) = (LOG_SEL[i].load(SeqCst), LOG_STATUS[i].load(SeqCst), LOG_VALUE[i].load(SeqCst));
        check(com1, &mut ok, NAMES[i], gs == *sel && gst == *status && gv == *value, &alloc::format!("selector {gs} cptr {} arg0 {:#x} status {gst} value {gv:#x}; expected selector {sel} status {status} value {value:#x}", LOG_CPTR[i].load(SeqCst), LOG_ARG0[i].load(SeqCst)));
    }
    // the completions the KERNEL wrote into the program's ring page, read back here, not reported by the program
    let want: [(u64, u64); 8] = [(0, 2), (0, 0), (0, 0), (0, 0), (1, 0), (21, 0), (20, 0), (0, 0)]; // (status, value) of batch A: retype 2, mint, signal, lookup, DENIED, NOT_RINGABLE, CANCELED, lookup
    let mut a_ok = true;
    for (i, (s, v)) in want.iter().enumerate() {
        let c = cqe(i);
        a_ok &= c[0] == 100 + i as u64 && c[1] == *s && c[2] == *v && c[3] == i as u64;
    }
    check(com1, &mut ok, "batch A completions in the ring page: retype 2, mint, signal, lookup OK; DENIED; NOT_RINGABLE; CANCELED; lookup OK, each with its user_data and sequence number", a_ok, &alloc::format!("{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}", cqe(0), cqe(1), cqe(2), cqe(3), cqe(4), cqe(5), cqe(6), cqe(7)));
    let mut b_ok = true;
    for i in 8..48usize {
        let c = cqe(i);
        b_ok &= c[0] == 100 + i as u64 && c[1] == 0 && c[3] == i as u64;
    }
    check(com1, &mut ok, "batch B: all 40 signals completed OK, in order, none lost (completions 8..47 in the ring page)", b_ok, "");
    let o = W_OUT;
    let (l1, l2) = ([RING.0[o].load(SeqCst), RING.0[o + 1].load(SeqCst), RING.0[o + 3].load(SeqCst), RING.0[o + 4].load(SeqCst)], [RING.0[o + 8].load(SeqCst), RING.0[o + 9].load(SeqCst), RING.0[o + 12].load(SeqCst)]);
    check(com1, &mut ok, "the kernel's lookup records landed in the ring page: a Notification capability with WRITE and badge 7, and again after the cancelled delete", l1 == [0, 6, WRITE, 7] && l2[0] == 0 && l2[1] == 6 && l2[2] == 7, &alloc::format!("{l1:?} {l2:?}"));
    check(com1, &mut ok, "the header mirror says 48 consumed and 48 posted (never read back by the kernel)", RING.0[5].load(SeqCst) == 48 && RING.0[7].load(SeqCst) == 48, &alloc::format!("sq_head {} cq_tail {}", RING.0[5].load(SeqCst), RING.0[7].load(SeqCst)));
    check(com1, &mut ok, "the kernel page offered as ring memory was NOT written", { let at = PROBE_AT.load(SeqCst); let idx = ((at - (&PROBE as *const Probe as u64)) / 8) as usize; PROBE.0[idx..idx + 512].iter().all(|w| w.load(SeqCst) == 0) }, "");
    let (census_clean, census_detail) = crate::scene_mem::heap_table_census();
    check(com1, &mut ok, "F7 census over the real-memory kernel: no table page of any address space is on the kernel heap", census_clean, &census_detail);
    let _ = writeln!(com1, "{}", if ok { "RING ALL PASS" } else { "RING FAILED" });
    ok
}
