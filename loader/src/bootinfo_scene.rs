// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F24 part (b): the ROOT TASK receives its boot information, read-only, in its own address space, and acts on its untyped memory from ring 3** (feature `bootinfo_scene`; planted fault `bootinfo_plant_writable`).
//!
//! `Kernel::boot_root_task` returns the encoded `BootInfo`; until this scene nothing handed those bytes to a task. Here the loader copies them into one 4 KiB page, `synthyrion_hal::set_gate_readonly_pages`
//! maps that page user-READABLE and with R/W CLEARED on its 4 KiB leaf, and a CPL-3 program (the root task, through `synthyrion_hal::run_ring3_gate` and the kernel gate, as `gate_scene`) reads it with plain loads.
//! What the scene checks, from the kernel's side and independently of what the program says:
//!   1. the program read the page (an FNV-1a fold of every word, and the magic word) and both agree with the encoded information;
//!   2. the page decodes back to exactly the `BootInfo` the boot returned, and is unchanged after the program ran;
//!   3. a gate call whose OUT pointer is that page is refused (`INVALID`: the kernel's walk finds the page not writable for the caller) and transfers nothing;
//!   4. the program retyped a TASK object out of the untyped capability the boot information names, through the gate, and the kernel shows the new slot as a Task capability.
//! Plant `bootinfo_plant_writable`: the page is mapped like any other user page (writable), the refused write goes through, check 3 and the unchanged-page check turn RED.
//! NOT done here, stated: admitting that child task (the spawn authority has no gate selector yet) and giving it an address space; bare metal. VM (QEMU TCG), not bare metal.
use core::fmt::Write;
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};

use synthyrion_hal::{GateOut, GateRegs};
use microkernel::{After, GateCall};

use crate::gate_scene::Identity;

/// Test-only selectors handled by the hook BEFORE the gate: the page address, its length in bytes, the first free slot of the root CNode, and the program's report words.
// F24-ENTRY-1: the page address is NOT asked of the gate any more: the kernel's loader puts it in `rdi` at root-task entry (the x86-64 first-argument register), as seL4 hands the root task its
// BootInfo pointer. The test selector below exists only behind `bootinfo_test_selector` (and the plant that puts it back); the default image does not answer it.
const SEL_BI_VA: u64 = 0xFFFF_FFF1;
const SEL_BI_LEN: u64 = 0xFFFF_FFF2;
const SEL_FREE: u64 = 0xFFFF_FFF3;
const SEL_REPORT: u64 = 0xFFFF_FFF4;
const D: u64 = 6; // the root CNode has 1 << 6 slots
const S_CNODE: u64 = microkernel::SLOT_ROOT_CNODE as u64;
const S_UNTYPED: u64 = microkernel::SLOT_FIRST_UNTYPED as u64;
const DONE: u64 = 0xE0E0_0000_0000_0001;

/// The page the loader fills with the encoded boot information (16-byte words, little endian).
#[repr(C, align(4096))]
struct BiPage([AtomicU64; 512]);
static BI: BiPage = BiPage([const { AtomicU64::new(0) }; 512]);
static BI_LEN: AtomicU64 = AtomicU64::new(0);
static FIRST_FREE: AtomicU64 = AtomicU64::new(0);
/// What the program reports: [0] fold of the page, [1] first word, [2] status of the out-pointer-into-the-page call, [3] status of the retype, [4] the free slot used, [7] DONE.
static REPORT: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
static CALLS_INTO_PAGE: AtomicU64 = AtomicU64::new(0);

#[repr(C, align(4096))]
struct UStack([u8; 8192]);
static STACK: UStack = UStack([0; 8192]);

fn fold(words: impl Iterator<Item = u64>) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for w in words {
        h = (h ^ w).wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn hook(r: &GateRegs) -> GateOut {
    // ARC-KERN-031 6b: the kernel lock FIRST; the kernel borrow and the caller's memory window exist only while it is held
    let held = crate::gate_scene::GATE_BKL.enter();
    match r.selector {
        #[cfg(any(feature = "bootinfo_test_selector", feature = "bootinfo_plant_selector_in_default"))]
        SEL_BI_VA => return GateOut { status: 0, value: &BI as *const BiPage as u64 },
        SEL_BI_LEN => return GateOut { status: 0, value: BI_LEN.load(SeqCst) },
        SEL_FREE => return GateOut { status: 0, value: FIRST_FREE.load(SeqCst) },
        SEL_REPORT => {
            if let Some(slot) = REPORT.get(r.args[1] as usize) {
                slot.store(r.args[0], SeqCst);
            }
            return GateOut { status: 0, value: 0 };
        }
        _ => {}
    }
    let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
    let Some(caller) = k.core_current(0) else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
    let mut ident = Identity;
    let mut mem = held.window(synthyrion_hal::read_cr3(), &mut ident);
    let g = k.kernel_gate(caller, GateCall { selector: r.selector, cptr: r.cptr, depth: r.depth, args: r.args }, &mut mem);
    if r.selector == 67 && r.args[0] & !0xFFF == &BI as *const BiPage as u64 {
        CALLS_INTO_PAGE.fetch_add(1, SeqCst);
    }
    if matches!(g.after, After::Exit(_)) {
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
            core::arch::asm!("syscall", inlateout("rax") ($sel as u64) => st, inlateout("rdi") ($cptr as u64) => _, inlateout("r9") ($depth as u64) => _, inlateout("rsi") ($a0 as u64) => _,
                inlateout("rdx") ($a1 as u64) => val, inlateout("r10") ($a2 as u64) => _, inlateout("r8") ($a3 as u64) => _, lateout("rcx") _, lateout("r11") _, options(nostack));
        }
        (st, val)
    }};
}

/// The root task: read the boot information from the page it was given, try to write it through the kernel, retype a Task out of the untyped capability, report, exit.
#[inline(never)]
extern "sysv64" fn prog(bi_arg: u64) -> ! {
    // the entry convention: the BootInfo page's address arrived in `rdi` (= `bi_arg`). The retired test selector is probed ONCE and its status reported: in the default image the gate answers NOT_WIRED.
    #[cfg(feature = "bootinfo_test_selector")]
    let (_, va) = sc!(SEL_BI_VA, 0, 0, 0, 0, 0, 0);
    #[cfg(not(feature = "bootinfo_test_selector"))]
    let va = bi_arg;
    let (st_probe, _) = sc!(SEL_BI_VA, 0, 0, 0, 0, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, st_probe, 5, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, bi_arg, 6, 0, 0);
    let (_, len) = sc!(SEL_BI_LEN, 0, 0, 0, 0, 0, 0);
    let (_, f) = sc!(SEL_FREE, 0, 0, 0, 0, 0, 0);
    // plain loads from the page, at CPL 3: an FNV-1a fold of every word the encoding occupies
    let words = len.div_ceil(8);
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut first = 0u64;
    let mut i = 0u64;
    while i < words {
        // SAFETY: `va` is the address of the boot-information page the loader mapped user-readable for this task, `i < words <= 512` stays inside it, and the loads are aligned.
        #[allow(unsafe_code)]
        let w = unsafe { core::ptr::read_volatile((va + i * 8) as *const u64) };
        if i == 0 {
            first = w;
        }
        h = (h ^ w).wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    let _ = sc!(SEL_REPORT, 0, 0, h, 0, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, first, 1, 0, 0);
    // the kernel is asked to WRITE five words into the boot-information page (the out buffer of a CNode lookup): a read-only page must be refused
    let (st_page, _) = sc!(67u64, S_CNODE, D, va, 0, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, st_page, 2, 0, 0);
    // the root task builds a child object out of the untyped memory the boot information names: a Task, retyped into its first free slot
    let (st_retype, _) = sc!(48u64, S_UNTYPED, D, synthyrion_abi::def::RETYPE_KIND_TASK_FLAG, 1, S_CNODE, f);
    let _ = sc!(SEL_REPORT, 0, 0, st_retype, 3, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, f, 4, 0, 0);
    let _ = sc!(SEL_REPORT, 0, 0, DONE, 7, 0, 0);
    let _ = sc!(6u64, 0, 0, 0, 0, 0, 0); // exit
    loop {}
}

fn check(com1: &mut dyn Write, ok: &mut bool, name: &str, pass: bool, detail: &str) {
    let _ = writeln!(com1, "BOOTINFO {} {}{}{}", if pass { "PASS" } else { "FAIL" }, name, if detail.is_empty() { "" } else { "  -- " }, detail);
    *ok &= pass;
}

/// Run the scene; `true` when every check passed.
pub(crate) fn run(com1: &mut synthyrion_hal::Serial, secret: [u8; 64]) -> bool {
    let mut ok = true;
    let _ = writeln!(com1, "BOOTINFO begin: the root task reads its boot information from a read-only page and builds from its untyped memory in ring 3 (VM, not bare metal when under QEMU)");
    // F6/F7 gap U4b: the scene's kernel is built over REAL, charged-frame object memory (as the live kernel is), never on the model arena
    let Some(k) = crate::scene_mem::kernel_over_real_memory(secret, 1) else {
        crate::scene_mem::report_fallback(com1, "BOOTINFO");
        check(com1, &mut ok, "the root task boots", false, "no real-memory kernel (the object-memory window was not attached)");
        let _ = writeln!(com1, "BOOTINFO FAILED");
        return false;
    };
    let Ok(rt) = k.boot_root_task(&[16], &[], D as u8) else {
        check(com1, &mut ok, "the root task boots", false, "boot_root_task refused");
        let _ = writeln!(com1, "BOOTINFO FAILED");
        return false;
    };
    if k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).is_err() {
        check(com1, &mut ok, "the root task's CSpace root is installed", false, "set_task_cspace refused");
        let _ = writeln!(com1, "BOOTINFO FAILED");
        return false;
    }
    // RELEASE-SEAL-FINDING-1: object creation is SEALED before any ring-3 code runs (the legacy heap creators are closed, as in the full loader at main.rs `live_boot_root_task`).
    if k.seal_object_creation(&rt.spawn).is_err() || !k.object_creation_sealed() {
        check(com1, &mut ok, "object creation is sealed before ring 3", false, "seal_object_creation refused");
        let _ = writeln!(com1, "BOOTINFO FAILED");
        return false;
    }
    // the loader: the encoded boot information, copied into the page the root task is given
    let bytes = rt.info.encode();
    check(com1, &mut ok, "the encoded boot information fits one page", bytes.len() <= 4096 && !bytes.is_empty(), &alloc::format!("{} bytes", bytes.len()));
    let mut expect_words = alloc::vec::Vec::new();
    for (i, chunk) in bytes.chunks(8).enumerate() {
        let mut w = [0u8; 8];
        w[..chunk.len()].copy_from_slice(chunk);
        let v = u64::from_le_bytes(w);
        BI.0[i].store(v, SeqCst);
        expect_words.push(v);
    }
    BI_LEN.store(bytes.len() as u64, SeqCst);
    FIRST_FREE.store(rt.info.first_free as u64, SeqCst);
    for r in &REPORT {
        r.store(0, SeqCst);
    }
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
    if first.is_none() {
        check(com1, &mut ok, "the scheduler dispatches the root task on core 0", false, "it never did");
        let _ = writeln!(com1, "BOOTINFO FAILED");
        return false;
    }
    synthyrion_hal::set_gate_hook(hook);
    synthyrion_hal::demo_own_gdt(com1);
    crate::gatestack::install(); // the hook builds kernels: the 2 KiB stack `demo_own_gdt` leaves is too small
    let page = (prog as *const () as usize as u64) & !0xFFF;
    let stack = &STACK as *const UStack as u64;
    let bi = &BI as *const BiPage as u64;
    #[cfg(not(feature = "bootinfo_plant_writable"))]
    {
        synthyrion_hal::set_gate_readonly_pages(&[bi]);
    }
    #[cfg(not(feature = "bootinfo_plant_writable"))]
    let pages = [page, page + 0x1000, page + 0x2000, page + 0x3000, stack, stack + 0x1000];
    // PLANT: the boot-information page is mapped like any other user page, writable
    #[cfg(feature = "bootinfo_plant_writable")]
    let pages = [page, page + 0x1000, page + 0x2000, page + 0x3000, stack, stack + 0x1000, bi];
    // F24-ENTRY-1: the address goes to the root task in `rdi`. PLANT (`bootinfo_plant_wrong_reg`): the register is loaded with the wrong address (eight bytes off).
    #[cfg(not(feature = "bootinfo_plant_wrong_reg"))]
    let entry_arg = bi;
    #[cfg(feature = "bootinfo_plant_wrong_reg")]
    let entry_arg = bi + 8;
    synthyrion_hal::run_ring3_gate_arg(com1, prog as *const () as usize as u64, stack + 8192 - 16, &pages, entry_arg);
    let (guard_ok, guard_detail) = crate::gate_kstack::verdict();
    check(com1, &mut ok, "the gate's kernel stack holds the deepest kernel write with its margin", guard_ok, &guard_detail);
    synthyrion_hal::set_gate_readonly_pages(&[]);

    check(com1, &mut ok, "the root task ran to its exit", REPORT[7].load(SeqCst) == DONE, "");
    let want = fold(expect_words.iter().copied());
    check(com1, &mut ok, "the root task READ the page at CPL 3 and its fold of every word equals the encoded information's", REPORT[0].load(SeqCst) == want, &alloc::format!("{:#x} vs {:#x}", REPORT[0].load(SeqCst), want));
    check(com1, &mut ok, "the root task entered with the BootInfo page address in rdi (the first-argument register)", REPORT[6].load(SeqCst) == &BI as *const BiPage as u64, &alloc::format!("{:#x} vs {:#x}", REPORT[6].load(SeqCst), &BI as *const BiPage as u64));
    #[cfg(not(feature = "bootinfo_test_selector"))]
    check(com1, &mut ok, "the test selector is NOT answered in this image (the gate says NOT_WIRED for it)", REPORT[5].load(SeqCst) == microkernel::gate_st::NOT_WIRED, &alloc::format!("status {}", REPORT[5].load(SeqCst)));
    #[cfg(feature = "bootinfo_test_selector")]
    check(com1, &mut ok, "the test selector answers behind its test-only feature (status OK; the default image does not)", REPORT[5].load(SeqCst) == 0, &alloc::format!("status {}", REPORT[5].load(SeqCst)));
    check(com1, &mut ok, "the first word it read is the boot-information header word", REPORT[1].load(SeqCst) == expect_words[0], "");
    let mut after = alloc::vec::Vec::new();
    for w in BI.0.iter().take(expect_words.len()) {
        after.extend_from_slice(&w.load(SeqCst).to_le_bytes());
    }
    after.truncate(bytes.len());
    check(com1, &mut ok, "the page decodes back to exactly the BootInfo the boot returned", microkernel::BootInfo::decode(&after).as_ref() == Ok(&rt.info), "");
    check(com1, &mut ok, "the page is unchanged after the program ran (a kernel write into it was refused)", after == bytes, "");
    check(com1, &mut ok, "a gate call whose out pointer is the boot-information page is refused (INVALID: the page is not writable for the caller)", REPORT[2].load(SeqCst) == microkernel::gate_st::INVALID && CALLS_INTO_PAGE.load(SeqCst) == 1, &alloc::format!("status {}", REPORT[2].load(SeqCst)));
    let f = REPORT[4].load(SeqCst);
    check(com1, &mut ok, "the root task retyped a Task out of the boot information's untyped capability through the gate (status OK)", REPORT[3].load(SeqCst) == 0 && f == rt.info.first_free as u64, &alloc::format!("status {} slot {}", REPORT[3].load(SeqCst), f));
    // the root task has EXITED: its retirement cleared its CSpace root (RETIRE-TASK-CLEANUP-1), so a lookup through the task's root finds nothing; the root CNode outlives it, and the scene looks at the
    // slot through the CNode capability the boot handed over. Plant `gate_plant_retiredroot`: look through the task's cleared root -> this check FAILS.
    #[cfg(not(feature = "gate_plant_retiredroot"))]
    let view = crate::boot_kernel_slot().as_mut().and_then(|kk| kk.cnode_lookup(&rt.cnode, f as usize).ok().flatten());
    #[cfg(feature = "gate_plant_retiredroot")]
    let view = crate::boot_kernel_slot().as_mut().and_then(|kk| kk.cs_lookup(rt.info.root_task, f, D as u8).ok().flatten());
    check(com1, &mut ok, "the kernel shows that slot as a Task capability", view.as_ref().is_some_and(|v| v.kind == synthyrion_caps::ObjKind::Task), "");
    let (census_clean, census_detail) = crate::scene_mem::heap_table_census();
    check(com1, &mut ok, "F7 census over the real-memory kernel: no table page of any address space is on the kernel heap", census_clean, &census_detail);
    let _ = writeln!(com1, "{}", if ok { "BOOTINFO ALL PASS" } else { "BOOTINFO FAILED" });
    ok
}
