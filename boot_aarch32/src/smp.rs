// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SMP on AArch32 (B18 / F25c, the "SMP" item the sizing named): the secondary cores are started with PSCI `CPU_ON` (SMC32 function id 0x8400_0003), share the boot core's LPAE page tables,
//! bring up their own banked GICv2 interface and generic timer, and take part in four proofs: the cores really come up and each reads its own MPIDR; a spinlock gives mutual exclusion; an
//! inter-core signal (a software-generated interrupt) arrives on exactly the core it names; and the microkernel, a single-core model, is used by all cores safely under one global lock.
//!
//! THE DESIGN, said plainly, is the one the AArch64 port uses (boot_aarch64/src/smp.rs) and for the same reason: the `microkernel` crate is a single-core model whose proofs and scenarios
//! assume one thread of control, so the sound way to run it on several cores without re-proving it is the BIG KERNEL LOCK: every entry into the kernel takes one global spinlock, kernel code is
//! mutually exclusive and the single-core argument still holds; per-core state (stacks, timer, interrupt interface) lives outside the lock. The lock is [`Bkl`], an exclusive-monitor
//! (`ldrex`/`strex`) test-and-test-and-set lock that needs the MMU on (the tables mark RAM Normal write-back inner-shareable); its test is a counter the cores increment NON-atomically.
//!
//! What is different from AArch64 and why: the ARMv7-A exception modes have BANKED stack pointers, so a secondary needs a stack for each of SVC, IRQ, abort and undefined (one 32 KiB slice per
//! core, split 16/8/4/4 KiB); a secondary that is started in Hyp (QEMU `virtualization=on`) drops to SVC exactly as the boot core does; the PSCI conduit is SMC from Hyp and HVC from SVC.
//!
//! EVIDENCE IS VM ONLY (QEMU TCG, `-smp 4`). TCG does not model caches or the Cortex-A15 `ACTLR.SMP` coherency bit, so the cache-coherence side of SMP (the clean of the image before the
//! secondaries run, ACTLR.SMP) is written from the Arm ARM and CANNOT be made to fail here: a silicon item, named in the sizing note.
use crate::mmu;
use crate::usr;
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

pub const MAX_CORES: usize = 4;
/// HEAPROW-INBOX-1c: the tasks the kernel-under-the-lock scene makes before the hand-off: the mailbox task and one task per core.
pub(crate) const SMP_BOOT_TASKS: usize = 5;
const _: () = assert!(SMP_BOOT_TASKS == MAX_CORES + 1);
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the smp scenes (frames, reserve not counted); the arena is derived from it.
// measured use 10 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const SMP_USED_FRAMES: usize = 92;
pub(crate) const SMP_ARENA_FRAMES: usize = crate::arena::arena_frames(SMP_USED_FRAMES, SMP_BOOT_TASKS);
/// One slice per core, 64 KiB: SVC 32 KiB | IRQ 12 KiB | abort 12 KiB | undefined 8 KiB. (The user layer builds its exception frames and runs the kernel's syscall and fault paths on these.)
const SLICE: usize = 64 * 1024;

#[repr(C, align(16))]
struct Stacks([u8; SLICE * MAX_CORES]);
#[allow(unsafe_code)] // the assembly entry stub names this symbol
#[no_mangle]
static mut SMP_STACKS: Stacks = Stacks([0; SLICE * MAX_CORES]);

/// Bit n set = core n has finished its bring-up.
static ONLINE: AtomicU32 = AtomicU32::new(0);
/// MPIDR Aff0 each core reported about itself (u32::MAX = not yet).
static REPORTED_ID: [AtomicU32; MAX_CORES] = [const { AtomicU32::new(u32::MAX) }; MAX_CORES];
/// The job the boot core hands the workers: 0 = idle, 1 = lock test, 2 = signal test, 3 = kernel-under-lock test, 4 = user tasks on every core, 5 = Hyp call, 0xFF = stop.
static JOB: AtomicU32 = AtomicU32::new(0);
/// Workers that finished the current job (bit n).
static DONE: AtomicU32 = AtomicU32::new(0);
/// The counter frequency the boot core read (workers use it for their time-outs).
static FREQ: AtomicU64 = AtomicU64::new(62_500_000);
/// Cores the device tree names.
static NCPU: AtomicU64 = AtomicU64::new(1);

/// Record the core count the device tree reported (called once by the boot core).
pub fn note_ncpu(n: u64) {
    NCPU.store(n, Ordering::SeqCst);
}

/// The global lock. A test-and-test-and-set spinlock on an exclusive-monitor `compare_exchange` (needs the MMU on).
pub struct Bkl {
    held: AtomicBool,
}

impl Bkl {
    pub const fn new() -> Self {
        Bkl { held: AtomicBool::new(false) }
    }
    pub fn lock(&self) {
        // PLANT (`plant_lock_noop`, proofs only): the lock grants itself to everyone, so the counter test and the kernel test see concurrent entry.
        if cfg!(feature = "plant_lock_noop") {
            return;
        }
        while self.held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            #[allow(unsafe_code)]
            // SAFETY: `wfe` is a hint; the unlocking core sends an event.
            unsafe {
                asm!("wfe", options(nomem, nostack));
            }
        }
    }
    pub fn unlock(&self) {
        if cfg!(feature = "plant_lock_noop") {
            return;
        }
        self.held.store(false, Ordering::Release);
        #[allow(unsafe_code)]
        // SAFETY: `sev` is a hint that wakes cores waiting in `wfe`; the DSB makes the release visible before the event.
        unsafe {
            asm!("dsb", "sev", options(nomem, nostack));
        }
    }
}

static BKL: Bkl = Bkl::new();

/// Take the big kernel lock (the user layer takes it on every exception from user mode).
pub fn bkl_lock() {
    BKL.lock();
}

/// Release the big kernel lock.
pub fn bkl_unlock() {
    BKL.unlock();
}
/// The shared counter the lock test hammers (volatile, deliberately NOT an atomic read-modify-write).
static mut SHARED: u32 = 0;

#[allow(unsafe_code)]
fn shared_inc() {
    // SAFETY: only ever called with `BKL` held (or, under the lock plant, deliberately without it: that is the proof); a volatile word access to this module's own static.
    unsafe {
        let p = core::ptr::addr_of_mut!(SHARED);
        let v = p.read_volatile();
        p.write_volatile(v + 1);
    }
}

#[allow(unsafe_code)]
fn shared_get() -> u32 {
    // SAFETY: as `shared_inc`.
    unsafe { core::ptr::addr_of!(SHARED).read_volatile() }
}

// ───────────────────────────── PSCI ─────────────────────────────

/// PSCI CPU_ON (SMC32): `core` is the target's MPIDR Aff0, `entry` the 32-bit address it starts at, the context id is the core number. The conduit follows the mode we booted in.
#[allow(unsafe_code)]
fn cpu_on(core: usize) -> i32 {
    let entry: u32;
    // SAFETY: loads the address of the entry stub below (a label in this image); no memory is touched.
    unsafe {
        asm!("movw {e}, #:lower16:a32_secondary_entry", "movt {e}, #:upper16:a32_secondary_entry", e = out(reg) entry, options(nomem, nostack));
    }
    let mut r = synthyrion_a32::PSCI_CPU_ON_32;
    // SAFETY: PSCI clobbers only r0-r3 per the SMC calling convention.
    unsafe {
        if crate::boot_mode() == synthyrion_a32::MODE_HYP {
            asm!(".arch_extension sec", "smc #0", inout("r0") r, in("r1") core as u32, in("r2") entry, in("r3") core as u32, options(nostack));
        } else {
            asm!(".arch_extension virt", "hvc #0", inout("r0") r, in("r1") core as u32, in("r2") entry, in("r3") core as u32, options(nostack));
        }
    }
    r as i32
}

#[allow(unsafe_code)] // the secondary entry stub can only be written in assembly
mod smp_asm {
    core::arch::global_asm!(
        r#"
    .arch_extension virt
    .section .text.smp, "ax"
    .arm
    .global a32_secondary_entry
a32_secondary_entry:
    @ r0 = the context id PSCI passes = the core number. MMU and caches are OFF, interrupts masked.
    mrs     r4, cpsr
    and     r8, r4, #0x1f
    cmp     r8, #0x1a               @ started in Hyp? (QEMU virtualization=on): drop to SVC exactly as the boot core does
    bne     1f
    mov     r4, #3
    mcr     p15, 4, r4, c14, c1, 0  @ CNTHCTL: PL1PCTEN | PL1PCEN
    mrc     p15, 0, r5, c0, c0, 5
    and     r5, r5, #3
    add     r5, r5, #1
    lsl     r5, r5, #12
    movw    r6, #:lower16:A32_HYP_STACKS
    movt    r6, #:upper16:A32_HYP_STACKS
    add     sp, r6, r5              @ Hyp mode's own stack (this core's 4 KiB)
    movw    r5, #:lower16:A32_HVBAR_SKIP
    movt    r5, #:upper16:A32_HVBAR_SKIP
    ldr     r5, [r5]
    cmp     r5, #0
    bne     0f
    movw    r6, #:lower16:a32_hyp_vectors
    movt    r6, #:upper16:a32_hyp_vectors
    mcr     p15, 4, r6, c12, c0, 0  @ HVBAR: the kernel keeps Hyp mode and owns its vector table (hyp.rs)
0:  mov     r5, #0
    mcr     p15, 4, r5, c1, c1, 0   @ HCR = 0: nothing is trapped until the kernel asks
    isb
    mov     r4, #0x1d3
    msr     spsr_hyp, r4
    adr     r4, 1f
    msr     elr_hyp, r4
    eret
1:  cpsid   if, #0x13
    mov     r9, r0
    movw    r1, #:lower16:SMP_STACKS
    movt    r1, #:upper16:SMP_STACKS
    add     r1, r1, r9, lsl #16     @ this core's 64 KiB slice
    add     r2, r1, #0xE000         @ abort stack top
    cps     #0x17
    mov     sp, r2
    add     r2, r1, #0x10000        @ undefined stack top
    cps     #0x1b
    mov     sp, r2
    add     r2, r1, #0xB000         @ IRQ stack top
    cps     #0x12
    mov     sp, r2
    cps     #0x13
    add     sp, r1, #0x8000         @ SVC stack top
    movw    r1, #:lower16:a32_vectors
    movt    r1, #:upper16:a32_vectors
    mcr     p15, 0, r1, c12, c0, 0  @ VBAR
    isb
    mov     r0, r9
    bl      a32_secondary_main
9:  wfe
    b       9b
    "#
    );
}

// ───────────────────────────── the secondary cores ─────────────────────────────

#[allow(unsafe_code)] // called from the assembly entry stub
#[no_mangle]
extern "C" fn a32_secondary_main(core: u32) -> ! {
    let core = core as usize;
    mmu::activate();
    crate::irq::gic_init_cpu();
    REPORTED_ID[core].store(crate::irq::core_id() as u32, Ordering::SeqCst);
    ONLINE.fetch_or(1 << core, Ordering::SeqCst);
    crate::irq::irq_enable();
    let mut seen = 0u32;
    loop {
        let j = JOB.load(Ordering::SeqCst);
        if j != 0 && j != seen {
            seen = j;
            work(core, j);
            DONE.fetch_or(1 << core, Ordering::SeqCst);
        }
        if j == 0xFF {
            // told to stop: sleep with interrupts masked
            crate::irq::irq_disable();
            loop {
                #[allow(unsafe_code)]
                // SAFETY: `wfe` is a hint.
                unsafe {
                    asm!("wfe", options(nomem, nostack));
                }
            }
        }
        core::hint::spin_loop();
    }
}

const LOCK_ITERS: u32 = 20_000;
const KERNEL_ITERS: u32 = 150;

fn work(core: usize, job: u32) {
    match job {
        1 => {
            for _ in 0..LOCK_ITERS {
                BKL.lock();
                shared_inc();
                BKL.unlock();
            }
        }
        2 => {
            // the signal test: each secondary waits for its SGI 1 from the boot core, then answers the boot core with SGI 1 + its own number
            let t0 = crate::mrs_cntpct();
            while crate::irq::sgi_count(core, 1) == 0 && crate::mrs_cntpct() < t0 + FREQ.load(Ordering::Relaxed) {
                core::hint::spin_loop();
            }
            if crate::irq::sgi_count(core, 1) > 0 {
                crate::irq::send_sgi(1, 1 + core as u8); // each sender uses its own id (2..=4) so the three answers stay three
            }
            // and a short run of the per-core timer
            crate::irq::timer_start(FREQ.load(Ordering::Relaxed), 5);
            let t1 = crate::mrs_cntpct();
            while crate::irq::core_ticks(core) < 3 && crate::mrs_cntpct() < t1 + FREQ.load(Ordering::Relaxed) / 2 {
                core::hint::spin_loop();
            }
            crate::irq::timer_stop();
        }
        3 => kernel_under_lock(core),
        4 => {
            // PLANT (`plant_user_boot_core_only`, proofs only): the other cores never enter the user layer, so only the boot core runs user tasks.
            if !cfg!(feature = "plant_user_boot_core_only") {
                let _ = usr::hart_run(FREQ.load(Ordering::Relaxed));
            }
        }
        5 => crate::hyp::core_call(core),
        _ => {}
    }
}

// ───────────────────────────── the microkernel under the big lock ─────────────────────────────

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::Kernel;

static mut KERN: Option<Kernel> = None;
/// Tasks of the shared kernel: the mailbox and one sender per core (kernel ids).
static mut TASK_IDS: [u64; MAX_CORES + 1] = [0; MAX_CORES + 1];
static SUM_SENT: AtomicU64 = AtomicU64::new(0);
static SUM_GOT: AtomicU64 = AtomicU64::new(0);
static GOT_N: AtomicU64 = AtomicU64::new(0);
static BAD: AtomicU64 = AtomicU64::new(0);

#[allow(unsafe_code)]
fn kernel_under_lock(core: usize) {
    for n in 0..KERNEL_ITERS {
        BKL.lock();
        // SAFETY: the big lock is held (that is the design under test): the single-core kernel model is entered by one core at a time.
        let (k, ids) = unsafe { ((*core::ptr::addr_of_mut!(KERN)).as_mut().unwrap_unchecked(), &*core::ptr::addr_of!(TASK_IDS)) };
        let (mailbox, me) = (ids[0], ids[1 + core]);
        let word = ((core as u64) << 16) | (u64::from(n) + 1);
        let w = k.sealed_endpoint_cap(mailbox, Rights::WRITE);
        let sent = k.syscall_sealed(me, SealedRequest { call: Syscall::Send, cap: w, args: [word, 0, 0, 0] });
        if sent == SysResult::Ok(0) {
            SUM_SENT.fetch_add(word, Ordering::SeqCst);
        } else {
            BAD.fetch_add(1, Ordering::SeqCst);
        }
        let r = k.sealed_endpoint_cap(mailbox, Rights::READ);
        match k.syscall_sealed(mailbox, SealedRequest { call: Syscall::Recv, cap: r, args: [0; 4] }) {
            SysResult::Ok(m) => {
                SUM_GOT.fetch_add(m, Ordering::SeqCst);
                GOT_N.fetch_add(1, Ordering::SeqCst);
            }
            _ => {
                BAD.fetch_add(1, Ordering::SeqCst);
            }
        }
        BKL.unlock();
    }
}

// ───────────────────────────── the proofs (boot core) ─────────────────────────────

fn report(name: &str, ok: bool, fails: &mut u32) {
    crate::puts(name);
    if ok {
        crate::puts(" PASS\n");
    } else {
        crate::puts(" FAIL\n");
        *fails += 1;
    }
}

fn wait_mask(var: &AtomicU32, want: u32, ticks: u64) -> bool {
    let t0 = crate::mrs_cntpct();
    while var.load(Ordering::SeqCst) & want != want {
        if crate::mrs_cntpct() > t0 + ticks {
            return false;
        }
        core::hint::spin_loop();
    }
    true
}

/// Run the SMP proofs on the boot core. Returns the number of failed checks; with fewer than `MAX_CORES` cores in the machine it reports a skip and returns 0.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64) -> u32 {
    let mut fails = 0u32;
    FREQ.store(freq, Ordering::SeqCst);
    let ncpu_dtb = NCPU.load(Ordering::SeqCst);
    if ncpu_dtb < MAX_CORES as u64 {
        crate::puts("A32-SKIP smp: the machine has ");
        crate::put_dec(ncpu_dtb);
        crate::puts(" core(s) (run with -smp 4)\n");
        return 0;
    }
    ONLINE.store(1, Ordering::SeqCst);
    // what a core that starts with its caches off will read must be in memory
    mmu::clean_image();
    let mut codes = [0i32; MAX_CORES];
    for (c, code) in codes.iter_mut().enumerate().skip(1) {
        *code = cpu_on(c);
    }
    let all = (1u32 << MAX_CORES) - 1;
    let up = wait_mask(&ONLINE, all, freq * 2);
    crate::puts("A32-SMP cpu_on results=");
    for code in codes.iter().skip(1) {
        crate::put_dec((*code as i64 & 0xff) as u64);
        crate::puts(" ");
    }
    crate::puts("online-mask=");
    crate::put_hex(u64::from(ONLINE.load(Ordering::SeqCst)));
    crate::puts("\n");
    report("A32-TEST smp-psci-cpu_on-brings-every-core-up", up && codes[1..].iter().all(|&c| c == 0), &mut fails);
    let ids_ok = (1..MAX_CORES).all(|c| REPORTED_ID[c].load(Ordering::SeqCst) == c as u32);
    report("A32-TEST smp-each-core-reports-its-own-mpidr", up && ids_ok, &mut fails);
    // a second CPU_ON for a core that is already on must say so
    report("A32-TEST smp-psci-refuses-cpu_on-for-a-core-already-on (ALREADY_ON)", i64::from(cpu_on(1)) == synthyrion_a32::gic::PSCI_ALREADY_ON, &mut fails);
    if !up {
        crate::puts("A32-SMP the secondary cores did not all come up: the remaining SMP proofs cannot run\n");
        return fails + 1;
    }
    let workers = all & !1;
    // 1. mutual exclusion: all four cores (boot core too) hammer one non-atomic counter under the lock
    DONE.store(0, Ordering::SeqCst);
    JOB.store(1, Ordering::SeqCst);
    for _ in 0..LOCK_ITERS {
        BKL.lock();
        shared_inc();
        BKL.unlock();
    }
    let finished = wait_mask(&DONE, workers, freq * 20);
    let total = shared_get();
    crate::puts("A32-SMP counter=");
    crate::put_dec(u64::from(total));
    crate::puts(" expected=");
    crate::put_dec(u64::from(LOCK_ITERS) * MAX_CORES as u64);
    crate::puts("\n");
    report("A32-TEST smp-spinlock-gives-mutual-exclusion (4 cores x 20000 non-atomic increments, none lost)", finished && total == LOCK_ITERS * MAX_CORES as u32, &mut fails);
    // 2. inter-core signals and per-core timers
    DONE.store(0, Ordering::SeqCst);
    JOB.store(2, Ordering::SeqCst);
    crate::irq::irq_enable();
    let t0 = crate::mrs_cntpct();
    let mut sent = false;
    // PLANT (`plant_sgi_wrong_target`, proofs only): the signal names cores 2 and 3 only, so core 1 never hears it.
    let named: u8 = if cfg!(feature = "plant_sgi_wrong_target") { 0b1100 } else { 0b1110 };
    while !sent && crate::mrs_cntpct() < t0 + freq / 4 {
        sent = crate::irq::send_sgi(named, 1);
    }
    let done2 = wait_mask(&DONE, workers, freq * 5);
    crate::irq::irq_disable();
    let got1 = [crate::irq::sgi_count(1, 1), crate::irq::sgi_count(2, 1), crate::irq::sgi_count(3, 1)];
    let back = crate::irq::sgi_count(0, 2) + crate::irq::sgi_count(0, 3) + crate::irq::sgi_count(0, 4);
    crate::puts("A32-SMP sgi1-per-core=");
    for g in got1 {
        crate::put_dec(g);
        crate::puts(" ");
    }
    crate::puts("answers-at-boot-core=");
    crate::put_dec(back);
    crate::puts(" ticks-per-core=");
    for c in 1..MAX_CORES {
        crate::put_dec(crate::irq::core_ticks(c));
        crate::puts(" ");
    }
    crate::puts("\n");
    report("A32-TEST smp-sgi-reaches-exactly-the-cores-it-names (one each) and the answers come back", done2 && got1 == [1, 1, 1] && crate::irq::sgi_count(0, 1) == 0 && back == 3, &mut fails);
    report("A32-TEST smp-each-core-has-its-own-timer-interrupt", (1..MAX_CORES).all(|c| crate::irq::core_ticks(c) >= 3), &mut fails);
    // 3. the microkernel model used by every core under the one lock
    #[allow(unsafe_code)]
    // SAFETY: the workers are idle (job 2 finished) and nothing else touches the kernel before job 3 is released.
    unsafe {
        // BOOT-SAFETY (12z): built INTO `KERN`, not in a local and moved (a Kernel is about 51 KB).
        let k = Kernel::init_in_with_arena_reserve(&mut *core::ptr::addr_of_mut!(KERN), crate::authority::authority512(b"synt.aarch32.smp.kernel.lock.001"), SMP_ARENA_FRAMES, SMP_BOOT_TASKS);
        crate::arena::close(Some(&*k), "smp", SMP_BOOT_TASKS);
        let mail = k.spawn();
        let mut ids = [0u64; MAX_CORES + 1];
        ids[0] = mail;
        for c in 0..MAX_CORES {
            ids[1 + c] = k.spawn();
        }
        TASK_IDS = ids;
        report("A32-TEST smp-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve is in use)", k.task_rows_by_home().0 == 0, &mut fails);
    }
    SUM_SENT.store(0, Ordering::SeqCst);
    SUM_GOT.store(0, Ordering::SeqCst);
    GOT_N.store(0, Ordering::SeqCst);
    BAD.store(0, Ordering::SeqCst);
    DONE.store(0, Ordering::SeqCst);
    JOB.store(3, Ordering::SeqCst);
    kernel_under_lock(0);
    let done3 = wait_mask(&DONE, workers, freq * 60);
    let n = u64::from(KERNEL_ITERS) * MAX_CORES as u64;
    crate::puts("A32-SMP kernel sends: sent-sum=");
    crate::put_dec(SUM_SENT.load(Ordering::SeqCst));
    crate::puts(" got-sum=");
    crate::put_dec(SUM_GOT.load(Ordering::SeqCst));
    crate::puts(" received=");
    crate::put_dec(GOT_N.load(Ordering::SeqCst));
    crate::puts(" refused=");
    crate::put_dec(BAD.load(Ordering::SeqCst));
    crate::puts("\n");
    report(
        "A32-TEST smp-the-single-core-microkernel-is-safe-under-the-big-lock (4 cores x 150 send+recv, every word delivered once)",
        done3 && GOT_N.load(Ordering::SeqCst) == n && BAD.load(Ordering::SeqCst) == 0 && SUM_SENT.load(Ordering::SeqCst) == SUM_GOT.load(Ordering::SeqCst),
        &mut fails,
    );
    // 5. Hyp mode on every core (F25c): each core owns its own Hyp vector and answers its own HVC (skipped by name when the image was started in SVC)
    if crate::boot_mode() == synthyrion_a32::MODE_HYP {
        DONE.store(0, Ordering::SeqCst);
        JOB.store(5, Ordering::SeqCst);
        crate::hyp::core_call(0);
        let done5 = wait_mask(&DONE, workers, freq * 10);
        report("A32-TEST hyp-vector-and-hvc-on-every-core (each of the 4 cores owns a Hyp vector and its own HVC was served by the handler)", done5 && crate::hyp::all_cores_answered(MAX_CORES), &mut fails);
    } else {
        crate::puts("A32-SKIP hyp-on-every-core: the image was started in SVC mode\n");
    }
    // 4. user tasks on EVERY core (F25c): the single-core run's seven programs plus four roll-callers that cannot exit until all four cores have run user code
    crate::set_scenario("user::smp");
    let prepared = usr::smp_prepare(freq);
    DONE.store(0, Ordering::SeqCst);
    JOB.store(4, Ordering::SeqCst);
    if prepared {
        let _ = usr::hart_run(freq);
    }
    let done4 = wait_mask(&DONE, workers, freq * 150);
    fails += usr::smp_judge(prepared && done4);
    JOB.store(0xFF, Ordering::SeqCst);
    fails
}
