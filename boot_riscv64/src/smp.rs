// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SMP on RISC-V (F25d): the other harts are started with the SBI HSM `hart_start`, share the boot hart's page tables, bring up their own trap vector and timer, and take part in
//! four proofs: the harts really come up; a spinlock gives mutual exclusion; an inter-processor interrupt arrives on exactly the harts it names; and the microkernel, a single-core
//! model, is used by all harts safely under one global lock.
//!
//! THE DESIGN, said plainly. The `microkernel` crate is a single-core model: its proofs and its scenarios assume one thread of control (declared in SEL4-FEATURES-1 #6). The sound
//! way to run it on several harts without re-proving it is the BIG KERNEL LOCK: every entry into the kernel takes one global spinlock, so kernel code is mutually exclusive and the
//! single-core argument still holds; per-hart state (stack, timer, trap vector) lives outside the lock. The global allocator is only entered with the lock held (or from the boot
//! hart before any other hart runs), so it needs no lock of its own. The lock is [`Bkl`]; the test of it is a counter the harts increment non-atomically (volatile read, add, volatile
//! write): any lost update shows. Hart ids are taken to be 0..MAX_HARTS (true of QEMU `virt`); a machine with other ids is skipped by name, not mis-driven.
use crate::irq;
use crate::mmu;
use crate::usr;
use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

pub const MAX_HARTS: usize = 4;
/// HEAPROW-INBOX-1c: the tasks the kernel-under-the-lock scene makes before the hand-off: the mailbox task and one task per hart.
pub(crate) const SMP_BOOT_TASKS: usize = 5;
const _: () = assert!(SMP_BOOT_TASKS == MAX_HARTS + 1);
/// ARCH-ARENA-1: the MEASURED end-of-scene use of the smp scenes (frames, reserve not counted); the arena is derived from it.
// measured use 10 (before EPOCHS-WIRE-1) + EPOCH_TABLE_FRAMES (82): the epoch table is part of every kernel's own frames (guard: the_foreign_arch_arena_pins_count_the_epoch_table)
pub(crate) const SMP_USED_FRAMES: usize = 92;
pub(crate) const SMP_ARENA_FRAMES: usize = crate::arena::arena_frames(SMP_USED_FRAMES, SMP_BOOT_TASKS);
const STACK: usize = 64 * 1024;

#[repr(C, align(16))]
struct Stacks([u8; STACK * MAX_HARTS]);
static mut SMP_STACKS: Stacks = Stacks([0; STACK * MAX_HARTS]);
/// Word 0 of each hart's descriptor (the `opaque` argument of `hart_start`): the top of that hart's stack. The entry stub loads sp from it.
#[repr(C, align(16))]
struct Desc([u64; 2]);
static mut DESCS: [Desc; MAX_HARTS] = [const { Desc([0; 2]) }; MAX_HARTS];

/// Bit n set = hart n has finished its bring-up.
static ONLINE: AtomicU32 = AtomicU32::new(0);
/// The id each hart read back from its own `tp` (u64::MAX = not yet).
static REPORTED_ID: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(u64::MAX) }; MAX_HARTS];
/// The job the boot hart hands the workers: 0 = idle, 1 = lock test, 2 = IPI test, 3 = kernel-under-lock test, 4 = ASID shootdown probe, 5 = user tasks on every hart, 0xFF = stop.
static JOB: AtomicU32 = AtomicU32::new(0);
/// Workers that finished the current job (bit n).
static DONE: AtomicU32 = AtomicU32::new(0);
/// The timebase frequency the boot hart read (workers use it for their time-outs).
static FREQ: AtomicU64 = AtomicU64::new(10_000_000);
/// Harts the device tree names.
static NCPU: AtomicU64 = AtomicU64::new(1);
/// Inter-processor interrupts each hart has taken.
static IPI_COUNT: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(0) }; MAX_HARTS];
/// Bit n set = hart n answered the boot hart's IPI (set by the worker after it took the IPI, before it sends the answer).
static ANSWERED: AtomicU32 = AtomicU32::new(0);

/// Record the hart count the device tree reported (called once by the boot hart).
pub fn note_ncpu(n: u64) {
    NCPU.store(n, Ordering::SeqCst);
}

/// The global lock. A test-and-test-and-set spinlock on `compare_exchange` (the A extension's LR/SC).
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
            core::hint::spin_loop();
        }
    }
    pub fn unlock(&self) {
        if cfg!(feature = "plant_lock_noop") {
            return;
        }
        self.held.store(false, Ordering::Release);
    }
}

static BKL: Bkl = Bkl::new();

/// Take the big kernel lock (the user layer takes it on every entry from U-mode, so the kernel and the task table are entered by one hart at a time).
pub fn bkl_lock() {
    BKL.lock();
}

/// Release the big kernel lock.
pub fn bkl_unlock() {
    BKL.unlock();
}
/// The shared counter the lock test hammers (volatile, deliberately NOT an atomic read-modify-write).
static mut SHARED: u64 = 0;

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
fn shared_get() -> u64 {
    // SAFETY: as `shared_inc`.
    unsafe { core::ptr::addr_of!(SHARED).read_volatile() }
}

// ───────────────────────────── inter-processor interrupts ─────────────────────────────

/// Send an IPI to the harts in `mask` (bit n = hart n) through the SBI IPI extension. The target takes a supervisor software interrupt.
pub fn send_ipi(mask: u64) -> bool {
    crate::sbi_call(synthyrion_rv64::sbi::EID_IPI, synthyrion_rv64::sbi::IPI_SEND_IPI, mask, 0, 0).0 == synthyrion_rv64::sbi::SUCCESS
}

/// The supervisor software interrupt handler: clear the pending bit (`sip.SSIP`) and count it for this hart.
#[allow(unsafe_code)]
pub fn on_ipi() {
    // SAFETY: clearing sip.SSIP acknowledges the software interrupt; nothing else is touched.
    unsafe {
        asm!("csrc sip, {}", in(reg) synthyrion_rv64::SIE_SSIE, options(nostack));
    }
    let h = irq::hart_id();
    if h < MAX_HARTS {
        IPI_COUNT[h].fetch_add(1, Ordering::SeqCst);
    }
}

#[allow(unsafe_code)]
fn enable_ipi() {
    // SAFETY: sets sie.SSIE, unmasking the supervisor software interrupt; the trap vector is installed before this is called.
    unsafe {
        asm!("csrs sie, {}", in(reg) synthyrion_rv64::SIE_SSIE, options(nostack));
    }
}

// ───────────────────────────── the secondary harts ─────────────────────────────

extern "C" {
    fn _secondary();
}

fn hart_start(h: usize) -> i64 {
    #[allow(unsafe_code)]
    // SAFETY: the descriptor is this module's own static, written here before the hart that reads it exists; the fence publishes the page tables, descriptor and stacks first.
    let desc = unsafe {
        let top = core::ptr::addr_of!(SMP_STACKS) as u64 + (STACK * (h + 1)) as u64;
        (*core::ptr::addr_of_mut!(DESCS))[h].0[0] = top;
        asm!("fence rw, rw", options(nostack));
        core::ptr::addr_of!(DESCS[h]) as u64
    };
    crate::sbi_call(synthyrion_rv64::sbi::EID_HSM, synthyrion_rv64::sbi::HSM_HART_START, h as u64, _secondary as *const () as usize as u64, desc).0
}

/// Entry of a hart started by `hart_start`: the stub has set `tp` and the stack; paging is off. Called from the assembly through `rv_secondary_main`.
pub fn secondary(hartid: u64, _desc: u64) -> ! {
    let h = hartid as usize;
    let _ = crate::install_vector();
    mmu::activate();
    REPORTED_ID[h].store(crate::csr_tp(), Ordering::SeqCst);
    ONLINE.fetch_or(1 << h, Ordering::SeqCst);
    enable_ipi();
    irq::irq_enable();
    let mut seen = 0u32;
    loop {
        let j = JOB.load(Ordering::SeqCst);
        if j != 0 && j != seen {
            seen = j;
            work(h, j);
            DONE.fetch_or(1 << h, Ordering::SeqCst);
        }
        if j == 0xFF {
            // told to stop: sleep with interrupts masked
            irq::irq_disable();
            loop {
                #[allow(unsafe_code)]
                // SAFETY: `wfi` is a hint.
                unsafe {
                    asm!("wfi", options(nomem, nostack));
                }
            }
        }
        core::hint::spin_loop();
    }
}

const LOCK_ITERS: u64 = 20_000;
const KERNEL_ITERS: u32 = 150;

fn work(h: usize, job: u32) {
    match job {
        1 => {
            for _ in 0..LOCK_ITERS {
                BKL.lock();
                shared_inc();
                BKL.unlock();
            }
        }
        2 => {
            // the IPI test: each worker waits for the boot hart's IPI, notes that it got one, and answers the boot hart with an IPI of its own
            let t0 = crate::rdtime();
            while IPI_COUNT[h].load(Ordering::SeqCst) == 0 && crate::rdtime() < t0 + FREQ.load(Ordering::Relaxed) {
                core::hint::spin_loop();
            }
            if IPI_COUNT[h].load(Ordering::SeqCst) > 0 {
                ANSWERED.fetch_or(1 << h, Ordering::SeqCst);
                let _ = send_ipi(1 << crate::RV_BOOT_HART.load(Ordering::SeqCst));
            }
            // and a short run of the per-hart timer
            irq::timer_start(FREQ.load(Ordering::Relaxed), 5);
            let t1 = crate::rdtime();
            while irq::hart_ticks(h) < 3 && crate::rdtime() < t1 + FREQ.load(Ordering::Relaxed) / 2 {
                core::hint::spin_loop();
            }
            irq::timer_stop();
        }
        3 => kernel_under_lock(h),
        4 => asid_probe_worker(h),
        5 => {
            // PLANT (`plant_user_boot_hart_only`, proofs only): the other harts never enter the user layer, so only the boot hart runs user tasks.
            if !cfg!(feature = "plant_user_boot_hart_only") {
                let _ = usr::hart_run(FREQ.load(Ordering::Relaxed));
            }
        }
        _ => {}
    }
}

// ───────────────────────────── the ASID shootdown probe ─────────────────────────────

/// The ASID every hart runs the probe under (a number inside the pool's range; the pool is idle while the probe runs).
const PROBE_ASID: u16 = 1;
static PROBE_READY: AtomicU32 = AtomicU32::new(0);
static PROBE_GO: AtomicU32 = AtomicU32::new(0);
static PROBE_FIRST: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(0) }; MAX_HARTS];
static PROBE_SECOND: [AtomicU64; MAX_HARTS] = [const { AtomicU64::new(0) }; MAX_HARTS];

/// A worker's share: map the probe page under the ASID and read it (this caches the translation in THIS hart's TLB), report ready, wait for the boot hart to retarget the mapping and run
/// the recycle flush, then read again WITHOUT any fence of its own and report what it sees.
fn asid_probe_worker(h: usize) {
    PROBE_FIRST[h].store(mmu::asid_probe_enter(PROBE_ASID), Ordering::SeqCst);
    PROBE_READY.fetch_or(1 << h, Ordering::SeqCst);
    let t0 = crate::rdtime();
    while PROBE_GO.load(Ordering::SeqCst) == 0 && crate::rdtime() < t0 + FREQ.load(Ordering::Relaxed) * 20 {
        core::hint::spin_loop();
    }
    PROBE_SECOND[h].store(mmu::asid_probe_read(), Ordering::SeqCst);
    mmu::asid_probe_leave();
}

// ───────────────────────────── the microkernel under the big lock ─────────────────────────────

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::Kernel;

static mut KERN: Option<Kernel> = None;
/// Tasks of the shared kernel: the mailbox and one sender per hart (kernel ids).
static mut TASK_IDS: [u64; MAX_HARTS + 1] = [0; MAX_HARTS + 1];
static KERNEL_OK: AtomicU32 = AtomicU32::new(0);
static SUM_SENT: AtomicU64 = AtomicU64::new(0);
static SUM_GOT: AtomicU64 = AtomicU64::new(0);
static GOT_N: AtomicU64 = AtomicU64::new(0);
static BAD: AtomicU64 = AtomicU64::new(0);

#[allow(unsafe_code)]
fn kernel_under_lock(h: usize) {
    for n in 0..KERNEL_ITERS {
        BKL.lock();
        // SAFETY: the big lock is held (that is the design under test): the single-core kernel model is entered by one hart at a time.
        let (k, ids) = unsafe { ((*core::ptr::addr_of_mut!(KERN)).as_mut().unwrap_unchecked(), &*core::ptr::addr_of!(TASK_IDS)) };
        let (mailbox, me) = (ids[0], ids[1 + h]);
        let word = ((h as u64) << 16) | (u64::from(n) + 1);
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
    KERNEL_OK.fetch_or(1 << h, Ordering::SeqCst);
}

// ───────────────────────────── the proofs (boot hart) ─────────────────────────────

fn wait_mask(var: &AtomicU32, want: u32, ticks: u64) -> bool {
    let t0 = crate::rdtime();
    while var.load(Ordering::SeqCst) & want != want {
        if crate::rdtime() > t0 + ticks {
            return false;
        }
        core::hint::spin_loop();
    }
    true
}

/// Run the SMP proofs on the boot hart. Returns the number of failed checks; with fewer than `MAX_HARTS` harts in the machine it reports a skip and returns 0.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64) -> u32 {
    let mut fails = 0u32;
    FREQ.store(freq, Ordering::SeqCst);
    let ncpu_dtb = NCPU.load(Ordering::SeqCst);
    let boot = crate::RV_BOOT_HART.load(Ordering::SeqCst) as usize;
    if ncpu_dtb < MAX_HARTS as u64 {
        crate::puts("RV64-SKIP smp: the machine has ");
        crate::put_dec(ncpu_dtb);
        crate::puts(" hart(s) (run with -smp 4)\n");
        return 0;
    }
    if boot >= MAX_HARTS {
        crate::puts("RV64-SKIP smp: boot hart id outside 0..4\n");
        return 0;
    }
    let all = (1u32 << MAX_HARTS) - 1;
    let me = 1u32 << boot;
    ONLINE.store(me, Ordering::SeqCst);
    let mut codes = [0i64; MAX_HARTS];
    for (c, code) in codes.iter_mut().enumerate() {
        if c != boot {
            *code = hart_start(c);
        }
    }
    let up = wait_mask(&ONLINE, all, freq * 2);
    crate::puts("RV64-SMP hart_start results=");
    for (c, code) in codes.iter().enumerate() {
        if c != boot {
            crate::put_dec(*code as u64 & 0xff);
            crate::puts(" ");
        }
    }
    crate::puts("online-mask=");
    crate::put_hex(u64::from(ONLINE.load(Ordering::SeqCst)));
    crate::puts("\n");
    crate::check("RV64-TEST smp-sbi-hart_start-brings-every-hart-up", up && codes.iter().enumerate().all(|(c, &r)| c == boot || r == 0), &mut fails);
    let ids_ok = (0..MAX_HARTS).all(|c| c == boot || REPORTED_ID[c].load(Ordering::SeqCst) == c as u64);
    crate::check("RV64-TEST smp-each-hart-reports-its-own-id", up && ids_ok, &mut fails);
    // a second hart_start for a hart that is already running must say so (SBI_ERR_ALREADY_AVAILABLE)
    let other = if boot == 1 { 2 } else { 1 };
    crate::check("RV64-TEST smp-sbi-refuses-hart_start-for-a-hart-already-running (ALREADY_AVAILABLE)", hart_start(other) == synthyrion_rv64::sbi::ERR_ALREADY_AVAILABLE, &mut fails);
    if !up {
        crate::puts("RV64-SMP the secondary harts did not all come up: the remaining SMP proofs cannot run\n");
        return fails + 1;
    }
    let workers = all & !me;
    // 1. mutual exclusion: all four harts (boot hart too) hammer one non-atomic counter under the lock
    DONE.store(0, Ordering::SeqCst);
    JOB.store(1, Ordering::SeqCst);
    for _ in 0..LOCK_ITERS {
        BKL.lock();
        shared_inc();
        BKL.unlock();
    }
    let finished = wait_mask(&DONE, workers, freq * 60);
    let total = shared_get();
    crate::puts("RV64-SMP counter=");
    crate::put_dec(total);
    crate::puts(" expected=");
    crate::put_dec(LOCK_ITERS * MAX_HARTS as u64);
    crate::puts("\n");
    crate::check("RV64-TEST smp-spinlock-gives-mutual-exclusion (4 harts x 20000 non-atomic increments, none lost)", finished && total == LOCK_ITERS * MAX_HARTS as u64, &mut fails);
    // 2. inter-processor interrupts and per-hart timers
    DONE.store(0, Ordering::SeqCst);
    ANSWERED.store(0, Ordering::SeqCst);
    JOB.store(2, Ordering::SeqCst);
    enable_ipi();
    irq::irq_enable();
    let ok_send = send_ipi(workers as u64);
    let done2 = wait_mask(&DONE, workers, freq * 10);
    irq::irq_disable();
    let counts = [IPI_COUNT[0].load(Ordering::SeqCst), IPI_COUNT[1].load(Ordering::SeqCst), IPI_COUNT[2].load(Ordering::SeqCst), IPI_COUNT[3].load(Ordering::SeqCst)];
    crate::puts("RV64-SMP ipi-per-hart=");
    for c in counts {
        crate::put_dec(c);
        crate::puts(" ");
    }
    crate::puts("answered-mask=");
    crate::put_hex(u64::from(ANSWERED.load(Ordering::SeqCst)));
    crate::puts(" ticks-per-hart=");
    for c in 0..MAX_HARTS {
        crate::put_dec(irq::hart_ticks(c));
        crate::puts(" ");
    }
    crate::puts("\n");
    // the IPI reached exactly the harts it named (one each, none for the sender), and each named hart's answer reached the sender
    let named_once = (0..MAX_HARTS).all(|c| if c == boot { true } else { counts[c] == 1 });
    crate::check("RV64-TEST smp-ipi-reaches-exactly-the-harts-it-names (one each) and the answers come back", ok_send && done2 && named_once && ANSWERED.load(Ordering::SeqCst) == workers && counts[boot] >= 1, &mut fails);
    crate::check("RV64-TEST smp-each-hart-has-its-own-timer-interrupt", (0..MAX_HARTS).filter(|&c| c != boot).all(|c| irq::hart_ticks(c) >= 3), &mut fails);
    // 3. the microkernel model used by every hart under the one lock
    #[allow(unsafe_code)]
    // SAFETY: the workers are idle (job 2 finished) and nothing else touches the kernel before job 3 is released.
    unsafe {
        // BOOT-SAFETY (12z): built INTO `KERN`, not in a local and moved (a Kernel is about 51 KB).
        let k = Kernel::init_in_with_arena_reserve(&mut *core::ptr::addr_of_mut!(KERN), crate::authority::authority512(b"synt.riscv64.smp.kernel.lock.001"), SMP_ARENA_FRAMES, SMP_BOOT_TASKS);
        crate::arena::close(Some(&*k), "smp", SMP_BOOT_TASKS);
        let mail = k.spawn();
        let mut ids = [0u64; MAX_HARTS + 1];
        ids[0] = mail;
        for c in 0..MAX_HARTS {
            ids[1 + c] = k.spawn();
        }
        TASK_IDS = ids;
        crate::check("RV64-TEST smp-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve is in use)", k.task_rows_by_home().0 == 0, &mut fails);
    }
    SUM_SENT.store(0, Ordering::SeqCst);
    SUM_GOT.store(0, Ordering::SeqCst);
    GOT_N.store(0, Ordering::SeqCst);
    BAD.store(0, Ordering::SeqCst);
    KERNEL_OK.store(0, Ordering::SeqCst);
    DONE.store(0, Ordering::SeqCst);
    JOB.store(3, Ordering::SeqCst);
    kernel_under_lock(boot);
    let done3 = wait_mask(&DONE, workers, freq * 120);
    let n = u64::from(KERNEL_ITERS) * MAX_HARTS as u64;
    crate::puts("RV64-SMP kernel sends: sent-sum=");
    crate::put_dec(SUM_SENT.load(Ordering::SeqCst));
    crate::puts(" got-sum=");
    crate::put_dec(SUM_GOT.load(Ordering::SeqCst));
    crate::puts(" received=");
    crate::put_dec(GOT_N.load(Ordering::SeqCst));
    crate::puts(" refused=");
    crate::put_dec(BAD.load(Ordering::SeqCst));
    crate::puts("\n");
    crate::check(
        "RV64-TEST smp-the-single-core-microkernel-is-safe-under-the-big-lock (4 harts x 150 send+recv, every word delivered once)",
        done3 && GOT_N.load(Ordering::SeqCst) == n && BAD.load(Ordering::SeqCst) == 0 && SUM_SENT.load(Ordering::SeqCst) == SUM_GOT.load(Ordering::SeqCst),
        &mut fails,
    );
    // 4. address-space identifiers (F25d d): the width, what the machine's TLB does with them, and the shootdown of a recycled number on every hart that cached it
    let bits = mmu::asid_bits();
    crate::puts("RV64-ASID width-bits=");
    crate::put_dec(u64::from(bits));
    crate::puts(" pool=");
    crate::put_dec(mmu::ASID_POOL as u64);
    crate::puts("\n");
    crate::check("RV64-TEST asid-width-probed-from-satp (the read-back ASID field is wide enough for the pool of 6 numbers: at least 3 bits)", bits >= 3, &mut fails);
    let (keeps_switch, keeps_foreign) = mmu::tlb_model();
    crate::puts("RV64-ASID tlb-model: entry-survives-an-asid-switch=");
    crate::puts(if keeps_switch { "yes" } else { "no" });
    crate::puts(" entry-survives-a-fence-of-another-asid=");
    crate::puts(if keeps_foreign { "yes" } else { "no" });
    crate::puts(" (QEMU TCG flushes on both; tagged silicon may keep both)\n");
    mmu::asid_probe_setup();
    PROBE_READY.store(me, Ordering::SeqCst);
    PROBE_GO.store(0, Ordering::SeqCst);
    for c in 0..MAX_HARTS {
        PROBE_FIRST[c].store(0, Ordering::SeqCst);
        PROBE_SECOND[c].store(0, Ordering::SeqCst);
    }
    DONE.store(0, Ordering::SeqCst);
    JOB.store(4, Ordering::SeqCst);
    PROBE_FIRST[boot].store(mmu::asid_probe_enter(PROBE_ASID), Ordering::SeqCst);
    let ready = wait_mask(&PROBE_READY, all, freq * 10);
    // every hart now holds the translation (probe page -> OLD word); retarget the mapping with a plain store: nobody has flushed anything
    mmu::asid_probe_retarget();
    let stale_boot = mmu::asid_probe_read();
    // the recycle path's own flush: this hart plus every hart that ran the number
    mmu::asid_flush_everywhere(PROBE_ASID, u64::from(all));
    PROBE_GO.store(1, Ordering::SeqCst);
    let fresh_boot = mmu::asid_probe_read();
    let done4 = wait_mask(&DONE, workers, freq * 10);
    mmu::asid_probe_leave();
    let cached_everywhere = (0..MAX_HARTS).all(|c| PROBE_FIRST[c].load(Ordering::SeqCst) == mmu::PROBE_OLD_VAL);
    let fresh_workers = (0..MAX_HARTS).filter(|&c| c != boot).all(|c| PROBE_SECOND[c].load(Ordering::SeqCst) == mmu::PROBE_NEW_VAL);
    crate::puts("RV64-ASID shootdown: every-hart-cached-old=");
    crate::puts(if cached_everywhere { "yes" } else { "NO" });
    crate::puts(" boot-stale-before-flush=");
    crate::puts(if stale_boot == mmu::PROBE_OLD_VAL { "yes" } else { "NO" });
    crate::puts(" boot-fresh-after=");
    crate::puts(if fresh_boot == mmu::PROBE_NEW_VAL { "yes" } else { "NO" });
    crate::puts(" workers-fresh-after=");
    crate::puts(if fresh_workers { "yes" } else { "NO" });
    crate::puts("\n");
    crate::check(
        "RV64-TEST asid-reuse-flushes-every-hart-that-cached-it (all 4 harts cached the old translation, the boot hart saw it stale before the flush, every hart saw the new one after the recycle flush)",
        ready && done4 && cached_everywhere && stale_boot == mmu::PROBE_OLD_VAL && fresh_boot == mmu::PROBE_NEW_VAL && fresh_workers,
        &mut fails,
    );
    // the per-hart page tables (a copy per hart) hold no writable-and-executable entry either
    let mut audited = 0usize;
    let mut violations = 0usize;
    for c in 0..MAX_HARTS {
        let (n, bad) = mmu::audit_wx_hart(c);
        audited += n;
        violations += bad;
    }
    crate::puts("RV64-MMU per-hart tables audited=");
    crate::put_dec(audited as u64);
    crate::puts(" wx-violations=");
    crate::put_dec(violations as u64);
    crate::puts("\n");
    crate::check("RV64-TEST smp-per-hart-page-tables-hold-no-writable-executable-entry (a root and a level-1 table per hart)", audited > 0 && violations == 0, &mut fails);
    // 5. user tasks on EVERY hart (F25d b): the same programs as the single-hart run plus four roll-callers that cannot finish until all four harts have run user code
    let prepared = usr::smp_prepare(freq);
    DONE.store(0, Ordering::SeqCst);
    JOB.store(5, Ordering::SeqCst);
    if prepared {
        let _ = usr::hart_run(freq);
    }
    let done5 = wait_mask(&DONE, workers, freq * 90);
    fails += usr::smp_judge(prepared && done5);
    JOB.store(0xFF, Ordering::SeqCst);
    fails
}
