// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SMP on AArch64 (B17): the secondary cores are started with PSCI `CPU_ON`, share the boot core's page tables, bring up their own banked interrupt interface and timer, and take part
//! in four proofs: the cores really come up; a spinlock gives mutual exclusion; an inter-core signal (a software-generated interrupt) arrives on exactly the core it names;
//! and the microkernel, a single-core model, is used by all cores safely under one global lock.
//!
//! THE DESIGN, said plainly. The `microkernel` crate is a single-core model: its proofs and its 55 scenarios assume one thread of control (declared in SEL4-FEATURES-1 #6). The
//! sound way to run it on several cores without re-proving it is the BIG KERNEL LOCK: every entry into the kernel takes one global ticket-free spinlock, so kernel code is
//! mutually exclusive and the single-core argument still holds; per-core state (stack, timer, interrupt interface, current task) lives outside the lock. It is the design early SMP
//! kernels used and the one seL4's SMP configuration moved away from for scalability; here it buys correctness first. The lock is [`Bkl`]; the test of it is a counter the cores
//! increment non-atomically (volatile read, add, volatile write): any lost update shows.
use crate::mmu;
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
const STACK: usize = 64 * 1024;

#[repr(C, align(16))]
struct Stacks([u8; STACK * (MAX_CORES + 1)]);
#[allow(unsafe_code)] // the assembly entry stub names this symbol
#[no_mangle]
static mut SMP_STACKS: Stacks = Stacks([0; STACK * (MAX_CORES + 1)]);

/// Bit n set = core n has finished its bring-up.
static ONLINE: AtomicU32 = AtomicU32::new(0);
/// MPIDR Aff0 each core reported about itself (u64::MAX = not yet).
static REPORTED_ID: [AtomicU64; MAX_CORES] = [const { AtomicU64::new(u64::MAX) }; MAX_CORES];
/// The job the boot core hands the workers: 0 = idle, 1 = lock test, 2 = signal test, 3 = kernel-under-lock test, 0xFF = stop.
static JOB: AtomicU32 = AtomicU32::new(0);
/// Workers that finished the current job (bit n).
static DONE: AtomicU32 = AtomicU32::new(0);
static EL2: AtomicBool = AtomicBool::new(false);
/// The counter frequency the boot core read (workers use it for their time-outs).
static FREQ: AtomicU64 = AtomicU64::new(62_500_000);
/// Cores the device tree names.
static NCPU: AtomicU64 = AtomicU64::new(1);

/// Record the core count the device tree reported (called once by the boot core).
pub fn note_ncpu(n: u64) {
    NCPU.store(n, Ordering::SeqCst);
}

/// The global lock. A test-and-test-and-set spinlock on an exclusive-monitor `compare_exchange` (needs the MMU on: the tables mark RAM Normal inner-shareable write-back).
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
        // SAFETY: `sev` is a hint that wakes cores waiting in `wfe`.
        unsafe {
            asm!("dsb ish", "sev", options(nomem, nostack));
        }
    }
}

static BKL: Bkl = Bkl::new();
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

// ───────────────────────────── PSCI ─────────────────────────────

/// PSCI call with three arguments: the conduit is HVC when running at EL1 and SMC at EL2 (QEMU virt).
#[allow(unsafe_code)]
fn psci3(fid: u64, a: u64, b: u64, c: u64) -> i64 {
    let mut r = fid;
    // SAFETY: PSCI clobbers only x0-x3 per the SMC calling convention.
    unsafe {
        if EL2.load(Ordering::Relaxed) {
            asm!("smc #0", inout("x0") r, in("x1") a, in("x2") b, in("x3") c, options(nostack));
        } else {
            asm!("hvc #0", inout("x0") r, in("x1") a, in("x2") b, in("x3") c, options(nostack));
        }
    }
    r as i64
}

fn cpu_on(core: usize) -> i64 {
    psci3(u64::from(synthyrion_a64::PSCI_CPU_ON_64), core as u64, a64_secondary_entry_addr(), core as u64)
}

fn a64_secondary_entry_addr() -> u64 {
    extern "C" {
        fn a64_secondary_entry();
    }
    a64_secondary_entry as *const () as usize as u64
}

#[allow(unsafe_code)] // the secondary entry stub can only be written in assembly
mod smp_asm {
    core::arch::global_asm!(
        r#"
    .text
    .global a64_secondary_entry
a64_secondary_entry:
    // x0 = the context id PSCI passes = the core number. MMU and caches are OFF, interrupts masked.
    mov     x19, x0
    adrp    x1, SMP_STACKS
    add     x1, x1, :lo12:SMP_STACKS
    mov     x2, #65536
    add     x3, x19, #1
    madd    x1, x2, x3, x1          // stack top of this core's slice
    mov     sp, x1
    adrp    x1, a64_vectors
    add     x1, x1, :lo12:a64_vectors
    mrs     x2, CurrentEL
    cmp     x2, #8
    b.eq    2f
    msr     vbar_el1, x1
    b       3f
2:  msr     vbar_el2, x1
3:  isb
    mov     x0, x19
    bl      a64_secondary_main
9:  wfe
    b       9b
    "#
    );
}

// ───────────────────────────── the secondary cores ─────────────────────────────

#[allow(unsafe_code)] // called from the assembly entry stub
#[no_mangle]
extern "C" fn a64_secondary_main(core: u64) -> ! {
    let core = core as usize;
    let el2 = EL2.load(Ordering::Relaxed);
    mmu::activate(el2);
    crate::irq::gic_init_cpu(core);
    REPORTED_ID[core].store(crate::irq::core_id() as u64, Ordering::SeqCst);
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

const LOCK_ITERS: u64 = 20_000;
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
            // the signal test: each secondary waits for its SGI 1 from the boot core, then answers the boot core with SGI 2
            let t0 = crate::mrs_cntpct();
            while crate::irq::sgi_count(core, 1) == 0 && crate::mrs_cntpct() < t0 + FREQ.load(Ordering::Relaxed) {
                core::hint::spin_loop();
            }
            if crate::irq::sgi_count(core, 1) > 0 {
                crate::irq::send_sgi(1, 1 + core as u8); // GICv3 keeps ONE pending bit per SGI id (no source field), so each sender uses its own id (2..=4): three answers stay three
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
static KERNEL_OK: AtomicU32 = AtomicU32::new(0);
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
    KERNEL_OK.fetch_or(1 << core, Ordering::SeqCst);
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

/// Run the SMP proofs on the boot core. Returns the number of failed checks; with fewer than `want` cores in the machine it reports a skip and returns 0.
#[allow(deprecated)]
pub fn run_scenarios(freq: u64, el2: bool) -> u32 {
    let mut fails = 0u32;
    EL2.store(el2, Ordering::SeqCst);
    FREQ.store(freq, Ordering::SeqCst);
    let ncpu_dtb = NCPU.load(Ordering::SeqCst);
    if ncpu_dtb < MAX_CORES as u64 {
        crate::puts("A64-SKIP smp: the machine has ");
        crate::put_dec(ncpu_dtb);
        crate::puts(" core(s) (run with -smp 4)\n");
        return 0;
    }
    ONLINE.store(1, Ordering::SeqCst);
    // what a core that starts with its caches off will read must be in memory
    mmu::clean_image();
    let mut codes = [0i64; MAX_CORES];
    for (c, code) in codes.iter_mut().enumerate().skip(1) {
        *code = cpu_on(c);
    }
    let all = (1u32 << MAX_CORES) - 1;
    let up = wait_mask(&ONLINE, all, freq * 2);
    crate::puts("A64-SMP cpu_on results=");
    for code in codes.iter().skip(1) {
        crate::put_dec((*code as i128 & 0xff) as u64);
        crate::puts(" ");
    }
    crate::puts("online-mask=");
    crate::put_hex(u64::from(ONLINE.load(Ordering::SeqCst)));
    crate::puts("\n");
    report("A64-TEST smp-psci-cpu_on-brings-every-core-up", up && codes[1..].iter().all(|&c| c == 0), &mut fails);
    let ids_ok = (1..MAX_CORES).all(|c| REPORTED_ID[c].load(Ordering::SeqCst) == c as u64);
    report("A64-TEST smp-each-core-reports-its-own-mpidr", up && ids_ok, &mut fails);
    // a second CPU_ON for a core that is already on must say so
    report("A64-TEST smp-psci-refuses-cpu_on-for-a-core-already-on (ALREADY_ON)", cpu_on(1) == synthyrion_a64::gic::PSCI_ALREADY_ON, &mut fails);
    if !up {
        crate::puts("A64-SMP the secondary cores did not all come up: the remaining SMP proofs cannot run\n");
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
    crate::puts("A64-SMP counter=");
    crate::put_dec(total);
    crate::puts(" expected=");
    crate::put_dec(LOCK_ITERS * MAX_CORES as u64);
    crate::puts("\n");
    report("A64-TEST smp-spinlock-gives-mutual-exclusion (4 cores x 20000 non-atomic increments, none lost)", finished && total == LOCK_ITERS * MAX_CORES as u64, &mut fails);
    // 2. inter-core signals and per-core timers
    DONE.store(0, Ordering::SeqCst);
    JOB.store(2, Ordering::SeqCst);
    crate::irq::irq_enable();
    let t0 = crate::mrs_cntpct();
    let mut sent = false;
    while !sent && crate::mrs_cntpct() < t0 + freq / 4 {
        sent = crate::irq::send_sgi(0b1110, 1);
    }
    let done2 = wait_mask(&DONE, workers, freq * 5);
    crate::irq::irq_disable();
    let got1: Vec3 = [crate::irq::sgi_count(1, 1), crate::irq::sgi_count(2, 1), crate::irq::sgi_count(3, 1)];
    let back = crate::irq::sgi_count(0, 2);
    crate::puts("A64-SMP sgi1-per-core=");
    for g in got1 {
        crate::put_dec(g);
        crate::puts(" ");
    }
    crate::puts("sgi2-at-boot-core=");
    crate::put_dec(back);
    crate::puts(" ticks-per-core=");
    for c in 1..MAX_CORES {
        crate::put_dec(crate::irq::core_ticks(c));
        crate::puts(" ");
    }
    crate::puts("\n");
    report("A64-TEST smp-sgi-reaches-exactly-the-cores-it-names (one each) and the answers come back", done2 && got1 == [1, 1, 1] && crate::irq::sgi_count(0, 1) == 0 && back == 3, &mut fails);
    report("A64-TEST smp-each-core-has-its-own-timer-interrupt", (1..MAX_CORES).all(|c| crate::irq::core_ticks(c) >= 3), &mut fails);
    // 3. the microkernel model used by every core under the one lock
    #[allow(unsafe_code)]
    // SAFETY: the workers are idle (job 2 finished) and nothing else touches the kernel before job 3 is released.
    unsafe {
        // BOOT-SAFETY (12z): built INTO `KERN`, not in a local and moved (a Kernel is about 51 KB).
        let k = Kernel::init_in_with_arena_reserve(&mut *core::ptr::addr_of_mut!(KERN), crate::authority::authority512(b"synt.aarch64.smp.kernel.lock.001"), SMP_ARENA_FRAMES, SMP_BOOT_TASKS);
        crate::arena::close(Some(&*k), "smp", SMP_BOOT_TASKS);
        let mail = k.spawn();
        let mut ids = [0u64; MAX_CORES + 1];
        ids[0] = mail;
        for c in 0..MAX_CORES {
            ids[1 + c] = k.spawn();
        }
        TASK_IDS = ids;
        report("A64-TEST smp-boot-tasks-are-frame-rows-not-heap-rows (the boot-task reserve is in use)", k.task_rows_by_home().0 == 0, &mut fails);
    }
    SUM_SENT.store(0, Ordering::SeqCst);
    SUM_GOT.store(0, Ordering::SeqCst);
    GOT_N.store(0, Ordering::SeqCst);
    BAD.store(0, Ordering::SeqCst);
    KERNEL_OK.store(0, Ordering::SeqCst);
    DONE.store(0, Ordering::SeqCst);
    JOB.store(3, Ordering::SeqCst);
    kernel_under_lock(0);
    let done3 = wait_mask(&DONE, workers, freq * 60);
    let n = u64::from(KERNEL_ITERS) * MAX_CORES as u64;
    crate::puts("A64-SMP kernel sends: sent-sum=");
    crate::put_dec(SUM_SENT.load(Ordering::SeqCst));
    crate::puts(" got-sum=");
    crate::put_dec(SUM_GOT.load(Ordering::SeqCst));
    crate::puts(" received=");
    crate::put_dec(GOT_N.load(Ordering::SeqCst));
    crate::puts(" refused=");
    crate::put_dec(BAD.load(Ordering::SeqCst));
    crate::puts("\n");
    report(
        "A64-TEST smp-the-single-core-microkernel-is-safe-under-the-big-lock (4 cores x 150 send+recv, every word delivered once)",
        done3 && GOT_N.load(Ordering::SeqCst) == n && BAD.load(Ordering::SeqCst) == 0 && SUM_SENT.load(Ordering::SeqCst) == SUM_GOT.load(Ordering::SeqCst),
        &mut fails,
    );
    JOB.store(0xFF, Ordering::SeqCst);
    fails
}

type Vec3 = [u64; 3];
