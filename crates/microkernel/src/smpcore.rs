// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **PER-CORE SCHEDULING IN THE KERNEL** (B15 / F23, owner ruling PARTIALS-FIRST-1, 2026-10-21). The kernel used to have one run queue and no notion of "this task is running on core N"; the SMP
//! model of `synthyrion_kmath::smpsched` found that the layer that gives every core its own task is what makes "no task runs on two cores" true, and this module IS that layer.
//!
//! What it adds, all under the CALLER's big kernel lock (the kernel itself stays single-entry; the lock is `synthyrion_smp::lock::TicketLock` in the boot path):
//! * **a current task per core** ([`Kernel::core_current`], [`Kernel::running_on`]);
//! * [`Kernel::dispatch_core`] -- the existing tier machinery (real-time EDF, strict priority, stride, TIME PARTITIONS) picks a task for an idle core and the layer CLAIMS it (it is off the
//!   run queue while it runs, so no other core can be handed it);
//! * [`Kernel::yield_core`] / [`Kernel::block_core`] / [`Kernel::wake_blocked`] -- the core gives its task back, the task stops, a blocked task is woken (never one that is running on a core);
//! * [`Kernel::tick_core`] -- a timer tick on a core: yield what it runs, dispatch the next (preemptive round robin through the real policy);
//! * **per-core time partitions** (SCHED-DOMAIN-1 must hold per core): every core has its OWN position in the partition schedule ([`Kernel::set_core_phase`]), so on every tick the
//!   partition that may run on core `c` is the one its own window names, and a window is never lent to another partition on any core.
//!
//! A kernel with one core (the default) behaves exactly as before: nothing here is reached unless a caller uses these functions, and the single-core schedulers are untouched.
//!
//! Plants (cargo features, never shipped): `plant_smp_noclaim` (a dispatched task stays on the run queue, so a second core can be handed the same task), `plant_smp_partition_leak` (every core
//! reads core 0's window position, so a partition's window leaks onto cores whose own window names another partition).
use crate::*;
use alloc::vec::Vec;

/// Most cores the kernel schedules.
pub const MAX_CORES: usize = 16;

/// Per-core state: the current task and the core's position in the partition schedule.
pub(crate) struct KernelS {
    current: Vec<Option<u64>>,
    ptick: Vec<u64>,
    /// The domain (partition) each core last ran a task of, and whether the LAST dispatch on the core crossed from one domain to another (TIME-PROT-1: the caller flushes microarchitectural state then).
    last_domain: Vec<Option<u64>>,
    switched: Vec<bool>,
    /// How many domain switches each core has made.
    switches: Vec<u64>,
}

impl Default for KernelS {
    fn default() -> Self {
        KernelS { current: alloc::vec![None], ptick: alloc::vec![0], last_domain: alloc::vec![None], switched: alloc::vec![false], switches: alloc::vec![0] }
    }
}

impl Kernel {
    /// Set the number of cores (1..=[`MAX_CORES`]). Refused -- `false`, nothing changed -- for 0, for more than the maximum, and when it would remove a core that has a current task.
    pub fn set_core_count(&mut self, n: usize) -> bool {
        if n == 0 || n > MAX_CORES || self.s.current.iter().skip(n).any(|c| c.is_some()) {
            return false;
        }
        self.s.current.resize(n, None);
        self.s.ptick.resize(n, 0);
        self.s.last_domain.resize(n, None);
        self.s.switched.resize(n, false);
        self.s.switches.resize(n, 0);
        true
    }

    /// How many cores the kernel schedules (1 until [`Kernel::set_core_count`]).
    pub fn core_count(&self) -> usize {
        self.s.current.len()
    }

    /// The task running on `core`, if any.
    pub fn core_current(&self, core: usize) -> Option<u64> {
        self.s.current.get(core).copied().flatten()
    }

    /// The core `task` is running on, if it is running on one.
    pub fn running_on(&self, task: u64) -> Option<usize> {
        self.s.current.iter().position(|&c| c == Some(task))
    }

    /// Put `core` at position `tick` of the partition schedule (cores may start in different windows). `false` for a core that does not exist.
    pub fn set_core_phase(&mut self, core: usize, tick: u64) -> bool {
        match self.s.ptick.get_mut(core) {
            Some(p) => {
                *p = tick;
                true
            }
            None => false,
        }
    }

    /// `core`'s position in the partition schedule (how many ticks it has been dispatched through, plus its phase).
    pub fn core_phase(&self, core: usize) -> Option<u64> {
        self.s.ptick.get(core).copied()
    }

    /// **Dispatch for an idle core.** `None` -- nothing changed -- if the core does not exist or already runs a task. Otherwise the real tiers decide ([`Kernel::schedule_partitioned`], which is
    /// [`Kernel::schedule_2tier`] when no partition schedule is installed) AT THIS CORE'S window position, and a task they pick is claimed for the core.
    pub fn dispatch_core(&mut self, core: usize) -> Option<Dispatch> {
        if core >= self.s.current.len() || self.s.current[core].is_some() {
            return None;
        }
        // PLANT (`plant_smp_partition_leak`): every core uses the SHARED window position, so cores' windows are not their own.
        let own = !cfg!(feature = "plant_smp_partition_leak");
        let saved = self.ptick;
        if own {
            self.ptick = self.s.ptick[core];
        }
        self.o.cur_core = u64::try_from(core).ok(); // F10 per-core SchedControl: the tiers pick only tasks whose context may run on this core
        let d = self.schedule_partitioned();
        self.o.cur_core = None;
        if own {
            self.s.ptick[core] = self.ptick;
            self.ptick = saved;
        }
        self.s.switched[core] = false;
        if let Dispatch::RealTime(id) | Dispatch::BestEffort(id) = d {
            if self.placement_refused(core, id) {
                return Some(Dispatch::Idle); // TIME-PROT-1: pinned elsewhere, or a sibling thread runs another domain
            }
            // TIME PROTECTION (TIME-PROT-1): a dispatch that moves this core from one domain to another is a DOMAIN SWITCH; the caller must flush the microarchitectural state before the task runs. The first task a core ever
            // runs is not a switch (nothing of another domain is there to leak); running a task of the same domain again is not one either. PLANT (`plant_smp_noswitchflag`): a switch is never reported.
            let dom = self.sched_partition_of(id);
            if let (Some(prev), Some(now)) = (self.s.last_domain[core], dom) {
                if prev != now && !cfg!(feature = "plant_smp_noswitchflag") {
                    self.s.switched[core] = true;
                    self.s.switches[core] += 1;
                }
            }
            if dom.is_some() {
                self.s.last_domain[core] = dom;
            }
            // L1: the hardware tables of the task's space must match the kernel's own image before a core is handed the task; a mismatch refuses the dispatch (the core idles, the task stays runnable).
            if !self.dispatch_tables_ok(id) {
                return Some(Dispatch::Idle);
            }
            // THE CLAIM: running on a core = off the run queue. PLANT (`plant_smp_noclaim`): the task stays runnable, so another core's dispatch can pick it too.
            if !cfg!(feature = "plant_smp_noclaim") {
                self.set_blocked(id);
            }
            self.s.current[core] = Some(id);
            // F24: the KERNEL switches the address space to the task it just dispatched (the arch layer's executor loads the real root; `None` = the kernel's own space).
            // PLANT (`plant_dispatch_stale_cr3`): the executor is not called, so the core keeps the previous task's space.
            if !cfg!(feature = "plant_dispatch_stale_cr3") {
                if let Some(f) = self.o.arch.as_ref().and_then(|a| a.space) {
                    let real = self.own_space_root(id).map(|r| self.spaces.real_phys(r));
                    f(real);
                }
            }
        }
        Some(d)
    }

    /// Did the LAST dispatch on `core` cross from one domain (partition) to another? The kernel's call-out point for time protection: the boot code flushes L1D / predictors / buffers when this is true, before the task runs.
    pub fn core_switched_domain(&self, core: usize) -> bool {
        self.s.switched.get(core).copied().unwrap_or(false)
    }

    /// How many domain switches `core` has made.
    pub fn core_domain_switches(&self, core: usize) -> u64 {
        self.s.switches.get(core).copied().unwrap_or(0)
    }

    /// `core` gives its task back: the task becomes runnable again (by the real join rule) and the core is idle. Returns the task, `None` if the core was idle.
    pub fn yield_core(&mut self, core: usize) -> Option<u64> {
        let id = self.s.current.get_mut(core)?.take()?;
        self.set_runnable(id);
        Some(id)
    }

    /// `core`'s task stops (it stays blocked until woken) and the core is idle. Returns the task, `None` if the core was idle.
    pub fn block_core(&mut self, core: usize) -> Option<u64> {
        let id = self.s.current.get_mut(core)?.take()?;
        self.set_blocked(id);
        Some(id)
    }

    /// Wake a blocked task. Refused -- `false`, nothing changed -- for a task that is running on a core (it is not blocked, and making it runnable would let a second core take it).
    pub fn wake_blocked(&mut self, task: u64) -> bool {
        if self.running_on(task).is_some() || !self.tasks.contains_key(&task) {
            return false;
        }
        self.set_runnable(task);
        true
    }

    /// **A timer tick on `core`**: the task it was running (if any) goes back, and the next one is dispatched. `None` for a core that does not exist.
    pub fn tick_core(&mut self, core: usize) -> Option<Dispatch> {
        if core >= self.s.current.len() {
            return None;
        }
        self.yield_core(core);
        self.dispatch_core(core)
    }

    /// A task has left the system: no core runs it any more.
    pub(crate) fn smp_forget(&mut self, id: u64) {
        // F29-HEAL 2b-iii part B (U2): a COUNTED pass over the core slots (at most `MAX_CORES`), no slice iterator.
        for i in 0..MAX_CORES {
            if let Some(c) = self.s.current.get_mut(i) {
                // PLANT (`plant_smp_forget_noop`): the core keeps running the retired task.
                if *c == Some(id) && !cfg!(feature = "plant_smp_forget_noop") {
                    *c = None;
                }
            }
        }
    }
}

#[cfg(test)]
impl Kernel {
    /// TEST-ONLY: make `id` the current task of `core` (the passes under test run from a retire, which needs a core that holds a task).
    pub(crate) fn test_set_current(&mut self, core: usize, id: u64) {
        if let Some(c) = self.s.current.get_mut(core) {
            *c = Some(id);
        }
    }
}
