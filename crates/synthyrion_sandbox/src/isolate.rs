// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Resource isolation (formerly the standalone `synthyrion_isolate` crate; merged into `synthyrion_sandbox`
//! 2026-09-24, owner ruling K17 / #25).
//!
//! Two mechanisms that keep one component from harming the rest, beyond what process boundaries and paging
//! alone provide:
//!
//! * **[`Cgroup`]** — a hard cap on the physical resources a group of processes may consume. A runaway or
//!   compromised component cannot exhaust memory or saturate I/O for everyone else: a charge past the cap
//!   is simply denied. ("The web server may use at most N bytes and M bytes/sec, no matter what.")
//! * **[`NamespaceSet`]** — per-resource visibility isolation. Two processes can see each other's network,
//!   mounts, PIDs, or users only if they *share* that namespace; [`NsAllocator`] hands out fresh namespaces
//!   so a sandbox is made to believe it is the only thing running.
//!
//! Pure integer logic, part of `synthyrion_sandbox`'s `#![forbid(unsafe_code)]`, `no_std` crate.

// ---- cgroups: hard resource caps ----

/// The caps for a control group. `io_bps` is a per-window byte budget; `cpu_shares` is a relative weight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResourceCap {
    pub mem_bytes: u64,
    pub cpu_shares: u32,
    pub io_bps: u64,
}

/// A control group with hard memory and per-window I/O caps.
pub struct Cgroup {
    cap: ResourceCap,
    mem_used: u64,
    io_used: u64,
}

impl Cgroup {
    pub fn new(cap: ResourceCap) -> Self {
        Self { cap, mem_used: 0, io_used: 0 }
    }

    /// Try to charge `bytes` of memory. Returns `false` (and charges nothing) if it would exceed the cap —
    /// the hard limit that stops a runaway allocation from starving the system.
    pub fn charge_mem(&mut self, bytes: u64) -> bool {
        match self.mem_used.checked_add(bytes) {
            Some(total) if total <= self.cap.mem_bytes => {
                self.mem_used = total;
                true
            }
            _ => false,
        }
    }

    /// Release previously-charged memory.
    pub fn release_mem(&mut self, bytes: u64) {
        self.mem_used = self.mem_used.saturating_sub(bytes);
    }

    pub fn mem_used(&self) -> u64 {
        self.mem_used
    }

    /// Whether `bytes` of I/O may proceed this window without exceeding `io_bps`. Records it if allowed.
    pub fn allow_io(&mut self, bytes: u64) -> bool {
        match self.io_used.checked_add(bytes) {
            Some(total) if total <= self.cap.io_bps => {
                self.io_used = total;
                true
            }
            _ => false,
        }
    }

    /// Start a new I/O accounting window (the throttle resets each period).
    pub fn reset_io_window(&mut self) {
        self.io_used = 0;
    }

    pub fn cap(&self) -> ResourceCap {
        self.cap
    }
}

// ---- namespaces: per-resource visibility isolation ----

/// A namespace identifier. `0` is the root namespace shared by default.
pub type NsId = u32;

/// The set of namespaces a process belongs to — one per isolatable resource.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NamespaceSet {
    pub net: NsId,
    pub mount: NsId,
    pub pid: NsId,
    pub user: NsId,
}

impl NamespaceSet {
    /// The root set — everything in namespace 0 (fully shared, no isolation).
    pub fn root() -> Self {
        Self { net: 0, mount: 0, pid: 0, user: 0 }
    }
    pub fn shares_net(&self, other: &Self) -> bool {
        self.net == other.net
    }
    pub fn shares_mount(&self, other: &Self) -> bool {
        self.mount == other.mount
    }
    pub fn shares_pid(&self, other: &Self) -> bool {
        self.pid == other.pid
    }
    pub fn shares_user(&self, other: &Self) -> bool {
        self.user == other.user
    }
}

/// Hands out fresh namespace ids so a process can `unshare` a resource into its own isolated view.
#[derive(Default)]
pub struct NsAllocator {
    next: NsId,
}

impl NsAllocator {
    pub fn new() -> Self {
        Self { next: 1 } // 0 is reserved for root
    }
    fn fresh(&mut self) -> NsId {
        let id = self.next;
        self.next += 1;
        id
    }
    /// Move `set` into a fresh network namespace (it can no longer see the old one's interfaces).
    pub fn unshare_net(&mut self, set: &mut NamespaceSet) {
        set.net = self.fresh();
    }
    pub fn unshare_mount(&mut self, set: &mut NamespaceSet) {
        set.mount = self.fresh();
    }
    pub fn unshare_pid(&mut self, set: &mut NamespaceSet) {
        set.pid = self.fresh();
    }
    pub fn unshare_user(&mut self, set: &mut NamespaceSet) {
        set.user = self.fresh();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cap(mem: u64, io: u64) -> ResourceCap {
        ResourceCap { mem_bytes: mem, cpu_shares: 100, io_bps: io }
    }

    // ---- cgroups (isolated) ----

    #[test]
    fn memory_cap_is_hard() {
        let mut cg = Cgroup::new(cap(1000, 0));
        assert!(cg.charge_mem(600));
        assert!(cg.charge_mem(400)); // exactly at the cap
        assert!(!cg.charge_mem(1), "one byte past the cap is denied");
        assert_eq!(cg.mem_used(), 1000);
    }

    #[test]
    fn releasing_memory_frees_the_budget() {
        let mut cg = Cgroup::new(cap(1000, 0));
        cg.charge_mem(800);
        cg.release_mem(500);
        assert_eq!(cg.mem_used(), 300);
        assert!(cg.charge_mem(700), "freed budget is reusable");
    }

    #[test]
    fn io_throttle_resets_each_window() {
        let mut cg = Cgroup::new(cap(0, 1000)); // 1000 bytes/window
        assert!(cg.allow_io(1000));
        assert!(!cg.allow_io(1), "window budget spent");
        cg.reset_io_window();
        assert!(cg.allow_io(500), "new window");
    }

    // ---- namespaces (isolated) ----

    #[test]
    fn root_processes_share_everything() {
        let a = NamespaceSet::root();
        let b = NamespaceSet::root();
        assert!(a.shares_net(&b) && a.shares_mount(&b) && a.shares_pid(&b) && a.shares_user(&b));
    }

    #[test]
    fn unshare_isolates_only_the_chosen_resource() {
        let mut alloc = NsAllocator::new();
        let host = NamespaceSet::root();
        let mut sandbox = NamespaceSet::root();
        alloc.unshare_net(&mut sandbox);
        assert!(!sandbox.shares_net(&host), "the sandbox has its own network view");
        assert!(sandbox.shares_mount(&host), "...but still shares mounts (only net was unshared)");
    }

    #[test]
    fn two_sandboxes_get_distinct_namespaces() {
        let mut alloc = NsAllocator::new();
        let mut a = NamespaceSet::root();
        let mut b = NamespaceSet::root();
        alloc.unshare_net(&mut a);
        alloc.unshare_net(&mut b);
        assert!(!a.shares_net(&b), "each sandbox is isolated from the other");
    }

    // ---- connection: synthyrion_isolate ↔ synthyrion_observe (cgroup usage is observable) ----

    #[test]
    fn cgroup_memory_usage_is_observable() {
        use synthyrion_observe::Observatory;
        let mut cg = Cgroup::new(cap(1000, 0));
        let mut obs = Observatory::new();
        obs.register(1, "cgroup_mem");
        obs.enable(1, true);
        for chunk in [200u64, 300, 400] {
            assert!(cg.charge_mem(chunk));
            obs.fire(1, cg.mem_used()); // observe the running total
        }
        assert_eq!(obs.stat(1).unwrap().max, 900, "peak cgroup memory observed");
        assert!(!cg.charge_mem(200), "the hard cap still bounds it at 1000");
    }
}
