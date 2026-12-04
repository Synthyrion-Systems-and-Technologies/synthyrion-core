// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F29 retire_task_cleanup: nothing keyed by a task id outlives the task.**
//!
//! **Is a task id ever reused today? No.** `insert_task` hands out `next_id` (a saturating counter), the retype path goes through the same function, and nothing else assigns a task id; the only way two
//! tasks share an id is the counter reaching `u64::MAX`, which no machine does. So today a table entry left behind by a retired task is a LEAK (it grows with every task that ever blocked, owned a root,
//! held a stamp ...), not yet a way to inherit state. It is a latent ISOLATION defect all the same: the day task ids come from somewhere that repeats (a task made in a frame slot, as HEAP-1 does for other
//! objects) an entry that names the old id attaches to the new task. `epochs.rs` already defends the capability side for a reused id; this module closes the table side: a CSpace root (the old CNode and its
//! capabilities), a blocked-wait mark, a reply capability, a badged endpoint that reaches it, a share offer, a ring that serves submissions as its owner. It is the REGISTRY of the kernel collections, so that a
//! collection added later cannot forget:
//!
//! * [`TASK_KEYED`]: collections keyed by (or holding) a task id that [`Kernel::forget_task_state`] clears. The census test touches every one, retires the task, re-uses the id and asserts the new task
//!   inherits nothing; it also asserts that the footprint of a touched task is EXACTLY this list (a name cannot be listed without being implemented, nor implemented without being listed);
//! * [`COVERED_ELSEWHERE`]: keyed by a task id, cleared by a named step of `retire_task` that has its own tests;
//! * [`NOT_TASK_KEYED`]: every other collection, with the reason.
//!
//! A SOURCE SCAN finds every collection-typed field of every `Kernel*` struct and fails if one is in none of the three lists (or a listed one no longer exists): adding a map without deciding turns the
//! scan RED. Planted faults (cargo features, never shipped): `plant_f29_retire_keeps_gate_wait` (the wait mark of a retired task is kept) -> the census goes RED; `plant_f29_registry_omits_stamps` (a
//! collection is left out of the registry) -> the scan goes RED.
use super::*;

/// Collections that hold a task id and are cleared by `forget_task_state` (the census drives each one).
#[cfg(test)]
pub const TASK_KEYED: &[&str] = &[
    // (retired 2026-11-20, F6F7 task-row family unit 2: `KernelC.roots` is gone; the task -> root CNode binding is `TaskCore::root`, a word of the task's own sealed core, and leaves with the row.)
    // (retired 2026-11-21, F6/F7 IPC-GATE-STATE-1: `KernelX.call_recv`, `gate_reply`, `gate_wait` and `reply_xfer` are gone; the four facts are fields of the task's own gate piece (ipcx/taskxgate.rs, frame
    // piece 4) and leave with the row. `a_reused_task_id_keeps_no_gate_state` holds that a reused id starts with none.)
    "KernelX.badged",
    "KernelO.rings",
    "KernelO.sc_of",
    "Kernel.shares",
];

/// Collections that name a task and are cleared by a named step of `retire_task` that has its own tests.
#[cfg(test)]
pub const COVERED_ELSEWHERE: &[(&str, &str)] = &[
    ("Kernel.tasks", "retire_task removes the entry itself"),
    ("Kernel.run_queue", "retire_task retains every other id"),
    ("KernelS.current", "smp_forget clears the core slot that ran the task"),
    ("KernelH.vcpus", "hv_task_retired marks a VCPU bound to the task Dead; a Dead VCPU cannot be entered and vcpu_bind refuses it"),
    ("KernelO.scs", "IN-FRAME store (U1): the holder and owner words of a context are words of its sealed block; sc_settle_retiring unbinds the owned ones and forget_task_state_o clears the held one"),
];

/// Every other collection of a `Kernel*` struct, with the reason it holds no task id.
#[cfg(test)]
pub const NOT_TASK_KEYED: &[(&str, &str)] = &[
    // HEAP-C unit 2b: `KernelC.born` (object id -> the capabilities that keep it alive) is gone: the ring through the capability slots (cspace/bornring.rs) holds no collection of the kernel
    ("KernelAuthority.epochs", "revocation epochs per object id; release_object frees the slot of a retired task"),
    ("KernelP.ranges", "IO port ranges: ports and generations, no owner"),
    ("KernelX.notifs", "notification id -> frame address"),
    ("KernelX.signals", "signal capability object -> (notification, badge)"),
    ("KernelX.irqs", "IRQ line -> signal capability"),
    // (retired 2026-11-16, F29 A2: `Kernel.partition_schedule` is a `PartSched` (partsched.rs), a fixed store of MAX_PARTITION_WINDOWS windows allocated once at construction and a length, not a collection field the scan can see: it holds partition roots, not task ids.)
    // (retired 2026-11-09, F29 U1: `Kernel.pvtime` is a fixed array of MAX_PARTITION_WINDOWS slots (pvtime.rs), not a collection: it holds partition roots, not task ids, and is cleared by the reset. The row was: ("Kernel.pvtime", "partition root -> virtual time").)
    ("KernelO.objs", "object headers, keyed by object id"),
    // (retired 2026-11-10, U-C: `KernelO.fmaps` is gone; mapping records live in the mapper's charged frames on a per-frame chain (mapchain.rs). The row was: ("KernelO.fmaps", "frame object -> (address-space root, virtual address)").)
    ("KernelO.asid", "ASID pools and the assigned address-space roots"),
    // (retired 2026-11-26, F29-HEAL 2b-iii part 2: `KernelH.contained` is gone; the poisoned/contained marks are flag bytes of the root record (rootidx.rs), and the retirement job keeps three scalars (retire_root, retire_cursor, poison_pending): none is a collection keyed by a task.)
    ("KernelS.ptick", "per-core tick counters"),
    ("KernelS.last_domain", "per-core scheduling domain"),
    ("KernelS.switched", "per-core flags"),
    ("KernelS.switches", "per-core counters"),
    ("KernelTp.pins", "partition -> cores"),
    ("KernelTp.apic", "per-core APIC ids"),
    ("KernelH.epts", "EPT objects, keyed by object id"),
    ("KernelH.tables", "the retyped paging-structure tables of the guest spaces (id -> frame and parent link), keyed by table id; the table is an object of an untyped region, not of a task"),
    ("KernelH.protected", "protected physical ranges"),
    // (retired 2026-11-25, CNFREE-1: ("KernelC.cn_free", "CNode table indices given back by destroyed CNodes (the CNode index allocator, cspace.rs): indices, not task ids"): the field is a cspace/cnfree.rs CnFree now, an intrusive list over a link table allocated once at MAX_CNODES, no longer a kernel collection; its one heap field is classified in docs/kernel/KERNEL_HEAP_INVENTORY.tsv)
    ("KernelC.cn_by_idx", "the CNode table: CNode table index -> the CNode object id (HEAP-1 arena 2a, cspace.rs); CNode ids, not task ids, and a destroyed CNode clears its entry"),
];

/// **TEST-ONLY FIELDS** (F29-HEAL 2b-ii, ruling of 2026-11-26): every field of a `Kernel*` struct that sits behind `#[cfg(feature = "fault_injection")]` or `#[cfg(test)]`, whatever its type. The scan is SOURCE-level, so this list is
/// the same in every build and nothing goes stale. A shipped kernel carries none of them; each exists to let a test read or steer state. None is task-keyed (they hold flags, counters and per-class unit counts, no task id), so none is
/// in the registry. A gated field in no entry, or an entry whose field lacks the gate, turns `every_collection_of_the_kernel_is_classified` RED.
#[cfg(test)]
pub const TEST_ONLY: &[(&str, &str)] = &[
    ("KernelC.pending", "test oracle (cfg(test) only): the old destruction work stack the queue is compared with; no kernel has it"),
    ("KernelC.log_killed", "test log (cfg(test) only): the objects kill_object destroyed, in order"),
    ("KernelC.oracle", "test switch (cfg(test) only): the destruction roots go to the old stack and its worker, the oracle of the queue tests"),
    ("KernelC.dq_steps_max", "test counter (cfg(test) only): the most descent steps one expand unit took"),
    ("KernelC.dq_units_started", "test counter (cfg(test) only): expand units started"),
    ("KernelC.dq_rebuild_steps", "test counter (cfg(test) only): rebuild steps taken"),
    ("KernelC.log_kill_at", "test log (cfg(test) only): capabilities deleted at the time of each kill"),
    ("KernelC.log_deleted", "test log (cfg(test) only): the capability ids delete_node_dying deleted, in order"),
    ("KernelC.suppress_expand", "test switch: the immediate Work::Expand of queue_expand is off, so the object scrub's orphan arm is the only way an emptied object dies"),
    ("KernelC.no_orphan_arm", "test switch: the object scrub's orphan arm is off (the equivalence test's oracle kernel)"),
    ("KernelC.orphans_found", "test counter: orphans the object scrub found"),
    ("KernelC.contain_hold", "test switch: the running capability job takes no step (a long job holding the one job slot)"),
    ("KernelH.job_steps", "test counter: the steps the capability and object jobs took in all (SCRUB-BUDGET-1: the per-call budget test reads the delta)"),
    ("KernelH.last_alloc", "test read-back: the units the last scrub step allotted to each of the CLASSES tables (an array of 8 counts: no task id, no owner)"),
    ("KernelH.last_task_rows", "test read-back: HOW MANY task rows the last scrub step was allowed (a count of rows, not a set of task ids: not task-keyed)"),
];

impl Kernel {
    /// **Drop every table entry keyed by `id`.** Called by `retire_task` after the steps that settle calls, replies and the run queue, and before the task itself is removed.
    pub(crate) fn forget_task_state(&mut self, id: u64) {
        self.forget_task_state_x(id);
        self.forget_task_state_o(id);
        self.forget_task_state_c(id);
        if let Some(peer) = core::num::NonZeroU64::new(id) {
            // an unconsumed share offer to this task can never be attached by it again: drop it, so a task that gets the id cannot attach it
            self.shares.retain_by(&mut self.spaces.obj_ram, &crate::sharetab::ShareKeep::Peer(peer));
        }
    }

    /// The registry names of every collection in which `id` still appears (sorted). TEST BUILD ONLY.
    #[cfg(test)]
    pub fn task_footprint(&self, id: u64) -> Vec<&'static str> {
        let mut out = Vec::new();
        self.footprint_x(id, &mut out);
        self.footprint_o(id, &mut out);
        self.footprint_c(id, &mut out);
        if let Some(peer) = core::num::NonZeroU64::new(id) {
            if (0..self.shares.len()).any(|i| self.shares.nth(&self.spaces.obj_ram, i).is_some_and(|(_, s)| s.peer == peer)) {
                out.push("Kernel.shares");
            }
        }
        out.sort_unstable();
        out
    }

    /// TEST HOOK (test build only): make `id` appear in every [`TASK_KEYED`] collection.
    #[cfg(test)]
    pub fn task_touch_all(&mut self, id: u64) {
        self.touch_x(id);
        self.touch_o(id);
        self.touch_c(id);
        if let Some(peer) = core::num::NonZeroU64::new(id) {
            let _ = self.shares.insert(&mut self.spaces.obj_ram, 7_000_000, crate::bindings::Share { owner_root: 1, owner_virt: 0, len: 4096, peer });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};

    fn kernel() -> Kernel {
        Kernel::with_secret(*b"synt.microkernel.taskstate.0001!synt.microkernel.taskstate.0001!")
    }

    /// The names the registry declares as task-keyed (the plant leaves one out).
    fn registry() -> BTreeSet<&'static str> {
        TASK_KEYED
            .iter()
            .copied()
            .filter(|n| !(cfg!(feature = "plant_f29_registry_omits_stamps") && *n == "KernelO.sc_of"))
            .collect()
    }

    /// **A touched task shows up in EXACTLY the registered collections.** A name cannot be listed without being implemented, nor implemented without being listed.
    #[test]
    fn the_footprint_of_a_touched_task_is_exactly_the_registry() {
        let mut k = kernel();
        #[allow(deprecated)]
        let t = k.spawn();
        k.task_touch_all(t);
        let got: BTreeSet<&str> = k.task_footprint(t).into_iter().collect();
        assert_eq!(got, registry(), "the footprint of the touched task vs the registry");
    }

    /// **THE CENSUS.** A task that touches every task-keyed collection is retired; its id is RE-USED by a new task; the new task inherits nothing. Planted fault `plant_f29_retire_keeps_gate_wait`
    /// (the wait mark of the retired task is kept) -> RED naming the collection.
    #[test]
    fn a_reused_task_id_inherits_nothing() {
        let mut k = kernel();
        #[allow(deprecated)]
        let t = k.spawn();
        k.task_touch_all(t);
        assert_eq!(k.task_footprint(t).len(), TASK_KEYED.len(), "every collection was really touched");
        k.retire_task(t);
        assert_eq!(k.task_footprint(t), Vec::<&str>::new(), "the retired task left state behind");
        // the id is re-used: the next task takes the same id
        k.next_id = t;
        #[allow(deprecated)]
        let t2 = k.spawn();
        assert_eq!(t2, t, "the id was re-used");
        assert_eq!(k.task_footprint(t2), Vec::<&str>::new(), "the new task inherited state from the old one");
    }

    /// **IPC-GATE-STATE-1: the four gate facts are in the task's own row, so a reused id starts with none.** A task holds a reply capability, a transfer list, a call-receive spec and a wait mark; it
    /// retires; the id is re-used; the new task holds none of them (the old entries were kernel maps that `forget_task_state` had to clear one by one).
    #[test]
    fn a_reused_task_id_keeps_no_gate_state() {
        let mut k = kernel();
        #[allow(deprecated)]
        let t = k.spawn();
        let cap = k.cap_authority.mint(ObjKind::Endpoint, t, Rights::WRITE);
        let mut xfer = crate::ipcx::XferList::EMPTY;
        assert!(xfer.push(crate::ipcx::XferCap::new(7, Rights::READ)));
        assert!(k
            .gate_update(t, |g| {
                g.gate_reply = Some(cap);
                g.reply_xfer = xfer;
                g.call_recv = Some((5, 2, 3));
                g.gate_wait = Some(Some(9));
            })
            .is_some());
        assert!(k.gate_of(t).gate_reply.is_some() && k.gate_of(t).call_recv == Some((5, 2, 3)) && k.gate_of(t).gate_wait == Some(Some(9)) && k.gate_of(t).reply_xfer.len() == 1, "the four were held");
        k.retire_task(t);
        assert!(k.gate_update(t, |_| ()).is_none(), "nothing is kept for a retired task");
        k.next_id = t;
        #[allow(deprecated)]
        let t2 = k.spawn();
        assert_eq!(t2, t, "the id was re-used");
        let g = k.gate_of(t2);
        assert!(g.gate_reply.is_none() && g.reply_xfer.is_empty() && g.call_recv.is_none() && g.gate_wait.is_none(), "the new task inherited gate state: {g:?}");
    }

    /// **FILE-GRANTS-STATE-1: the file grants are in the task's own row, so a reused id starts with none.** A task holds grants over two files; it retires; the id is re-used; the new task holds
    /// none (the old map `FsBinding.grants` was keyed by (task, file) and was deliberately never pruned: authority that outlived its task).
    #[test]
    fn a_reused_task_id_keeps_no_file_grants() {
        let mut k = kernel();
        #[allow(deprecated)]
        let t = k.spawn();
        let cap = |f: u64| k.cap_authority.mint(ObjKind::Memory, f, Rights::READ);
        let (c1, c2) = (cap(1), cap(2));
        assert!(k.file_grant_put(t, 1, c1) && k.file_grant_put(t, 2, c2));
        assert!(k.file_grant_of(t, 1).is_some() && k.file_grant_of(t, 2).is_some() && k.file_grant_of(t, 3).is_none(), "the two were held");
        k.retire_task(t);
        assert!(k.file_grant_of(t, 1).is_none() && !k.file_grant_put(t, 1, c1), "nothing is kept for a retired task");
        k.next_id = t;
        #[allow(deprecated)]
        let t2 = k.spawn();
        assert_eq!(t2, t, "the id was re-used");
        assert!(k.file_grant_of(t2, 1).is_none() && k.file_grant_of(t2, 2).is_none(), "the new task inherited a file grant");
    }

    /// Touching and retiring many tasks leaves no entry behind in any task-keyed collection.
    #[test]
    fn retiring_many_tasks_leaves_no_entries() {
        // 64 spawns and retirements: a boot slot is not reused after its task retires (a life count, HEAPROW-INBOX-1c), so this test names a model reserve of 64 (a model/test configuration)
        let mut k = Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.taskstate.0001!synt.microkernel.taskstate.0001!", crate::DEFAULT_MODEL_ARENA_FRAMES, 64);
        for _ in 0..64 {
            #[allow(deprecated)]
            let t = k.spawn();
            k.task_touch_all(t);
            k.retire_task(t);
            assert!(k.task_footprint(t).is_empty());
        }
    }

    // ---------------------------------------------------------------- the source scan

    fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                sources(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }

    /// The `Kernel*.field` of every UNGATED collection-typed field of every struct whose name starts with `Kernel`, and (second) every GATED field of any type: a field whose preceding attribute is
    /// `#[cfg(feature = "fault_injection")]` or `#[cfg(test)]`. Source text, not cfg-aware on purpose: the same answer in every build. PLANT `plant_taskstate_scan_ignores_gate`: the gate is not recognised.
    fn scan_fields(text: &str) -> (Vec<String>, Vec<String>) {
        let mut out = Vec::new();
        let mut gated_out = Vec::new();
        let (mut cur, mut depth): (Option<String>, i32) = (None, 0);
        let mut gate = false;
        for line in text.lines() {
            let t = line.trim_start();
            if cur.is_none() {
                let rest = t.strip_prefix("pub(crate) ").or_else(|| t.strip_prefix("pub ")).unwrap_or(t);
                if let Some(r) = rest.strip_prefix("struct Kernel") {
                    let name: String = format!("Kernel{}", r.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>());
                    if t.contains('{') {
                        cur = Some(name);
                        depth = 1;
                        gate = false;
                    }
                }
                continue;
            }
            depth += t.matches('{').count() as i32 - t.matches('}').count() as i32;
            if depth <= 0 {
                cur = None;
                continue;
            }
            if t.starts_with("//") {
                continue;
            }
            if t.starts_with("#[") {
                if !cfg!(feature = "plant_taskstate_scan_ignores_gate") && (t.starts_with("#[cfg(feature = \"fault_injection\")]") || t.starts_with("#[cfg(test)]")) {
                    gate = true;
                }
                continue;
            }
            let f = t.strip_prefix("pub(crate) ").or_else(|| t.strip_prefix("pub ")).unwrap_or(t);
            let field = f.split_once(": ");
            let was_gated = gate;
            gate = false;
            let Some((name, ty)) = field else { continue };
            if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let full = format!("{}.{name}", cur.clone().unwrap_or_default());
            if was_gated {
                gated_out.push(full);
                continue;
            }
            let collection = ["Map", "Set", "Deque", "Vec<", "BTab", "Tab", "Stack", "List", "Table", "Store", "BoundedIdx"].iter().any(|k| ty.contains(k)) || (ty.starts_with('[') && ty.contains(';'));
            if collection {
                out.push(full);
            }
        }
        (out, gated_out)
    }

    /// The ungated collections of `text` (kept for the scan's self-test).
    fn collection_fields(text: &str) -> Vec<String> {
        scan_fields(text).0
    }

    /// What is wrong between the gated fields found and the TEST_ONLY names listed: a gated field in no entry, and an entry whose field is not gated (or no longer exists).
    fn gate_problems(gated: &BTreeSet<String>, listed: &BTreeSet<String>) -> Vec<String> {
        let mut v: Vec<String> = gated.difference(listed).map(|n| format!("gated field {n} is in no TEST_ONLY entry")).collect();
        v.extend(listed.difference(gated).map(|n| format!("TEST_ONLY entry {n} names a field that lacks the gate (or no longer exists)")));
        v
    }

    fn classified() -> BTreeSet<String> {
        let mut s: BTreeSet<String> = registry().iter().map(|n| n.to_string()).collect();
        s.extend(COVERED_ELSEWHERE.iter().map(|(n, _)| n.to_string()));
        s.extend(NOT_TASK_KEYED.iter().map(|(n, _)| n.to_string()));
        s
    }

    /// **A collection added without a decision turns this RED.** Every collection-typed field of every `Kernel*` struct is in exactly one of the three lists, and every listed name still exists.
    /// Planted fault `plant_f29_registry_omits_stamps` (one collection is left out of the registry) -> RED naming it.
    #[test]
    fn every_collection_of_the_kernel_is_classified() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut files = Vec::new();
        sources(&root, &mut files);
        let mut found: BTreeSet<String> = BTreeSet::new();
        let mut gated: BTreeSet<String> = BTreeSet::new();
        for f in &files {
            let (c, g) = scan_fields(&std::fs::read_to_string(f).expect("readable source"));
            found.extend(c);
            gated.extend(g);
        }
        assert!(found.len() > 25, "the scan really found the kernel collections: {found:?}");
        // the three lists only: `known` deliberately excludes TEST_ONLY (gated fields are matched against TEST_ONLY by `gate_problems`, below), so a gated field is never reported stale here
        let known = classified();
        let unclassified: Vec<&String> = found.difference(&known).collect();
        let stale: Vec<&String> = known.difference(&found).collect();
        assert!(unclassified.is_empty(), "collections in no list (decide: task-keyed and cleared, covered elsewhere, or not task-keyed): {unclassified:?}");
        assert!(stale.is_empty(), "listed names that no longer exist: {stale:?}");
        // the gated (test-only) fields: every one in TEST_ONLY, every entry gated, and none of them in the other lists
        let listed: BTreeSet<String> = TEST_ONLY.iter().map(|(n, _)| n.to_string()).collect();
        let problems = gate_problems(&gated, &listed);
        assert!(problems.is_empty(), "test-only fields: {problems:?}");
        assert!(listed.iter().all(|n| !known.contains(n)), "a TEST_ONLY name is also in another list");
        // and each name is in exactly one list
        let mut seen = BTreeSet::new();
        for n in TASK_KEYED.iter().copied().chain(COVERED_ELSEWHERE.iter().map(|(n, _)| *n)).chain(NOT_TASK_KEYED.iter().map(|(n, _)| *n)) {
            assert!(seen.insert(n), "{n} is in two lists");
        }
    }

    /// **The gate scan can fail** (and TEST_ONLY with it): a gated collection field of a fixture is found as gated (not as an ungated collection), an unlisted one is convicted by name, and an entry whose field
    /// lacks the gate is convicted. Planted `plant_taskstate_scan_ignores_gate` (the scan does not recognise the gate) -> this goes RED, and so does the main test (its entries find no gate).
    #[test]
    fn an_unlisted_gated_field_and_an_entry_without_a_gate_are_both_convicted_by_name() {
        let src = "pub(crate) struct KernelZ {\n    #[cfg(feature = \"fault_injection\")]\n    pub(crate) hook: Vec<u64>,\n    #[cfg(test)]\n    seen: u32,\n    plain: Vec<u64>,\n    flag: bool,\n}\n";
        let (cols, gated) = scan_fields(src);
        assert_eq!(cols, vec!["KernelZ.plain".to_string()], "the gated Vec is not an ungated collection");
        assert_eq!(gated, vec!["KernelZ.hook".to_string(), "KernelZ.seen".to_string()], "both gated fields are found, whatever their type");
        let gated: BTreeSet<String> = gated.into_iter().collect();
        // an unlisted gated field is convicted by name
        let none: BTreeSet<String> = BTreeSet::new();
        let p = gate_problems(&gated, &none);
        assert!(p.iter().any(|m| m.contains("KernelZ.hook")) && p.iter().any(|m| m.contains("KernelZ.seen")), "{p:?}");
        // an entry whose field lacks the gate is convicted
        let wrong: BTreeSet<String> = ["KernelZ.hook".to_string(), "KernelZ.seen".to_string(), "KernelZ.plain".to_string()].into_iter().collect();
        let p = gate_problems(&gated, &wrong);
        assert_eq!(p.len(), 1);
        assert!(p[0].contains("KernelZ.plain") && p[0].contains("lacks the gate"), "{p:?}");
        // and the exact listing is clean
        assert!(gate_problems(&gated, &gated).is_empty());
    }

    /// The scan itself can fail: a hostile fixture with an unclassified collection is found.
    #[test]
    fn the_scan_finds_a_hostile_field() {
        let hostile = "pub(crate) struct KernelZ {\n    pub(crate) by_task: BTreeMap<u64, u64>,\n    flag: bool,\n}\n";
        assert_eq!(collection_fields(hostile), vec!["KernelZ.by_task".to_string()]);
        assert!(!classified().contains("KernelZ.by_task"));
    }
}
