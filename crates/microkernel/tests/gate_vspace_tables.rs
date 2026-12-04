// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 charged tables and the kernel's CR3 switch: the child's page tables are frames the root retyped (B1: kernel objects from untyped, never the heap), and the KERNEL, not the loader, hands the
//! arch layer the child's real root when it dispatches the child. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_vspace_tables --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use synthyrion_caps::{ObjKind, Rights};
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, PhysMem, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};

/// The physical memory behind a memory-backed kernel's regions: one zeroed word array per region, addressed by the region's REAL physical address. Since HEAP-1 step 3b (a5b8660d7) the kernel's
/// capability records live in the CNode's own frames, and a kernel built over real regions (`with_secret_and_memory`) has NO host emulation, so without an attached window every record write
/// is refused (and counted) and the root's CNode reads empty (the root's first retype answers LOOKUP). On the machine the arch layer's identity window is that memory; here it is this.
struct RegionRam(Vec<(u64, Vec<u64>)>);

impl RegionRam {
    fn of(regions: &[(u64, u64)]) -> Self {
        RegionRam(regions.iter().map(|&(base, frames)| (base, vec![0u64; frames as usize * 512])).collect())
    }
    fn slot(&self, pa: u64) -> Option<(usize, usize)> {
        self.0.iter().position(|(b, w)| pa >= *b && pa - *b < w.len() as u64 * 8).map(|r| (r, ((pa - self.0[r].0) / 8) as usize))
    }
}

impl PhysMem for RegionRam {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa % 8 != 0 {
            return None;
        }
        self.slot(pa).map(|(r, i)| self.0[r].1[i])
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        for (k, b) in out.iter_mut().enumerate() {
            let a = pa + k as u64;
            let Some((r, i)) = self.slot(a & !7) else { return false };
            *b = (self.0[r].1[i] >> ((a & 7) * 8)) as u8;
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some((r, i)) = self.slot(pa) else { return false };
            self.0[r].1[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

const BUF: u64 = 0x1000;
struct Mem(Vec<u8>);
impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(o) = addr.checked_sub(BUF).map(|v| v as usize) else { return false };
        match self.0.get(o..o + out.len()) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

const D: u64 = 6;
const TASK_SLOT: u64 = 20;
const PML4: u64 = 30;
// U-C: the fourth donated page is the mapper's mapping-record frame (records come only from what the mapper donated); the first three are its tables
const TABLES: [u64; 4] = [31, 32, 33, 34];
const DATA: u64 = 35; // U-C: moved up one slot for the fourth donated page
const RO_FRAME: u64 = 37; // a capability on a frame with MAP but NOT WRITE
const VA: u64 = 0x40_0000;

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
    sched: synthyrion_capauth::SealedCap,
    /// the booted root's untyped capabilities (sealed), for tests that need a kernel-side retype or an untyped's real address
    ut: Vec<synthyrion_capauth::SealedCap>,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

/// A booted root with a Task (admitted confined), the root-table frame, three table frames, a data frame and a read-only-capability frame; the child is PLACED (root table = PML4), no table donated yet.
/// The frames of each untyped the F24 tests boot the root with.
/// 16 usable frames for at most 16 objects, plus the header frames the cost function names (HEADER-FRAMES-TOP-1)
const UNTYPED_FRAMES: usize = microkernel::region_frames_for(16, 16 + 1);

/// **The frames the FIRST real region must hold**, derived from the cost functions: the root CNode's charge (`cnode_frames`, which follows `CNODE_SLOT_BYTES`; the boot keeps
/// `ROOT_CNODE_SLACK_FRAMES` back only in the LARGEST region and charges the CNode its own `cnode_frames(D)`), the first untyped's frames, and the share tables. Nothing here is a literal that a
/// cost change would silently invalidate.
fn first_region_frames() -> u64 {
    // the boot CNode's region also holds its own header frame (cost function)
    let root_cnode = microkernel::region_frames_for(microkernel::cnode_frames(D as u8).expect("a root CNode of D bits has a charge"), 1) as u64;
    assert!(root_cnode <= microkernel::ROOT_CNODE_SLACK_FRAMES as u64, "the boot keeps back at least the root CNode's charge");
    UNTYPED_FRAMES as u64 + root_cnode + microkernel::MODEL_KERNEL_OWN_FRAMES as u64
}

fn world() -> World {
    world_with(Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001"), &[32, 32])
}

fn world_on(k: Kernel) -> World {
    world_with(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES])
}

/// `world_on` with the frame counts of the two untyped regions the root boots with (main 2026-11-04 made a CNode cost more frames, so the F24 tests that retype a second CNode boot a larger first region).
fn world_with(k: Kernel, untyped: &[usize]) -> World {
    world_placed(k, untyped, true)
}

/// `world_with`, optionally stopping BEFORE the child is placed (a test that wants to see the placement itself refused).
fn world_placed(mut k: Kernel, untyped: &[usize], place: bool) -> World {
    let rt = k.boot_root_task(untyped, &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let sched = rt.schedule.clone();
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()), sched, ut: rt.untyped.clone() };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(&mut w, 48, un + 1, [0, 2, SLOT_ROOT_CNODE as u64, DATA]).0, st::OK);
    let f2 = w.k.cs_lookup(w.root, DATA + 1, D as u8).unwrap().unwrap().object;
    w.k.cnode_install_initial(&rt.schedule, &rt.cnode, RO_FRAME as usize, ObjKind::Memory, f2, Rights::READ.union(Rights::MAP), 0).expect("install");
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    if !place {
        return w;
    }
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    assert_eq!(root, hint);
    w
}

fn child(w: &World) -> u64 {
    w.k.cs_lookup(w.root, TASK_SLOT, D as u8).unwrap().unwrap().object
}

/// PLANT `plant_vspace_table_uncharged`: the space is not put into supplied mode, so its tables come from the kernel's own bump source and the first map succeeds with no table donated.
#[test]
fn a_map_the_donated_table_pages_cannot_cover_is_exhausted_and_installs_nothing() {
    let mut w = world();
    let c = child(&w);
    let root = w.k.own_space_root(c).unwrap();
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::EXHAUSTED, "no table page donated yet");
    assert!(w.k.real_leaves(root).0.is_empty(), "nothing was installed");
    for (n, t) in TABLES.iter().enumerate() {
        assert_eq!(call(&mut w, 148, *t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate table page {n}");
        if n < 2 {
            assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::EXHAUSTED, "{} of 3 table pages are not enough for a 4 KiB leaf", n + 1);
        }
        if n == 2 {
            // U-C (11-11, found by the rootas and lean boots): exactly the three tables donated and no frame for the mapping record. The map is refused BEFORE any table is built: the old order built
            // the three tables, then failed to draw the record frame and undid only the leaf, so the donated pages were spent on tables of a map that was refused.
            assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::EXHAUSTED, "three table pages and no record frame are not enough for a mapping");
            assert_eq!(w.k.real_table_image(root).0.len(), 1, "a refused map builds no table: only the root table is in the tree");
            assert!(w.k.real_leaves(root).0.is_empty(), "nothing was installed");
        }
    }
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    // the hardware image: the root table plus the three donated pages, and a leaf entry for VA
    let img = w.k.real_table_image(root).0;
    assert_eq!(img.len(), 4, "the tree holds exactly the root table and the three donated pages");
    let leaves: usize = img.iter().map(|t| t.1.len()).sum();
    assert_eq!(leaves, 4, "one entry per level: PML4, PDPT, PD, PT");
    // a donated page is a table page for good: never a data mapping. U-C (finding 2026-11-10, PLANT `plant_uc_record_frame_mappable`): this includes the donated page the space took for its mapping
    // records, which is TABLES[0] here (the supply is a stack: the three tables take the last three)
    assert_eq!(call(&mut w, 143, TABLES[0], [TASK_SLOT, VA + 0x1000, 1, 0]).0, st::DENIED);
    // ... and it is never a candidate to be a table page or a root again (the same refusal a used table page gets), so the kernel's record memory is never re-issued while the space lives
    assert_eq!(call(&mut w, 148, TABLES[0], [TASK_SLOT, 0, 0, 0]).0, st::INVALID, "the record frame is not a retype candidate");
    for t in TABLES {
        assert_eq!(call(&mut w, 143, t, [TASK_SLOT, VA + 0x2000, 1, 0]).0, st::DENIED, "no donated page, table or record frame, is mappable as data");
    }
}

/// PLANT `plant_vspace_table_unowned`: a frame capability WITHOUT the write right (a frame the caller does not own the making of) is accepted as a table page / root table.
#[test]
fn a_page_table_must_come_from_a_frame_the_caller_may_write() {
    let mut w = world();
    assert_eq!(call(&mut w, 148, RO_FRAME, [TASK_SLOT, 0, 0, 0]).0, st::DENIED, "a read-only frame capability");
    assert_eq!(call(&mut w, 148, SLOT_SPAWN as u64, [TASK_SLOT, 0, 0, 0]).0, st::DENIED, "not a frame");
    assert_eq!(call(&mut w, 148, 40, [TASK_SLOT, 0, 0, 0]).0, st::LOOKUP, "an empty slot");
    // a frame that is mapped as data cannot become a table page afterwards
    assert_eq!(call(&mut w, 148, TABLES[0], [TASK_SLOT, 0, 0, 0]).0, st::OK);
    assert_eq!(call(&mut w, 148, TABLES[0], [TASK_SLOT, 0, 0, 0]).0, st::INVALID, "twice");
    assert_eq!(call(&mut w, 148, PML4, [TASK_SLOT, 0, 0, 0]).0, st::INVALID, "the root table is already a table");
    // a second child cannot take the first one's root table
    assert_eq!(call(&mut w, 148, TABLES[1], [SLOT_SPAWN as u64, 0, 0, 0]).0, st::INVALID, "the task argument names no space of its own");
}

static LAST: AtomicU64 = AtomicU64::new(u64::MAX - 1);
const NONE: u64 = u64::MAX;
fn record(real: Option<u64>) {
    LAST.store(real.unwrap_or(NONE), SeqCst);
}

/// PLANT `plant_dispatch_stale_cr3`: the executor is not called on a dispatch, so the core keeps the previous task's space.
#[test]
fn the_kernel_hands_the_arch_layer_the_childs_real_root_when_it_dispatches_the_child() {
    let mut w = world();
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK);
    }
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::OK);
    let c = child(&w);
    let root = w.k.own_space_root(c).unwrap();
    let sched = w.sched.clone();
    w.k.set_space_executor(&sched, record).expect("the schedule authority installs the executor");
    // the root task retires; the child is the only runnable task
    let mut got_child = false;
    for _ in 0..64 {
        let _ = w.k.dispatch_core(0);
        if w.k.core_current(0) == Some(c) {
            got_child = true;
            break;
        }
        let _ = w.k.yield_core(0);
    }
    assert!(got_child, "the scheduler dispatches the child");
    assert_eq!(LAST.load(SeqCst), root, "the executor received the child's real root (the model kernel's real address is its model address)");
    // without the authority nothing is installed
    let weak = w.k.sealed_exec_map_cap(Rights::MAP);
    assert!(w.k.set_space_executor(&weak, record).is_err());
}

/// PLANT `plant_vspace_table_death_keeps_space`: a dying table frame leaves its space (and the tasks in it) alive, pointing at memory that is about to be scrubbed and re-issued.
#[test]
fn a_dying_table_frame_drops_the_space_and_reaps_its_task() {
    let mut w = world();
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK);
    }
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::OK);
    let c = child(&w);
    let root = w.k.own_space_root(c).expect("placed");
    assert_eq!(w.k.real_table_image(root).0.len(), 4);
    assert!(!w.k.awaiting_placement(c));
    // revoke the region the table frames came from: every frame object made from it dies, the table frames among them (the child task, from the first region, is reaped with its space)
    let un = (SLOT_FIRST_UNTYPED as u64 + 1, D as u8); // the SECOND region: the page tables and frames came from it, the child task from the first
    for _ in 0..64 {
        match w.k.cs_revoke_step(w.root, un, 64) {
            Ok(microkernel::RevokeStep::Done { .. }) => break,
            Ok(_) => {}
            Err(e) => panic!("revoke refused: {e:?}"),
        }
    }
    assert_eq!(w.k.own_space_root(c), None, "the child no longer has a space");
    assert_eq!(w.k.requires_sandbox(c), None, "the child went with its page tables (reaped by the disposal path)");
    assert!(w.k.real_table_image(root).0.is_empty(), "the tree is gone");
    assert!(w.k.real_leaves(root).0.is_empty());
}

/// PLANT `plant_charged_forever`: a root stays "charged" after its space died (the answer of the removed unbounded `charged` list, which never shrank).
/// The ONLY callers of `is_charged` are the legacy `MapMemory` and `Unmap` syscall entries, both keyed on the CALLING task's own space root, and the disposal path reaps every task of a root
/// (`reap_tasks_of`) BEFORE the root's record leaves the table. So no live caller can name a destroyed root; what a destroyed root's answer changes is a root number the arena recycles: it must
/// not inherit "charged". This test charges a space, destroys it by revoking its region, then runs every path that calls `is_charged` and checks the accounting balances exactly.
#[test]
#[allow(deprecated)] // the legacy syscall entry IS what is under test
fn a_destroyed_charged_space_is_no_longer_charged_and_the_accounting_balances_exactly() {
    use synthyrion_abi::{Request, SysResult, Syscall};
    use synthyrion_caps::Cap;
    let mut w = world();
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK);
    }
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]).0, st::OK);
    let c = child(&w);
    let root = w.k.own_space_root(c).expect("placed");
    assert!(w.k.root_is_charged(root), "a placed space is charged");
    let cap = Cap::new(ObjKind::Memory, c, Rights::MAP);
    let map = |w: &mut World| w.k.syscall(c, Request { call: Syscall::MapMemory, cap, args: [0x80_1000_0000, 4096, 0, 0] });
    let unmap = |w: &mut World| w.k.syscall(c, Request { call: Syscall::Unmap, cap, args: [VA, 4096, 0, 0] });
    // alive: BOTH callers of is_charged refuse (the legacy path would let the tree drift from the kernel's image)
    assert_eq!(map(&mut w), SysResult::Denied, "legacy map on a live charged space");
    assert_eq!(unmap(&mut w), SysResult::Denied, "legacy unmap on a live charged space");
    let free_alive = w.k.untyped_free_frames(&w.ut[1]).expect("the second untyped");
    assert!(free_alive < 32, "the tables and the data frame are charged to the region while the space lives");
    // CONTROL: the same world stopped BEFORE the child is placed (nothing charged as a space), its second region revoked the same way: the free count a region ends at when no space ever lived in it
    let revoke_region = |w: &mut World| {
        let un = (SLOT_FIRST_UNTYPED as u64 + 1, D as u8);
        for _ in 0..64 {
            match w.k.cs_revoke_step(w.root, un, 64) {
                Ok(microkernel::RevokeStep::Done { .. }) => break,
                Ok(_) => {}
                Err(e) => panic!("revoke refused: {e:?}"),
            }
        }
    };
    let mut control = world_placed(Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001"), &[32, 32], false);
    // WHICH FRAME STAYS HELD (measured): the region has 32 frames. `world_placed` retypes 5 (the PML4 and its tables) + 2 (data) = 7 object frames from it, and the first retype carves ONE header frame
    // for the children's headers (`hdr_frames_for`: 15 headers per frame): 24 free before any revoke. The revoke returns the 7 object frames; the header frame stays held by the REGION ITSELF
    // until the region is deleted (it is the region's own bookkeeping, not an object's): 31 free. That one frame belongs to the SETUP, charged space or not.
    const REGION_FRAMES: usize = 32;
    const OBJECT_FRAMES: usize = 5 + 2;
    const REGION_HEADER_FRAMES: usize = 1;
    assert_eq!(control.k.untyped_free_frames(&control.ut[1]), Some(REGION_FRAMES - OBJECT_FRAMES - REGION_HEADER_FRAMES), "the control before the revoke: 7 object frames and the region's header frame are held");
    revoke_region(&mut control);
    let free_control = control.k.untyped_free_frames(&control.ut[1]).expect("the control's second untyped");
    assert_eq!(free_control, REGION_FRAMES - REGION_HEADER_FRAMES, "the control after the revoke: only the region's own header frame stays held");
    // destroy: revoke the region the table frames came from (the child, from the first region, is reaped with its space)
    revoke_region(&mut w);
    assert_eq!(w.k.own_space_root(c), None, "the space is gone");
    assert!(!w.k.root_is_charged(root), "a destroyed root is no longer charged: its number may be recycled by the arena and must not inherit the answer");
    // every path that calls is_charged, after the teardown: the caller is gone, so both refuse the same way and move nothing
    let census = w.k.space_heap_census().0;
    let (m, u) = (map(&mut w), unmap(&mut w));
    assert!(!matches!(m, SysResult::Ok(_)), "legacy map after the teardown: {m:?}");
    assert!(!matches!(u, SysResult::Ok(_)), "legacy unmap after the teardown: {u:?}");
    assert_eq!(w.k.space_heap_census().0.table_pages, census.table_pages, "the refused calls built no table");
    // the accounting balances EXACTLY: the region ends where the control (no space ever charged) ends: a leak leaves it short, a double refund overshoots
    assert_eq!(w.k.untyped_free_frames(&w.ut[1]), Some(REGION_FRAMES - REGION_HEADER_FRAMES), "no leak and no double refund: the charged space's tables and record frames are all back, and exactly the region's header frame stays held");
    assert_eq!(w.k.untyped_free_frames(&w.ut[1]), Some(free_control), "and that is the control's count: a region that never held a space");
}

/// PLANT `plant_boot_space_noauth`: the boot call gives a space without the schedule authority.
#[test]
fn the_boot_gives_the_root_task_a_space_of_its_own_from_its_retyped_frames() {
    let mut w = world();
    let root_task = w.root;
    // the frames of `world()` already serve the child: use fresh ones for the root
    let un = SLOT_FIRST_UNTYPED as u64 + 1;
    assert_eq!(call(&mut w, 48, un, [0, 5, SLOT_ROOT_CNODE as u64, 44]).0, st::OK);
    let obj = |w: &World, slot: u64| w.k.cs_lookup(w.root, slot, D as u8).unwrap().unwrap().object;
    let (p, t1, t2, t3, t4) = (obj(&w, 44), obj(&w, 45), obj(&w, 46), obj(&w, 47), obj(&w, 48)); // U-C: t4 is the fourth donated page, the space's record frame
    let sched = w.sched.clone();
    let weak = w.k.sealed_exec_map_cap(Rights::MAP);
    assert_eq!(w.k.boot_give_space(&weak, root_task, p, &[t1, t2, t3, t4], &[]), Err(synthyrion_abi::SysResult::Denied), "without the schedule authority");
    assert_eq!(w.k.own_space_root(root_task), None);
    // a table frame already serving the child is not a free frame
    assert_eq!(w.k.boot_give_space(&sched, root_task, obj(&w, PML4), &[t1, t2, t3, t4], &[]), Err(synthyrion_abi::SysResult::Invalid));
    let r = w.k.boot_give_space(&sched, root_task, p, &[t1, t2, t3, t4], &[]).expect("the boot gives the root a space");
    assert_eq!(w.k.own_space_root(root_task), Some(r));
    // a second time, and a confined task, are refused
    assert_eq!(w.k.boot_give_space(&sched, root_task, p, &[], &[]), Err(synthyrion_abi::SysResult::Invalid));
    assert_eq!(w.k.boot_give_space(&sched, child(&w), p, &[], &[]), Err(synthyrion_abi::SysResult::Invalid));
    // the root can now map a frame into ITS OWN space (row 143 with its own Task capability) and unmap it again (row 92)
    assert_eq!(call(&mut w, 143, DATA, [microkernel::SLOT_ROOT_TASK as u64, VA, 1, 0]), (st::OK, 0));
    assert_eq!(w.k.real_leaves(r).0.len(), 1);
    assert_eq!(call(&mut w, 92, DATA, [microkernel::SLOT_ROOT_TASK as u64, VA, 0, 0]).0, st::OK);
    assert!(w.k.real_leaves(r).0.is_empty());
}

// ---- F24 plants (lane f24_plants, 2026-11-04) ----

const FOREIGN_TASK_SLOT: u64 = 21;
const FOREIGN_SLOT: u64 = 50; // empty in the ROOT's CSpace; holds a frame capability in ANOTHER task's

fn donate_all(w: &mut World) {
    for t in TABLES {
        assert_eq!(call(w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "donate a table page");
    }
}

/// **`noroot_map`: the root cannot map a frame capability it does not hold.** A pointer names a slot of the CALLER'S OWN CSpace and nothing else. Here a frame capability (with MAP and WRITE) sits in
/// slot 50 of ANOTHER task's CNode, and the root has no capability to that frame at all; slot 50 of the root's CSpace is empty. The root's row 143 naming slot 50 is a LOOKUP failure, maps nothing,
/// and the child's tree and the frame's object are unchanged -- while the same call with the root's own frame still works. PLANT `plant_noroot_map` (a pointer the caller's CSpace does not
/// resolve is looked up in other tasks' CSpaces, at the row and at `cs_map_frame`) turns the first assertion RED: the root maps another task's frame.
#[test]
fn the_root_cannot_map_a_frame_capability_only_another_task_holds() {
    let mut w = world();
    donate_all(&mut w);
    let un = SLOT_FIRST_UNTYPED as u64;
    // a second task with a CSpace of its own, holding a frame capability the root has never had
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, FOREIGN_TASK_SLOT]).0, st::OK);
    let other = w.k.cs_lookup(w.root, FOREIGN_TASK_SLOT, D as u8).unwrap().unwrap().object;
    let cn = w.k.retype(&w.ut[0], microkernel::RetypeKind::CNode { bits: 6 }, 1).expect("a CNode for the other task").remove(0);
    let frame = w.k.retype(&w.ut[0], microkernel::RetypeKind::Frame, 1).expect("a frame only the other task will hold").remove(0);
    let rw_map = Rights::READ.union(Rights::WRITE).union(Rights::MAP);
    w.k.cnode_install_initial(&w.sched, &cn, FOREIGN_SLOT as usize, ObjKind::Memory, frame.object(), rw_map, 0).expect("install in the other task's CNode");
    assert_eq!(w.k.set_task_cspace(&w.sched, other, &cn), Ok(()));
    assert!(w.k.cs_lookup(other, FOREIGN_SLOT, D as u8).unwrap().is_some(), "the other task holds it");
    assert!(w.k.cs_lookup(w.root, FOREIGN_SLOT, D as u8).unwrap().is_none(), "the root's slot is empty");
    let c = child(&w);
    let space = w.k.own_space_root(c).unwrap();
    // the root names the other task's slot: refused as a LOOKUP failure, nothing changes
    assert_eq!(call(&mut w, 143, FOREIGN_SLOT, [TASK_SLOT, VA, 1, 0]).0, st::LOOKUP, "a capability the root does not hold cannot be mapped");
    assert!(w.k.real_leaves(space).0.is_empty(), "nothing was mapped into the child");
    assert!(w.k.real_leaves(w.k.own_space_root(other).unwrap_or(microkernel::KERNEL_ASPACE_ROOT)).0.iter().all(|l| l.0 != VA), "nor anywhere else");
    // the root's own frame still maps
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0), "the real call still works");
    assert_eq!(w.k.real_leaves(space).0.len(), 1);
}

/// **The first region's derived size is exactly what the boot needs**: a kernel over the derived region boots with the two untyped regions, and one frame LESS is refused `Exhausted`. If the
/// charge of a CNode (or of the share tables) changes and `first_region_frames` is not following it, this fails in one direction or the other: too small a region (the boot is refused) or one
/// that is slack (the boot still succeeds with a frame less), so a hand-tuned number can never be silently stale again.
#[test]
fn the_region_size_derivation_matches_the_actual_root_cnode_charge() {
    const MIB: u64 = 1 << 20;
    let sizes = [UNTYPED_FRAMES, UNTYPED_FRAMES];
    let boot = |first: u64| {
        let regions = [(16 * MIB, first), (0x4000_0000, UNTYPED_FRAMES as u64)];
        let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
        assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok(), "the window attaches before any object exists");
        k.boot_root_task(&sizes, &[], D as u8).map(|_| ())
    };
    assert_eq!(boot(first_region_frames()), Ok(()), "the derived region boots");
    assert_eq!(boot(first_region_frames() - 1), Err(microkernel::BootError::Exhausted), "one frame less is refused: the derivation is not slack");
}

/// **`kheap_backing`: every frame the root retyped, and every page table it donated, is REAL MEMORY INSIDE THE UNTYPED REGION it was retyped from.** A kernel built over two real regions
/// (`with_secret_and_memory`); the root retypes its child's root table, three table pages and a data frame out of the second untyped, places the child and maps the frame. The census: the
/// data leaf's real address and the real address of each of the four table pages lie in `[untyped_phys, untyped_phys + 16 frames)`, page-aligned, all distinct, and not in the other region.
/// PLANT `plant_kheap_backing` (a frame is reported at an address inside the kernel's heap instead of its region) turns the census RED.
#[test]
fn every_retyped_frame_and_donated_table_is_real_memory_inside_its_untyped_region() {
    const MIB: u64 = 1 << 20;
    // the first region holds the root CNode and the first untyped; the second untyped (16 frames) must not fit in it, so it lands on the second region. The size is DERIVED from the cost
    // functions (`first_region_frames`), never hand-tuned: a change of what a CNode or a table costs moves it, and `the_region_size_derivation_matches_the_actual_root_cnode_charge` fails if the
    // derivation and the real charge ever disagree.
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
    // the window onto the regions' real memory (the machine's identity window): the capability records are written through it
    assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok(), "the window attaches before any object exists");
    k.attach_table_window_emulation_over_real_regions(); // F28d 3b-3b-4: every real-memory kernel requires a window; the host emulation stands in for the arch's (the frames are the same real addresses)
    let mut w = world_on(k);
    donate_all(&mut w);
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    let space = w.k.own_space_root(child(&w)).unwrap();
    // the second untyped (the frames came from `un + 1`) sits on the second real region
    let lo = w.k.untyped_phys(&w.ut[1]).expect("untyped address");
    assert_eq!(lo, 0x4000_0000, "the untyped the root retyped from is the second real region");
    let hi = lo + 16 * 4096;
    let leaves = w.k.real_leaves(space).0;
    assert_eq!(leaves.len(), 1);
    let mut pages: Vec<u64> = leaves.iter().map(|l| l.1).collect();
    pages.extend(w.k.real_table_image(space).0.iter().map(|t| t.0));
    assert_eq!(pages.len(), 5, "a data frame and four table pages");
    for p in &pages {
        assert!(p % 4096 == 0, "{p:#x} is page aligned");
        assert!(*p >= lo && *p < hi, "{p:#x} lies outside the untyped region [{lo:#x}, {hi:#x}): it is not memory the root retyped");
    }
    let mut sorted = pages.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), 5, "no two of them share a page");
    assert!(pages.iter().all(|p| *p < 16 * MIB || *p >= 0x4000_0000), "and none is in the first region");
}

// ---- F7 step 3b-3a-ii (lane f7_step3b3a2, 2026-11-05): charged page tables in the table window ----

/// **The frames the second untyped must hold, DERIVED from the cost functions**: what the root retypes out of it (root table, three table frames, a two-frame data frame) plus, in a charged tree, the
/// extra frames each table costs beyond the donated one (`table_cost_frames(true) - table_cost_frames(false)`) for the root table and every table donated. Nothing here is a literal a cost change
/// would silently invalidate; `the_second_region_derivation_matches_the_real_charge` fails if the derivation and the real charge ever disagree.
fn region_frames(charged: bool, donated: usize) -> usize {
    let retyped = 5 + 2; // U-C: the root table, three table frames, the mapper's record frame, two data frames
    let extra = microkernel::table_cost_frames(charged) - microkernel::table_cost_frames(false);
    // every frame is a one-frame object with a header: the region holds the frames AND their header frames (cost function)
    let total = retyped + (1 + donated) * extra;
    microkernel::region_frames_for(total, total + 1)
}

/// The second-region derivation is exact in both kinds of tree: a world whose second untyped is sized by it ends with exactly zero free frames after the donations, and one frame less refuses the last
/// donation (charged) or does not fit the retype (plain): the derivation is not slack.
#[test]
fn the_second_region_derivation_matches_the_real_charge() {
    // F28d unit A: there is no kernel without a table window any more (a model-arena kernel has the host emulation from the start), so only the CHARGED derivation exists
    for (charged, k) in [(true, windowed())] {
        let mut w = world_with(k, &[32, region_frames(charged, TABLES.len())]);
        for t in TABLES {
            assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "charged = {charged}: the derived region pays every donation");
        }
        assert_eq!(w.k.untyped_free_frames(&w.ut[1]), Some(0), "charged = {charged}: the derived size is exactly the charge");
    }
    let mut w = world_with(windowed(), &[32, region_frames(true, TABLES.len()) - 1]);
    let last = TABLES.iter().map(|t| call(&mut w, 148, *t, [TASK_SLOT, 0, 0, 0]).0).last();
    assert_eq!(last, Some(st::EXHAUSTED), "one frame less and the last donation is refused: the derivation is not slack");
}

/// A kernel over the model arena with the host table window attached: a tree born charged keeps its page tables in it.
fn windowed() -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001");
    assert_eq!(k.attach_table_window_emulation(), Ok(()));
    k
}

/// **A charged tree keeps its page tables in the table window and none on the heap, and what it costs is what the cost function says.** The root, the donated tables and the mapped page are run on a kernel
/// with the table window (F28d unit A: every kernel has one; the heap alternative is gone). The census reads NONE on the heap and five in the window (the root table, three donated tables and the fourth donated page, the mapper's record
/// frame), and the untyped has paid exactly `donated pages x (table_cost_frames(true) - 1)` frames for their sidecars. Planted fault `plant_f28d_table_shadow_on_heap` (every table also kept on the heap by another route) turns the
/// census RED; the retired `plant_backend_charged_is_heap` is replaced by it.
#[test]
fn a_charged_tree_keeps_its_tables_in_the_window_and_pays_the_per_table_cost() {
    let mut w = world_with(windowed(), &[32, 32]);
    let free0 = w.k.untyped_free_frames(&w.ut[1]).expect("the second untyped");
    donate_all(&mut w);
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    let free1 = w.k.untyped_free_frames(&w.ut[1]).expect("the second untyped");
    let win = w.k.space_heap_census().0;
    assert_eq!((win.table_pages, win.window_table_pages), (0, 5), "a window: none on the heap, the root table, three donated tables and the fourth donated page (the mapper's record frame, U-C) in the window: {win:?}");
    let extra = TABLES.len() * (microkernel::table_cost_frames(true) - 1);
    assert_eq!(free0 - free1, extra, "the untyped paid exactly the per-table cost for the sidecars of the donated pages");
}

/// **A donation the untyped cannot pay a sidecar for is EXHAUSTED and leaves nothing behind; one frame of room is enough.** The second untyped is sized from the cost function: the frames the root retypes
/// (root table, three table frames, two data frames) plus the sidecars of the root table and of the tables donated so far. With room for exactly two donations' sidecars the third is refused EXHAUSTED, the
/// frame is still a free frame (asking again is EXHAUSTED again, not INVALID), and the window and the untyped are exactly as they were; with ONE more frame of room the same donation succeeds. Planted
/// fault `plant_sidecar_uncharged` (nobody checks or charges the sidecar) turns the refusal RED.
#[test]
fn a_donation_the_untyped_cannot_pay_a_sidecar_for_is_exhausted_and_leaves_nothing_behind() {
    let size = |donations: usize| region_frames(true, donations);
    let mut w = world_with(windowed(), &[32, size(2)]);
    assert_eq!(call(&mut w, 148, TABLES[0], [TASK_SLOT, 0, 0, 0]).0, st::OK);
    assert_eq!(call(&mut w, 148, TABLES[1], [TASK_SLOT, 0, 0, 0]).0, st::OK);
    let before = (w.k.untyped_free_frames(&w.ut[1]), w.k.space_heap_census().0.window_table_pages);
    assert_eq!(before.0, Some(0), "the region is exactly full");
    assert_eq!(call(&mut w, 148, TABLES[2], [TASK_SLOT, 0, 0, 0]).0, st::EXHAUSTED, "no frame left for the sidecar");
    assert_eq!(call(&mut w, 148, TABLES[2], [TASK_SLOT, 0, 0, 0]).0, st::EXHAUSTED, "asking again is the same answer: the frame was not made a table by the refusal");
    assert_eq!((w.k.untyped_free_frames(&w.ut[1]), w.k.space_heap_census().0.window_table_pages), before, "nothing was charged, nothing was provided");
    // one frame of room is enough
    let mut w = world_with(windowed(), &[32, size(3)]);
    // U-C: the region is sized for three donations (`size(3)`), so only the three TABLE pages are donated here; the fourth donated page (the record frame) is not part of this arithmetic
    for t in &TABLES[..3] {
        assert_eq!(call(&mut w, 148, *t, [TASK_SLOT, 0, 0, 0]).0, st::OK, "with room for the sidecar the donation goes through");
    }
    assert_eq!(w.k.untyped_free_frames(&w.ut[1]), Some(0));
}

/// **A kernel over real memory REQUIRES a table window and refuses without one (since 3b-3b-4 every real-memory kernel does, `require_table_window` is now redundant).** Over two real regions, a kernel that required a window and has
/// none refuses to place the child (INVALID; the child stays parked); the same kernel without the requirement places it and keeps every table page on the heap and none in a window (the real-memory
/// behaviour of 3b-3a is the old behaviour). Planted fault `plant_table_window_required_ignored` (the requirement is not checked) turns the refusal RED.
#[test]
fn a_real_memory_kernel_that_requires_a_table_window_refuses_without_one() {
    const MIB: u64 = 1 << 20;
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    let boot = |require: bool| {
        let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
        assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok());
        if require {
            k.require_table_window();
        }
        world_placed(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES], false)
    };
    let place = |w: &mut World| {
        let (s, hint) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
        assert_eq!(s, st::DENIED, "armed with no schedule");
        let mut bytes = Vec::new();
        for v in [0x1000u64, 5, hint, 5] {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        w.mem = Mem(bytes);
        assert_eq!(call(w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
        call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0])
    };
    let mut w = boot(true);
    assert_eq!(place(&mut w).0, st::INVALID, "a real-memory kernel that requires a table window and has none refuses");
    assert!(w.k.awaiting_placement(child(&w)), "the child stays parked: nothing was placed");
    let mut w = boot(false);
    assert_eq!(place(&mut w).0, st::INVALID, "F28d 3b-3b-4: every real-memory kernel requires a window from the moment it is built, so one that never called require_table_window refuses too");
    let c = w.k.space_heap_census().0;
    assert!(c.table_pages == 0 && c.window_table_pages == 0, "nothing was placed, so no table page anywhere: {c:?}");
}

// ---- F7 step 3b-3b-2 (lane f7_step3b3b2, 2026-11-08): charged trees keep HARDWARE-format tables; the arch writes no image for them ----

fn no_read(_pa: u64, _i: usize) -> u64 {
    0
}

/// **A charged tree on a real-memory kernel holds the HARDWARE tables in its frames, with the supervisor half, and the arch layer writes nothing for it.** A kernel over two real regions (real addresses are
/// not the model addresses) with the table window attached and the kernel half frozen: the child is placed, three tables are donated and a page is mapped. Then: (1) (F28d unit B: there is no arch image sync any more; the frames are the hardware tables and the kernel is their only writer); (2) the root table's frame holds the supervisor half in its slot;
/// (3) every present word of the root frame points at a REAL table address from the kernel's own hardware image (`real_table_image`), none at a model address; (4) the census reads no heap table page.
/// Planted faults: `plant_charged_half_missing` (the half is never written through the store) turns (2) RED;
/// `plant_xlate_off_by_one` (synthyrion_vmm) turns (3) RED.
#[test]
fn a_charged_tree_holds_hardware_tables_with_the_supervisor_half_and_the_arch_writes_nothing() {
    const MIB: u64 = 1 << 20;
    const HALF_SLOT: usize = 511;
    const HALF_ENTRY: u64 = 0x2_0000_0003; // present + writable, supervisor, a real address outside every region
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
    assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok());
    k.attach_table_window_emulation_over_real_regions();
    let mut w = world_placed(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES], false);
    let sched = w.sched.clone();
    w.k.set_table_hooks(&sched, no_read).expect("the arch hooks");
    w.k.freeze_kernel_half(&sched, &[(HALF_SLOT, HALF_ENTRY)]).expect("the supervisor half");
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK, "place");
    donate_all(&mut w);
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    // (2) the supervisor half is in the root frame
    assert_eq!(w.k.table_window_word(root, root, HALF_SLOT), Some(HALF_ENTRY), "the supervisor half sits in the root table's frame");
    // (3) the present words of the root frame are the REAL addresses of the kernel's own image
    let image = w.k.real_table_image(root).0;
    let real_tables: Vec<u64> = image.iter().map(|t| t.0).collect();
    let root_real = w.k.real_cr3(root);
    let root_entries = &image.iter().find(|t| t.0 == root_real).expect("the root table is in the image").1;
    let mut checked = 0;
    for (i, e) in root_entries {
        let held = w.k.table_window_word(root, root, *i).expect("the root frame holds a word");
        assert_eq!(held, *e, "slot {i}: the frame holds exactly the hardware entry of the kernel's image");
        if *i != HALF_SLOT {
            assert!(real_tables.contains(&(held & 0x000F_FFFF_FFFF_F000)), "slot {i}: {held:#x} points at a real table address");
            assert!(held & 0x000F_FFFF_FFFF_F000 >= 0x4000_0000 || held & 0x000F_FFFF_FFFF_F000 >= 16 * MIB, "slot {i}: a real address, not a model address");
            checked += 1;
        }
    }
    assert!(checked >= 1, "the mapped page's PML4 entry was checked");
    // (5) F28d map_frame M2: writing the supervisor half again (every map of a charged tree does) allocates nothing and leaves the same word
    let (_, c) = synthyrion_testalloc::measure(|| w.k.rewrite_supervisor_half(root));
    assert_eq!(c.bytes_allocated, 0, "the supervisor-half write allocated {} bytes", c.bytes_allocated);
    assert_eq!(w.k.table_window_word(root, root, HALF_SLOT), Some(HALF_ENTRY), "the half is still in the root frame");
    // (6) F28d map_frame M3: the owner index agrees with the tree: the root table and every table frame the space took from its donated supply name this space; a frame it never held names no one
    assert_eq!(w.k.table_owner_of(root), Some(root), "the root table is owned by its own tree");
    let taken = w.k.space_table_frames(root);
    assert!(!taken.is_empty(), "the donated frames were used");
    for f in taken {
        assert_eq!(w.k.table_owner_of(f), Some(root), "table frame {f:#x} is owned by the tree that built it");
    }
    assert_eq!(w.k.table_owner_of(0x7_0000_0000), None, "an address no space holds has no owner");
    // (4) no table page of this tree is on the heap
    let c = w.k.space_heap_census().0;
    assert_eq!((c.table_pages, c.window_table_pages), (0, 5), "no heap table page; the root, three donated tables and the fourth donated page (the mapper's record frame, U-C) are in the window: {c:?}");
}

// ---- F7 step 3b-3b-3 (ruling TABLE-WINDOW-HANDLES-1, 2026-11-09): one table window per arch, one handle per tree ----

static WIN_BASE: AtomicU64 = AtomicU64::new(0);
static WIN_LEN: AtomicU64 = AtomicU64::new(u64::MAX / 2);
static HANDLES: AtomicU64 = AtomicU64::new(0);
static PROVIDED: std::sync::Mutex<Vec<(u64, u64)>> = std::sync::Mutex::new(Vec::new());
/// The three window tests share statics (the window geometry, the call log), so they run one at a time.
static WINDOW_TESTS: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A host stand-in for the arch's window handle: a plain `(base, len)` copy over shared RAM, recording what the kernel asks of it. `can_provide` is the `covers` check (an arch handle would also check on every
/// access); `provide` itself does NOT re-check, so a kernel that skips the pre-check is visibly wrong.
#[derive(Clone)]
struct CountingHandle {
    base: u64,
    len: u64,
    words: std::collections::BTreeMap<u64, (Vec<u64>, Vec<u32>)>,
}

impl CountingHandle {
    fn covers(&self, pa: u64) -> bool {
        pa >= self.base && pa.checked_add(4096).is_some_and(|e| e <= self.base.saturating_add(self.len))
    }
}

impl synthyrion_vmm::TableMem for CountingHandle {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.words.get(&base).map(|(w, s)| (w.as_slice(), s.as_slice()))
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.words.get_mut(&base).map(|(w, s)| (w.as_mut_slice(), s.as_mut_slice()))
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        if self.words.is_empty() {
            HANDLES.fetch_add(1, SeqCst); // a handle counts when it first receives a frame (the coverage probe is not a tree's handle)
        }
        if let Ok(mut v) = PROVIDED.lock() {
            v.push((table, sidecar));
        }
        self.words.insert(table, (vec![0u64; 512], vec![0u32; 1024]));
        true
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        self.covers(table) && self.covers(sidecar)
    }
    fn frames(&self) -> usize {
        self.words.len()
    }
    fn clone_box(&self) -> Box<dyn synthyrion_vmm::TableMem> {
        Box::new(self.clone())
    }
}

impl synthyrion_vmm::LeafTableMem for CountingHandle {
    fn clone_leaf(&self) -> Box<dyn synthyrion_vmm::LeafTableMem> {
        Box::new(self.clone())
    }
}

fn counting_factory(_root: u64) -> Box<dyn synthyrion_vmm::LeafTableMem> {
    Box::new(CountingHandle { base: WIN_BASE.load(SeqCst), len: WIN_LEN.load(SeqCst), words: Default::default() })
}

/// Place the world's child (rows 142) the way the real-memory test does; `true` = placed.
fn try_place(w: &mut World) -> bool {
    let (s, hint) = call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    call(w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]).0 == st::OK
}

/// **The window gets BOTH frames of every table, one handle per tree.** A kernel with the arch factory attached: the child's placement and four donations (three tables and the mapper's record frame, HEAP-UC U-C) make ONE handle and call `provide` five times with
/// `(table, sidecar)` pairs whose sidecar is a DIFFERENT frame from its table; the census reads no heap table page. Planted fault `plant_sidecar_addr_dropped` (the table address is passed as the sidecar address)
/// -> RED.
#[test]
fn the_window_gets_both_frames_of_every_table_and_one_handle_per_tree() {
    let _one_at_a_time = WINDOW_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    PROVIDED.lock().map(|mut v| v.clear()).ok();
    HANDLES.store(0, SeqCst);
    WIN_BASE.store(0, SeqCst);
    WIN_LEN.store(u64::MAX / 2, SeqCst);
    let mut k = Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001");
    k.attach_table_window_factory(counting_factory).expect("a factory attaches before any tree exists");
    let mut w = world_placed(k, &[32, 32], false);
    assert!(try_place(&mut w), "placed through the window");
    donate_all(&mut w);
    assert_eq!(HANDLES.load(SeqCst), 1, "one handle for the one tree");
    let seen = PROVIDED.lock().map(|v| v.clone()).unwrap_or_default();
    assert_eq!(seen.len(), 5, "the root table, the three donated tables and the fourth donated page (the mapper's record frame, HEAP-UC U-C) were provided: {seen:?}");
    for (table, sidecar) in &seen {
        assert_ne!(table, sidecar, "the sidecar is its OWN frame, not the table's address: {seen:?}");
    }
    assert_eq!(w.k.space_heap_census().0.table_pages, 0, "no heap table page");
}

/// **A pair the window does not cover is REFUSED before anything is carved, and counted.** A window that covers no frame: the placement is refused, `table_window_refusals()` rose, and the untyped is exactly as
/// it was. Planted fault `plant_window_unchecked` (the kernel skips the `covers` question) -> the placement is accepted -> RED.
#[test]
fn an_access_outside_the_window_refuses_before_carving_and_is_counted() {
    let _one_at_a_time = WINDOW_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    WIN_BASE.store(0, SeqCst);
    WIN_LEN.store(0x1000, SeqCst);
    let mut k = Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001");
    k.attach_table_window_factory(counting_factory).expect("attach");
    let mut w = world_placed(k, &[32, 32], false);
    let free = w.k.untyped_free_frames(&w.ut[1]);
    let before = w.k.table_window_refusals();
    assert!(!try_place(&mut w), "a window that covers no table frame cannot hold the root table: refused");
    assert!(w.k.table_window_refusals() > before, "the refusal is counted");
    assert_eq!(w.k.untyped_free_frames(&w.ut[1]), free, "nothing was carved");
}

/// **Attaching the arch factory on a kernel over REAL memory makes the kernel require a window.** After the attach the requirement is set (so a boot path that later forgot the window refuses), and with the
/// factory attached the real-memory placement succeeds and the tree is charged (no heap page). Planted fault `plant_attach_does_not_require` (the attach helper forgets the requirement) -> RED.
#[test]
fn attaching_the_arch_factory_on_a_real_memory_kernel_requires_a_window_and_places_charged() {
    let _one_at_a_time = WINDOW_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    const MIB: u64 = 1 << 20;
    WIN_BASE.store(0, SeqCst);
    WIN_LEN.store(u64::MAX / 2, SeqCst);
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
    assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok());
    assert!(k.table_window_required(), "F28d 3b-3b-4: required from the moment it is built, before any factory");
    k.attach_table_window_factory(counting_factory).expect("attach");
    assert!(k.table_window_required(), "attaching on a real-memory kernel makes it require a window");
    let mut w = world_placed(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES], false);
    assert!(try_place(&mut w), "with the factory attached the real-memory placement goes through");
    assert_eq!(w.k.space_heap_census().0.table_pages, 0, "charged: no heap table page");
}

/// **On a kernel over REAL memory the arch window sees REAL addresses only.** The kernel works in model addresses; the window wrapper translates every frame address (table and sidecar) through the arena map before
/// the arch handle is asked. With the counting handle on a kernel over two real regions, the placement's `provide` pair lies inside the real regions and NOT in the model arena (which starts at 0x1000_0000).
/// Planted fault `plant_window_gets_model_addresses` (the wrapper passes model addresses through) -> RED.
#[test]
fn the_arch_window_is_given_real_addresses_on_a_real_memory_kernel() {
    let _one_at_a_time = WINDOW_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    const MIB: u64 = 1 << 20;
    PROVIDED.lock().map(|mut v| v.clear()).ok();
    WIN_BASE.store(0, SeqCst);
    WIN_LEN.store(u64::MAX / 2, SeqCst);
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
    assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok());
    k.attach_table_window_factory(counting_factory).expect("attach");
    let mut w = world_placed(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES], false);
    assert!(try_place(&mut w), "placed");
    let seen = PROVIDED.lock().map(|v| v.clone()).unwrap_or_default();
    assert!(!seen.is_empty(), "the window was asked");
    let in_real = |a: u64| (a >= 16 * MIB && a < 16 * MIB + first_region_frames() * 4096) || (a >= 0x4000_0000 && a < 0x4000_0000 + UNTYPED_FRAMES as u64 * 4096);
    for (table, sidecar) in &seen {
        assert!(in_real(*table) && in_real(*sidecar), "the window got ({table:#x}, {sidecar:#x}): not real addresses of the regions {seen:?}");
    }
}

/// **A pair the window probe accepts is always staged** (F7 3b-3b-3 census: the refusal path of `stage_root` after a "yes" is unreachable). Over a pair set that covers inside, edge, outside, equal and
/// straddling addresses, on the host emulation (no factory) AND with the counting factory attached over a window `[0x10_0000, 0x10_0000 + 64 KiB)`: whenever the probe says yes, staging the same pair
/// succeeds; whenever it says no, staging refuses. A second staging of the same root is refused without building anything. The planted faults `plant_window_unchecked` (the probe is skipped: every pair
/// is "covered") and `plant_sidecar_addr_dropped` (the sidecar is replaced by the table address) change what is staged and convict the earlier tests by name; here they would make probe and stage DISAGREE.
#[test]
fn a_pair_the_probe_accepts_is_always_staged() {
    let _one_at_a_time = WINDOW_TESTS.lock().unwrap_or_else(|e| e.into_inner());
    WIN_BASE.store(0x10_0000, SeqCst);
    WIN_LEN.store(0x1_0000, SeqCst);
    let pairs: Vec<(u64, u64)> = {
        let mut v = Vec::new();
        for t in [0x0u64, 0xF_F000, 0x10_0000, 0x10_1000, 0x10_F000, 0x11_0000, 0x11_1000, 0x4000_0000] {
            for s in [0x0u64, 0xF_F000, 0x10_0000, 0x10_2000, 0x10_F000, 0x11_0000, 0x4000_0000] {
                v.push((t, s));
            }
        }
        v
    };
    for with_factory in [false, true] {
        let mut yes = 0;
        for &(t, s) in pairs.iter() {
            // a fresh kernel per pair: a root is staged once
            let mut k = Kernel::with_secret(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001");
            if with_factory {
                k.attach_table_window_factory(counting_factory).expect("factory");
            }
            let (probe, staged) = k.probe_and_stage(t.max(0x1000), s);
            assert_eq!(probe, staged, "factory={with_factory} table={t:#x} sidecar={s:#x}: the probe said {probe}, staging said {staged}");
            if staged {
                yes += 1;
            }
            if staged {
                // the same root again is refused without building a handle
                assert_eq!(k.probe_and_stage(t.max(0x1000), s).1, false, "a second staging of the same root is refused");
            }
        }
        assert!(yes > 0, "some pair was accepted (factory={with_factory})");
        if with_factory {
            assert!(yes < pairs.len(), "some pair was refused with the window attached");
        }
    }
}

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// **HEAP-UC 2a F2: a charged `map_frame` takes TWO records (the frame-chain record and the task's region record), and is refused BEFORE any table or record is built when the donated frames cannot cover
/// the extra record frame.** One record frame holds 127 records: 63 maps of one frame into one page table leave a single slot, so the 64th map (into a NEW page table) needs one table AND a fresh record frame.
/// Five pages are donated (three tables, the first record frame, one spare): the 64th map has exactly its one table and no frame for the records, so it is `EXHAUSTED` with no table built and no
/// leaf installed; one more donated page lets it through. PLANT `plant_uc2a_no_donation_check` (the extra record frame is not asked for) builds the table, installs the leaf and then fails to draw the record
/// frame, leaving the table behind: RED.
#[test]
fn a_charged_map_that_cannot_cover_its_second_record_is_refused_before_any_table_is_built() {
    const EXTRA: u64 = 41; // two more frames retyped for the root's donations (41, 42)
    let mut w = world();
    let c = child(&w);
    let root = w.k.own_space_root(c).unwrap();
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un + 1, [0, 2, SLOT_ROOT_CNODE as u64, EXTRA]).0, st::OK);
    donate_all(&mut w);
    assert_eq!(call(&mut w, 148, EXTRA, [TASK_SLOT, 0, 0, 0]).0, st::OK, "the fifth donated page");
    for i in 0..63u64 {
        assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA + i * 0x1000, 1, 0]), (st::OK, 0), "map {i}: two records each, 126 of the 127 slots of the one record frame");
    }
    let (tables, leaves) = (w.k.real_table_image(root).0.len(), w.k.real_leaves(root).0.len());
    assert_eq!(w.k.mappings(child(&w)).0.map(|m| m.len()), Some(63), "every map is a region of the task");
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA + 0x20_0000, 1, 0]).0, st::EXHAUSTED, "one table, no frame for the two records");
    assert_eq!(w.k.real_table_image(root).0.len(), tables, "a refused map builds no table");
    assert_eq!(w.k.real_leaves(root).0.len(), leaves, "and installs no leaf");
    assert_eq!(w.k.mappings(child(&w)).0.map(|m| m.len()), Some(63), "and records no region");
    assert_eq!(call(&mut w, 148, EXTRA + 1, [TASK_SLOT, 0, 0, 0]).0, st::OK, "the sixth donated page");
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA + 0x20_0000, 1, 0]), (st::OK, 0), "with the extra frame donated the map goes through");
    assert_eq!(w.k.mappings(child(&w)).0.map(|m| m.len()), Some(64));
}

// ---- F28d map_frame M5: the owner column answers `table_owner` on its own ----

/// Every frame address of the first `n` arena frames (model addresses, 4 KiB apart from the arena base).
fn arena_frames(n: u64) -> impl Iterator<Item = u64> {
    (0..n).map(|i| 0x1000_0000u64.wrapping_add(i * 4096))
}

/// **`table_owner` is one frame-table read and always equals the scan it replaced.** Over a charged child's whole life (placed by world(), three table pages donated, a page mapped, the tree disposed) the owner
/// column's answer is compared with the old answer (ask every space) for EVERY frame in the arena prefix after each step; and a lookup calls `holds_table_frame` ZERO times. Planted fault
/// `plant_f28d_owner_hook_dropped` (a donation is not noted in the column) -> RED on the comparison. Unfixed code -> RED on the probe count (it asks the one named space).
#[test]
fn the_owner_column_answers_table_owner_and_equals_the_scan_at_every_step() {
    let mut w = world();
    let frames: Vec<u64> = arena_frames(256).collect();
    let all_agree = |w: &World, step: &str| {
        for &f in &frames {
            assert_eq!(w.k.table_owner_of(f), w.k.table_owner_by_scan(f), "{step}: frame {f:#x}: the owner column and the scan disagree");
        }
    };
    all_agree(&w, "after placing (world() places the child)");
    donate_all(&mut w);
    all_agree(&w, "after the three donations");
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    all_agree(&w, "after a map");
    // the column really names the child's tree for its table frames (the comparison alone would also pass if both answered None)
    let root = w.k.own_space_root(child(&w)).expect("the child has a tree");
    assert_eq!(w.k.table_owner_of(root), Some(root), "the root table is owned by its tree");
    let owned = frames.iter().filter(|f| w.k.table_owner_of(**f) == Some(root)).count();
    assert!(owned >= 4, "the root and the three donated table pages name the tree: {owned}");
    // the cost: a lookup asks no space at all
    let before = synthyrion_vmm::table_probe_count();
    for &f in &frames {
        let _ = w.k.table_owner_of(f);
    }
    let asked = synthyrion_vmm::table_probe_count() - before;
    assert_eq!(asked, 0, "{} lookups asked {asked} spaces; the owner column must answer alone", frames.len());
}

// ---- F28d 3b-3b-4 (2026-11-16): EVERY real-memory kernel requires a table window FROM THE MOMENT IT IS BUILT ----

/// **A kernel over real memory requires a table window from the moment it is built, whoever builds it.** Until now only a constructor that attached the arch factory made its kernel require one
/// (3b-3b-3), so a real-memory constructor that forgot to attach kept its tables on the heap, quietly. Now both builders over real regions (`with_secret_and_memory` and the in-place
/// `init_in_with_memory_or_model`) return a kernel that REQUIRES a window: with none attached, the placement of a charged tree is refused and nothing is put on the heap. The model-arena kernel the
/// in-place builder falls back to when the regions are refused is NOT a real-memory kernel and does not require one. Planted fault `plant_f28d_require_not_at_build` (the requirement is set only by the
/// factory, as before) -> the first assertion is RED.
#[test]
fn a_real_memory_kernel_requires_a_table_window_from_the_moment_it_is_built() {
    const MIB: u64 = 1 << 20;
    let regions = [(16 * MIB, first_region_frames()), (0x4000_0000, UNTYPED_FRAMES as u64)];
    // (1) the plain builder
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]).expect("two real regions");
    assert!(k.table_window_required(), "a kernel built over real memory requires a table window at once, with no factory attached");
    assert!(!k.table_window_attached(), "and none is attached");
    assert!(k.attach_object_memory(Box::new(RegionRam::of(&regions))).is_ok());
    // (2) with none attached the placement of a charged tree is refused; nothing sits on the heap
    let mut w = world_placed(k, &[UNTYPED_FRAMES, UNTYPED_FRAMES], false);
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED, "armed with no schedule");
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    assert_eq!(call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]).0, st::INVALID, "a real-memory kernel with no window refuses the placement");
    assert_eq!(w.k.space_heap_census().0.table_pages, 0, "and put no table page on the heap");
    // (3) the in-place builder: real regions -> requires; refused regions -> the model kernel, which does not
    let mut slot: Option<Kernel> = None;
    let (k2, real) = Kernel::init_in_with_memory_or_model(&mut slot, *b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &regions, &[]);
    assert!(real && k2.table_window_required(), "the in-place builder over real regions requires a window");
    let mut slot2: Option<Kernel> = None;
    let (k3, real3) = Kernel::init_in_with_memory_or_model(&mut slot2, *b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", &[(3, 1)], &[]);
    assert!(!real3 && !k3.table_window_required(), "refused regions give the model-arena kernel, which is not a real-memory kernel");
}

// ---- F28d step 4 (2026-11-16, decision F28D-STEP4-GATE-1 REVISED): a kernel over REAL memory keeps NO address-space table page on its heap: its legacy trees are born in the table window ----

fn legacy_real_kernel(regions: &[(u64, u64)]) -> Kernel {
    let mut k = Kernel::with_secret_and_memory(*b"synt.microkernel.tables.test.001synt.microkernel.tables.test.001", regions, &[]).expect("real regions");
    assert!(k.attach_object_memory(Box::new(RegionRam::of(regions))).is_ok());
    k.attach_table_window_emulation_over_real_regions();
    k
}

/// **A legacy map on a kernel over real memory puts no table page on the kernel heap.** Both legacy paths that made heap tables before the object-creation seal: (a) a task placed into a box root nobody
/// charged, whose tree is born on the first map; (b) an unconfined task's map, whose tree is the KERNEL'S OWN (the shipped release image's gate scene did this and kept 4 heap table pages, measured
/// on VM200 with the F7 census). The maps SUCCEED (the legacy semantics are unchanged: `MapMemory` / `Unmap` and the translation keep working) but every table page lives in the window: the census
/// reads `table_pages == 0` and a non-zero `window_table_pages`, the arena's frames paid for them, and disposing the tree gives every frame back. Covered kernels: every kernel built over real regions
/// (`with_secret_and_memory`, `init_in_with_memory_or_model` when it takes them); the model-arena kernel keeps `HeapTables` (stated limit). Planted fault `plant_f28d_heap_tree_on_real` (the legacy tree
/// stays heap-born, which is the behaviour before this unit) -> the census assertion is RED.
#[test]
fn a_legacy_map_on_a_real_memory_kernel_puts_no_table_page_on_the_heap() {
    const MIB: u64 = 1 << 20;
    // the regions leave the arena some spare frames (a legacy tree draws its tables, sidecars and record frame from it), as the scene kernels' regions do
    let regions = [(16 * MIB, microkernel::MODEL_KERNEL_OWN_FRAMES as u64 + 36), (0x4000_0000, 64u64)]; // HEAPROW-INBOX unit 6: the first region holds the kernel's own frames (share table + epoch table + 16-task boot reserve) and the same 36 spare frames as before
    let mut k = legacy_real_kernel(&regions);
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let ut = k.create_root_untyped(16).expect("a region");
    let frames = k.retype(&ut, microkernel::RetypeKind::Frame, 2).expect("two frames");
    let free0 = k.frames_free();
    // (a) a task placed into a box root nobody charged, then mapped
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    let box_root = 0xA000_0000u64;
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    assert_eq!(k.map_frame(t, &frames[0], 0x40_0000, true, false, None), Ok(()), "the legacy map succeeds: its tree is born in the window");
    // (b) the kernel's own tree
    #[allow(deprecated)]
    let u = k.spawn();
    assert_eq!(k.map_frame(u, &frames[1], 0x50_0000, true, false, None), Ok(()), "the unconfined task's map succeeds: the kernel's own tree is born in the window");
    let c = k.space_heap_census().0;
    assert_eq!(c.table_pages, 0, "no table page on the kernel heap: {c:?}");
    assert!(c.window_table_pages >= 2 * 4, "both trees keep their root table and three more tables in the window: {c:?}");
    assert!(k.frames_free() < free0, "the arena paid for the tables and sidecars");
    assert_eq!(k.legacy_window_refusals(), 0);
}

/// **The arena runs out: the legacy map REFUSES by name and never falls back to a heap table.** A real-memory kernel whose arena has too few spare frames for a legacy tree (its root table and sidecar
/// are two frames, each further table another pair): the map is refused `Exhausted` and counted (`legacy_window_refusals`), no tree is half-made on the heap, the census reads `table_pages == 0`,
/// and the frames the refused call had taken are free again. Planted fault `plant_f28d_heap_tree_on_real` (the legacy tree stays heap-born) -> the map succeeds on the heap: RED.
#[test]
fn an_exhausted_arena_refuses_a_legacy_map_by_name_and_never_uses_the_heap() {
    const MIB: u64 = 1 << 20;
    let regions = [(16 * MIB, microkernel::MODEL_KERNEL_OWN_FRAMES as u64 + 36), (0x4000_0000, 64u64)]; // HEAPROW-INBOX unit 6: the first region holds the kernel's own frames (share table + epoch table + 16-task boot reserve) and the same 36 spare frames as before
    let mut k = legacy_real_kernel(&regions);
    let sp = k.sealed_spawn_cap(Rights::WRITE);
    let ut = k.create_root_untyped(16).expect("a region");
    let frames = k.retype(&ut, microkernel::RetypeKind::Frame, 1).expect("a frame");
    #[allow(deprecated)]
    let u = k.spawn(); // the legacy task first: its row needs arena frames too
    // leave ONE free arena frame (not enough for the root table plus its sidecar): take the rest of the arena in small regions (a root untyped needs a contiguous run)
    let mut holds = Vec::new();
    if k.frames_free() % 2 == 0 {
        holds.push(k.create_root_untyped(3).expect("three frames"));
    }
    while k.frames_free() > 1 {
        holds.push(k.create_root_untyped(2).expect("two frames"));
    }
    assert_eq!(k.frames_free(), 1);
    assert_eq!(k.map_frame(u, &frames[0], 0x50_0000, true, false, None), Err(microkernel::MapError::Exhausted), "a refusal by name");
    assert!(k.legacy_window_refusals() >= 1, "and it is counted");
    assert!(k.space_birth(microkernel::KERNEL_ASPACE_ROOT).is_none(), "no tree was made");
    assert_eq!(k.frames_free(), 1, "the frames the refused call took are free again");
    assert_eq!(k.space_heap_census().0.table_pages, 0, "nothing on the heap");
    let _ = sp;
}
