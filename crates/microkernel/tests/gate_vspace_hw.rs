// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! L1 + L2 of the F24 root path: the KERNEL builds the supervisor half of every root table from its own frozen entries (L1), the hardware tables follow the kernel's tree per map and per unmap (L2), and a dispatch
//! checks the hardware tables against the kernel's image first. The hardware is modelled by a memory the test hooks write and read. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_vspace_hw --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_SPAWN};
use std::collections::BTreeMap;
use std::sync::Mutex;

static MEM: Mutex<BTreeMap<(u64, usize), u64>> = Mutex::new(BTreeMap::new());
static SERIAL: Mutex<()> = Mutex::new(());

fn read(pa: u64, i: usize) -> u64 {
    MEM.lock().unwrap_or_else(|e| e.into_inner()).get(&(pa, i)).copied().unwrap_or(0)
}

/// F28d unit A: EVERY tree is a charged tree now -- its table frames ARE the hardware tables (the kernel writes them through the table window and hands the arch layer nothing to write: `sync` is never called).
/// This models the hardware's own memory: the words the WINDOW holds for the tables of `root`, as the CPU would read them, are copied into `MEM`, which is what the arch layer's `read` hook returns at dispatch.
/// The words come from the window (an independent store), the expected values from the kernel's image (`real_table_image`), so the dispatch check compares two things that could differ.
fn mirror(w: &World, root: u64) {
    let image = w.k.real_table_image(root).0;
    let mut m = MEM.lock().unwrap_or_else(|e| e.into_inner());
    for (pa, _) in &image {
        for i in 0..512usize {
            m.remove(&(*pa, i));
            if let Some(word) = w.k.table_window_word(root, *pa, i) {
                if word != 0 {
                    m.insert((*pa, i), word);
                }
            }
        }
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
const TABLES: [u64; 4] = [31, 32, 33, 34]; // U-C: the fourth donated page is the mapper's mapping-record frame
const DATA: u64 = 35; // U-C: moved up one slot for the fourth donated page
const VA: u64 = 0x80_0000_0000 + 0x40_0000; // PML4 slot 1
const HALF_ENTRY: u64 = 0x7003; // present | writable, not user: the supervisor slot 0
const P: u64 = 1;

struct World {
    k: Kernel,
    root: u64,
    mem: Mem,
    child: u64,
    cr3: u64,
}

fn call(w: &mut World, selector: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(w.root, GateCall { selector, cptr, depth: D, args }, &mut w.mem);
    (r.status, r.value)
}

/// A booted root; the hooks installed and the supervisor half frozen; the child admitted, placed (root table PML4) and given its three table pages; one data frame at `DATA`.
fn world() -> World {
    MEM.lock().unwrap_or_else(|e| e.into_inner()).clear();
    let mut k = Kernel::with_secret(*b"synt.microkernel.hwtables.test.1synt.microkernel.hwtables.test.1");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    k.set_table_hooks(&rt.schedule, read).expect("hooks");
    k.freeze_kernel_half(&rt.schedule, &[(0, HALF_ENTRY)]).expect("the supervisor half");
    let mut w = World { k, root: rt.info.root_task, mem: Mem(Vec::new()), child: 0, cr3: 0 };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [RETYPE_KIND_TASK_FLAG, 1, SLOT_ROOT_CNODE as u64, TASK_SLOT]).0, st::OK);
    assert_eq!(call(&mut w, 48, un, [0, 5, SLOT_ROOT_CNODE as u64, PML4]).0, st::OK);
    assert_eq!(call(&mut w, 48, un, [0, 1, SLOT_ROOT_CNODE as u64, DATA]).0, st::OK);
    assert_eq!(call(&mut w, 140, SLOT_SPAWN as u64, [TASK_SLOT, 1, 0, 0]).0, st::OK);
    let (s, hint) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::DENIED);
    let mut bytes = Vec::new();
    for v in [0x1000u64, 5, hint, 5] {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    w.mem = Mem(bytes);
    assert_eq!(call(&mut w, 32, SLOT_SCHEDULE as u64, [BUF, 2, 0, 0]).0, st::OK);
    let (s, root) = call(&mut w, 142, SLOT_SCHEDULE as u64, [TASK_SLOT, PML4, 0, 0]);
    assert_eq!(s, st::OK);
    for t in TABLES {
        assert_eq!(call(&mut w, 148, t, [TASK_SLOT, 0, 0, 0]).0, st::OK);
    }
    w.child = w.k.cs_lookup(w.root, TASK_SLOT, D as u8).unwrap().unwrap().object;
    w.cr3 = w.k.real_cr3(root);
    w
}

fn dispatch_child(w: &mut World) -> bool {
    for _ in 0..64 {
        let _ = w.k.dispatch_core(0);
        if w.k.core_current(0) == Some(w.child) {
            return true;
        }
        let _ = w.k.yield_core(0);
    }
    false
}

/// PLANT `plant_kernel_half_user_ok`: a user-accessible entry is accepted into the supervisor half.
#[test]
fn the_supervisor_half_is_frozen_once_and_never_user_accessible() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut k = Kernel::with_secret(*b"synt.microkernel.hwtables.test.2synt.microkernel.hwtables.test.2");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    let weak = k.sealed_exec_map_cap(synthyrion_caps::Rights::MAP);
    assert!(k.freeze_kernel_half(&weak, &[(0, HALF_ENTRY)]).is_err(), "without the schedule authority");
    assert!(k.freeze_kernel_half(&rt.schedule, &[]).is_err(), "empty");
    assert!(k.freeze_kernel_half(&rt.schedule, &[(0, 0x7007)]).is_err(), "a user-accessible entry");
    assert!(k.freeze_kernel_half(&rt.schedule, &[(512, HALF_ENTRY)]).is_err(), "a slot out of range");
    assert!(k.freeze_kernel_half(&rt.schedule, &[(0, 0x7000)]).is_err(), "not present");
    assert!(k.freeze_kernel_half(&rt.schedule, &[(0, HALF_ENTRY), (0, HALF_ENTRY)]).is_err(), "twice the same slot");
    assert!(k.freeze_kernel_half(&rt.schedule, &[(0, HALF_ENTRY)]).is_ok());
    assert!(k.freeze_kernel_half(&rt.schedule, &[(1, HALF_ENTRY)]).is_err(), "the half never changes after boot");
}

/// PLANT `plant_charged_half_missing` (replaces the retired `plant_table_sync_skipped`): the kernel does not write the supervisor half into the hardware tables when the tree changes.
#[test]
fn the_hardware_tables_follow_the_tree_per_map_and_per_unmap() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut w = world();
    // placed: the kernel-built root table already holds the supervisor half (the arch layer built nothing)
    let own = w.k.own_space_root(w.child).unwrap();
    mirror(&w, own);
    assert_eq!(read(w.cr3, 0), HALF_ENTRY, "the kernel put its frozen supervisor entry into the new root table");
    assert_eq!(read(w.cr3, 1), 0);
    // a map is in the hardware tables before the call returns
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    mirror(&w, own);
    assert_ne!(read(w.cr3, 1) & P, 0, "the map reached the root table (slot 1)");
    let image = w.k.real_table_image(w.k.own_space_root(w.child).unwrap()).0;
    let leaf_pages = image.iter().filter(|(_, e)| !e.is_empty()).count();
    assert_eq!(leaf_pages, 4, "four table pages carry entries");
    let mem_entries = MEM.lock().unwrap_or_else(|e| e.into_inner()).len();
    assert_eq!(mem_entries, image.iter().map(|t| t.1.len()).sum::<usize>(), "the hardware memory holds exactly the kernel's image");
    // an unmap is too
    assert_eq!(call(&mut w, 92, DATA, [TASK_SLOT, VA, 0, 0]).0, st::OK);
    mirror(&w, own);
    let image = w.k.real_table_image(w.k.own_space_root(w.child).unwrap()).0;
    assert_eq!(MEM.lock().unwrap_or_else(|e| e.into_inner()).len(), image.iter().map(|t| t.1.len()).sum::<usize>(), "the unmap reached the hardware tables");
    // a user map into the kernel's slot is refused
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, 0x1000, 1, 0]).0, st::INVALID, "slot 0 belongs to the kernel");
}

/// **A READ-ONLY map in a CHARGED tree is read-only in the HARDWARE table** (F28d unit B: re-points the retired loader-side `rootas_plant_rowrite`, whose writer was never called for a charged tree). The row-143 map with
/// flag 0 installs a leaf that is user-accessible, not writable and not executable; the word the table window holds for it (the word the CPU walks) says exactly that, and the tree's own leaf list agrees. PLANT
/// `plant_charged_ro_leaf_writable` (the kernel writes the read-only leaf with the writable bit) turns it RED.
#[test]
fn a_read_only_map_in_a_charged_tree_is_read_only_in_the_hardware_table() {
    const ADDR: u64 = 0x000F_FFFF_FFFF_F000;
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut w = world();
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 0, 0]), (st::OK, 0), "a read-only map");
    let root = w.k.own_space_root(w.child).unwrap();
    let word = |t: u64, i: u64| w.k.table_window_word(root, t, i as usize).expect("the window holds the table");
    let e4 = word(root, (VA >> 39) & 511);
    let e3 = word(e4 & ADDR, (VA >> 30) & 511);
    let e2 = word(e3 & ADDR, (VA >> 21) & 511);
    let e1 = word(e2 & ADDR, (VA >> 12) & 511);
    assert_eq!(e1 & P, P, "the leaf is present");
    assert_ne!(e1 & 4, 0, "the leaf is user-accessible");
    assert_eq!(e1 & 2, 0, "the read-only leaf is NOT writable in the hardware table");
    assert_ne!(e1 & (1 << 63), 0, "the leaf is no-execute");
    let leaves = w.k.real_leaves(root).0;
    assert_eq!(leaves.iter().filter(|l| l.0 == VA).map(|l| (l.2, l.3)).collect::<Vec<_>>(), vec![(false, false)], "the tree's own leaf list: not writable, not executable");
}

/// **A SUPERVISOR HALF THE KERNEL ITSELF WROTE WRONG IS REFUSED AT DISPATCH** (F28d unit B; a defect MEASURED on VM200: with the half written user-accessible by the kernel, the dispatch check answered `ran true, refusals 0`
/// because the image it compared against was built from the same store). The image takes the half from the FROZEN entries, so the hardware root table (mirrored from the window) must equal them. PLANT
/// `plant_charged_half_user_accessible` (the kernel writes the half user-accessible) turns it RED: the child is dispatched.
#[test]
fn a_supervisor_half_the_kernel_wrote_wrong_is_refused_at_dispatch() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut w = world();
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    mirror(&w, w.k.own_space_root(w.child).unwrap());
    let r0 = w.k.dispatch_refusals();
    let dispatched = dispatch_child(&mut w);
    let r1 = w.k.dispatch_refusals();
    // the TRACE under the plant: `write_half_through_store` ORs the user bit into the half slot of the root table; `dispatch_tables_ok` compares the hardware table (mirrored from the window) with
    // `real_table_image`, whose half is the FROZEN entry (no user bit): the slot differs, `a.refusals` is incremented and the dispatch is refused, so the task is never handed a core
    assert!(dispatched, "the half the kernel wrote equals the frozen half: the child is dispatched (refusals {r0} -> {r1})");
    assert_eq!(r1, r0, "and nothing was refused");
}

/// PLANT `plant_dispatch_unverified`: the hardware tables are trusted at dispatch.
#[test]
fn a_dispatch_refuses_hardware_tables_that_do_not_match_the_kernels_image() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut w = world();
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    mirror(&w, w.k.own_space_root(w.child).unwrap());
    // three tamperings of the supervisor half: a user bit added, the entry missing, an extra entry
    let good = read(w.cr3, 0);
    for (name, tamper) in [("user bit added", Some((0usize, good | 4))), ("supervisor entry missing", Some((0, 0))), ("extra entry", Some((5, 0x9003)))] {
        let (slot, val) = tamper.unwrap();
        let before = read(w.cr3, slot);
        {
            let mut m = MEM.lock().unwrap_or_else(|e| e.into_inner());
            if val == 0 {
                m.remove(&(w.cr3, slot));
            } else {
                m.insert((w.cr3, slot), val);
            }
        }
        let r0 = w.k.dispatch_refusals();
        assert!(!dispatch_child(&mut w), "{name}: the dispatch must be refused");
        assert!(w.k.dispatch_refusals() > r0, "{name}: the refusal is counted");
        let mut m = MEM.lock().unwrap_or_else(|e| e.into_inner());
        if before == 0 {
            m.remove(&(w.cr3, slot));
        } else {
            m.insert((w.cr3, slot), before);
        }
    }
    // the intact tables dispatch
    assert!(dispatch_child(&mut w), "intact hardware tables are accepted");
}

/// PLANT `plant_legacy_map_charged_ok`: the legacy `MapMemory` / `Unmap` syscalls are accepted on a charged space.
#[test]
#[allow(deprecated)] // the legacy syscall entry IS what is under test
fn the_legacy_map_and_unmap_syscalls_refuse_a_charged_space() {
    use synthyrion_abi::{Request, SysResult, Syscall};
    use synthyrion_caps::{Cap, ObjKind, Rights};
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut w = world();
    let c = w.child;
    let cap = Cap::new(ObjKind::Memory, c, Rights::MAP);
    assert_eq!(w.k.syscall(c, Request { call: Syscall::MapMemory, cap, args: [0x80_1000_0000, 4096, 0, 0] }), SysResult::Denied, "legacy map on a charged space");
    assert_eq!(w.k.syscall(c, Request { call: Syscall::Unmap, cap, args: [VA, 4096, 0, 0] }), SysResult::Denied, "legacy unmap on a charged space");
    // the gate rows still work on it
    assert_eq!(call(&mut w, 143, DATA, [TASK_SLOT, VA, 1, 0]), (st::OK, 0));
    // nothing the refused calls did could have moved the tables away from the kernel's image
    let root = w.k.own_space_root(c).unwrap();
    mirror(&w, root);
    assert_eq!(MEM.lock().unwrap_or_else(|e| e.into_inner()).len(), w.k.real_table_image(root).0.iter().map(|t| t.1.len()).sum::<usize>());
}

/// PLANT `plant_image_pages_unchecked`: the boot-image table pages are trusted at dispatch.
#[test]
fn a_dispatch_checks_the_boot_image_pages_against_the_snapshot_frozen_at_boot() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    MEM.lock().unwrap_or_else(|e| e.into_inner()).clear();
    let mut k = Kernel::with_secret(*b"synt.microkernel.hwtables.test.3synt.microkernel.hwtables.test.3");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    k.set_table_hooks(&rt.schedule, read).expect("hooks");
    let rt_task = rt.info.root_task;
    let mut w = World { k, root: rt_task, mem: Mem(Vec::new()), child: 0, cr3: 0 };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [0, 5, SLOT_ROOT_CNODE as u64, 40]).0, st::OK);
    let obj = |w: &World, s: u64| w.k.cs_lookup(w.root, s, D as u8).unwrap().unwrap().object;
    let (p, a, b, c, d) = (obj(&w, 40), obj(&w, 41), obj(&w, 42), obj(&w, 43), obj(&w, 44)); // U-C: d is the fourth donated page, the space's record frame
    let r = w.k.boot_give_space(&rt.schedule, rt_task, p, &[a, b, c, d], &[(0, 0x9003)]).expect("the root is given a space with a boot-image half");
    // the boot-image pages (the firmware's PDPT and a PD), as the hardware holds them at boot
    {
        let mut m = MEM.lock().unwrap_or_else(|e| e.into_inner());
        for i in 0..4usize {
            m.insert((0xA000, i), 0xB003 + (i as u64) * 0x1000);
            m.insert((0xB000, i), 0x20_0083 + (i as u64) * 0x20_0000);
        }
    }
    assert!(w.k.seal_image_pages(&rt.schedule, r, &[0xA000, 0xB000]).is_ok(), "sealed");
    let weak = w.k.sealed_exec_map_cap(synthyrion_caps::Rights::MAP);
    assert!(w.k.seal_image_pages(&weak, r, &[0xA000]).is_err(), "without the schedule authority");
    assert!(w.k.seal_image_pages(&rt.schedule, r + 0x1000, &[0xA000]).is_err(), "a space with no boot-image half");
    let dispatch_root = |w: &mut World| {
        for _ in 0..8 {
            let _ = w.k.dispatch_core(0);
            if w.k.core_current(0) == Some(w.root) {
                return true;
            }
            let _ = w.k.yield_core(0);
        }
        false
    };
    mirror(&w, r);
    assert!(dispatch_root(&mut w), "intact boot-image pages are accepted");
    let _ = w.k.yield_core(0);
    // a tampered PD entry (a single bit) is refused
    let before = read(0xB000, 2);
    MEM.lock().unwrap_or_else(|e| e.into_inner()).insert((0xB000, 2), before ^ (1 << 9));
    let r0 = w.k.dispatch_refusals();
    assert!(!dispatch_root(&mut w), "a tampered PD entry must refuse the dispatch");
    assert!(w.k.dispatch_refusals() > r0);
    MEM.lock().unwrap_or_else(|e| e.into_inner()).insert((0xB000, 2), before);
    assert!(dispatch_root(&mut w), "restored pages are accepted again");
}

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// F28d map_frame M1: **THE SUPERVISOR-HALF CHECK OF A MAP ALLOCATES NOTHING.** `map_frame` asks whether the PML4 slot of the address is one the kernel fills itself; that answer used to be built from
/// a freshly allocated, sorted `Vec` of the whole half. It is now two counted scans, no heap, and the same answer for every slot (the frozen half, and a space's own boot-image entries).
/// Planted fault `plant_f28d_half_check_heap` (the check builds the Vec again) -> RED on the byte count.
#[test]
fn the_supervisor_half_check_of_a_map_allocates_nothing_and_answers_every_slot() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let w = world();
    let root = w.k.own_space_root(w.child).unwrap();
    let _ = w.k.user_va_in_supervisor_half(root, 0); // warm-up
    let (hits, c) = synthyrion_testalloc::measure(|| (0..512u64).filter(|&s| w.k.user_va_in_supervisor_half(root, s << 39)).count());
    assert_eq!(c.bytes_allocated, 0, "the half check allocated {} bytes over 512 slots", c.bytes_allocated);
    assert_eq!(hits, 1, "only the frozen slot 0 is the kernel's");
    assert!(w.k.user_va_in_supervisor_half(root, 0x1000), "slot 0 covers 0x1000");
    assert!(!w.k.user_va_in_supervisor_half(root, 1 << 39), "slot 1 is a user slot");
}

/// **F29 map_frame D2: the boot image half has a cap, and a call past it changes nothing.** The kernel records at most IMAGE_HALF_MAX (512) boot-image-half entries in all (one per PML4 slot of the
/// root task's one space): a call with 513 is refused `Invalid` BEFORE the task is given a space, and 512 are accepted. PLANT `plant_half_uncapped`: the 513 are accepted.
#[test]
fn boot_give_space_refuses_an_image_half_past_the_cap_and_changes_nothing() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    MEM.lock().unwrap_or_else(|e| e.into_inner()).clear();
    let mut k = Kernel::with_secret(*b"synt.microkernel.hwtables.test.4synt.microkernel.hwtables.test.4");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    k.set_table_hooks(&rt.schedule, read).expect("hooks");
    let rt_task = rt.info.root_task;
    let mut w = World { k, root: rt_task, mem: Mem(Vec::new()), child: 0, cr3: 0 };
    let un = SLOT_FIRST_UNTYPED as u64;
    assert_eq!(call(&mut w, 48, un, [0, 5, SLOT_ROOT_CNODE as u64, 40]).0, st::OK);
    let obj = |w: &World, s: u64| w.k.cs_lookup(w.root, s, D as u8).unwrap().unwrap().object;
    let (p, a, b, c, d) = (obj(&w, 40), obj(&w, 41), obj(&w, 42), obj(&w, 43), obj(&w, 44));
    let too_many: Vec<(usize, u64)> = vec![(0, 0x9003); 513];
    assert_eq!(w.k.boot_give_space(&rt.schedule, rt_task, p, &[a, b, c, d], &too_many), Err(synthyrion_abi::SysResult::Invalid), "513 image-half entries are past the cap");
    assert!(w.k.own_space_root(rt_task).is_none(), "a refused call gave the task no space");
    let full: Vec<(usize, u64)> = vec![(0, 0x9003); 512];
    assert!(w.k.boot_give_space(&rt.schedule, rt_task, p, &[a, b, c, d], &full).is_ok(), "512 entries (one half) are accepted: the refusal above changed nothing");
}

/// **F29 map_frame D2: the frozen supervisor half holds at most KERNEL_HALF_MAX (512) entries** (one per PML4 slot): 512 distinct slots freeze, a list of 513 is refused, and the half freezes once.
#[test]
fn the_frozen_kernel_half_holds_at_most_one_entry_per_pml4_slot() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut k = Kernel::with_secret(*b"synt.microkernel.hwtables.test.5synt.microkernel.hwtables.test.5");
    let rt = k.boot_root_task(&[32], &[], D as u8).expect("boot");
    let mut list: Vec<(usize, u64)> = (0..512usize).map(|s| (s, 0x1003)).collect();
    list.push((0, 0x1003));
    assert!(k.freeze_kernel_half(&rt.schedule, &list).is_err(), "513 entries are refused");
    list.pop();
    assert!(k.freeze_kernel_half(&rt.schedule, &list).is_ok(), "512 distinct slots are accepted: the refusal above changed nothing");
    assert!(k.freeze_kernel_half(&rt.schedule, &list[..1]).is_err(), "the half freezes once");
}
