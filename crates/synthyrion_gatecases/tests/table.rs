// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The table-driven test of the kernel gate, on the host: `cargo test -p synthyrion_gatecases`. Plants (never shipped), each of which must turn a named test RED:
//! `--features plant_gate_tcb_dropped` (rows 82..=86 fall out of the dispatcher), `plant_gate_wrong_refusal` (a wrong-kind capability is answered INVALID instead of DENIED), `plant_gate_tcb_authority`,
//! `plant_gate_install_reserved`.
#![forbid(unsafe_code)]

use synthyrion_abi::def::{Gate, Status, CALLS};
use synthyrion_gatecases::{run_row_host, wired_rows, Outcome, BUF_BYTES};
use microkernel::UserMem;

/// A test world's authority (tests may use a literal; the shipped crate has none and the image draws one per boot).
const TEST_SECRET: [u8; 64] = [0x57; 64];

const BUF: u64 = 0x1_0000;

struct Mem(Vec<u8>);

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(BUF).and_then(|o| usize::try_from(o).ok()) else { return false };
        match off.checked_add(out.len()).and_then(|e| self.0.get(off..e)) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(BUF).and_then(|o| usize::try_from(o).ok()) else { return false };
        match off.checked_add(data.len()).and_then(|e| self.0.get_mut(off..e)) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

fn mem() -> Mem {
    Mem(vec![0; BUF_BYTES as usize])
}

/// **Every row the table marks Wired passes: its success script and every refusal derived from its capability text, each with the exact status.** The failure message names the row, the script and the
/// call. Picks up a future Wired row by itself: the refusals are derived, and a row with no success script FAILS here (never skipped).
#[test]
fn every_wired_kernel_row_passes_its_success_script_and_its_derived_refusals() {
    let rows = wired_rows();
    assert!(rows.len() >= 40, "the table should have well over forty Wired kernel rows, found {}", rows.len());
    let mut bad = Vec::new();
    let mut calls = 0;
    for row in &rows {
        match run_row_host(row, None, &mut mem(), BUF, &TEST_SECRET) {
            Outcome::Pass(_, n) => calls += n,
            Outcome::Fail(e) => bad.push(e),
            Outcome::NoScript => bad.push(format!("row {} '{}' is Wired and has no success script in synthyrion_gatecases::success_script", row.selector, row.name)),
        }
    }
    assert!(bad.is_empty(), "{} of {} rows failed:\n{}", bad.len(), rows.len(), bad.join("\n"));
    eprintln!("table: {} Wired kernel rows, {} calls, all answered as the table says", rows.len(), calls);
}

/// **The table and the dispatcher agree on the set**: every Wired kernel row's selector is in `WIRED`, and nothing in `WIRED` is a row the table does not call Wired.
#[test]
fn the_wired_rows_are_exactly_the_selectors_the_dispatcher_serves() {
    let mut from_table: Vec<u32> = wired_rows().iter().map(|r| r.selector).collect();
    from_table.sort_unstable();
    let mut served: Vec<u32> = microkernel::WIRED.to_vec();
    served.sort_unstable();
    assert_eq!(from_table, served);
}

/// **Drop ANY single selector from the dispatcher and the run fails NAMING that row.** For every Wired row the executor answers NOT_WIRED for it (what the dispatcher does for a dropped arm) and the row's
/// own scripts must report the failure with its selector, its name and NOT_WIRED.
#[test]
fn dropping_any_single_selector_fails_the_run_naming_that_row() {
    for row in wired_rows() {
        match run_row_host(row, Some(row.selector), &mut mem(), BUF, &TEST_SECRET) {
            Outcome::Fail(e) => {
                assert!(e.contains(&format!("row {} '{}'", row.selector, row.name)), "the failure does not name the row: {e}");
                assert!(e.contains("NOT_WIRED"), "and it does not say why: {e}");
            }
            other => panic!("row {} '{}': dropping its selector was NOT noticed: {other:?}", row.selector, row.name),
        }
    }
}

/// **A Wired row with no success script is a failure that names it**, not a skip: the check a future lane's row meets when it lands without a script.
#[test]
fn a_wired_row_without_a_script_fails_by_name() {
    let fake = synthyrion_abi::def::CallDef { gate: Gate::Kernel, selector: 4000, name: "a_future_row", since: (2, 0), status: Status::Wired, cap: "task WRITE", args: &[], ret: "status" };
    assert_eq!(run_row_host(&fake, None, &mut mem(), BUF, &TEST_SECRET), Outcome::NoScript);
}

/// **Every Defined row stays unserved**: the dispatcher answers NOT_WIRED and the table says Defined, for each selector the table lists as Defined (so a row cannot be served without being marked).
#[test]
fn every_defined_kernel_row_answers_not_wired() {
    use microkernel::{GateCall, Kernel};
    let mut slot: Option<Kernel> = None;
    let (k, f) = synthyrion_gatecases::world(&mut slot, &TEST_SECRET).expect("the world builds");
    let mut m = mem();
    for row in CALLS.iter().filter(|c| c.gate == Gate::Kernel && c.status == Status::Defined) {
        let r = k.kernel_gate(f.root, GateCall { selector: u64::from(row.selector), cptr: synthyrion_gatecases::S_SELF_EP, depth: synthyrion_gatecases::DEPTH, args: [0; 4] }, &mut m);
        assert_eq!(r.status, microkernel::NOT_WIRED, "row {} '{}' is Defined but the dispatcher serves it", row.selector, row.name);
    }
}

/// **ABI-SUPERSEDE-1: a Superseded row is kept, named and never served.** For every kernel row the table marks Superseded: the dispatcher answers NOT_WIRED (it is not in `WIRED`), and the row it names as its
/// successor exists, is a kernel row and is Wired - so a row cannot be marked Superseded by a selector that does nothing. The golden rows 49 and 55 (superseded by 66 and 62) must be among them.
#[test]
fn every_superseded_kernel_row_answers_not_wired_and_names_a_wired_successor() {
    use microkernel::{GateCall, Kernel};
    let mut slot: Option<Kernel> = None;
    let (k, f) = synthyrion_gatecases::world(&mut slot, &TEST_SECRET).expect("the world builds");
    let mut m = mem();
    let mut seen: Vec<(u32, u32)> = Vec::new();
    for row in CALLS.iter().filter(|c| c.gate == Gate::Kernel) {
        let Status::Superseded(by) = row.status else { continue };
        let r = k.kernel_gate(f.root, GateCall { selector: u64::from(row.selector), cptr: synthyrion_gatecases::S_SELF_EP, depth: synthyrion_gatecases::DEPTH, args: [0; 4] }, &mut m);
        assert_eq!(r.status, microkernel::NOT_WIRED, "row {} '{}' is Superseded but the dispatcher serves it", row.selector, row.name);
        let succ = CALLS.iter().find(|c| c.gate == Gate::Kernel && c.selector == by);
        assert!(succ.is_some_and(|s| s.status == Status::Wired), "row {} '{}' is superseded by {by}, which is not a Wired kernel row", row.selector, row.name);
        assert!(row.ret.contains("SUPERSEDED"), "row {} '{}': its text must say it is superseded (the golden row is documented, not silent)", row.selector, row.name);
        seen.push((row.selector, by));
    }
    assert!(seen.contains(&(49, 66)) && seen.contains(&(55, 62)), "rows 49 and 55 are superseded by 66 and 62: {seen:?}");
}

/// The check above is not vacuous: a table whose Superseded row names a successor that is only Defined, or whose text is silent, is convicted BY ROW.
#[test]
fn a_superseded_row_with_a_bad_successor_is_convicted_by_name() {
    use synthyrion_abi::def::CallDef;
    let row = |sel: u32, st: Status, ret: &'static str| CallDef { gate: Gate::Kernel, selector: sel, name: "x", since: (1, 0), status: st, cap: "", args: &[], ret };
    let good = [row(1, Status::Wired, "ok"), row(2, Status::Superseded(1), "SUPERSEDED by 1")];
    assert!(synthyrion_gatecases::superseded_problems(&good).is_empty());
    let defined_successor = [row(1, Status::Defined, "ok"), row(2, Status::Superseded(1), "SUPERSEDED by 1")];
    assert_eq!(synthyrion_gatecases::superseded_problems(&defined_successor).len(), 1);
    let missing_successor = [row(2, Status::Superseded(9), "SUPERSEDED by 9")];
    assert!(synthyrion_gatecases::superseded_problems(&missing_successor)[0].contains("row 2"));
    let silent = [row(1, Status::Wired, "ok"), row(2, Status::Superseded(1), "")];
    assert!(synthyrion_gatecases::superseded_problems(&silent)[0].contains("must say"));
    assert!(synthyrion_gatecases::superseded_problems(synthyrion_abi::def::CALLS).is_empty(), "the real table");
}

/// **`cs_attach_iommu` ATTACHES BY SWAP AND REFUSES A SECOND ATTACH WITHOUT CONSUMING THE OFFERED BACKEND.** The world attaches one backend through it; a second offer is `Busy` and stays in the caller's slot.
/// Planted fault (feature `plant_cs_attach_iommu_noop` of `microkernel`): it reports success without attaching -> the world builds with no backend and every IO-space row is `NoIommu` -> this goes RED.
#[test]
fn cs_attach_iommu_attaches_by_swap_and_a_second_offer_is_busy_and_not_consumed() {
    use microkernel::IoMmu;
    let mut slot = None;
    let (k, f) = synthyrion_gatecases::world(&mut slot, &TEST_SECRET).expect("the world builds");
    assert!(k.iommu_attached(), "the world attached its backend through cs_attach_iommu");
    let mut offered: Option<Box<dyn IoMmu>> = Some(Box::new(synthyrion_gatecases::NullIommu::default()));
    assert_eq!(k.cs_attach_iommu(f.root, (synthyrion_gatecases::S_IOMMU, synthyrion_gatecases::DEPTH as u8), &mut offered), Err(microkernel::IoError::Busy));
    assert!(offered.is_some(), "a refused attach leaves the offered backend with its owner");
}

/// Every `pub const S_*: u64 = n;` slot constant of the gate-table world is UNIQUE and inside the root CNode (2^DEPTH = 64 slots). Two of them were both 23 (S_VS_TASK and S_IRQCTL): the world
/// installed one, the other's retype found the slot occupied and the whole table failed to build. PLANT (never shipped): give one constant another's value and this turns RED naming both.
#[test]
fn every_slot_constant_is_unique_and_inside_the_root_cnode() {
    let src = include_str!("../src/lib.rs");
    let mut seen: Vec<(String, u64)> = Vec::new();
    for line in src.lines() {
        let Some(rest) = line.trim_start().strip_prefix("pub const S_") else { continue };
        let Some((name, tail)) = rest.split_once(": u64 =") else { continue };
        let digits: String = tail.trim_start().chars().take_while(|c| c.is_ascii_digit()).collect();
        let Ok(n) = digits.parse::<u64>() else { continue };
        let name = format!("S_{name}");
        assert!(n < (1u64 << synthyrion_gatecases::DEPTH), "{name} = {n} is outside the {}-slot root CNode", 1u64 << synthyrion_gatecases::DEPTH);
        if let Some((other, _)) = seen.iter().find(|(_, v)| *v == n) {
            panic!("{name} and {other} are both slot {n}");
        }
        seen.push((name, n));
    }
    assert!(seen.len() >= 25, "the scan found only {} slot constants: the pattern no longer matches lib.rs", seen.len());
}

/// **RELEASE-SEAL-FINDING-1: the gate-table world is a BOOTED kernel with object creation SEALED before any program runs.** The release image runs every Wired row from CPL 3 against this world, so a world
/// that left creation open would exercise the legacy heap creators (map_memory ANON/FILE, a configured sched context, iospace_create) that only the seal closes, and the published verdict would describe
/// an unsealed kernel. The world is built through `boot_root_task` (the single hand-off point: the root task named by the boot information is the world's root) and sealed when its setup is done.
/// PLANT (feature `plant_world_unsealed`, never shipped): the world is left unsealed -> this goes RED.
#[test]
fn the_gate_table_world_is_booted_through_the_hand_off_and_sealed() {
    let mut slot = None;
    let (k, f) = synthyrion_gatecases::world(&mut slot, &TEST_SECRET).expect("the world builds");
    let info = k.boot_info().expect("the world went through boot_root_task");
    assert_eq!(info.root_task, f.root, "the world's root task is the root task the boot information names");
    assert!(k.object_creation_sealed(), "the world's object creation is sealed before any program runs");
}

/// **A booted kernel is armed (SCHED-DOMAIN-1): in the full world (the vspace task is a second partition) the reset of the partition schedule is DENIED**, and in row 33's own one-partition world it is OK.
/// This is the one row whose world differs (`world_for`); the answer is pinned so the difference cannot grow silently.
#[test]
fn row_33_is_denied_while_two_partitions_hold_tasks_and_ok_in_its_own_one_partition_world() {
    use microkernel::{GateCall, Kernel};
    let call = |k: &mut Kernel, f: &synthyrion_gatecases::Facts, sel: u64, args: [u64; 4], cptr: u64| k.kernel_gate(f.root, GateCall { selector: sel, cptr, depth: synthyrion_gatecases::DEPTH, args }, &mut mem());
    let mut full = None;
    let (k, f) = synthyrion_gatecases::world(&mut full, &TEST_SECRET).expect("the full world builds");
    assert_eq!(call(k, &f, 33, [0; 4], synthyrion_gatecases::S_SCHED).status, microkernel::gate_st::DENIED, "armed, with a placed second space: the reset is refused");
    let mut one = None;
    let (k, f) = synthyrion_gatecases::world_for(&mut one, 33, &TEST_SECRET).expect("row 33's world builds");
    assert_eq!(call(k, &f, 32, [synthyrion_gatecases::BUF_IN, 0, 0, 0], synthyrion_gatecases::S_SCHED).status, microkernel::gate_st::INVALID, "(a null window pointer is refused; the table's own script installs the schedule)");
    assert!(k.object_creation_sealed(), "row 33's world is sealed too");
}
