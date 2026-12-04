// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F21 U4 (lane KERNEL-VSPACE): rows 90 `frame_flush` and 91 `frame_unify` EXECUTE the validated plan through the arch layer's cache executor. Host test of the model kernel with a RECORDING executor (an
//! ordinary function writing atomics): the instructions themselves run in the boot image's scene (`vspace_scene`, VM). One test function, because the executor records into process-wide statics.
//! Planted faults (cargo features, never shipped): `plant_cache_exec_before_check`, `plant_cache_cap_missing`, `plant_cache_unify_flushes`:
//! `cargo test -p microkernel --test gate_cache_exec --features <plant>`.
#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, MAX_FLUSH_LINES, SLOT_FIRST_UNTYPED};

struct NoMem;
impl UserMem for NoMem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, _: u64, _: &[u8]) -> bool {
        false
    }
}

static CALLS: AtomicU64 = AtomicU64::new(0);
static FIRST: AtomicU64 = AtomicU64::new(0);
static COUNT: AtomicU64 = AtomicU64::new(0);
static UNIFY: AtomicU64 = AtomicU64::new(0);

fn recorder(first: u64, count: u64, unify: bool) -> u64 {
    CALLS.fetch_add(1, SeqCst);
    FIRST.store(first, SeqCst);
    COUNT.store(count, SeqCst);
    UNIFY.store(u64::from(unify), SeqCst);
    count
}

fn calls() -> u64 {
    CALLS.load(SeqCst)
}

const DEPTH: u64 = 6;
const S_FRAME: u64 = 30;
const S_BIG: u64 = 31;

fn call(sel: u64, cptr: u64, args: [u64; 4]) -> GateCall {
    GateCall { selector: sel, cptr, depth: DEPTH, args }
}

/// **The executor runs the VALIDATED plan, once per accepted call, and never for a refused one.** A 4 KiB frame and a 2 MiB frame sit in the root CNode. Row 90 over bytes `[63, 65)` of the small frame runs the
/// executor on 2 lines starting at the frame's first line; row 91 runs it with `unify = true`; a range past the frame, an empty range, a capability without READ and an empty slot run it NOT AT ALL; a range of
/// more than `MAX_FLUSH_LINES` lines is `EXHAUSTED` and runs nothing, while exactly the cap runs. Without an installed executor the rows still answer the line count. Installing one needs the schedule authority.
/// Planted faults: `plant_cache_exec_before_check` (the raw range is executed before validation), `plant_cache_cap_missing` (a 2 MiB flush is accepted), `plant_cache_unify_flushes` (a unify is executed as a flush) -> RED.
#[test]
fn the_executor_runs_the_validated_plan_once_and_never_for_a_refused_call() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.cache.0001synt.microkernel.gate.cache.0001");
    let rt = k.boot_root_task(&[1100], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    let root = rt.info.root_task;
    let ut = rt.untyped[0];
    let frame = k.retype(&ut, RetypeKind::Frame, 1).expect("frame")[0];
    let big = k.retype(&ut, RetypeKind::Frame2M, 1).expect("2 MiB frame")[0];
    let rw = Rights::READ.union(Rights::WRITE);
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_FRAME as usize, ObjKind::Memory, frame.object(), rw, 0).expect("slot");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_BIG as usize, ObjKind::Memory, big.object(), rw, 0).expect("slot");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, 32, ObjKind::Memory, frame.object(), Rights::WRITE, 0).expect("write-only slot");
    let _ = SLOT_FIRST_UNTYPED;
    let g = |k: &mut Kernel, sel: u64, cptr: u64, args: [u64; 4]| k.kernel_gate(root, call(sel, cptr, args), &mut NoMem);

    // no executor yet: the plan is still answered, nothing runs
    let r = g(&mut k, 90, S_FRAME, [0, 4096, 0, 0]);
    assert_eq!((r.status, r.value), (st::OK, 64));
    assert_eq!(calls(), 0, "no executor is installed");
    // installing one needs the schedule authority
    let ut_cap = rt.untyped[0];
    assert!(k.set_cache_executor(&ut_cap, recorder).is_err(), "a capability that is not the schedule authority cannot install code that runs in a call");
    assert_eq!(k.set_cache_executor(&rt.schedule, recorder), Ok(()));

    let base = k.frame_base(&frame).expect("the frame's base address");
    let r = g(&mut k, 90, S_FRAME, [63, 2, 0, 0]);
    assert_eq!((r.status, r.value), (st::OK, 2));
    assert_eq!((calls(), COUNT.load(SeqCst), UNIFY.load(SeqCst)), (1, 2, 0), "one run, two lines, a flush");
    assert_eq!(FIRST.load(SeqCst), base, "starting at the frame's first line");
    let r = g(&mut k, 91, S_FRAME, [0, 64, 0, 0]);
    assert_eq!((r.status, r.value), (st::OK, 1));
    assert_eq!((calls(), UNIFY.load(SeqCst)), (2, 1), "row 91 is a unify, not a flush");

    // refused calls run nothing
    let before = calls();
    assert_eq!(g(&mut k, 90, S_FRAME, [4096, 1, 0, 0]).status, 13, "past the frame");
    assert_eq!(g(&mut k, 90, S_FRAME, [0, 0, 0, 0]).status, 12, "empty");
    assert_eq!(g(&mut k, 90, 32, [0, 64, 0, 0]).status, st::DENIED, "no READ");
    assert_eq!(g(&mut k, 90, 40, [0, 64, 0, 0]).status, st::LOOKUP, "an empty slot");
    assert_eq!(calls(), before, "a refused call executed nothing");

    // the cap: exactly MAX_FLUSH_LINES lines run, one more is refused and runs nothing
    let cap_bytes = MAX_FLUSH_LINES * 64;
    let r = g(&mut k, 90, S_BIG, [0, cap_bytes, 0, 0]);
    assert_eq!((r.status, r.value), (st::OK, MAX_FLUSH_LINES), "exactly the cap runs");
    assert_eq!(COUNT.load(SeqCst), MAX_FLUSH_LINES);
    let before = calls();
    assert_eq!(g(&mut k, 90, S_BIG, [0, cap_bytes + 64, 0, 0]).status, st::EXHAUSTED, "one line more than the cap: split the range");
    assert_eq!(calls(), before, "and nothing ran");
}
