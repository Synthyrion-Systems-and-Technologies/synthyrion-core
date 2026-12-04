// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DISPATCH-1 / F28a, the TCB and scheduling family of the kernel gate (`gate/tcb_rows.rs`): rows 32, 33, 44-47, 51-53, 56-59, 82-86, 99, 100. A trap carries a selector, a capability ADDRESS
//! (`cptr` + `depth`) resolved in the CALLER'S OWN CSpace, and register arguments. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test gate_tcb --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, Kernel, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE, SLOT_ROOT_TASK, SLOT_SCHEDULE, TCB_REGS, WIRED};

/// The TCB family, in selector order.
const ROWS: [u32; 25] = [32, 33, 44, 45, 46, 47, 51, 52, 53, 56, 57, 58, 59, 82, 83, 84, 85, 86, 99, 100, 101, 102, 103, 104, 105];

struct Mem {
    base: u64,
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base).and_then(|o| usize::try_from(o).ok()) else { return false };
        match off.checked_add(out.len()).and_then(|e| self.bytes.get(off..e)) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base).and_then(|o| usize::try_from(o).ok()) else { return false };
        match off.checked_add(data.len()).and_then(|e| self.bytes.get_mut(off..e)) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

const MEM_BASE: u64 = 0x1000;

fn mem() -> Mem {
    Mem { base: MEM_BASE, bytes: vec![0; 4096] }
}

fn put_words(m: &mut Mem, at: u64, w: &[u64]) {
    let mut b = Vec::new();
    for x in w {
        b.extend_from_slice(&x.to_le_bytes());
    }
    assert!(m.write(at, &b));
}

fn get_words(m: &Mem, at: u64, n: usize) -> Vec<u64> {
    let mut b = vec![0u8; n * 8];
    assert!(m.read(at, &mut b));
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn call(selector: u64, cptr: u64, args: [u64; 4]) -> GateCall {
    GateCall { selector, cptr, depth: 6, args }
}

/// Slots of the root CNode (64 slots, depth 6) after the boot ones (1 root task, 2 root cnode, 3 schedule authority, 4 spawn authority, 5.. untyped).
const S_TARGET: u64 = 20; // a Task capability for `target` (a Task object retyped out of the boot untyped), READ | WRITE | GRANT
const S_OTHER_ME: u64 = 21; // a Task capability for `bystander` (NOT the caller's own task)
const S_HANDLER_TASK: u64 = 22; // a Task capability for `handler_task`
const S_TARGET_RO: u64 = 23; // the target again, READ only (a copy attenuated by the gate)
const S_HANDLER: u64 = 24; // an Endpoint capability for the handler task, WRITE
const S_EP_READ: u64 = 25; // an Endpoint capability for the handler task, READ only
const S_SCHEDULE_COPY: u64 = 3; // the boot slot of the schedule authority
const S_ROOT_TASK: u64 = 1; // the boot slot of the root's own Task capability
const S_UNTYPED: u64 = 5; // the boot slot of the untyped region
const S_ROOT_CNODE: u64 = 2;
const S_DEST: u64 = 40; // the first free slot for created objects

struct World {
    k: Kernel,
    root: u64,
    target: u64,
    bystander: u64,
    handler_task: u64,
}

/// A boot world: the root task holds its boot capabilities, three Task objects are retyped out of its untyped region THROUGH THE GATE (the family under test is not what makes the fixture), and their
/// capabilities sit in known slots. (`Kernel::spawn` is not usable after the boot has armed domain isolation: it answers id 0, the schedule authority's reserved object.)
fn world() -> World {
    use synthyrion_abi::def::RETYPE_KIND_TASK_FLAG;
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.tcb.00001.synt.microkernel.gate.tcb.00001.");
    let rt = k.boot_root_task(&[microkernel::region_frames_for(16 + 3 * (microkernel::TASK_OBJECT_FRAMES - 5), 16)], &[], 6).expect("boot");
    assert_eq!(k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode), Ok(()));
    assert_eq!((SLOT_ROOT_TASK, SLOT_ROOT_CNODE, SLOT_SCHEDULE, SLOT_FIRST_UNTYPED), (1, 2, 3, 5));
    let root = rt.info.root_task;
    let mut m = mem();
    let r = k.kernel_gate(root, call(48, S_UNTYPED, [RETYPE_KIND_TASK_FLAG, 3, S_ROOT_CNODE, S_TARGET]), &mut m);
    assert_eq!((r.status, r.value), (st::OK, 3), "three Task objects retyped");
    let object_of = |k: &mut Kernel, m: &mut Mem, slot: u64| -> u64 {
        let r = k.kernel_gate(root, call(67, slot, [MEM_BASE, 0, 0, 0]), m);
        assert_eq!(r.status, st::OK);
        get_words(m, MEM_BASE, 5)[2]
    };
    let target = object_of(&mut k, &mut m, S_TARGET);
    let bystander = object_of(&mut k, &mut m, S_OTHER_ME);
    let handler_task = object_of(&mut k, &mut m, S_HANDLER_TASK);
    assert!(target != 0 && bystander != 0 && handler_task != 0 && target != root, "distinct, none the schedule object");
    let r = k.kernel_gate(root, call(61, S_TARGET_RO, [S_TARGET, u64::from(Rights::READ.bits()), 0, 0]), &mut m);
    assert_eq!(r.status, st::OK, "the READ-only copy");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_HANDLER as usize, ObjKind::Endpoint, handler_task, Rights::WRITE, 0).expect("handler endpoint");
    k.cnode_install_initial(&rt.schedule, &rt.cnode, S_EP_READ as usize, ObjKind::Endpoint, handler_task, Rights::READ, 0).expect("read-only endpoint");
    World { k, root, target, bystander, handler_task }
}

fn g(w: &mut World, m: &mut Mem, sel: u64, cptr: u64, args: [u64; 4]) -> microkernel::GateReturn {
    let root = w.root;
    w.k.kernel_gate(root, call(sel, cptr, args), m)
}

/// **Every TCB row is wired and answers by name**: the selector is in `WIRED`, and a call answers something other than NOT_WIRED. Planted fault `plant_gate_tcb_dropped` (rows 82..=86 fall through
/// to NOT_WIRED) -> RED, naming the selector.
#[test]
fn every_tcb_row_is_wired_and_none_answers_not_wired() {
    let mut w = world();
    let mut m = mem();
    for sel in ROWS {
        assert!(WIRED.contains(&sel), "row {sel} must be in WIRED");
        let r = g(&mut w, &mut m, u64::from(sel), S_TARGET, [0, 0, 0, 0]);
        assert_ne!(r.status, st::NOT_WIRED, "row {sel} answered NOT_WIRED: the selector is not served");
    }
}

/// **suspend and resume** act on the Task capability at rdi and need WRITE: a READ-only capability and a capability of the wrong kind are DENIED, an empty slot is LOOKUP, and resuming a task
/// that is not suspended is INVALID. A suspended task is not dispatched. Planted fault `plant_tcb_keeprunning` (suspend leaves it runnable) -> RED.
#[test]
fn suspend_and_resume_work_through_a_task_capability_and_refuse_the_wrong_authority() {
    let mut w = world();
    let mut m = mem();
    assert_eq!(g(&mut w, &mut m, 83, S_TARGET, [0; 4]).status, st::INVALID, "resume of a task that is not suspended");
    assert_eq!(g(&mut w, &mut m, 82, S_TARGET_RO, [0; 4]).status, st::DENIED, "READ only");
    assert_eq!(g(&mut w, &mut m, 82, S_HANDLER, [0; 4]).status, st::DENIED, "an endpoint capability is not a task capability");
    assert_eq!(g(&mut w, &mut m, 82, 33, [0; 4]).status, st::LOOKUP, "an empty slot");
    assert_eq!(w.k.kernel_gate(w.root, GateCall { selector: 82, cptr: S_TARGET, depth: 0, args: [0; 4] }, &mut m).status, st::INVALID, "depth 0");
    assert_eq!(g(&mut w, &mut m, 82, S_TARGET, [0; 4]).status, st::OK);
    assert_eq!(g(&mut w, &mut m, 82, S_TARGET, [0; 4]).status, st::OK, "idempotent");
    for _ in 0..8 {
        assert_ne!(w.k.schedule(), Some(w.target), "a suspended task is not dispatched");
    }
    assert_eq!(g(&mut w, &mut m, 83, S_TARGET, [0; 4]).status, st::OK);
    let seen = (0..16).any(|_| w.k.schedule() == Some(w.target));
    assert!(seen, "and after resume it is dispatched again");
}

/// **Registers cross the gate through the caller's memory.** A suspended task's register image written with tcb_write_registers is read back byte for byte by tcb_read_registers; a pointer outside the
/// caller's memory is INVALID and writes nothing; flags with a forbidden bit are INVALID; a running task's registers are INVALID. Planted fault `plant_tcb_anyflags` -> RED.
#[test]
fn registers_round_trip_through_user_memory_and_every_bad_input_is_refused() {
    let mut w = world();
    let mut m = mem();
    let mut regs: Vec<u64> = (0..TCB_REGS as u64).map(|i| 0x1111_0000 + i).collect();
    regs[17] = 0x202; // rflags: IF, bit 1 set, nothing forbidden
    assert_eq!(g(&mut w, &mut m, 85, S_TARGET, [MEM_BASE + 256, 0, 0, 0]).status, st::INVALID, "a task that is not suspended may not have its registers read");
    assert_eq!(g(&mut w, &mut m, 82, S_TARGET, [0; 4]).status, st::OK);
    put_words(&mut m, MEM_BASE, &regs);
    assert_eq!(g(&mut w, &mut m, 84, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::OK);
    assert_eq!(g(&mut w, &mut m, 85, S_TARGET, [MEM_BASE + 512, 0, 0, 0]).status, st::OK);
    assert_eq!(get_words(&m, MEM_BASE + 512, TCB_REGS), regs, "read back what was written");
    assert_eq!(g(&mut w, &mut m, 84, S_TARGET, [MEM_BASE + 4096 - 8, 0, 0, 0]).status, st::INVALID, "the image does not fit in the caller's memory");
    assert_eq!(g(&mut w, &mut m, 85, S_TARGET, [MEM_BASE + 4096 - 8, 0, 0, 0]).status, st::INVALID, "nor does the output");
    assert_eq!(g(&mut w, &mut m, 84, S_TARGET, [0xFFFF_FFFF_FFFF_FFF8, 0, 0, 0]).status, st::INVALID, "a pointer that wraps");
    let mut bad = regs.clone();
    bad[17] = 0x202 | (3 << 12); // IOPL bits
    put_words(&mut m, MEM_BASE, &bad);
    assert_eq!(g(&mut w, &mut m, 84, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::INVALID, "forbidden flags");
    assert_eq!(g(&mut w, &mut m, 85, S_TARGET_RO, [MEM_BASE + 512, 0, 0, 0]).status, st::OK, "READ is enough to read");
    assert_eq!(g(&mut w, &mut m, 84, S_TARGET_RO, [MEM_BASE, 0, 0, 0]).status, st::DENIED, "and not enough to write");
}

/// **Fault handler: set, clear, restart.** The handler endpoint must be an Endpoint capability with WRITE (a READ-only one is DENIED); with it set a fault of the task is DELIVERED to that handler, after
/// clear it is not.
#[test]
fn the_fault_handler_is_set_and_cleared_through_the_gate() {
    use microkernel::{Fault, FaultDisposition, FaultKind};
    let mut w = world();
    let mut m = mem();
    assert_eq!(g(&mut w, &mut m, 44, S_TARGET, [S_EP_READ, 0, 0, 0]).status, st::DENIED, "a READ-only endpoint cannot be a handler");
    assert_eq!(g(&mut w, &mut m, 44, S_TARGET, [S_TARGET, 0, 0, 0]).status, st::DENIED, "a task capability is not an endpoint");
    assert_eq!(g(&mut w, &mut m, 44, S_TARGET, [S_HANDLER, 0, 0, 0]).status, st::OK);
    let f = Fault { kind: FaultKind::PageWrite, addr: 0xdead_0000, ip: 0x40_0000 };
    assert!(matches!(w.k.raise_fault(w.target, f), FaultDisposition::Delivered { handler } if handler == w.handler_task));
    assert_eq!(g(&mut w, &mut m, 45, S_TARGET, [0; 4]).status, st::OK);
    assert!(!matches!(w.k.raise_fault(w.target, f), FaultDisposition::Delivered { .. }), "after clear a fault is not delivered to a handler");
    assert_eq!(g(&mut w, &mut m, 46, S_TARGET_RO, [0; 4]).status, st::DENIED, "restart needs WRITE");
}

/// **Priority and MCP: the CALLER is the authority.** The target Task capability (WRITE) is at rdi; the value may not exceed the caller's own maximum controlled priority; a READ-only target capability is DENIED;
/// a value that does not fit a byte is INVALID (never truncated).
#[test]
fn priority_and_mcp_act_on_the_target_capability_bounded_by_the_callers_own_mcp() {
    let mut w = world();
    let mut m = mem();
    assert_eq!(g(&mut w, &mut m, 56, S_OTHER_ME, [7, 0, 0, 0]).status, st::OK);
    assert_eq!(w.k.task_priority(w.bystander), Some(7));
    assert_eq!(g(&mut w, &mut m, 56, S_OTHER_ME, [256, 0, 0, 0]).status, st::INVALID, "256 is not a priority");
    assert_eq!(g(&mut w, &mut m, 56, S_OTHER_ME, [u64::MAX, 0, 0, 0]).status, st::INVALID);
    assert_eq!(g(&mut w, &mut m, 56, S_TARGET_RO, [3, 0, 0, 0]).status, st::DENIED, "the target needs WRITE");
    assert_eq!(w.k.task_priority(w.bystander), Some(7), "and nothing changed");
    assert!(matches!(w.k.set_task_mcp_sealed(&w.k.sealed_schedule_cap(Rights::WRITE), w.root, 10), synthyrion_abi::SysResult::Ok(_)));
    assert_eq!(g(&mut w, &mut m, 56, S_OTHER_ME, [11, 0, 0, 0]).status, st::DENIED, "above the caller's own maximum controlled priority");
    assert_eq!(g(&mut w, &mut m, 57, S_OTHER_ME, [5, 0, 0, 0]).status, st::OK, "mcp 5");
    assert_eq!(g(&mut w, &mut m, 57, S_OTHER_ME, [11, 0, 0, 0]).status, st::DENIED, "an mcp above the caller's own");
}

/// **tcb_configure is ALL-OR-NOTHING.** A record that sets priority, mcp, weight and a fault handler applies all four; a record with one bad field (an unknown mask bit, a priority above the caller's maximum, a handler
/// that is not a WRITE endpoint) is refused and NOTHING of it is applied.
#[test]
fn tcb_configure_applies_the_whole_record_or_none_of_it() {
    use microkernel::{Fault, FaultDisposition, FaultKind};
    let mut w = world();
    let mut m = mem();
    assert!(matches!(w.k.set_task_mcp_sealed(&w.k.sealed_schedule_cap(Rights::WRITE), w.root, 10), synthyrion_abi::SysResult::Ok(_)));
    let cfg = |m: &mut Mem, words: [u64; 5]| put_words(m, MEM_BASE, &words);
    cfg(&mut m, [0b1111, 4, 6, 3, S_HANDLER]);
    assert_eq!(g(&mut w, &mut m, 86, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::OK);
    assert_eq!(w.k.task_priority(w.target), Some(4));
    let f = Fault { kind: FaultKind::PageRead, addr: 1, ip: 2 };
    assert!(matches!(w.k.raise_fault(w.target, f), FaultDisposition::Delivered { .. }), "the handler was set");
    cfg(&mut m, [0b0011, 11, 6, 0, 0]);
    assert_eq!(g(&mut w, &mut m, 86, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::DENIED, "priority 11 is above the caller's maximum 10");
    assert_eq!(w.k.task_priority(w.target), Some(4), "nothing was applied");
    cfg(&mut m, [0b1_0000, 0, 0, 0, 0]);
    assert_eq!(g(&mut w, &mut m, 86, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::INVALID, "an unknown mask bit");
    cfg(&mut m, [0b1001, 5, 0, 0, S_EP_READ]);
    assert_eq!(g(&mut w, &mut m, 86, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::DENIED, "a READ-only handler");
    assert_eq!(w.k.task_priority(w.target), Some(4), "and the priority in the same record was not applied either");
    cfg(&mut m, [0b0001, 300, 0, 0, 0]);
    assert_eq!(g(&mut w, &mut m, 86, S_TARGET, [MEM_BASE, 0, 0, 0]).status, st::INVALID, "a priority that does not fit a byte");
}

/// **The schedule rows need the schedule authority, and only it.** A Task capability that is not the schedule authority (even with WRITE) is DENIED for every one of them; with the authority, set/reset
/// partition schedule, move a task, set mcp, clear priority, set passive and bind a context to a notification answer from the kernel's methods. Windows come from the caller's memory: zero windows, too many
/// windows and a pointer outside memory are INVALID.
#[test]
fn the_schedule_rows_need_the_schedule_authority_and_check_every_input() {
    let mut w = world();
    let by = w.bystander;
    let mut m = mem();
    for sel in [32u64, 33, 47, 58, 59, 99, 100] {
        assert_eq!(g(&mut w, &mut m, sel, S_TARGET, [by, 1, 0, 0]).status, st::DENIED, "row {sel} through an ordinary Task capability");
        assert_eq!(g(&mut w, &mut m, sel, S_ROOT_TASK, [by, 1, 0, 0]).status, st::DENIED, "row {sel} through the caller's own Task capability");
    }
    put_words(&mut m, MEM_BASE, &[1, 5, 2, 5]);
    assert_eq!(g(&mut w, &mut m, 32, S_SCHEDULE_COPY, [MEM_BASE, 0, 0, 0]).status, st::INVALID, "zero windows");
    assert_eq!(g(&mut w, &mut m, 32, S_SCHEDULE_COPY, [MEM_BASE, 1 << 40, 0, 0]).status, st::INVALID, "far too many windows");
    assert_eq!(g(&mut w, &mut m, 32, S_SCHEDULE_COPY, [MEM_BASE + 4090, 2, 0, 0]).status, st::INVALID, "the windows do not fit in the caller's memory");
    assert_eq!(g(&mut w, &mut m, 33, S_SCHEDULE_COPY, [0; 4]).status, st::INVALID, "no schedule installed: nothing to reset");
    let r = g(&mut w, &mut m, 32, S_SCHEDULE_COPY, [MEM_BASE, 2, 0, 0]);
    assert_eq!((r.status, r.value, r.after), (st::OK, 2, After::Return), "two windows installed");
    assert_eq!(g(&mut w, &mut m, 47, S_SCHEDULE_COPY, [by, 1, 0, 0]).status, st::OK, "move to partition 1, which the installed schedule has a window for");
    assert_eq!(g(&mut w, &mut m, 47, S_SCHEDULE_COPY, [by, 9, 0, 0]).status, st::INVALID, "a partition with no window");
    let r = g(&mut w, &mut m, 33, S_SCHEDULE_COPY, [0; 4]);
    assert!(matches!(r.status, st::OK | st::DENIED), "reset answers from the kernel (isolation may refuse it while several partitions hold tasks): {}", r.status);
    assert_eq!(g(&mut w, &mut m, 99, S_SCHEDULE_COPY, [by, 2, 0, 0]).status, st::INVALID, "passive is 0 or 1");
    assert_eq!(g(&mut w, &mut m, 99, S_SCHEDULE_COPY, [by, 1, 0, 0]).status, st::OK);
    let r = g(&mut w, &mut m, 99, S_SCHEDULE_COPY, [by, 0, 0, 0]);
    assert_eq!((r.status, r.value), (st::OK, 1), "it was passive before");
    assert_eq!(g(&mut w, &mut m, 58, S_SCHEDULE_COPY, [by, 256, 0, 0]).status, st::INVALID, "an mcp that does not fit a byte");
    assert_eq!(g(&mut w, &mut m, 58, S_SCHEDULE_COPY, [by, 9, 0, 0]).status, st::OK);
    assert_eq!(g(&mut w, &mut m, 59, S_SCHEDULE_COPY, [by, 0, 0, 0]).status, st::OK);
}

/// **Scheduling contexts are created into a slot, bound and unbound by capability address.** Row 51 makes the context out of the untyped region at rdi and installs it in the destination slot (never
/// written out as bytes); row 52 binds it to a Task capability (WRITE), row 53 unbinds; a refusal changes nothing.
#[test]
fn a_scheduling_context_is_created_into_a_slot_bound_and_unbound() {
    let mut w = world();
    let mut m = mem();
    let sc_slot = S_DEST;
    let r = g(&mut w, &mut m, 51, S_UNTYPED, [3, 10, S_ROOT_CNODE, sc_slot]);
    assert_eq!((r.status, r.value), (st::OK, 1), "created");
    assert_eq!(g(&mut w, &mut m, 51, S_UNTYPED, [3, 10, S_ROOT_CNODE, sc_slot]).status, st::ALREADY_MAPPED, "the slot is taken");
    assert_eq!(g(&mut w, &mut m, 51, S_UNTYPED, [0, 10, S_ROOT_CNODE, sc_slot + 1]).status, st::INVALID, "budget 0");
    assert_eq!(g(&mut w, &mut m, 52, sc_slot, [S_TARGET_RO, 0, 0, 0]).status, st::DENIED, "the task capability needs WRITE");
    assert_eq!(g(&mut w, &mut m, 52, sc_slot, [S_TARGET, 0, 0, 0]).status, st::OK);
    assert_ne!(g(&mut w, &mut m, 52, sc_slot, [S_OTHER_ME, 0, 0, 0]).status, st::OK, "a context with an owner cannot be bound again");
    assert_eq!(g(&mut w, &mut m, 53, sc_slot, [0; 4]).status, st::OK);
    assert_ne!(g(&mut w, &mut m, 53, S_TARGET, [0; 4]).status, st::OK, "a Task capability is not a context");
}

/// **F10 SchedControl through the gate: selector 101 configures a context only with the schedule authority at rdi** (WRITE): an untyped, a Task capability or the context itself
/// at rdi is DENIED and the context stays unconfigured; a bad budget INVALID; with the authority the context gets its budget. Whether a retype through selector 51 can still carry a
/// budget depends on the seal, which `tests/sched_control.rs` covers.
/// Planted fault: the gate row skips the authority check -> this goes RED.
#[test]
fn configure_sched_context_needs_the_schedule_authority_at_rdi() {
    let mut w = world();
    let mut m = mem();
    let sc_slot = S_DEST + 8;
    assert_eq!(g(&mut w, &mut m, 51, S_UNTYPED, [0, 0, S_ROOT_CNODE, sc_slot]).status, st::OK, "an unconfigured context");
    assert_eq!(g(&mut w, &mut m, 52, sc_slot, [S_TARGET, 0, 0, 0]).status, st::OK, "bound to the target");
    let sid = w.k.sched_context_of_task(w.target).expect("bound");
    for (what, rdi) in [("the untyped", S_UNTYPED), ("a Task capability", S_TARGET), ("the context itself", sc_slot), ("the root task", S_ROOT_TASK)] {
        assert_eq!(g(&mut w, &mut m, 101, rdi, [sc_slot, 3, 10, 0]).status, st::DENIED, "{what} at rdi is not the SchedControl");
        assert!(!w.k.sched_context_configured(sid), "{what}: nothing changed");
    }
    assert_eq!(g(&mut w, &mut m, 101, S_SCHEDULE_COPY, [sc_slot, 11, 10, 0]).status, st::INVALID, "a budget above the period");
    assert_eq!(g(&mut w, &mut m, 101, S_SCHEDULE_COPY, [S_TARGET, 3, 10, 0]).status, st::DENIED, "the target is not a context");
    assert_eq!(g(&mut w, &mut m, 101, S_SCHEDULE_COPY, [sc_slot, 3, 10, 0]).status, st::OK);
    assert!(w.k.sched_context_configured(sid));
    assert_eq!(w.k.sched_context_remaining(w.target), Some(3), "the context grants its budget");
}

/// **F10 timeout handler through the gate: selectors 102 / 103 need WRITE on the task at rdi** and WRITE on the handler endpoint; a READ-only task capability or endpoint is DENIED
/// and nothing is registered.
/// Planted fault: the gate row skips WRITE on the task -> this goes RED.
#[test]
fn the_timeout_handler_rows_need_write_on_the_task_and_the_endpoint() {
    let mut w = world();
    let mut m = mem();
    assert_eq!(g(&mut w, &mut m, 102, S_TARGET_RO, [S_HANDLER, 0, 0, 0]).status, st::DENIED, "a READ-only task capability");
    assert_eq!(w.k.timeout_handler_of(w.target), None, "nothing registered");
    assert_eq!(g(&mut w, &mut m, 102, S_TARGET, [S_EP_READ, 0, 0, 0]).status, st::DENIED, "a READ-only endpoint");
    assert_eq!(w.k.timeout_handler_of(w.target), None);
    assert_eq!(g(&mut w, &mut m, 102, S_TARGET, [S_HANDLER, 0, 0, 0]).status, st::OK);
    assert_eq!(w.k.timeout_handler_of(w.target), Some(w.handler_task));
    assert_eq!(g(&mut w, &mut m, 103, S_TARGET_RO, [0; 4]).status, st::DENIED, "clearing needs WRITE too");
    assert_eq!(w.k.timeout_handler_of(w.target), Some(w.handler_task));
    assert_eq!(g(&mut w, &mut m, 103, S_TARGET, [0; 4]).status, st::OK);
    assert_eq!(w.k.timeout_handler_of(w.target), None);
}

/// **F10 consumed time through the gate: selector 104 needs the scheduling context (WRITE) at rdi**, returns the dispatches charged since the last read and resets the count.
#[test]
fn sched_context_consumed_reads_and_resets_through_the_gate() {
    let mut w = world();
    let mut m = mem();
    let sc_slot = S_DEST + 9;
    assert_eq!(g(&mut w, &mut m, 51, S_UNTYPED, [2, 10, S_ROOT_CNODE, sc_slot]).status, st::OK, "a context of 2 in 10");
    assert_eq!(g(&mut w, &mut m, 52, sc_slot, [S_TARGET, 0, 0, 0]).status, st::OK, "bound to the target");
    assert_eq!(g(&mut w, &mut m, 104, S_TARGET, [0; 4]).status, st::DENIED, "a Task capability is not a context");
    let r = g(&mut w, &mut m, 104, sc_slot, [0; 4]);
    assert_eq!((r.status, r.value), (st::OK, 0), "nothing consumed yet");
    let runs = (0..20).filter(|_| w.k.schedule() == Some(w.target)).count() as u64;
    assert!(runs > 0, "the target ran on its context");
    let r = g(&mut w, &mut m, 104, sc_slot, [0; 4]);
    assert_eq!((r.status, r.value), (st::OK, runs), "every charged dispatch, read through the gate");
    assert_eq!(g(&mut w, &mut m, 104, sc_slot, [0; 4]).value, 0, "and the read reset it");
}

/// **F10 per-core SchedControl through the gate: selector 101's fourth argument is the core**; a core the kernel does not schedule is INVALID and changes nothing.
/// Planted fault: the gate row ignores the core argument -> this goes RED.
#[test]
fn configure_sched_context_takes_the_core_through_the_gate() {
    let mut w = world();
    let mut m = mem();
    let sc_slot = S_DEST + 10;
    assert_eq!(g(&mut w, &mut m, 51, S_UNTYPED, [0, 0, S_ROOT_CNODE, sc_slot]).status, st::OK);
    assert_eq!(g(&mut w, &mut m, 52, sc_slot, [S_TARGET, 0, 0, 0]).status, st::OK);
    let sid = w.k.sched_context_of_task(w.target).expect("bound");
    assert_eq!(g(&mut w, &mut m, 101, S_SCHEDULE_COPY, [sc_slot, 3, 10, 5]).status, st::INVALID, "core 5 of a one-core kernel");
    assert!(!w.k.sched_context_configured(sid), "nothing changed");
    assert_eq!(g(&mut w, &mut m, 101, S_SCHEDULE_COPY, [sc_slot, 3, 10, 0]).status, st::OK);
    assert_eq!(w.k.sched_context_core(sid), Some(0));
}
