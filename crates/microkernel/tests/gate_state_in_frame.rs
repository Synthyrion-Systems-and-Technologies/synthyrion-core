// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S IPC GATE STATE LIVES IN ITS OWN FRAME, NOT IN FOUR KERNEL TABLES** (F6/F7 IPC-GATE-STATE-1). Where a gate call asked the reply's capabilities to land (`call_recv`), the one-shot reply
//! capability a task last received a call with (`gate_reply`), the mark of a task blocked in a gate wait with the word a signal handed it (`gate_wait`) and the capabilities a reply carries to a
//! blocked caller (`reply_xfer`) were `KernelX` `BTreeMap`s keyed by task id. They are now one sealed piece of the task's own frame (`ipcx/taskxgate.rs`), so holding them allocates NOTHING.
//!
//! What this measures (the workspace's counting allocator): two RETYPED tasks drive the real gate (`kernel_gate`), and at each point where one of the four is HELD the live kernel heap is exactly
//! where it was before the step: the call that records `call_recv` and blocks, the receive that parks `gate_reply`, the wait that records `gate_wait`, the signal that hands it a word. The values
//! really are held (the reply is made, the caller resumes with the answer, the waiter resumes with the word), so a measurement that saw nothing is refused. RED before the move: the first insert into
//! each map allocated a node. Planted fault (feature `plant_gate_state_heap`): every gate-state update leaks a 64 B heap block again -> RED.
#![allow(deprecated)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{After, GateCall, Kernel, ModelRam, RetypeKind, UserMem};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA: usize = 4096;

struct Mem {
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(0x1000) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

fn gate(k: &mut Kernel, who: u64, sel: u64, cptr: u64, args: [u64; 4], m: &mut Mem) -> microkernel::GateReturn {
    k.kernel_gate(who, GateCall { selector: sel, cptr, depth: 3, args }, m)
}

#[test]
fn the_four_gate_facts_of_a_retyped_task_keep_no_kernel_heap() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.gate.frame.0001synt.microkernel.gate.frame.0001", ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's window"))).is_ok());
    let rt = k.boot_root_task(&[2600], &[], 8).expect("boot");
    let ut = rt.untyped[0];
    let mk_task = |k: &mut Kernel| {
        let cap = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
        k.retyped_task_id(&cap).expect("its id")
    };
    let (t, srv) = (mk_task(&mut k), mk_task(&mut k));
    let root_t = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t's CNode").remove(0);
    let root_s = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("srv's CNode").remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let rw = Rights::READ.union(Rights::WRITE);
    let n = k.create_notification();
    k.cnode_install_initial(&auth, &root_t, 1, ObjKind::Endpoint, srv, rw, 0).expect("t -> srv");
    k.cnode_install_initial(&auth, &root_t, 4, ObjKind::Notification, n, Rights::READ, 0).expect("t waits on n");
    k.cnode_install_initial(&auth, &root_s, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv's own endpoint");
    k.cnode_install_initial(&auth, &root_s, 3, ObjKind::Notification, n, Rights::WRITE, 5).expect("srv signals n");
    assert_eq!(k.set_task_cspace(&auth, t, &root_t), Ok(()));
    assert_eq!(k.set_task_cspace(&auth, srv, &root_s), Ok(()));
    let mut m = Mem { bytes: vec![0; 4096] };
    // NO warm-up in any step: a map that was filled and emptied once keeps nothing, but its first node is exactly the allocation this test exists to catch

    // t CALLS srv naming a receive CNode for the reply's capabilities (args[3] = cptr << 16 | first slot): `call_recv` is recorded and t blocks
    let (r, d_call) = synthyrion_testalloc::measure(|| gate(&mut k, t, 34, 1, [0x1234, 0, 0, (1 << 16) | 2], &mut m));
    assert_eq!((r.status, r.after), (st::OK, After::Block), "the call blocks its caller");
    assert_eq!(live(&d_call), 0, "a call that records its receive spec allocated {} B of kernel heap (a call_recv map again?)", live(&d_call));

    // srv RECEIVES the call: its reply capability is parked (`gate_reply`)
    let (r, d_recv) = synthyrion_testalloc::measure(|| gate(&mut k, srv, 37, 1, [0x1000, 0, 0, 0], &mut m));
    assert_eq!((r.status, r.value), (st::OK, 2), "a CALL arrives");
    assert_eq!(live(&d_recv), 0, "a receive that parks the reply capability allocated {} B of kernel heap (a gate_reply map again?)", live(&d_recv));

    // srv REPLIES: the one-shot capability is used, t resumes with the answer
    let (r, d_reply) = synthyrion_testalloc::measure(|| gate(&mut k, srv, 35, 0, [0x4321, 0, 0, 0], &mut m));
    assert_eq!((r.status, r.value), (st::OK, 0), "the reply is accepted (so the reply capability WAS held)");
    assert_eq!(live(&d_reply), 0, "a reply allocated {} B of kernel heap", live(&d_reply));
    assert_eq!(k.gate_resume_value(t), (st::OK, 0x4321), "t resumes with the answer (so the call really was recorded)");
    let again = gate(&mut k, srv, 35, 0, [1, 0, 0, 0], &mut m);
    assert_eq!(again.status, st::INVALID, "the reply capability was single use");

    // t WAITS on the notification: `gate_wait` is recorded, t blocks
    let (r, d_wait) = synthyrion_testalloc::measure(|| gate(&mut k, t, 39, 4, [0; 4], &mut m));
    assert_eq!((r.status, r.after), (st::OK, After::Block), "the wait blocks");
    assert_eq!(live(&d_wait), 0, "a wait that records its mark allocated {} B of kernel heap (a gate_wait map again?)", live(&d_wait));
    // srv SIGNALS: the word is handed to the waiter in place
    let (r, d_sig) = synthyrion_testalloc::measure(|| k.cs_signal(srv, 3, 3));
    assert_eq!(r, synthyrion_abi::SysResult::Ok(0));
    assert_eq!(live(&d_sig), 0, "a signal that hands a waiting task its word allocated {} B of kernel heap", live(&d_sig));
    assert_eq!(k.gate_resume_value(t), (st::OK, 5), "t resumes with the badge word (so the wait mark WAS held)");
}
