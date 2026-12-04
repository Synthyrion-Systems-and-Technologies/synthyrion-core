// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE PIECE-LEVEL HEAP-VS-FRAME DIFFERENTIAL** (HEAP-1 unit 1b-2). A heap row and a frame row start from the same values; the SAME 3,000 random updates (core, scalar IPC and call pieces) go to both
//! through the one piece API; after EVERY update the two rows read equal (core, scalar, call state, `is_held`, `held_by_other`). The row's storage is invisible to every reader. (The kernel-level
//! differential is the existing suites, which now run on frame rows, and `sel4_equiv` in the heavy set.)
use super::*;
use crate::ipcx::{CallResult, CallState};
use crate::taskrow::TaskCore;

fn one_framed_task() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.taskdiff.0001..synt.microkernel.taskdiff.0001..");
    let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 2, 2).expect("a region for one task object");
    let caps = k.retype(&ut, RetypeKind::Task, 1).expect("a task retyped");
    let id = k.retyped_task_id(&caps[0]).expect("a task id");
    (k, id)
}

#[test]
fn a_model_and_a_frame_row_read_equal_after_every_one_of_3000_random_updates() {
    let (mut k, fid) = one_framed_task();
    // the same starting values
    let (c0, x0, k0) = {
        let t = k.tasks.get(&fid).expect("row");
        (t.core(&k.spaces.obj_ram), t.x(&k.spaces.obj_ram), t.ipc_call(&k.spaces.obj_ram))
    };
    let (mut mc, mut mx, mut mk) = (c0, x0, k0.clone());
    let mut r = 0x1B87_3593_9E37_79B9u64;
    let mut next = move || {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        r
    };
    for step in 0..3000u32 {
        let (a, b, c) = (next(), next(), next());
        match a % 3 {
            0 => {
                let f = move |p: &mut TaskCore| {
                    p.runnable = b & 1 == 1;
                    p.requires_sandbox = b & 2 == 2;
                    p.awaiting_placement = b & 4 == 4;
                    p.ran = c;
                    p.weight = (b >> 8) % 1000 + 1;
                    p.pass = c >> 3;
                    p.rt = if b & 8 == 8 { Some(RtParams { period: b >> 16, deadline: c >> 9 }) } else { None };
                    p.aspace_root = b >> 20;
                    p.vault_ops = c >> 11;
                };
                f(&mut mc);
                k.tasks.get_mut(&fid).expect("row").update_core(&mut k.spaces.obj_ram, f);
            }
            1 => {
                let f = move |p: &mut crate::ipcx::taskxrow::TaskXCore| {
                    p.bound = if b & 1 == 1 { Some(c >> 8) } else { None };
                    p.waiting_notif = if b & 2 == 2 { Some(c >> 12) } else { None };
                    p.nq_prev = b >> 4;
                    p.nq_next = c >> 5;
                    p.fault_handler = if b & 4 == 4 { Some(c >> 20) } else { None };
                    p.timeout_handler = if b & 8 == 8 { Some(b >> 24) } else { None };
                    p.mcp = (b >> 32) as u8;
                    p.sched_partition = if b & 32 == 32 { Some(c >> 30) } else { None };
                    p.restarts = c >> 40;
                    p.ipc_buffer = b >> 36;
                    p.outstanding = ((c >> 48) as u32) % 33;
                };
                f(&mut mx);
                k.tasks.get_mut(&fid).expect("row").update_x(&mut k.spaces.obj_ram, f);
            }
            _ => {
                let state = match b % 4 {
                    0 => CallState::Idle,
                    1 => CallState::Waiting(c),
                    2 => CallState::Done(CallResult::Aborted),
                    _ => CallState::Done(CallResult::Replied { msg: c, caps: [].into() }),
                };
                let (s1, s2) = (state.clone(), state);
                mk.call = s1;
                k.tasks.get_mut(&fid).expect("row").update_call(&mut k.spaces.obj_ram, move |p| p.call = s2);
            }
        }
        let t = k.tasks.get(&fid).expect("row");
        let ram = &k.spaces.obj_ram;
        assert_eq!(mc, t.core(ram), "step {step}: core");
        assert_eq!(mx, t.x(ram), "step {step}: scalar IPC state");
        assert_eq!(format!("{:?}", mk.call), format!("{:?}", t.call_value(ram)), "step {step}: call state");
        let by_other = crate::ipcx::held_by_other_of(matches!(mk.call, CallState::Waiting(_)), mx.waiting_notif.is_some(), mx.fault.is_some());
        assert_eq!(crate::ipcx::is_held_of(by_other, mx.suspended.is_some()), t.is_held(ram), "step {step}: is_held");
        assert_eq!(by_other, t.held_by_other(ram), "step {step}: held_by_other");
    }
}
