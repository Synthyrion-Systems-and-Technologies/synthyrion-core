// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **EVERY CUT POINT OF A FRAMED UPDATE READS OLD OR NEW, NEVER DAMAGED OR OTHER DATA** (HEAP-1 unit 1b-2; the ruling asks for the claim at EVERY word, on the path production uses). The write-cut hook
//! (`ObjRam::set_write_cut`) now covers the DENSE write path as well as the emulation path (it used to bypass the dense path, so production dense writes had no cut coverage): ONE mechanism for
//! both. For each of the three framed pieces the update sequence is measured (journal body, tag, commit word, the piece rewrite, the journal clear: its length L in writes), then for EVERY k from
//! 0 to L the update is cut after k writes and the piece must read as the OLD value or the NEW one (read-only decode, as if recovered), and after recovery through
//!   * a READ (the decode itself),
//!   * an UPDATE (a second, distinguishing update applies on top of exactly that old-or-new value), and
//!   * the SCRUBBER (`selfheal_step`: no unrepairable piece, the same value, and no journal left pending in the frame).
//! The cut must really take effect (a refused write is counted for every k < L), so a mechanism that does not cut cannot pass. Planted faults: `plant_taskframe_in_place` (the journal is skipped:
//! a cut inside the target leaves a torn block) and `plant_dense_ignores_cut` (the dense path ignores the cut: nothing is ever interrupted).
use super::*;
use crate::ipcx::taskxrow::TaskXCore;
use crate::ipcx::CallState;
use crate::objhdr::HdrMem;
use crate::selfheal::TASK_SCRUB_PER_STEP;
use crate::taskframe::{JNL_N, OFF_JNL};

fn fresh() -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.taskcut.0001...synt.microkernel.taskcut.0001...");
    let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 2, 2).expect("a region for one task object");
    let caps = k.retype(&ut, RetypeKind::Task, 1).expect("a task retyped");
    let id = k.retyped_task_id(&caps[0]).expect("a task id");
    (k, id)
}

fn journal_pending(k: &Kernel, id: u64) -> bool {
    let pa = k.tasks.get(&id).and_then(|t| t.frame_pa()).expect("framed");
    k.spaces.obj_ram.rd(pa + 8 * (OFF_JNL + JNL_N + 1) as u64).expect("readable") != 0
}

struct Piece<T> {
    name: &'static str,
    read: fn(&Kernel, u64) -> T,
    update: fn(&mut Kernel, u64),
    bump: fn(&mut Kernel, u64),
    same: fn(&T, &T) -> bool,
    bumped_ok: fn(&T, &T) -> bool,
}

fn every_cut_point<T: Clone + core::fmt::Debug>(p: &Piece<T>) {
    // the length of the update sequence, measured through the cut counter itself
    let (mut k0, id0) = fresh();
    let old = (p.read)(&k0, id0);
    k0.spaces.obj_ram.set_write_cut(Some(1_000_000));
    (p.update)(&mut k0, id0);
    let len = 1_000_000 - k0.spaces.obj_ram.write_cut_left().expect("a cut is set");
    k0.spaces.obj_ram.set_write_cut(None);
    let new = (p.read)(&k0, id0);
    assert!(!(p.same)(&old, &new), "{}: the update changes the piece", p.name);
    assert!(len >= JNL_N + 2 + 8, "{}: the update is {len} writes: a journal body, tag, commit, the block and the clear", p.name);
    for k in 0..=len {
        for path in 0..3 {
            let (mut kn, id) = fresh();
            let faults = kn.spaces.obj_ram.faults();
            kn.spaces.obj_ram.set_write_cut(Some(k));
            (p.update)(&mut kn, id);
            kn.spaces.obj_ram.set_write_cut(None);
            if k < len {
                assert!(kn.spaces.obj_ram.faults() > faults, "{}: a cut after {k} of {len} writes took no effect (the cut mechanism is not covering this path)", p.name);
            }
            let seen = (p.read)(&kn, id);
            assert!((p.same)(&seen, &old) || (p.same)(&seen, &new), "{}: cut after {k} of {len} writes: the piece reads {seen:?}, neither old {old:?} nor new {new:?}", p.name);
            if k == 0 {
                assert!((p.same)(&seen, &old), "{}: nothing written, the piece is OLD", p.name);
            }
            if k == len {
                assert!((p.same)(&seen, &new), "{}: nothing cut, the piece is NEW", p.name);
            }
            match path {
                0 => {} // the read above IS the read recovery
                1 => {
                    (p.bump)(&mut kn, id);
                    let after = (p.read)(&kn, id);
                    assert!((p.bumped_ok)(&seen, &after), "{}: cut after {k}: the update path did not build on the old-or-new value ({seen:?} then {after:?})", p.name);
                }
                _ => {
                    let st = kn.selfheal_step(2 * TASK_SCRUB_PER_STEP);
                    assert_eq!(st.unrepairable, 0, "{}: cut after {k}: the scrubber found the piece unrepairable", p.name);
                    let after = (p.read)(&kn, id);
                    assert!((p.same)(&seen, &after), "{}: cut after {k}: the scrubber changed the value ({seen:?} -> {after:?})", p.name);
                    assert!(!journal_pending(&kn, id), "{}: cut after {k}: a journal is still pending after the scrub", p.name);
                }
            }
        }
    }
}

#[test]
fn every_cut_point_of_a_core_update_reads_old_or_new_through_a_read_an_update_and_the_scrubber() {
    every_cut_point(&Piece {
        name: "core",
        read: |k, id| k.tasks.get(&id).expect("row").core(&k.spaces.obj_ram),
        update: |k, id| {
            k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| {
                c.ran = 77;
                c.weight = 5;
            })
        },
        bump: |k, id| k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| c.ran = c.ran.wrapping_add(1000)),
        same: |a, b| a == b,
        bumped_ok: |seen, after| after.ran == seen.ran.wrapping_add(1000) && after.weight == seen.weight,
    });
}

#[test]
fn every_cut_point_of_a_scalar_update_reads_old_or_new_through_a_read_an_update_and_the_scrubber() {
    every_cut_point(&Piece::<TaskXCore> {
        name: "scalar",
        read: |k, id| k.tasks.get(&id).expect("row").x(&k.spaces.obj_ram),
        update: |k, id| {
            k.tasks.get_mut(&id).expect("row").update_x(&mut k.spaces.obj_ram, |p| {
                p.restarts = 3;
            })
        },
        bump: |k, id| k.tasks.get_mut(&id).expect("row").update_x(&mut k.spaces.obj_ram, |p| p.restarts = p.restarts.wrapping_add(1000)),
        same: |a, b| a == b,
        bumped_ok: |seen, after| after.restarts == seen.restarts.wrapping_add(1000),
    });
}

#[test]
fn every_cut_point_of_a_call_update_reads_old_or_new_through_a_read_an_update_and_the_scrubber() {
    every_cut_point(&Piece::<String> {
        name: "call",
        read: |k, id| format!("{:?}", k.tasks.get(&id).expect("row").call_value(&k.spaces.obj_ram)),
        update: |k, id| {
            k.tasks.get_mut(&id).expect("row").update_call(&mut k.spaces.obj_ram, |p| p.call = CallState::Waiting(123))
        },
        bump: |k, id| k.tasks.get_mut(&id).expect("row").update_call(&mut k.spaces.obj_ram, |p| p.call = CallState::Waiting(456)),
        same: |a, b| a == b,
        bumped_ok: |_seen, after| after == "Waiting(456)",
    });
}
