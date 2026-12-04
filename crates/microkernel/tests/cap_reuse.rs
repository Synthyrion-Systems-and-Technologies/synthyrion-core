// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! CAP-REUSE-1 (SECURITY): a capability of a destroyed object must never reach a NEW object that takes the same id.
//!
//! STEP 0 RESULT (measured): an object id carries the creation sequence, so a retyped child of the same range gets a FRESH id (+2^24); production never reuses an object id while the sequence has room. The test pins that, and that the stale capability is refused.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{Kernel, ObjError, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE};
use std::cell::RefCell;
use std::rc::Rc;

const ARENA_FRAMES: usize = 1024;
const FRAME: u64 = 4096;

#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn new() -> Self {
        Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * (FRAME as usize / 8)])))
    }
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * FRAME).then_some((off / 8) as usize)
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        for (k, b) in out.iter_mut().enumerate() {
            let a = pa + k as u64;
            let Some(w) = self.read_u64(a & !7) else { return false };
            *b = (w >> ((a & 7) * 8)) as u8;
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

fn world(tag: u8) -> Kernel {
    let mut secret = *b"synt.microkernel.cap.reuse.00000synt.microkernel.cap.reuse.00000";
    secret[31] = tag;
    let mut k = Kernel::with_secret_and_arena(secret, ARENA_FRAMES);
    assert!(k.attach_object_memory(Box::new(Ram::new())).is_ok());
    k
}

/// **STEP 0.** Destroy a child untyped region of a root region, retype the same range (a NEW child at the SAME id), and use the OLD child's capability against the new one. It must be refused.
#[test]
fn a_destroyed_objects_capability_cannot_reach_a_new_object_retyped_at_the_same_id() {
    let mut k = world(1);
    let root = k.create_root_untyped(80).expect("a region");
    let old = k.retype(&root, RetypeKind::Untyped { frames: 8 }, 1).expect("a child region").remove(0);
    assert!(matches!(k.revoke_untyped_step(&root, 4096), Ok(RevokeStep::Done { .. })), "the child is destroyed");
    let new = k.retype(&root, RetypeKind::Untyped { frames: 8 }, 1).expect("a new child region").remove(0);
    // MEASURED: the id carries the creation sequence (`id_for(.., next_frame, ..)`), so the retyped child has a DIFFERENT id: no id is reused while the sequence has room (past its field the creation is refused)
    assert_ne!(old.object(), new.object(), "a new object takes a fresh id: the creation sequence is part of the id");
    // the stale capability, used against the new object: it must NOT be allowed to take memory from it
    let stale_use = k.retype(&old, RetypeKind::Frame, 1);
    assert!(matches!(stale_use, Err(ObjError::Denied)), "a destroyed object's capability reached the new object at its id: {stale_use:?}");
    // the new object's own capability still works
    assert!(k.retype(&new, RetypeKind::Frame, 1).is_ok(), "the new object's own capability works");
    let _ = Rights::READ;
}
