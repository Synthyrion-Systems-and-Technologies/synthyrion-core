// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27A-NEXT unit A on IN-FRAME task rows (IPC-INFRAME3): **a failed gate receive puts the message back at the FRONT of the in-frame inbox ring.** `gate_receive_atomic` runs on heap task rows
//! (`spawn`); the receiver here is a task made by `retype` (its row, reply slot and whole inbox ring live in the frames it was charged for), so `unreceive` must go through the sealed ring's
//! `push_front` (slot `head - 1` first, control record second), not the heap `VecDeque`.
//!
//! The method of `gate_receive_atomic`: two identical worlds A and B. Two words (0xAA then 0xAB) are queued for the in-frame receiver. In A the first receive consumes 0xAA and the record write FAILS
//! (INVALID); `unreceive` must put 0xAA back at the FRONT. Then A and B are observed the same way: the next two receives must return 0xAA then 0xAB (ORDER preserved), a third finds the ring
//! empty (so the control record counts exactly two), and A's answers equal B's word for word. PLANTS (cargo features, never shipped): `plant_unreceive_front_in_frame_skipped` (the in-frame
//! push_front is skipped: the message is lost, so A's first answer is 0xAB) and `plant_unreceive_skips_inbox` (every home) -> `an_in_frame_receiver_gets_the_message_back_at_the_front` goes RED.
#![forbid(unsafe_code)]

use synthyrion_caps::{ObjKind, Rights};
use microkernel::gate_st as st;
use microkernel::{GateCall, Kernel, RetypeKind, UserMem, TASK_OBJECT_FRAMES};

struct Mem {
    base: u64,
    bytes: Vec<u8>,
}

impl UserMem for Mem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get(off as usize..(off as usize).saturating_add(out.len())) {
            Some(s) => {
                out.copy_from_slice(s);
                true
            }
            None => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let Some(off) = addr.checked_sub(self.base) else { return false };
        match self.bytes.get_mut(off as usize..(off as usize).saturating_add(data.len())) {
            Some(s) => {
                s.copy_from_slice(data);
                true
            }
            None => false,
        }
    }
}

/// The receiver's buffer is unmapped right after the writability probe: the first write lands, every later write fails.
struct UnmapAfterProbe {
    inner: Mem,
    writes: usize,
}

impl UserMem for UnmapAfterProbe {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        self.inner.read(addr, out)
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        self.writes += 1;
        self.writes == 1 && self.inner.write(addr, data)
    }
}

const REC: u64 = 0x1000;
const D: u64 = 3;

fn mem() -> Mem {
    Mem { base: 0x1000, bytes: vec![0; 4096] }
}

fn rights(bits: &[Rights]) -> Rights {
    bits.iter().fold(Rights::EMPTY, |a, b| a.union(*b))
}

struct World {
    k: Kernel,
    t: u64,
    srv: u64,
}

/// `t` (a heap task) sends words to `srv`, an IN-FRAME task (a retyped Task object). `t`'s CSpace slot 2: endpoint of `srv` R|W. `srv`'s CSpace: slot 1 its own endpoint READ, slot 2 Memory (its own
/// CNode, the receive CNode).
fn world() -> World {
    let mut k = Kernel::with_secret(*b"synt.microkernel.gate.inframe.01synt.microkernel.gate.inframe.01");
    #[allow(deprecated)]
    let t = k.spawn();
    let rw = rights(&[Rights::READ, Rights::WRITE]);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let spawn_auth = k.sealed_spawn_cap(Rights::WRITE);
    let ut = k.create_root_untyped_for(8, 2).expect("region");
    let root = k.retype(&ut, RetypeKind::CNode { bits: 3 }, 1).expect("t root").remove(0);
    let ut2 = k.create_root_untyped_for(TASK_OBJECT_FRAMES + microkernel::cnode_frames(3).expect("a size") + 2, 3).expect("region");
    let task_cap = k.retype(&ut2, RetypeKind::Task, 1).expect("the receiver task").remove(0);
    let srv = k.retyped_task_id(&task_cap).expect("task id");
    assert_eq!(k.admit_task_object(&spawn_auth, srv, false), Ok(()));
    let root2 = k.retype(&ut2, RetypeKind::CNode { bits: 3 }, 1).expect("srv root").remove(0);
    k.cnode_install_initial(&auth, &root, 2, ObjKind::Endpoint, srv, rw, 0).expect("t -> srv endpoint");
    assert_eq!(k.set_task_cspace(&auth, t, &root), Ok(()));
    k.cnode_install_initial(&auth, &root2, 1, ObjKind::Endpoint, srv, Rights::READ, 0).expect("srv endpoint");
    k.cnode_install_initial(&auth, &root2, 2, ObjKind::Memory, root2.object(), rw, 0).expect("receive CNode");
    assert_eq!(k.set_task_cspace(&auth, srv, &root2), Ok(()));
    World { k, t, srv }
}

fn gate(w: &mut World, who: u64, m: &mut dyn UserMem, sel: u64, cptr: u64, args: [u64; 4]) -> (u64, u64) {
    let r = w.k.kernel_gate(who, GateCall { selector: sel, cptr, depth: D, args }, m);
    (r.status, r.value)
}

fn rec_of(m: &Mem) -> [u64; 7] {
    let mut rec = [0u64; 7];
    for (i, x) in rec.iter_mut().enumerate() {
        *x = u64::from_le_bytes(m.bytes[i * 8..i * 8 + 8].try_into().unwrap());
    }
    rec
}

/// The receiver `srv` receives through its slot 1 into its CNode slot 2.
fn receive(w: &mut World) -> (u64, u64, [u64; 7]) {
    let mut m = mem();
    let srv = w.srv;
    let (s, v) = gate(w, srv, &mut m, 37, 1, [REC, 2, 4, 0]);
    (s, v, rec_of(&m))
}

fn failing_receive(w: &mut World) -> (u64, u64, usize) {
    let mut m = UnmapAfterProbe { inner: mem(), writes: 0 };
    let srv = w.srv;
    let res = w.k.kernel_gate(srv, GateCall { selector: 37, cptr: 1, depth: D, args: [REC, 2, 4, 0] }, &mut m);
    (res.status, res.value, m.writes)
}

fn queued_world() -> World {
    let mut w = world();
    // HEAPROW-INBOX unit 6: the world's one boot task is a frame row too (born in the boot reserve), so the frame-homed rows are the boot task and the retyped receiver
    assert_eq!(w.k.task_rows_by_home().1, 2, "the receiver's row is IN FRAMES (two frame-homed task rows: the boot task and the receiver)");
    let t = w.t;
    for word in [0xAAu64, 0xAB] {
        assert_eq!(gate(&mut w, t, &mut mem(), 1, 2, [word, 0, 0, 0]).0, st::OK, "t queues {word:#x} for the in-frame receiver");
    }
    w
}

/// **A failed receive on an in-frame row puts the message back at the FRONT.** A: receive consumes 0xAA and the record write fails (INVALID, value 0: the undo was whole). Then A and B (never failed)
/// are observed the same way and must answer the same, in the ORDER 0xAA, 0xAB, then empty. Planted faults: `plant_unreceive_front_in_frame_skipped`, `plant_unreceive_skips_inbox` -> RED by name.
#[test]
fn an_in_frame_receiver_gets_the_message_back_at_the_front() {
    let mut a = queued_world();
    let mut b = queued_world();
    let (status, value, writes) = failing_receive(&mut a);
    assert_eq!((status, value, writes), (st::INVALID, 0, 2), "the record write fails: INVALID, an undo that is whole answers value 0 (probe and record write both attempted)");
    let ra: Vec<_> = (0..3).map(|_| receive(&mut a)).collect();
    let rb: Vec<_> = (0..3).map(|_| receive(&mut b)).collect();
    assert_eq!(ra, rb, "after a failed receive the in-frame inbox answers as if it never happened (A = failed first, B = never)");
    assert!(ra[0].2.contains(&0xAA), "the first receive after the failure returns the message that was put back (0xAA), at the FRONT: {:?}", ra[0]);
    assert!(ra[1].2.contains(&0xAB), "then 0xAB: the order is preserved: {:?}", ra[1]);
    assert!(!ra[2].2.contains(&0xAA) && !ra[2].2.contains(&0xAB), "then the ring is empty (the control record counts exactly two): {:?}", ra[2]);
    assert_ne!(ra[0].2, ra[1].2);
}

/// The same, with the failure at the SECOND message: 0xAB is consumed and put back while 0xAA is already gone, so the ring that had one entry is refilled to one and not two.
#[test]
fn a_failed_receive_of_the_last_queued_message_keeps_exactly_one() {
    let mut a = queued_world();
    let mut b = queued_world();
    assert_eq!(receive(&mut a).0, receive(&mut b).0);
    let (status, value, _) = failing_receive(&mut a);
    assert_eq!((status, value), (st::INVALID, 0));
    let ra: Vec<_> = (0..2).map(|_| receive(&mut a)).collect();
    let rb: Vec<_> = (0..2).map(|_| receive(&mut b)).collect();
    assert_eq!(ra, rb);
    assert!(ra[0].2.contains(&0xAB), "0xAB came back: {:?}", ra[0]);
    assert!(!ra[1].2.contains(&0xAB), "and only once: {:?}", ra[1]);
}
