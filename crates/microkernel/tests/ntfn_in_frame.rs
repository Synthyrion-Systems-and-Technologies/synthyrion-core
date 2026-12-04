// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A NOTIFICATION'S STATE LIVES IN THE FRAME IT WAS CHARGED** (F6/F7-g, lane SMP+SCHED, 2026-10-29). seL4 keeps a kernel object in the untyped memory it was retyped from; the F6/F7
//! rows stated that this kernel kept the state of a retyped object in kernel tables that the charged frame only accounted for. For NOTIFICATIONS that is now false: the pending word,
//! the bound task and the waiter queue's head and tail are four words at the start of the notification's own frame, written through the object-memory window (`objmem.rs`), and
//! the queue is linked through the waiting tasks, as seL4 links its TCBs. The kernel keeps one index entry (notification id -> frame).
//!
//! These tests ATTACH their own RAM (a preallocated buffer standing for the machine's memory) and read the notification's frame IN THAT RAM, behind the kernel's back: a word the
//! kernel kept anywhere else would not be there. They also write the frame behind the kernel's back and see the kernel read it.
//!
//! Strength: HOST-TESTED (the frame is the model's; the arch window onto real memory is the existing `PhysMem` trait, not exercised on a VM here).
//! Planted faults (`90_support/parity/sel4test/plants_ntfn_in_frame.py`): the state kept at another address than the charged frame; no scrub when the notification is destroyed;
//! no zeroing when it is made; the oldest waiter not the one woken; an exiting task left in the queue; the memory attachable after a notification exists.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use; admission is not what is under test

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, FRAME_ARENA_BASE};
use std::cell::RefCell;
use std::rc::Rc;

const ARENA_FRAMES: usize = 1024;
const FRAME: u64 = 4096;

/// The machine's memory for these tests: the whole model arena, preallocated, shared with the test so it can look at a frame without asking the kernel.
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
    fn word(&self, pa: u64) -> u64 {
        self.0.borrow()[Self::index(pa).expect("inside the arena")]
    }
    fn set(&self, pa: u64, v: u64) {
        self.0.borrow_mut()[Self::index(pa).expect("inside the arena")] = v;
    }
    /// The notification's four state words: (pending word, bound task + 1, queue head + 1, queue tail + 1).
    fn ntfn(&self, f: u64) -> (u64, u64, u64, u64) {
        (self.word(f), self.word(f + 8), self.word(f + 16), self.word(f + 24))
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

fn world() -> (Kernel, Ram) {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.ntfn.inframe.01synt.microkernel.ntfn.inframe.01", ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok(), "the memory attaches before any object exists");
    assert!(k.attach_object_memory(Box::new(Ram::new())).is_err(), "and only once");
    (k, ram)
}

fn exit_task(k: &mut Kernel, id: u64) {
    let cap = k.sealed_task_cap(id, Rights::EMPTY);
    assert_eq!(k.syscall_sealed(id, SealedRequest { call: Syscall::Exit, cap, args: [0; 4] }), SysResult::Ok(0));
}

/// **The pending word, the bound task and the waiter queue are IN the charged frame; the kernel reads them from there; the revoke leaves the frame zero.**
/// Planted faults: the state at another address / no scrub on destroy / no zeroing on retype -> this goes RED.
#[test]
fn a_notifications_state_lives_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero() {
    let (mut k, ram) = world();
    let (t1, t2, t3) = (k.spawn(), k.spawn(), k.spawn());
    let ut = k.create_root_untyped(8).expect("a region");
    let free = k.untyped_free_frames(&ut).expect("region");
    // the next frame of the region holds garbage before the retype (what an earlier holder left): the notification must not start with it
    let probe = k.retype(&ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    let next = k.retyped_frame_phys(&probe).expect("its address") + FRAME;
    for i in 0..4 {
        ram.set(next + 8 * i, 0xDEAD_0000 + i);
    }
    let nobj = k.retype(&ut, RetypeKind::Notification, 1).expect("a notification").remove(0);
    assert_eq!(k.untyped_free_frames(&ut), Some(free - 2), "a frame and the notification: one frame each");
    let n = k.retyped_notification(&nobj).expect("its id");
    let f = k.notification_frame(n).expect("its frame");
    assert_eq!(f, next, "the notification's state is at the frame the region was charged for it");
    assert_eq!(ram.ntfn(f), (0, 0, 0, 0), "a new notification starts zero, whatever the frame held");
    assert_eq!(k.notification_word(n), Some(0));

    let sig = k.retype_signal_slot(&ut, &nobj, 0b101).expect("a signal slot");
    let wc = k.sealed_wait_cap(n);
    assert_eq!(k.signal(t1, &sig), SysResult::Ok(0));
    assert_eq!(ram.word(f), 0b101, "the signal ORed its badge into the word IN THE FRAME");
    assert_eq!(k.wait(t2, &wc), SysResult::Ok(0b101), "and the wait collected it");
    assert_eq!(ram.word(f), 0, "which cleared the word in the frame");

    // the kernel READS the frame: a word written there behind its back is what it reports and what a wait collects
    ram.set(f, 0b1000);
    assert_eq!(k.notification_word(n), Some(0b1000), "the kernel's answer comes from the frame");
    assert_eq!(k.wait(t2, &wc), SysResult::Ok(0b1000));

    // the waiter queue: head and tail are in the frame, oldest first
    assert_eq!(k.wait(t2, &wc), SysResult::WouldBlock);
    assert_eq!(k.wait(t3, &wc), SysResult::WouldBlock);
    assert_eq!(ram.ntfn(f), (0, 0, t2 + 1, t3 + 1), "head = the oldest waiter, tail = the newest");
    assert_eq!(k.notification_invariants(), Ok(()));
    // the binding is in the frame too
    assert_eq!(k.bind_notification(&k.sealed_task_cap(t1, Rights::WRITE), &wc), SysResult::Ok(0));
    assert_eq!(ram.word(f + 8), t1 + 1, "the bound task is in the frame");
    // a signal wakes the OLDEST waiter: t2 leaves the head
    assert_eq!(k.signal(t1, &sig), SysResult::Ok(0));
    assert!(!k.is_waiting_notification(t2) && k.is_waiting_notification(t3));
    assert_eq!((ram.word(f + 16), ram.word(f + 24)), (t3 + 1, t3 + 1), "t3 is now head and tail");
    assert_eq!(k.notification_invariants(), Ok(()));

    // the revoke: the notification dies, its waiter is released, and the frame goes back to the region holding NOTHING of it
    assert_ne!(ram.ntfn(f), (0, 0, 0, 0), "before the revoke the frame holds the notification's state");
    assert!(matches!(k.revoke_untyped_step(&ut, 64), Ok(RevokeStep::Done { .. })));
    assert_eq!(k.notification_word(n), None, "the notification is gone");
    assert!(!k.is_waiting_notification(t3), "its waiter is released");
    assert!((0..8).any(|_| k.schedule() == Some(t3)), "and runs again (before F6/F7-g a waiter of a destroyed notification was woken while still held, so it was never dispatched again)");
    assert_eq!(k.bound_notification(t1), None, "its bound task unbound");
    assert_eq!(ram.ntfn(f), (0, 0, 0, 0), "the frame holds nothing of it: scrubbed when it was destroyed");
    assert_eq!(k.notification_invariants(), Ok(()));
    assert_eq!(k.object_memory_faults(), 0, "every access reached the attached memory");
}

/// **The waiter queue, linked through the tasks, keeps FIFO order through an exit from its middle and a task moving to another notification.**
/// Planted faults: the newest waiter woken first / an exiting task left in the queue -> this goes RED.
#[test]
fn the_waiter_queue_is_first_in_first_out_and_an_exiting_task_leaves_it() {
    let (mut k, ram) = world();
    let s = k.spawn();
    let ws: Vec<u64> = (0..4).map(|_| k.spawn()).collect();
    let ut = k.create_root_untyped(8).expect("a region");
    let nobj = k.retype(&ut, RetypeKind::Notification, 1).expect("a notification").remove(0);
    let n = k.retyped_notification(&nobj).expect("its id");
    let f = k.notification_frame(n).expect("its frame");
    let sig = k.retype_signal_slot(&ut, &nobj, 1).expect("a signal slot");
    let wc = k.sealed_wait_cap(n);
    for &w in &ws {
        assert_eq!(k.wait(w, &wc), SysResult::WouldBlock);
    }
    assert_eq!(k.notification_invariants(), Ok(()));
    // the second waiter exits: it leaves the queue (no dead task is ever woken)
    exit_task(&mut k, ws[1]);
    assert_eq!(k.notification_invariants(), Ok(()), "the exited task left the queue");
    // a waiter waiting again on the same notification keeps its place (one entry per task)
    assert_eq!(k.wait(ws[0], &wc), SysResult::WouldBlock);
    let mut woken = Vec::new();
    for _ in 0..3 {
        assert_eq!(k.signal(s, &sig), SysResult::Ok(0));
        let w = ws.iter().copied().find(|&w| w != ws[1] && !woken.contains(&w) && !k.is_waiting_notification(w)).expect("one waiter was woken");
        woken.push(w);
        assert_eq!(k.wait(w, &wc), SysResult::Ok(1), "the woken task collects the word");
        assert_eq!(k.notification_invariants(), Ok(()));
    }
    assert_eq!(woken, vec![ws[0], ws[2], ws[3]], "oldest first, the exited task skipped");
    assert_eq!((ram.word(f + 16), ram.word(f + 24)), (0, 0), "the queue is empty in the frame");
    // a task moved to ANOTHER notification leaves the first queue (it is in at most one)
    let n2obj = k.retype(&ut, RetypeKind::Notification, 1).expect("a second notification").remove(0);
    let n2 = k.retyped_notification(&n2obj).expect("its id");
    let wc2 = k.sealed_wait_cap(n2);
    assert_eq!(k.wait(ws[2], &wc), SysResult::WouldBlock);
    assert_eq!(k.wait(ws[2], &wc2), SysResult::WouldBlock);
    assert_eq!((ram.word(f + 16), ram.word(f + 24)), (0, 0), "it left the first queue");
    assert_eq!(k.notification_invariants(), Ok(()));
    assert_eq!(k.object_memory_faults(), 0);
}

/// **The memory is attached only at boot**: not after a notification exists (its state would be left behind), not twice; a kernel with nothing attached keeps the same behaviour.
/// Planted fault: attachable after a notification exists -> this goes RED.
#[test]
fn the_object_memory_attaches_only_before_any_notification_exists() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.ntfn.inframe.02synt.microkernel.ntfn.inframe.02", ARENA_FRAMES);
    let t = k.spawn();
    let n = k.create_notification();
    assert_ne!(n, 0);
    assert!(k.attach_object_memory(Box::new(Ram::new())).is_err(), "a notification exists: refused");
    // the built-in emulation holds the state when nothing is attached, with the same behaviour
    let sig = k.sealed_signal_cap(n, 0b11).expect("a signal capability");
    assert_eq!(k.signal(t, &sig), SysResult::Ok(0));
    assert_eq!(k.notification_word(n), Some(0b11));
    assert_eq!(k.wait(t, &k.sealed_wait_cap(n)), SysResult::Ok(0b11));
    assert!(k.notification_frame(n).is_some(), "the legacy path took a frame from the allocator");
}
