// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TLBK-DEADLOCK-1: A SAME-CORE RE-ACQUISITION OF A TICKET LOCK IS A DEADLOCK, AND THE LOCK-PATH GUARD REFUSES IT BEFORE IT CAN SPIN.**
//! Model of the 2026-11-27 hang: a core waits for the big lock (ticket `n`), a stale tick handler on the SAME core asks for it again (ticket `n + 1`), and the turn of `n + 1` never comes because `n`'s frame is below the
//! handler. Every other core queues behind `n`. The tests (1) show the deadlock with the real `TicketLock` over a bounded number of polls, (2) show that with the guard the handler is refused (deferred) and the
//! lock drains, (3) pin the guard's bookkeeping. Planted fault `plant_lockpath_never_busy` (the guard never reports busy or re-entry) -> RED by name.
use synthyrion_smp::lock::TicketLock;
use synthyrion_smp::lockpath::CoreLockPath;

const POLLS: u32 = 200_000;

/// One core's lock wait with a handler that arrives in its interrupt window. Returns whether EVERY core got the lock within the bounded polls.
fn run(guard: bool) -> (bool, u32) {
    let lock = TicketLock::new();
    let path: CoreLockPath<4> = CoreLockPath::new();
    // core 0 holds the lock; cores 1..3 and core 2's later handler queue behind it
    let t0 = lock.take();
    assert!(lock.ready(t0));
    let tickets: [u32; 3] = [lock.take(), lock.take(), lock.take()]; // cores 1, 2, 3 wait
    for c in 1..4 {
        assert!(!path.enter(c), "the first entry of a core is never a re-entry");
    }
    // core 2's interrupt window opens: the stale tick handler asks for the lock again
    let mut deferred = 0u32;
    let nested = if guard && path.busy(2) {
        deferred += 1; // refused: the handler returns without waiting
        None
    } else {
        let reentry = path.enter(2);
        assert!(reentry || !guard, "the second entry of a busy core is NAMED a re-entry");
        Some(lock.take())
    };
    // core 0 releases; each core in ticket order runs and leaves, EXCEPT that core 2's outer frame can only run after its nested handler returns
    lock.unlock();
    let mut served = [false; 3];
    let mut stuck_nested = false;
    for _ in 0..POLLS {
        for (i, &t) in tickets.iter().enumerate() {
            if served[i] || !lock.ready(t) {
                continue;
            }
            if i == 1 {
                if let Some(nt) = nested {
                    // core 2's outer ticket is being served but its frame is below the nested handler, which waits for `nt` > this ticket: the outer frame cannot proceed
                    if !lock.ready(nt) {
                        stuck_nested = true;
                        continue;
                    }
                }
            }
            served[i] = true;
            lock.unlock();
        }
        if served.iter().all(|&s| s) {
            break;
        }
    }
    (served.iter().all(|&s| s) && !stuck_nested, deferred)
}

#[test]
fn a_nested_wait_on_the_same_core_deadlocks_every_core_behind_it() {
    let (all_served, _) = run(false);
    assert!(!all_served, "without the guard the nested ticket of core 2 blocks cores 2 and 3 for ever (model of the 2026-11-27 hang)");
}

#[test]
fn with_the_lock_path_guard_the_handler_is_deferred_and_every_core_gets_the_lock() {
    let (all_served, deferred) = run(true);
    assert!(all_served, "with the guard every core is served");
    assert_eq!(deferred, 1, "the handler of the busy core was refused exactly once");
}

#[test]
fn the_guard_counts_entries_per_core_and_names_a_re_entry() {
    let p: CoreLockPath<4> = CoreLockPath::new();
    assert!(!p.busy(1));
    assert!(!p.enter(1));
    assert!(p.busy(1) && !p.busy(0) && !p.busy(2), "busy is per core");
    assert!(p.enter(1), "a second entry of a busy core is a re-entry");
    assert_eq!(p.depth(1), 2);
    p.leave(1);
    assert!(p.busy(1), "one leave of two entries leaves the core busy");
    p.leave(1);
    assert!(!p.busy(1));
    p.leave(1);
    assert_eq!(p.depth(1), 0, "a stray leave saturates at zero");
    assert!(!p.enter(1));
    p.reset(1);
    assert!(!p.busy(1), "a contained fault abandons the frame: its depth is gone");
    assert!(!p.enter(99) && p.busy(3), "a core index past the table counts as the last core and never panics");
}
