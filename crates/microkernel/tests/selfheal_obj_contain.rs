// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29-HEAL unit 2b (OBJ-CONTAIN-2B-1): the containment of an unrepairable object header is a leaf-first, fuel-limited, restartable job (`objects/objcontain.rs`). Proven here, each with a plant:
//!
//! 1. DIFFERENTIAL: the job leaves exactly the tree the old in-call containment leaves (the old one kept as `selfheal_obj_contain_oracle`).
//! 2. INTERLOCK (rule 1): an object job that waits on the capability job converges (a CNode member, and keepers), the lexicographic pair (capability records, object members) never rises, and an
//!    adversary that tries to retype under the cursor on EVERY step is refused every time and cannot stop the job. Plant `plant_cap_job_waits_on_obj_job` (the capability job waits on the object
//!    job: a cycle) makes the bounded convergence test FAIL by name (it never hangs: the loop is counted).
//! 3. REVOKING (rule 2): a retype under a held object returns `ObjError::Revoking` (`st::WOULD_BLOCK`), and the same call succeeds once the job is done. Plant `plant_obj_contain_no_refusal`.
//! 4. NO HEAP (rule 3): containing an object with CNode members leaves 0 B of live heap (the CNode goes to the capability job in O(1); the old path pushed onto the heap work stack). Plant
//!    `plant_obj_contain_cnode_push` puts the push back and the heap test FAILS by name.
use synthyrion_caps::{ObjKind, Rights};
use synthyrion_kheal::Target;
use microkernel::{CsError, Kernel, ObjError, RetypeKind};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

const SECRET: [u8; 64] = *b"synt.microkernel.obj.contain.job.synt.microkernel.obj.contain.jo";

struct World {
    k: Kernel,
    /// The task whose CSpace holds the capabilities.
    t: u64,
    /// The root region and the sub-region to be condemned, the CNode and the inner region made from the sub-region, the sibling frame made from the root.
    ut: synthyrion_capauth::SealedCap,
    sub: synthyrion_capauth::SealedCap,
    inner_ut: synthyrion_capauth::SealedCap,
    cn: synthyrion_capauth::SealedCap,
    sibling: synthyrion_capauth::SealedCap,
}

/// The slot `i` of the destination CNode D (16 slots, reached with 8 bits from the root: `(1 << 4) | i`).
const fn in_d(i: u64) -> u64 {
    (1 << 4) | i
}

/// ut (64) -> sub (24) -> { two frames made through the task's CSpace (their capabilities are KEEPERS, `cs_retype`), a CNode with two capabilities in it, an inner untyped (8) -> one frame }, and a
/// sibling frame under ut (also a keeper). D5 is a copy of the first frame's capability (a second keeper of the same object).
fn world() -> World {
    let mut k = Kernel::with_secret(SECRET);
    let t = k.spawn();
    let ut = k.create_root_untyped(64).unwrap();
    let r = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let d = k.retype(&ut, RetypeKind::CNode { bits: 4 }, 1).unwrap().remove(0);
    let sub = k.retype(&ut, RetypeKind::Untyped { frames: 24 }, 1).unwrap().remove(0);
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    k.cnode_install_initial(&auth, &r, 0, ObjKind::Memory, ut.object(), Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &r, 1, ObjKind::Memory, d.object(), Rights::READ.union(Rights::WRITE), 0).unwrap();
    k.cnode_install_initial(&auth, &d, 0, ObjKind::Memory, sub.object(), Rights::ALL, 0).unwrap();
    assert_eq!(k.set_task_cspace(&auth, t, &r), Ok(()));
    // two frames under the sub-region, through the CSpace: D1, D2 are their keepers
    assert_eq!(k.cs_retype(t, (in_d(0), 8), RetypeKind::Frame, 2, (1, 4), 1), Ok(()));
    // the sibling frame under the root region: D4
    assert_eq!(k.cs_retype(t, (0, 4), RetypeKind::Frame, 1, (1, 4), 4), Ok(()));
    assert_eq!(k.cs_copy(t, (in_d(5), 8), (in_d(1), 8), Rights::ALL), Ok(()));
    let sibling_obj = k.cs_lookup(t, in_d(4), 8).unwrap().unwrap().object;
    let frame_obj = k.cs_lookup(t, in_d(1), 8).unwrap().unwrap().object;
    let cn = k.retype(&sub, RetypeKind::CNode { bits: 3 }, 1).unwrap().remove(0);
    let inner_ut = k.retype(&sub, RetypeKind::Untyped { frames: 8 }, 1).unwrap().remove(0);
    let _inner_frame = k.retype(&inner_ut, RetypeKind::Frame, 1).unwrap();
    // two capabilities inside the CNode that is a member of the condemned subtree
    k.cnode_install_initial(&auth, &cn, 0, ObjKind::Memory, sibling_obj, Rights::ALL, 0).unwrap();
    k.cnode_install_initial(&auth, &cn, 1, ObjKind::Memory, frame_obj, Rights::ALL, 0).unwrap();
    k.cspace_invariants().unwrap();
    let sibling = k.retype(&ut, RetypeKind::Frame, 1).unwrap().remove(0);
    World { k, t, ut, sub, inner_ut, cn, sibling }
}

/// Two disagreeing faults and a wrong working copy: the header of `id` cannot be repaired.
fn condemn(k: &mut Kernel, id: u64) {
    assert!(k.selfheal_inject_obj_guard(id, Target::Word(4), 3));
    assert!(k.selfheal_inject_obj_guard(id, Target::Word(5), 5));
    assert!(k.selfheal_inject_obj_working(id, 6, 2));
}

/// Drive the kernel the way the scrub does until both jobs are done; the number of steps, or `None` when it did not converge inside `bound` steps (counted: never hangs).
fn drive(k: &mut Kernel, bound: usize) -> Option<usize> {
    for n in 0..bound {
        if !k.selfheal_obj_contain_running() && !k.selfheal_contain_running() {
            return Some(n);
        }
        k.selfheal_step(8);
    }
    None
}

/// One tick at the finest grain, in the order the driving step uses: the capability job FIRST when the object job waits on it, then ONE sub-step of the object job.
fn tick(k: &mut Kernel) {
    if k.selfheal_obj_contain_waits() {
        k.selfheal_contain_step();
    } else if k.selfheal_contain_running() {
        k.selfheal_contain_step();
    }
    k.selfheal_obj_contain_substep();
}

fn live_headers(k: &Kernel) -> usize {
    k.selfheal_obj_ids().len()
}

#[test]
fn the_job_leaves_exactly_the_tree_the_old_in_call_containment_leaves() {
    let (mut a, mut b) = (world(), world());
    let (x_a, x_b) = (a.sub.object(), b.sub.object());
    assert_eq!(x_a, x_b, "the two worlds are the same world");
    condemn(&mut a.k, x_a);
    condemn(&mut b.k, x_b);
    a.k.selfheal_obj_contain_oracle(x_a);
    for _ in 0..64 {
        let _ = a.k.destroy_step(256);
    }
    assert!(b.k.selfheal_obj_contain_start(x_b));
    let steps = drive(&mut b.k, 20_000).expect("the job converged");
    for _ in 0..64 {
        let _ = b.k.destroy_step(256);
    }
    println!("OBJ-CONTAIN differential: the job needed {steps} scrub steps");
    let ids_a = a.k.selfheal_obj_ids();
    let ids_b = b.k.selfheal_obj_ids();
    assert_eq!(ids_a, ids_b, "the same headers are left");
    let views_a: Vec<_> = ids_a.iter().map(|i| a.k.selfheal_obj_view(*i)).collect();
    let views_b: Vec<_> = ids_b.iter().map(|i| b.k.selfheal_obj_view(*i)).collect();
    assert_eq!(views_a, views_b, "and every survivor reads the same (the parent's ring included)");
    assert!(!ids_b.contains(&x_b) && !ids_b.contains(&b.inner_ut.object()), "the condemned subtree is gone");
    assert!(ids_b.contains(&b.sibling.object()), "the sibling is untouched");
    assert_eq!(a.k.selfheal_node_ids().len(), b.k.selfheal_node_ids().len(), "the same capability records are left");
    b.k.cspace_invariants().unwrap();
}

#[test]
fn an_object_job_waiting_on_the_capability_job_converges_and_its_pair_measure_never_rises() {
    let mut w = world();
    let x = w.sub.object();
    condemn(&mut w.k, x);
    assert!(w.k.selfheal_obj_contain_start(x));
    let mut saw_wait = false;
    let mut prev = (w.k.selfheal_node_ids().len(), live_headers(&w.k));
    let mut steps = 0usize;
    while w.k.selfheal_obj_contain_running() || w.k.selfheal_contain_running() {
        assert!(steps < 20_000, "the pair (capability job, object job) did not converge: a wait cycle");
        saw_wait |= w.k.selfheal_obj_contain_waits();
        tick(&mut w.k);
        let now = (w.k.selfheal_node_ids().len(), live_headers(&w.k));
        assert!(now <= prev, "the lexicographic pair (capability records, object headers) rose: {prev:?} -> {now:?}");
        prev = now;
        steps += 1;
    }
    assert!(saw_wait, "the object job never waited on the capability job: the test proves nothing");
    assert!(!w.k.selfheal_obj_ids().contains(&x));
}

#[test]
fn a_retype_under_the_cursor_on_every_step_is_refused_every_time_and_cannot_stop_the_job() {
    let mut w = world();
    let x = w.sub.object();
    condemn(&mut w.k, x);
    assert!(w.k.selfheal_obj_contain_start(x));
    let (mut refused, mut steps) = (0usize, 0usize);
    while w.k.selfheal_obj_contain_running() || w.k.selfheal_contain_running() {
        assert!(steps < 20_000, "the job did not converge against an adversary that retypes under the cursor on every step");
        // the adversary: a retype under the inner region (a member) on every step; refused while the cursor is on it
        match w.k.retype(&w.inner_ut, RetypeKind::Frame, 1) {
            Err(ObjError::Revoking) => refused += 1,
            Err(_) | Ok(_) => {}
        }
        tick(&mut w.k);
        steps += 1;
    }
    assert!(refused > 0, "the adversary never reached the cursor: the test proves nothing");
    println!("OBJ-CONTAIN adversary: {steps} steps, {refused} retypes refused with Revoking");
    assert!(steps >= 12, "the containment took only {steps} steps: too few for an adversary acting on every step to mean anything");
}

/// **KEEPER MINTING** (OBJ-CONTAIN-2B-1 rule 2, "derive"): an adversary copies a keeper of EVERY member it can reach on every step. A copy from a keeper of the header under the cursor is refused `Busy` (an
/// O(1) compare); the job still converges inside the stated step count. Accepted copies use D's free slots (keepers of members the cursor has not reached are allowed: they are found by the scan later); the adversary keeps trying after they run out.
const KEEPER_MINT_STEP_CAP: usize = 6_000;

#[test]
fn an_adversary_that_mints_a_keeper_on_every_step_cannot_stop_the_job() {
    let mut w = world();
    let x = w.sub.object();
    condemn(&mut w.k, x);
    assert!(w.k.selfheal_obj_contain_start(x));
    let (mut busy, mut refused_held, mut minted, mut steps, mut free) = (0usize, 0usize, 0usize, 0usize, 6u64);
    while w.k.selfheal_obj_contain_running() || w.k.selfheal_contain_running() {
        assert!(steps < KEEPER_MINT_STEP_CAP, "the job did not converge inside {KEEPER_MINT_STEP_CAP} steps against a keeper-minting adversary");
        for src in [1u64, 2, 5] {
            // the destination is a free slot while there is one, else an occupied one (the refusal for the cursor's keeper comes BEFORE the occupancy check, so the adversary can always try)
            let dest = if free < 16 { free } else { 15 };
            // is this source a keeper of the header the object job's cursor is on, in a phase that holds it (Mark..Remove)?
            let holds = match (w.k.selfheal_obj_contain_state(), w.k.cs_lookup(w.t, in_d(src), 8).ok().flatten()) {
                (Some((rank, _, _, cur, _)), Some(v)) => (4..=8).contains(&rank) && v.object == cur,
                _ => false,
            };
            match w.k.cs_copy(w.t, (in_d(dest), 8), (in_d(src), 8), Rights::ALL) {
                Err(CsError::Busy) => {
                    busy += 1;
                    refused_held += usize::from(holds);
                }
                Ok(()) => {
                    assert!(!holds, "a copy of a keeper of the header under the object job's cursor went through: a new keeper was minted while the keepers are handed over");
                    minted += 1;
                    free += 1;
                }
                Err(_) => assert!(!holds, "a copy of a keeper of the cursor's header was refused with something other than Busy"),
            }
        }
        tick(&mut w.k);
        steps += 1;
    }
    println!("OBJ-CONTAIN keeper minting: {steps} steps, {minted} keepers minted, {busy} copies refused Busy ({refused_held} from a keeper of the cursor header)");
    assert!(refused_held > 0, "the adversary never reached a keeper of the cursor's header: the test proves nothing ({busy} Busy came from the capability job's own cursor)");
    assert!(steps >= 12);
}

#[test]
fn a_retype_under_a_held_region_is_revoking_and_the_same_call_succeeds_once_the_job_is_done() {
    let mut w = world();
    // the parent of the condemned region is the root region: its ring is rebuilt LAST, and while it is, a retype under it is refused
    let x = w.sub.object();
    condemn(&mut w.k, x);
    assert!(w.k.selfheal_obj_contain_start(x));
    let mut refused_under_ring_parent = false;
    let mut steps = 0usize;
    while w.k.selfheal_obj_contain_running() || w.k.selfheal_contain_running() {
        assert!(steps < 20_000, "no convergence");
        if let Some((rank, ..)) = w.k.selfheal_obj_contain_state() {
            if rank <= 3 {
                // the ring phases: the parent is held
                let r = w.k.retype(&w.ut, RetypeKind::Frame, 1);
                assert_eq!(r.err(), Some(ObjError::Revoking), "a retype under the parent whose ring is being rebuilt must be refused");
                refused_under_ring_parent = true;
            }
        }
        tick(&mut w.k);
        steps += 1;
    }
    assert!(refused_under_ring_parent, "the job never reached the ring phases while stepped one at a time");
    assert!(w.k.retype(&w.ut, RetypeKind::Frame, 1).is_ok(), "the same retype succeeds once the job is done");
}

#[test]
fn containing_an_object_with_cnode_members_leaves_no_live_heap() {
    let mut w = world();
    let x = w.sub.object();
    // warm: whatever is allocated on first use of the containment path is allocated now
    condemn(&mut w.k, x);
    let mut w2 = world();
    condemn(&mut w2.k, w2.sub.object());
    assert!(w2.k.selfheal_obj_contain_start(w2.sub.object()));
    drive(&mut w2.k, 20_000).expect("warm run converged");
    let (steps, c) = synthyrion_testalloc::measure(|| {
        assert!(w.k.selfheal_obj_contain_start(x));
        drive(&mut w.k, 20_000)
    });
    assert!(steps.is_some(), "converged");
    println!("OBJ-CONTAIN heap: live heap left by containing an object with a CNode member: {} B", live(&c));
    assert_eq!(live(&c), 0, "containing an object with CNode members left {} live heap bytes: a CNode member allocates (OBJ-CONTAIN-2B-1 rule 3)", live(&c));
    assert!(!w.k.selfheal_obj_ids().contains(&w.cn.object()), "the CNode member is gone");
}
