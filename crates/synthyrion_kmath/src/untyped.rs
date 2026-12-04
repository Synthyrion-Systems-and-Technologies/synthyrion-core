// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE UNTYPED-MEMORY MODEL AND ITS REFINEMENT** (lane SEL4-EQUIV, 2026-10-19; `docs/kernel/SYNTHYRION_SEL4_EQUIVALENCE_2026-10-19.md`
//! rows F6, F7 and F5, blockers B1 and B4).
//!
//! The model is a TREE: the root is a region of [`UT_ROOT_FRAMES`] frames, each node is either a frame or a smaller untyped region
//! that owns children laid end to end from its start. `retype` appends children (and fails when the region has too few free frames, or
//! while it is being revoked); a budgeted revoke step deletes the LAST LEAF under the target, `budget` times, and ends the revoking
//! state when nothing is left below the target. The tree has no watermark and no table of ids: it is a different shape from the
//! kernel's flat table, which is what makes the refinement a check rather than a copy.
//!
//! The REAL `Kernel::{create_root_untyped, retype, revoke_untyped_step}` is run over EVERY operation sequence of the stated domain to
//! [`UT_DEPTH`], breadth first, with abstract states deduplicated. After every step the kernel must return what the model returns
//! AND every issued capability must observe as the model says: dead (refused), or an untyped with the same free frames and the same
//! number of live descendants, or a frame at the same offset from the root. The kernel's own structural check
//! (`Kernel::untyped_invariants`) must also hold after every step.
//!
//! # The domain, stated
//!
//! One root of [`UT_ROOT_FRAMES`] frames. Operations: retype 1 or 2 frames, split off an untyped of 2 or 3 frames, revoke with budget 1
//! or 2 -- each against every LIVE untyped in issue order, plus `retype` against every capability whose object has been deleted (which
//! must be refused). Sequences to depth [`UT_DEPTH`]. Nothing outside this is shown: a root of 7 frames, a budget of 3, or a depth of 9
//! are not covered, and the module says so rather than implying a proof for all sizes.
//!
//! # Memory is ZEROED before it is re-issued (RESOURCE-REALLOC-1, obligation 2; added 2026-10-20)
//!
//! The model also tracks one word per frame of the root region. `Write` puts a non-zero word into a live frame; deleting an object (a frame, or an untyped
//! with nothing left in it) zeroes the frames it covered; nothing else changes a word. After EVERY step the real kernel's physical frame words
//! (`Kernel::physical_frame_word`, read straight from the arena, independent of any capability) must equal the model's. So a frame handed out again after
//! a revoke reads zero, and a frame that was never deleted keeps what was written: the property "no data survives into the next owner" over the whole
//! domain, and its converse "nothing is erased that was not deleted".
//!
//! # Kernel objects are charged to the region and die with it (B1, added 2026-10-20)
//!
//! `Obj { task }` retypes a TASK or a NOTIFICATION out of a region (one frame each, like a frame). After every step the real kernel must agree with the
//! model on which of them are alive (a task is alive iff the kernel still has its row, a notification iff it still exists) AND on how many tasks the
//! kernel holds in total (`task_count`, so a task that was created without being charged, or one that survived its region's revoke, is a divergence).
//! This is the accounting property "every task and notification in the kernel is an object charged to a live region". F6/F7-a adds the third kind: a SCHEDULING CONTEXT
//! (`kind` 3), whose liveness is `sched_context_exists` and whose total is `sched_context_count`, so a context made without being charged, or one that outlives its region, is a divergence.
//!
//! First-party, std, `forbid(unsafe_code)`.

use std::collections::BTreeSet;

use synthyrion_capauth::SealedCap;
use microkernel::{Kernel, ObjError, RetypeKind, RevokeStep};

/// Frames in the root region.
pub const UT_ROOT_FRAMES: usize = 8;
/// Breadth-first depth of the sweep.
pub const UT_DEPTH: usize = 5;
/// Safety cap on distinct abstract states.
pub const UT_CAP: usize = 500_000;

/// One node of the model tree.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Node {
    /// The order in which the object was issued (the root is 0); the harness holds the capability at this index.
    serial: usize,
    frames: usize,
    untyped: bool,
    /// 0 = a frame (or an untyped), 1 = a task, 2 = a notification, 3 = a scheduling context.
    special: u8,
    revoking: bool,
    /// HEADER-FRAMES-TOP-1: header frames this region has carved BEYOND the one the root is born with; they stay until a revoke of THIS region finishes with no descendants left (the disclosed header-frame waste in between; the kernel's `Obj::free` = frames - mark - hdr).
    hdr_extra: usize,
    /// REVOKE-CURSOR-INTERLEAVE-1: the node a revoke of THIS region stopped at (serial), kept in the REGION'S OWN header in the kernel (`Obj::rev_cursor`): the node its descent was cut short at, or the parent of a leaf
    /// it deleted as the budget ended. Per region, so no other revoker touches it. Taken and cleared at the start of every revoke call of this region; honoured only while the node is still under the region.
    rev_cursor: Option<usize>,
    kids: Vec<Node>,
}

/// The abstract state: the tree, and what each serial was (so stale capabilities can still be presented).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UState {
    root: Node,
    issued: Vec<bool>,
    /// What each serial was when issued: 0 frame or untyped, 1 task, 2 notification, 3 scheduling context.
    special: Vec<u8>,
    /// The word in each frame of the root region, by offset from its start (0 = zero).
    words: Vec<u64>,
}

/// One operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum UOp {
    /// Retype `n` frames out of the untyped issued as `target`.
    Frames { target: usize, n: usize },
    /// Split an untyped of `f` frames out of `target`.
    Split { target: usize, f: usize },
    /// One budgeted revoke step on `target`.
    Revoke { target: usize, budget: usize },
    /// Write a non-zero word into the frame issued as `target`.
    Write { target: usize },
    /// Retype one kernel object out of `target`: `kind` 1 a task, 2 a notification, 3 a scheduling context.
    Obj { target: usize, kind: u8 },
}

impl UOp {
    fn target(self) -> usize {
        match self {
            UOp::Frames { target, .. } | UOp::Split { target, .. } | UOp::Revoke { target, .. } | UOp::Write { target } | UOp::Obj { target, .. } => target,
        }
    }
}

/// What an operation returned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UResult {
    Retyped(usize),
    Wrote,
    Refused(ObjError),
    Step(RevokeStep),
}

fn find_mut(n: &mut Node, serial: usize) -> Option<&mut Node> {
    if n.serial == serial {
        return Some(n);
    }
    n.kids.iter_mut().find_map(|k| find_mut(k, serial))
}

fn descendants(n: &Node) -> usize {
    n.kids.iter().map(|k| 1 + descendants(k)).sum()
}

fn free_frames(n: &Node) -> usize {
    n.frames.saturating_sub(n.kids.iter().map(|k| k.frames).sum::<usize>()).saturating_sub(n.hdr_extra)
}

/// Whether `add_objs` more objects of `add_frames` frames in all fit in `n` (HEADER-FRAMES-TOP-1: one header frame per 15 headers in the region, the root's own header counting as one and its
/// first header frame being part of its birth size), and the header frames the region then has carved. `None` when they do not fit.
fn fits(n: &Node, add_objs: usize, add_frames: usize) -> Option<usize> {
    let is_root = usize::from(n.serial == 0);
    let total = microkernel::hdr_frames_for(n.kids.len() + add_objs + is_root);
    let extra = n.hdr_extra.max(total.saturating_sub(is_root));
    let used: usize = n.kids.iter().map(|k| k.frames).sum();
    (used + add_frames + extra <= n.frames).then_some(extra)
}

/// The offset (in frames from the root's start) of the node issued as `serial`, given that `n` starts at `at`.
fn offset_of(n: &Node, at: usize, serial: usize) -> Option<usize> {
    if n.serial == serial {
        return Some(at);
    }
    let mut off = at;
    for k in &n.kids {
        if let Some(o) = offset_of(k, off, serial) {
            return Some(o);
        }
        off += k.frames;
    }
    None
}

/// The node issued as `serial` in the subtree of `n`.
fn node_of(n: &Node, serial: usize) -> Option<&Node> {
    if n.serial == serial {
        return Some(n);
    }
    n.kids.iter().find_map(|k| node_of(k, serial))
}

/// The serial of the parent of `serial` in the subtree of `n`.
fn parent_serial(n: &Node, serial: usize) -> Option<usize> {
    if n.kids.iter().any(|k| k.serial == serial) {
        return Some(n.serial);
    }
    n.kids.iter().find_map(|k| parent_serial(k, serial))
}

/// Remove the leaf issued as `serial` from the subtree of `n`; its `(offset, frames)` given that `n` starts at `at`. `None` when it is not a leaf there.
fn remove_leaf(n: &mut Node, at: usize, serial: usize) -> Option<(usize, usize)> {
    let mut off = at;
    for i in 0..n.kids.len() {
        if n.kids[i].serial == serial {
            if !n.kids[i].kids.is_empty() {
                return None;
            }
            let covered = (off, n.kids[i].frames);
            n.kids.remove(i);
            return Some(covered);
        }
        let frames = n.kids[i].frames;
        if let Some(c) = remove_leaf(&mut n.kids[i], off, serial) {
            return Some(c);
        }
        off += frames;
    }
    None
}

fn count_special(n: &Node, kind: u8) -> usize {
    usize::from(n.special == kind) + n.kids.iter().map(|k| count_special(k, kind)).sum::<usize>()
}

fn live_untyped(n: &Node, out: &mut Vec<usize>) {
    if n.untyped {
        out.push(n.serial);
    }
    for k in &n.kids {
        live_untyped(k, out);
    }
}

/// What a capability observes: dead, an untyped (`free`, `descendants`), or a frame at `offset` frames from the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Obs {
    Dead,
    Untyped { free: usize, desc: usize },
    Frame { offset: usize },
    /// A retyped task that the kernel still holds.
    Task,
    /// A retyped notification that still exists.
    Notif,
    /// A retyped scheduling context that still exists.
    Sc,
}

fn model_obs(s: &UState) -> Vec<Obs> {
    fn walk(n: &Node, at: usize, out: &mut Vec<Obs>) {
        out[n.serial] = if n.untyped {
            Obs::Untyped { free: free_frames(n), desc: descendants(n) }
        } else if n.special == 1 {
            Obs::Task
        } else if n.special == 2 {
            Obs::Notif
        } else if n.special == 3 {
            Obs::Sc
        } else {
            Obs::Frame { offset: at }
        };
        let mut off = at;
        for k in &n.kids {
            walk(k, off, out);
            off += k.frames;
        }
    }
    let mut out = vec![Obs::Dead; s.issued.len()];
    walk(&s.root, 0, &mut out);
    out
}

/// The model's step. `defect` plants a wrong model: a split is not charged to its parent.
fn step(s: &UState, op: UOp, defect: bool) -> (UResult, UState) {
    let mut t = s.clone();
    let at = offset_of(&s.root, 0, op.target());
    if let UOp::Write { target } = op {
        // only a LIVE FRAME can be written; an untyped, a dead serial: refused
        let is_frame = !s.issued[target] && s.special[target] == 0;
        return match (at, is_frame) {
            (Some(off), true) => {
                t.words[off] = 1;
                (UResult::Wrote, t)
            }
            _ => (UResult::Refused(ObjError::Denied), t),
        };
    }
    let Some(node) = find_mut(&mut t.root, op.target()) else {
        return (UResult::Refused(ObjError::Denied), t);
    };
    match op {
        UOp::Write { .. } => unreachable!("handled above"),
        UOp::Obj { .. } if node.revoking => (UResult::Refused(ObjError::Revoking), t),
        UOp::Obj { kind, .. } => {
            // a task object is charged its row and its whole inbox (`TASK_OBJECT_FRAMES`); the other kinds one frame
            let need = if kind == 1 { microkernel::TASK_OBJECT_FRAMES } else { 1 };
            let Some(extra) = fits(node, 1, need) else {
                return (UResult::Refused(ObjError::Exhausted), t);
            };
            node.hdr_extra = extra;
            let serial = t.issued.len();
            t.issued.push(false);
            let special = kind;
            t.special.push(special);
            find_mut(&mut t.root, op.target()).expect("target exists").kids.push(Node { serial, frames: need, untyped: false, special, revoking: false, hdr_extra: 0, rev_cursor: None, kids: vec![] });
            (UResult::Retyped(1), t)
        }
        UOp::Frames { n, .. } | UOp::Split { f: n, .. } if node.revoking => {
            let _ = n;
            (UResult::Refused(ObjError::Revoking), t)
        }
        UOp::Frames { n, .. } => {
            let Some(extra) = fits(node, n, n) else {
                return (UResult::Refused(ObjError::Exhausted), t);
            };
            node.hdr_extra = extra;
            for _ in 0..n {
                let serial = t.issued.len();
                t.issued.push(false);
                find_mut(&mut t.root, op.target()).expect("target exists").kids.push(Node { serial, frames: 1, untyped: false, special: 0, revoking: false, hdr_extra: 0, rev_cursor: None, kids: vec![] });
                t.special.push(0);
            }
            (UResult::Retyped(n), t)
        }
        UOp::Split { f, .. } => {
            let Some(extra) = fits(node, 1, f) else {
                return (UResult::Refused(ObjError::Exhausted), t);
            };
            node.hdr_extra = extra;
            let serial = t.issued.len();
            t.issued.push(true);
            // The planted defect: the child is recorded with no frames, so the parent is never charged.
            let frames = if defect { 0 } else { f };
            find_mut(&mut t.root, op.target()).expect("target exists").kids.push(Node { serial, frames, untyped: true, special: 0, revoking: false, hdr_extra: 0, rev_cursor: None, kids: vec![] });
            t.special.push(0);
            (UResult::Retyped(1), t)
        }
        UOp::Revoke { budget, .. } => {
            node.revoking = true;
            let target = node.serial;
            let base = at.unwrap_or(0);
            let mut deleted = 0;
            let mut work = 0usize;
            let mut zeroed: Vec<(usize, usize)> = Vec::new();
            // the kernel's `revoke_untyped_step`: the cursor of the last call (validated: the node must still be under this region), cleared now and set again only if the descent is cut short
            let mut resume: Option<usize> = node.rev_cursor.take().filter(|c| node_of(node, *c).is_some_and(|_| *c != target));
            while work < budget {
                // follow the last child down to a leaf; EVERY descent step is one unit of the budget, and a descent the budget cuts short keeps its node for the next call
                let mut cur = resume.take().unwrap_or(target);
                let mut paused = false;
                while let Some(c) = node_of(node, cur).and_then(|n| n.kids.last()).map(|k| k.serial) {
                    cur = c;
                    work += 1;
                    if work >= budget {
                        paused = true;
                        break;
                    }
                }
                if paused {
                    node.rev_cursor = Some(cur);
                    break;
                }
                if cur == target {
                    break;
                }
                // a node may only be deleted as the YOUNGEST child of its parent (REVOKE-CURSOR-YOUNGEST-1): a node a kept cursor names may have gained a younger sibling since; the descent then goes on from the parent
                let parent = parent_serial(node, cur).expect("a node below the region has a parent");
                if node_of(node, parent).and_then(|n| n.kids.last()).map(|k| k.serial) != Some(cur) {
                    resume = Some(parent);
                    continue;
                }
                // the leaf goes (one unit); the next descent starts at its parent
                let covered = remove_leaf(node, base, cur).expect("the descent ended at a leaf");
                zeroed.push(covered);
                resume = Some(parent);
                deleted += 1;
                work += 1;
            }
            // the budget ended right after a deletion: the parent is kept as the cursor (the region itself is not a cursor)
            if let Some(p) = resume.filter(|p| *p != target) {
                node.rev_cursor = Some(p);
            }
            let left = descendants(node);
            let done = left == 0;
            if done {
                node.revoking = false;
                node.hdr_extra = 0; // the kernel releases the header frames of the region it just emptied, at the end of the revoke that emptied it (not when a descendant empties)
            }
            // deleting an object zeroes the frames it covered: re-issued memory is never dirty
            for (off, frames) in zeroed {
                for w in t.words.iter_mut().skip(off).take(frames) {
                    *w = 0;
                }
            }
            if done {
                (UResult::Step(RevokeStep::Done { deleted, work }), t)
            } else {
                (UResult::Step(RevokeStep::More { deleted, work, remaining: left }), t)
            }
        }
    }
}

fn menu(s: &UState) -> Vec<UOp> {
    let mut live = Vec::new();
    live_untyped(&s.root, &mut live);
    let mut ops = Vec::new();
    for &t in &live {
        for n in [1usize, 2] {
            ops.push(UOp::Frames { target: t, n });
        }
        for f in [2usize, 3] {
            ops.push(UOp::Split { target: t, f });
        }
        for budget in [1usize, 2] {
            ops.push(UOp::Revoke { target: t, budget });
        }
        for kind in [1u8, 2, 3] {
            ops.push(UOp::Obj { target: t, kind });
        }
    }
    // A capability whose object was deleted is presented too: it must be refused, and change nothing.
    let alive: BTreeSet<usize> = model_obs(s).iter().enumerate().filter(|(_, o)| **o != Obs::Dead).map(|(i, _)| i).collect();
    // A write goes to every issued frame, live or not (a dead one is refused and changes nothing).
    for (i, &was_untyped) in s.issued.iter().enumerate() {
        if !was_untyped && s.special[i] == 0 {
            ops.push(UOp::Write { target: i });
        }
    }
    for (i, &was_untyped) in s.issued.iter().enumerate() {
        if was_untyped && !alive.contains(&i) {
            ops.push(UOp::Frames { target: i, n: 1 });
        }
    }
    ops
}

struct World {
    k: Kernel,
    caps: Vec<SealedCap>,
    /// The task id or notification id behind each serial (0 for the rest).
    ids: Vec<u64>,
}

fn build(secret: [u8; 64]) -> World {
    let mut k = Kernel::with_secret(secret);
    let root = k.create_root_untyped_for(UT_ROOT_FRAMES, UT_ROOT_FRAMES).expect("FIXTURE: a fresh kernel has room for the root");
    World { k, caps: vec![root], ids: vec![0] }
}

fn apply(w: &mut World, op: UOp) -> UResult {
    let cap = w.caps[op.target()];
    match op {
        UOp::Frames { n, .. } => match w.k.retype(&cap, RetypeKind::Frame, n) {
            Ok(c) => {
                let len = c.len();
                w.caps.extend(c);
                w.ids.resize(w.caps.len(), 0);
                UResult::Retyped(len)
            }
            Err(e) => UResult::Refused(e),
        },
        UOp::Obj { kind, .. } => match w.k.retype(&cap, match kind { 1 => RetypeKind::Task, 2 => RetypeKind::Notification, _ => RetypeKind::SchedContext { budget: 1, period: 2 } }, 1) {
            Ok(c) => {
                let id = match kind {
                    1 => w.k.retyped_task_id(&c[0]),
                    2 => w.k.retyped_notification(&c[0]),
                    _ => w.k.sched_context_cap(&c[0]).map(|sc| sc.object()),
                };
                w.caps.extend(c);
                w.ids.resize(w.caps.len() - 1, 0);
                w.ids.push(id.unwrap_or(0));
                UResult::Retyped(1)
            }
            Err(e) => UResult::Refused(e),
        },
        UOp::Split { f, .. } => match w.k.retype(&cap, RetypeKind::Untyped { frames: f }, 1) {
            Ok(c) => {
                let len = c.len();
                w.caps.extend(c);
                w.ids.resize(w.caps.len(), 0);
                UResult::Retyped(len)
            }
            Err(e) => UResult::Refused(e),
        },
        UOp::Revoke { budget, .. } => match w.k.revoke_untyped_step(&cap, budget) {
            Ok(r) => UResult::Step(r),
            Err(e) => UResult::Refused(e),
        },
        UOp::Write { .. } => {
            if w.k.retyped_frame_write(&cap, 1) {
                UResult::Wrote
            } else {
                UResult::Refused(ObjError::Denied)
            }
        }
    }
}

/// The real word in every frame of the root region, read straight from the arena by physical address.
fn real_words(w: &World) -> Vec<u64> {
    let base = w.k.untyped_phys(&w.caps[0]).expect("the root capability is never revoked in this domain");
    (0..UT_ROOT_FRAMES as u64).map(|i| w.k.physical_frame_word(base + i * 4096)).collect()
}

fn real_obs(w: &World, s: &UState) -> Vec<Obs> {
    let base = w.k.untyped_phys(&w.caps[0]);
    (0..s.issued.len())
        .map(|i| {
            let c = &w.caps[i];
            if s.issued[i] {
                match (w.k.untyped_free_frames(c), w.k.untyped_descendants(c)) {
                    (Some(free), Some(desc)) => Obs::Untyped { free, desc },
                    _ => Obs::Dead,
                }
            } else if s.special[i] == 1 {
                if w.k.partition_of(w.ids[i]).is_some() { Obs::Task } else { Obs::Dead }
            } else if s.special[i] == 2 {
                if w.k.notification_word(w.ids[i]).is_some() { Obs::Notif } else { Obs::Dead }
            } else if s.special[i] == 3 {
                if w.k.sched_context_exists(w.ids[i]) { Obs::Sc } else { Obs::Dead }
            } else {
                match (w.k.retyped_frame_phys(c), base) {
                    (Some(p), Some(b)) => Obs::Frame { offset: ((p - b) / 4096) as usize },
                    _ => Obs::Dead,
                }
            }
        })
        .collect()
}

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UntypedProof {
    Refines { states: usize, steps: usize, depth: usize },
    NonRefining { trace: Vec<UOp>, op: UOp, kernel: String, model: String },
    Incomplete { why: String },
}

fn initial() -> UState {
    UState { root: Node { serial: 0, frames: UT_ROOT_FRAMES, untyped: true, special: 0, revoking: false, hdr_extra: 0, rev_cursor: None, kids: vec![] }, issued: vec![true], special: vec![0], words: vec![0; UT_ROOT_FRAMES] }
}

fn prove(secret: [u8; 64], defect: bool) -> UntypedProof {
    let s0 = initial();
    let mut visited: BTreeSet<UState> = BTreeSet::new();
    visited.insert(s0.clone());
    let mut frontier: Vec<(Vec<UOp>, UState)> = vec![(vec![], s0)];
    let mut steps = 0usize;
    for _ in 0..UT_DEPTH {
        let mut next = Vec::new();
        for (trace, s) in &frontier {
            for op in menu(s) {
                let (want, after) = step(s, op, defect);
                let mut w = build(secret);
                for &o in trace {
                    let _ = apply(&mut w, o);
                }
                let got = apply(&mut w, op);
                steps += 1;
                let kernel_obs = real_obs(&w, &after);
                let model_obs_v = model_obs(&after);
                if let Err(why) = w.k.untyped_invariants() {
                    return UntypedProof::NonRefining { trace: trace.clone(), op, kernel: format!("invariant broken: {why}"), model: "invariants hold".into() };
                }
                let (kt, mt) = (w.k.task_count(), count_special(&after.root, 1));
                if kt != mt {
                    return UntypedProof::NonRefining { trace: trace.clone(), op, kernel: format!("{kt} tasks held"), model: format!("{mt} task objects alive") };
                }
                let (ks, ms) = (w.k.sched_context_count(), count_special(&after.root, 3));
                if ks != ms {
                    return UntypedProof::NonRefining { trace: trace.clone(), op, kernel: format!("{ks} scheduling contexts held"), model: format!("{ms} scheduling-context objects alive") };
                }
                let (kw, mw) = (real_words(&w), after.words.clone());
                if kw != mw {
                    return UntypedProof::NonRefining { trace: trace.clone(), op, kernel: format!("frame words {kw:?}"), model: format!("frame words {mw:?}") };
                }
                if got != want || kernel_obs != model_obs_v {
                    return UntypedProof::NonRefining {
                        trace: trace.clone(),
                        op,
                        kernel: format!("{got:?} -> {kernel_obs:?}"),
                        model: format!("{want:?} -> {model_obs_v:?}"),
                    };
                }
                if visited.insert(after.clone()) {
                    if visited.len() > UT_CAP {
                        return UntypedProof::Incomplete { why: format!("more than {UT_CAP} states") };
                    }
                    let mut t = trace.clone();
                    t.push(op);
                    next.push((t, after));
                }
            }
        }
        frontier = next;
    }
    UntypedProof::Refines { states: visited.len(), steps, depth: UT_DEPTH }
}

/// **LIVENESS OF INTERLEAVED REVOKES (REVOKE-CURSOR-INTERLEAVE-1).** Two sibling regions A and B, each holding a nested region holding a frame (three objects, two deep), are revoked ALTERNATELY with a budget of 1,
/// the budget at which a call's whole unit is one descent step. The kernel and the model take every step together (same result, same observations, the kernel's tree well formed after every call, as in the sweep),
/// and BOTH regions must be empty after `MAX_ROUNDS` rounds of the alternation: a revoke whose progress depends on another revoker's (the old single kernel-wide cursor, cleared by every call) leaves both stuck
/// at three objects forever and fails here. Returns the rounds it took.
pub fn untyped_interleaved_revokes_finish(secret: [u8; 64]) -> Result<usize, String> {
    const MAX_ROUNDS: usize = 12;
    let setup = [
        UOp::Split { target: 0, f: 3 },
        UOp::Split { target: 0, f: 3 },
        UOp::Split { target: 1, f: 2 },
        UOp::Split { target: 2, f: 2 },
        UOp::Frames { target: 3, n: 1 },
        UOp::Frames { target: 4, n: 1 },
    ];
    let (mut s, mut w) = (initial(), build(secret));
    let check = |s: &mut UState, w: &mut World, op: UOp| -> Result<(), String> {
        let (want, after) = step(s, op, false);
        let got = apply(w, op);
        w.k.untyped_invariants().map_err(|e| format!("{op:?}: the kernel's tree is broken: {e}"))?;
        let (ko, mo) = (real_obs(w, &after), model_obs(&after));
        if got != want || ko != mo {
            return Err(format!("{op:?}: kernel {got:?} -> {ko:?}, model {want:?} -> {mo:?}"));
        }
        *s = after;
        Ok(())
    };
    for op in setup {
        check(&mut s, &mut w, op)?;
    }
    for round in 1..=MAX_ROUNDS {
        for target in [1usize, 2] {
            if node_of(&s.root, target).is_some_and(|n| !n.kids.is_empty()) {
                check(&mut s, &mut w, UOp::Revoke { target, budget: 1 })?;
            }
        }
        if [1usize, 2].iter().all(|t| node_of(&s.root, *t).is_none_or(|n| n.kids.is_empty())) {
            return Ok(round);
        }
    }
    Err(format!("after {MAX_ROUNDS} alternating rounds the regions still hold {} and {} objects", descendants(node_of(&s.root, 1).expect("A")), descendants(node_of(&s.root, 2).expect("B"))))
}

/// **THE REFINEMENT SWEEP.** See the module header.
/// `secret` is the kernel's capability-minting key; the caller says where it came from (a test passes a literal, a shipping caller must not).
pub fn prove_untyped_refinement(secret: [u8; 64]) -> UntypedProof {
    prove(secret, false)
}

/// The same sweep against a deliberately WRONG model (a split is not charged to its parent). It must be refuted: a sweep that cannot
/// fail proves nothing.
pub fn untyped_refinement_against_a_wrong_model(secret: [u8; 64]) -> UntypedProof {
    prove(secret, true)
}

