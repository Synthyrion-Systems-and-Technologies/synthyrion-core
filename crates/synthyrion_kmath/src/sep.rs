// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **C6 REFINEMENT** (KERNEL-MATH-2, 2026-10-09): the REAL `microkernel` address-space code refines the
//! abstract separation model that row V-543 (`sepkernel`) proves disjoint.
//!
//! # What V-543 left open, and what this closes
//!
//! V-543 sweeps every reachable state of an executable ABSTRACT model of `microkernel::space` (who holds
//! which physical frame; four transitions: map-anonymous, publish, attach, unmap) and proves the separation
//! invariant there. A proof about a model is only worth what the model is worth: if the kernel can do
//! something the model cannot, the proof says nothing about the kernel. That gap is the classic one a
//! REFINEMENT closes (seL4's abstract-to-executable refinement is the published shape of the argument):
//!
//! 1. an **abstraction function** `alpha` from concrete kernel state to model state -- here it is almost the
//!    identity, read out of the REAL page tables by [`microkernel::Kernel::frame_holders`]: a frame is its
//!    physical address, a root is its CR3 value (the model's `step` is defined over every frame and every
//!    root: `KERNEL_ROOT` is the kernel's `KERNEL_ASPACE_ROOT` and every root `>= 0x1_0000` is a box), and
//!    the model's `published` set is a HISTORY variable: every `(owner box root, peer box root)` pair for
//!    which a CONSUMABLE share has ever been open -- one whose owner and named peer are both placed in
//!    boxes, and different boxes. The kernel deliberately lets a share be ADDRESSED to a task that cannot
//!    consume it yet or ever (a parked task, S-10: "the offer survives placement"; a same-box sibling, S-9)
//!    and enforces at ATTACH, so an offer becomes the model's `Publish` at the moment it becomes consumable;
//! 2. a **coupling invariant** the model states and the abstraction must preserve: a frame's holder count IS
//!    its reference count (`frame_refs`), and the allocator's in-use count is exactly the number of held
//!    frames PLUS the kernel's own named frames -- the share table's and, since HEAP-UC 2a, the mapper's
//!    record frames (`Kernel::mapper_record_frames`) and, since F28d unit A, the legacy trees' table-window frames (`Kernel::legacy_window_arena_frames`, less the record frames it contains) -- so no frame is allocated with no holder and none
//!    held while free (KMATH-SEP-RED-1: the record term was missing and the sweep went red);
//! 3. **forward simulation**: for EVERY concrete step the kernel takes -- every syscall of the domain from
//!    every reachable concrete state, refusals included -- `alpha(after)` must be reachable from
//!    `alpha(before)` by a sequence of the model's OWN `step`s (one per changed holder or authorization; zero
//!    for a refusal, which must change nothing), and `alpha(after)` must satisfy the model's invariant.
//!
//! The model is not a copy: `model` below is `tools/synthyrion_suitectl/src/checks/sepkernel_model.rs`, the very
//! file V-543 compiles, included by path. The kernel is not a copy either: every step is a
//! `Kernel::syscall_sealed` on a real `Kernel` with real `synthyrion_sandbox` boxes.
//!
//! # The bounded domain, stated (a proof names its domain, never "for all time")
//!
//! One unconfined task (kernel root), one task placed in box A, one in box B (`TASKS`), optionally a second
//! task in box A ([`SepDomain::same_box_peer`]), two one-page virtual slots each (`SLOTS`), and the operations
//! map / unmap / publish (to every other task) / attach (every open share) / exit / dispose-a-box, plus
//! file-backed map when [`SepDomain::files`] is set. Breadth-first over every sequence to [`SepDomain::depth`],
//! deduplicated on the full concrete observation. `Refines` reports how many concrete states and steps it
//! checked; [`STATE_CAP`] bounds the sweep, past which it is `Incomplete`, never a pass.
//!
//! First-party, std, no unsafe. Kani/CBMC/TLA+ stay OUTSIDE as second opinions on a copy (rule 6b).

use synthyrion_sandbox::KernelPlace;
use std::collections::{BTreeMap, BTreeSet};

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use synthyrion_kfile::KernelFiles;
use microkernel::{Kernel, KERNEL_ASPACE_ROOT, MAP_MODE_ANON, MAP_MODE_FILE, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};

/// THE MODEL V-543 PROVES -- the same source file, compiled here. See the module header.
#[path = "ext_sepkernel_model.rs"]
mod model;
use model::{invariant_holds, prove_separation, render, step, SepProof, State, Transition, FILE_OWNER};

/// Page size the slots map (one page each).
const PAGE: u64 = 4096;
/// The virtual slots every task may map at.
const SLOTS: [u64; 2] = [0x4000, 0x8000];
/// Safety cap on distinct concrete states, so the sweep always terminates.
pub const STATE_CAP: usize = 400_000;
/// The depth the row's anonymous/share domain is swept to. Deep enough for every finding this module names
/// (the longest, a double attach into one tree, is five steps); depth 6 with four tasks passed the state cap
/// (measured 2026-10-09: more than 400,000 distinct concrete states).
pub const DEPTH: usize = 5;

/// The two task-spawning paths, supplied by the caller: a CONFINED task (parked until placed in a box) and
/// an UNCONFINED first-party task. Passed in because the only genuine admission grants available off a
/// signed artifact are `synthyrion_admit`'s test fixture, which may only be enabled from `[dev-dependencies]`.
#[derive(Clone, Copy)]
pub struct Spawners {
    pub confined: fn(&mut Kernel) -> u64,
    pub unconfined: fn(&mut Kernel) -> u64,
    /// The capability-minting secret of the model-check kernel. The CALLER supplies it (a test passes a literal): no literal secret sits on a shipping path.
    pub secret: [u8; 64],
}

/// Which concrete operations the sweep issues.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SepDomain {
    /// Also issue file-backed maps (`MAP_MODE_FILE`) of one shared, granted file.
    pub files: bool,
    /// Add a second task in box A (same root as the first).
    pub same_box_peer: bool,
    /// Include the unconfined task (kernel root) as task 0.
    pub kernel_task: bool,
    /// Add a THIRD box with one task (KERNEL-MATH-3): the only layout in which a page can travel on from
    /// its owner's named peer to a box the owner never named.
    pub third_box: bool,
    /// Breadth-first depth.
    pub depth: usize,
}

/// The row's domain: anonymous maps, the share handshake, unmap, exit and box disposal.
pub const ROW_DOMAIN: SepDomain =
    SepDomain { files: false, same_box_peer: true, kernel_task: true, third_box: false, depth: DEPTH };

/// **THE RE-SHARING DOMAIN** (KERNEL-MATH-3, row V-555): three boxes, one task each, no kernel task, swept to
/// [`RESHARE_DEPTH`]. The shortest unconsented re-share the kernel could take once the multi-peer rule
/// (KM6-D3) holds is six steps -- owner maps, publishes to B, B attaches, owner unmaps, B publishes to C,
/// C attaches -- so the depth is six; dropping the kernel task is what keeps depth six under [`STATE_CAP`].
pub const RESHARE_DOMAIN: SepDomain =
    SepDomain { files: false, same_box_peer: false, kernel_task: false, third_box: true, depth: RESHARE_DEPTH };

/// **THE FILE-DOOR DOMAIN** (lane KERNEL-NEXT, 2026-10-09; owner ruling RECOMMENDATIONS-ACCEPTED-1 FILE-DOOR): the
/// unconfined task and one task in each of boxes A and B, all GRANTED the one seeded file, plus a task in a third
/// box C that is NOT granted it, with file-backed maps added to the menu. The model carries the file door as
/// authorised sharing (the grant is the authority) and refuses it across the kernel/sandbox line; this domain is
/// where the kernel must refine that. The ungranted box is what makes laundering a file page through the share door
/// a question the sweep can answer: between two GRANTED boxes the model reads the attach as the peer's own
/// authorised map. Depth four reaches every finding the door had (a kernel-and-box co-mapping is two steps;
/// laundering a file page to the ungranted box is three).
pub const FILE_DOMAIN: SepDomain =
    SepDomain { files: true, same_box_peer: false, kernel_task: true, third_box: true, depth: FILE_DEPTH };

/// See [`FILE_DOMAIN`].
pub const FILE_DEPTH: usize = 4;

/// See [`RESHARE_DOMAIN`].
pub const RESHARE_DEPTH: usize = 6;

/// One concrete operation. Task indices follow [`SepDomain`]'s layout, in order: the unconfined task (if
/// `kernel_task`), box A, box B, a second box-A task (if `same_box_peer`), a box-C task (if `third_box`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Op {
    Map { task: usize, slot: usize },
    Unmap { task: usize, slot: usize },
    Publish { task: usize, slot: usize, peer: usize },
    /// Attach the `share`-th open share (in id order) at `slot`.
    Attach { task: usize, slot: usize, share: usize },
    MapFile { task: usize, slot: usize },
    Exit { task: usize },
    Dispose { boxi: usize },
}

/// A concrete step the model does not allow -- a REAL finding, with the trace that reaches it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefineWitness {
    /// The operations from the initial state to the state the failing step starts in.
    pub trace: Vec<Op>,
    /// The failing step and what the kernel answered.
    pub op: Op,
    pub result: String,
    /// What the abstraction saw, and why no model step sequence matches it.
    pub why: String,
}

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineProof {
    /// Every concrete step from every reachable state of the domain was matched by model steps, and every
    /// abstract state satisfied the model invariant and the coupling invariant.
    Refines { states: usize, steps: usize, depth: usize },
    /// A concrete step with no matching model behaviour (or a broken coupling invariant).
    NonRefining(Box<RefineWitness>),
    /// The sweep did not finish -- nothing proven.
    Incomplete { why: String },
}

/// The concrete world: a real kernel, a real sandboxer with two real boxes, and the history variable.
struct World {
    k: Kernel,
    sb: Sandboxer,
    boxes: Vec<SessionBox>,
    /// Task ids by index.
    tids: Vec<u64>,
    /// Which box each task index lives in (`None` = unconfined).
    home: Vec<Option<usize>>,
    disposed: Vec<bool>,
    file: Option<u64>,
    /// THE HISTORY VARIABLE: `(owner root, peer root)` of every share that has ever been open AND
    /// consumable (both ends placed in boxes, different boxes). See [`absorb_consumable`].
    published: BTreeSet<(u64, u64)>,
    /// THE SECOND HISTORY VARIABLE (KERNEL-MATH-3): `frame -> the root it first appeared in` -- the frame's
    /// OWNER, the model's `origin`. See [`absorb_origin`].
    origin: BTreeMap<u64, u64>,
    /// The roots of every task granted the seeded file (lane KERNEL-NEXT) -- the model's `granted`. Fixed at
    /// build: granting is the volume's act, and no operation of the domain grants or revokes.
    granted: BTreeSet<u64>,
}

/// The resource envelope every box in the sweep is opened with.
const RES: ResourceCap = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };

/// The model arena of the lean worlds (SUITE-SPEED-5): 4,096 frames instead of the default 65,536, whose per-frame columns (~5 MiB) were allocated and filled on EVERY build, most of
/// a step. These sweeps DO use frames (address-space tables, mapped pages, the seeded file), so the arena is not assumed unused: `check_entry` asserts, after every step, that no more
/// than HALF of it is in use, so no operation of the domain ever comes near exhaustion and the answers are those of an unbounded arena. A sweep that needed more fails by name.
pub const LEAN_ARENA_FRAMES: usize = 4096;

fn build(d: SepDomain, sp: Spawners) -> World {
    build_in(d, sp, None)
}

fn build_in(d: SepDomain, sp: Spawners, arena: Option<usize>) -> World {
    let mut k = match arena {
        Some(n) => Kernel::with_secret_and_arena(sp.secret, n),
        None => Kernel::with_secret(sp.secret),
    };
    let mut sb = Sandboxer::new(DirId(1));
    let rights = vec![Permission::Storage];
    let nboxes = if d.third_box { 3 } else { 2 };
    let boxes: Vec<SessionBox> = (0..nboxes).map(|_| sb.open_session(&rights, &[Permission::Storage], RES)).collect();
    let mut home = Vec::new();
    if d.kernel_task {
        home.push(None);
    }
    home.extend([Some(0), Some(1)]);
    if d.same_box_peer {
        home.push(Some(0));
    }
    if d.third_box {
        home.push(Some(2));
    }
    let mut tids = Vec::new();
    for h in &home {
        let id = match h {
            None => (sp.unconfined)(&mut k),
            Some(b) => {
                let id = (sp.confined)(&mut k);
                let placed = boxes[*b].placement().map(|p| k.place(id, &p)).unwrap_or(false);
                assert!(placed, "FIXTURE: a confined task must be placed in a live box");
                id
            }
        };
        tids.push(id);
    }
    let mut granted = BTreeSet::new();
    let file = if d.files {
        k.attach_volume(synthyrion_fs::Volume::new(synthyrion_kcrypto::hmac_sha512(b"synt_kmath/model-volume/v1", b"sep")));
        let f = k.fs_create().unwrap_or(0);
        assert_ne!(f, 0, "FIXTURE: a volume is attached, so a file is created (ids start at 1)");
        assert!(k.fs_write(f, 0, &[0x5Au8; PAGE as usize]), "FIXTURE: seeding the file");
        for (i, &t) in tids.iter().enumerate() {
            // The third box's task (always last in the layout) is NOT granted the file: see `FILE_DOMAIN`.
            if d.third_box && i + 1 == tids.len() {
                continue;
            }
            assert!(k.grant_file(t, f, Rights::READ.union(Rights::WRITE)), "FIXTURE: grant");
            let part = k.partition_of(t);
            assert!(part.is_some(), "FIXTURE: a live task has a partition");
            granted.extend(part);
        }
        Some(f)
    } else {
        None
    };
    World { k, sb, boxes, tids, home, disposed: vec![false; nboxes], file, published: BTreeSet::new(), origin: BTreeMap::new(), granted }
}

fn alive(w: &World, task: usize) -> bool {
    w.k.aspace_root(w.tids[task]).is_some()
}

fn sys(w: &mut World, task: usize, call: Syscall, args: [u64; 4]) -> SysResult {
    let id = w.tids[task];
    let cap = w.k.sealed_task_cap(id, Rights::MAP);
    w.k.syscall_sealed(id, SealedRequest { call, cap, args })
}

/// Apply one operation. `None` = not issuable in this state (a dead task, a disposed box, no such share).
fn apply(w: &mut World, op: Op) -> Option<SysResult> {
    let r = apply_raw(w, op)?;
    absorb_consumable(w);
    absorb_origin(w);
    Some(r)
}

/// Keep the owner history in step with the real page tables: a frame that has just become held by exactly
/// one tree is owned by that tree; a frame no tree holds any more has no owner. A frame that appears in two
/// or more trees AT ONCE gets no owner, which the model's invariant convicts (a held frame always has one).
fn absorb_origin(w: &mut World) {
    let held = w.k.frame_holders().0;
    w.origin.retain(|f, _| held.get(f).is_some_and(|(r, _)| !r.is_empty()));
    for (f, (roots, _)) in held {
        // A frame backing a page of the file is the FILE's (the model's `FILE_OWNER`), whoever paged it in.
        if !roots.is_empty() && !w.origin.contains_key(&f) && w.k.is_file_frame(f) {
            w.origin.insert(f, FILE_OWNER);
            continue;
        }
        if roots.len() == 1 && !w.origin.contains_key(&f) {
            if let Some(&r) = roots.iter().next() {
                w.origin.insert(f, r);
            }
        }
    }
}

fn apply_raw(w: &mut World, op: Op) -> Option<SysResult> {
    let live = |w: &World, t: usize| alive(w, t);
    Some(match op {
        Op::Map { task, slot } if live(w, task) => sys(w, task, Syscall::MapMemory, [SLOTS[slot], PAGE, MAP_MODE_ANON, 0]),
        Op::Unmap { task, slot } if live(w, task) => sys(w, task, Syscall::Unmap, [SLOTS[slot], 0, 0, 0]),
        Op::Publish { task, slot, peer } if live(w, task) && live(w, peer) => {
            sys(w, task, Syscall::MapMemory, [SLOTS[slot], PAGE, MAP_MODE_SHARE_PUBLISH, w.tids[peer]])
        }
        Op::Attach { task, slot, share } if live(w, task) => {
            let id = w.k.open_shares().get(share)?.0;
            sys(w, task, Syscall::MapMemory, [SLOTS[slot], PAGE, MAP_MODE_SHARE_ATTACH, id])
        }
        Op::MapFile { task, slot } if live(w, task) => {
            let f = w.file?;
            sys(w, task, Syscall::MapMemory, [SLOTS[slot], PAGE, MAP_MODE_FILE, f])
        }
        Op::Exit { task } if live(w, task) => sys(w, task, Syscall::Exit, [0; 4]),
        Op::Dispose { boxi } if !w.disposed[boxi] => {
            let World { sb, boxes, k, disposed, .. } = w;
            assert!(sb.close(&mut boxes[boxi]), "FIXTURE: a live box closes");
            let Some(disposal) = boxes[boxi].disposal() else {
                // synthyrion-sast: allow kernel-no-panic -- a HOST proof-harness fixture check (synthyrion_kmath is never linked into a kernel image): a closed box that mints no Disposal means the fixture itself is broken, which must stop the sweep loudly, not be absorbed.
                panic!("a closed box mints a Disposal");
            };
            disposed[boxi] = true;
            if k.dispose(&disposal) {
                SysResult::Ok(1)
            } else {
                SysResult::Ok(0)
            }
        }
        _ => return None,
    })
}

/// Fold every currently-open CONSUMABLE share into the history variable: owner root a box, the named peer
/// alive and placed in a box, and a different box. Run after every step, so `published` only ever grows.
fn absorb_consumable(w: &mut World) {
    for (_, owner_root, _, _, peer) in w.k.open_shares() {
        let Some(peer_root) = w.k.partition_of(peer) else { continue };
        let boxed = |r: u64| r != 0 && r != KERNEL_ASPACE_ROOT;
        if boxed(owner_root) && boxed(peer_root) && owner_root != peer_root {
            w.published.insert((owner_root, peer_root));
        }
    }
}

/// Every operation of the domain in `w`'s state, in a fixed order.
fn menu(w: &World, d: SepDomain) -> Vec<Op> {
    let n = w.tids.len();
    let shares = w.k.open_shares().len();
    let mut v = Vec::new();
    for task in 0..n {
        for slot in 0..SLOTS.len() {
            v.push(Op::Map { task, slot });
            v.push(Op::Unmap { task, slot });
            for peer in 0..n {
                if peer != task {
                    v.push(Op::Publish { task, slot, peer });
                }
            }
            for share in 0..shares {
                v.push(Op::Attach { task, slot, share });
            }
            if d.files {
                v.push(Op::MapFile { task, slot });
            }
        }
        v.push(Op::Exit { task });
    }
    for boxi in 0..w.boxes.len() {
        v.push(Op::Dispose { boxi });
    }
    v
}

/// One task's part of [`Key`]: alive, its mapping list, and what each slot translates to.
type TaskObservation = (bool, Vec<(u64, u64)>, Vec<Option<u64>>);

/// The full concrete observation states are deduplicated on: every input to every later decision.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    /// `(frame, holder roots, reference count, the frame's word)`. The word is what tells a file page (paged
    /// in from the seeded file) from an anonymous one at the same frame and mapping -- measured: without it
    /// an anonymous map and a file map of the same slot deduplicated to one state, and the file door's
    /// sharing was never explored.
    holders: Vec<(u64, Vec<u64>, u64, u64)>,
    resident_file_pages: usize,
    tasks: Vec<TaskObservation>,
    shares: Vec<(u64, u64, u64, u64)>,
    published: Vec<(u64, u64)>,
    origin: Vec<(u64, u64)>,
    disposed: Vec<bool>,
    in_use: usize,
}

fn key(w: &World) -> Key {
    let holders = w
        .k
        .frame_holders().0
        .into_iter()
        .map(|(p, (r, n))| (p, r.into_iter().collect(), n, w.k.physical_frame_word(p)))
        .collect();
    let tasks = (0..w.tids.len())
        .map(|t| {
            let id = w.tids[t];
            let maps = w.k.mappings(id).0.map(|m| m.to_vec()).unwrap_or_default();
            let tr = SLOTS.iter().map(|&v| w.k.translate(id, v).0.map(|(p, _)| p)).collect();
            (alive(w, t), maps, tr)
        })
        .collect();
    let shares = w.k.open_shares().into_iter().map(|(_, o, v, l, p)| (o, v, l, p)).collect();
    Key {
        holders,
        resident_file_pages: w.k.resident_file_pages(),
        tasks,
        shares,
        published: w.published.iter().copied().collect(),
        origin: w.origin.iter().map(|(&f, &r)| (f, r)).collect(),
        disposed: w.disposed.clone(),
        in_use: w.k.frames_in_use(),
    }
}

/// **THE ARENA HALF OF THE COUPLING**, as a pure function so it can be tested without a kernel: every allocated frame is a tree's hold, one of the share table's frames, or one of the
/// mapper's record frames. `Err` names the three counts. Neither side may drift: one more allocated frame than the three terms explain is a LEAK (a frame allocated with no holder),
/// one fewer is a frame held while free.
fn arena_coupling(held: usize, share_table: usize, record_frames: usize, window_frames: usize, in_use: usize) -> Result<(), String> {
    if held.saturating_add(share_table).saturating_add(record_frames).saturating_add(window_frames) != in_use {
        return Err(format!(
            "COUPLING: {in_use} frame(s) allocated but {held} held by any tree, {share_table} by the kernel's share table, {record_frames} by the mapper's record frames and {window_frames} by the legacy trees' table windows -- \
             a frame allocated with no holder (leaked) or held while free"
        ));
    }
    Ok(())
}

/// **THE ABSTRACTION FUNCTION** plus the coupling invariant. `Err` names the broken coupling.
fn alpha(w: &World) -> Result<State, String> {
    let mut s = State::empty();
    let mut held = 0usize;
    for (phys, (roots, refs)) in w.k.frame_holders().0 {
        if roots.len() as u64 != refs {
            return Err(format!(
                "COUPLING: frame {phys:#x} is mapped by {} tree(s) {:?} but carries reference count {refs} -- \
                 the model's holder set IS the reference count",
                roots.len(),
                roots.iter().map(|r| format!("{r:#x}")).collect::<Vec<_>>()
            ));
        }
        if !roots.is_empty() {
            held += 1;
            s.holders.insert(phys, roots.into_iter().collect());
        }
    }
    // the kernel's OWN frames are allocated and held by no tree, and the coupling counts each kind by name, not by a slack: the share table's (F6/F7, reserved when the kernel is built)
    // and the mapper's RECORD frames (HEAP-UC 2a: one per mapped legacy tree, kept until the tree is disposed), the latter read from the kernel's own exact count
    // F28d unit A: a legacy tree lives in the table window; its root table, sidecars and supplied tables are arena frames held by no tree either. The window term excludes the record frames (a record frame is one of
    // the window's table frames taken from the supply, and is already named by its own term)
    let records = w.k.mapper_record_frames();
    let window = w.k.legacy_window_arena_frames().saturating_sub(records);
    // HEAPROW-INBOX unit 6: the 16-task boot-task reserve every plain constructor carves from the arena is held by the reserve owner (the kernel), beside the share table and the epoch table
    arena_coupling(held, microkernel::SHARE_TABLE_FRAMES + microkernel::MODEL_BOOT_RESERVE_FRAMES, records, window, w.k.frames_in_use())?;
    s.published = w.published.clone();
    s.origin = w.origin.clone();
    s.granted = w.granted.clone();
    Ok(s)
}

/// One unit of abstract change between two model states.
#[derive(Clone, Copy, Debug)]
enum Atom {
    Add { frame: u64, root: u64 },
    Del { frame: u64, root: u64 },
    Pub { owner: u64, peer: u64 },
}

/// The model transitions that could realise `a` from `cur` -- the model's own `step` decides which apply.
fn candidates(cur: &State, a: Atom) -> Vec<Transition> {
    match a {
        Atom::Add { frame, root } => {
            let mut v = vec![Transition::MapAnon { root, frame }, Transition::MapFile { root, frame }];
            for owner in cur.held_by(frame) {
                v.push(Transition::Attach { owner, peer: root, frame });
            }
            v
        }
        Atom::Del { frame, root } => vec![Transition::Unmap { root, frame }],
        Atom::Pub { owner, peer } => vec![Transition::Publish { owner, peer }],
    }
}

fn search(cur: &State, atoms: &[Atom], target: &State, path: &mut Vec<Transition>) -> bool {
    if atoms.is_empty() {
        return cur == target;
    }
    for i in 0..atoms.len() {
        for t in candidates(cur, atoms[i]) {
            if let Some(next) = step(cur, t) {
                if next == *cur {
                    continue; // a no-op step realises nothing
                }
                let mut rest = atoms.to_vec();
                rest.remove(i);
                path.push(t);
                if search(&next, &rest, target, path) {
                    return true;
                }
                path.pop();
            }
        }
    }
    false
}

/// **FORWARD SIMULATION FOR ONE STEP.** `Ok(path)` = the model steps that take `s` to `s2`; `Err` = none do.
fn simulate(s: &State, s2: &State) -> Result<Vec<Transition>, String> {
    if !s.published.is_subset(&s2.published) {
        return Err("HISTORY: an authorization disappeared from the history variable".into());
    }
    let mut atoms = Vec::new();
    let frames: BTreeSet<u64> = s.holders.keys().chain(s2.holders.keys()).copied().collect();
    for f in frames {
        let (a, b) = (s.held_by(f), s2.held_by(f));
        for &r in b.difference(&a) {
            atoms.push(Atom::Add { frame: f, root: r });
        }
        for &r in a.difference(&b) {
            atoms.push(Atom::Del { frame: f, root: r });
        }
    }
    for &(owner, peer) in s2.published.difference(&s.published) {
        atoms.push(Atom::Pub { owner, peer });
    }
    if atoms.len() > 6 {
        return Err(format!("SEARCH LIMIT: {} abstract changes in one step -- beyond the search this check performs", atoms.len()));
    }
    let mut path = Vec::new();
    if search(s, &atoms, s2, &mut path) {
        Ok(path)
    } else {
        Err(format!("NO MODEL STEP: no sequence of the model's own steps takes [{}] to [{}] (changes: {atoms:?})", show(s), show(s2)))
    }
}

fn show(s: &State) -> String {
    let p: Vec<String> = s.published.iter().map(|(o, q)| format!("{o:#x}->{q:#x}")).collect();
    let o: Vec<String> = s.origin.iter().map(|(f, r)| format!("{f:#x}:{r:#x}")).collect();
    format!("{}; published {{{}}}; owner {{{}}}", render(s), p.join(", "), o.join(", "))
}

fn replay(trace: &[Op], d: SepDomain, sp: Spawners) -> World {
    replay_in(trace, d, sp, None)
}

fn replay_in(trace: &[Op], d: SepDomain, sp: Spawners, arena: Option<usize>) -> World {
    let mut w = build_in(d, sp, arena);
    for &op in trace {
        let _ = apply(&mut w, op);
    }
    w
}

/// **THE SWEEP.** Breadth-first over every operation sequence of the domain to `d.depth`, checking forward
/// simulation and both invariants at every step. Stops at the first non-refining step.
pub fn prove_refinement(d: SepDomain, sp: Spawners) -> RefineProof {
    explore_refinement(d, sp, true, all_cores()).0
}

/// **THE SURVEY.** The same sweep, but a non-refining step does not stop it: the state it reaches is not
/// expanded, and the first witness of each distinct kind (operation shape + reason) is kept. This is how a
/// finding list is MEASURED rather than discovered one fix at a time. The outcome is `Refines` only if no
/// witness was found.
pub fn survey_refinement(d: SepDomain, sp: Spawners) -> (RefineProof, Vec<RefineWitness>) {
    let (proof, found, _) = explore_refinement_survey(d, sp, false, all_cores());
    (proof, found)
}

fn all_cores() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 16)
}

/// The kind a witness is deduplicated on in a survey: the operation's shape (which task kinds it involves)
/// and the reason's first clause.
fn kind(w: &RefineWitness, homes: &[Option<usize>]) -> String {
    let who = |t: usize| match homes.get(t).copied().flatten() {
        None => "kernel",
        Some(_) => "box",
    };
    let shape = match w.op {
        Op::Map { task, .. } => format!("Map({})", who(task)),
        Op::Unmap { task, .. } => format!("Unmap({})", who(task)),
        Op::Publish { task, peer, .. } => {
            let same = homes.get(task) == homes.get(peer) && homes.get(task).copied().flatten().is_some();
            format!("Publish({}->{}{})", who(task), who(peer), if same { ",same box" } else { "" })
        }
        Op::Attach { task, .. } => format!("Attach({})", who(task)),
        Op::MapFile { task, .. } => format!("MapFile({})", who(task)),
        Op::Exit { task } => format!("Exit({})", who(task)),
        Op::Dispose { .. } => "Dispose".to_string(),
    };
    let reason = w.why.split(':').next().unwrap_or("").to_string();
    format!("{shape} / {reason}")
}

/// What a worker found for one frontier entry (SUITE-SPEED-5).
struct EntryOutcome {
    steps: usize,
    found: Vec<Found>,
}

enum Found {
    /// A non-refining step.
    Witness(RefineWitness),
    /// A state that lost its abstraction: the sweep cannot continue.
    Incomplete(String),
    /// A successor of a new state, not visited at the start of the level.
    New { op: Op, key: Key },
}

/// The checks of one frontier entry (the original loop body): replay the trace once, then every operation of its menu, REUSING the world after any step that left the observation unchanged.
fn check_entry(d: SepDomain, sp: Spawners, arena: Option<usize>, visited: &BTreeSet<Key>, trace: &[Op]) -> EntryOutcome {
    let mut out = EntryOutcome { steps: 0, found: Vec::new() };
    let base = replay_in(trace, d, sp, arena);
    let s = match alpha(&base) {
        Ok(s) => s,
        Err(e) => {
            out.found.push(Found::Incomplete(format!("a visited state lost its abstraction: {e}")));
            return out;
        }
    };
    let base_key = key(&base);
    let ops = menu(&base, d);
    let mut spare = Some(base);
    for op in ops {
        let mut w = match spare.take() {
            Some(w) => w,
            None => replay_in(trace, d, sp, arena),
        };
        let Some(r) = apply(&mut w, op) else {
            spare = Some(w);
            continue;
        };
        if let Some(n) = arena {
            assert!(w.k.frames_in_use() * 2 <= n, "a step of the sweep uses {} of the {n} frames of the lean arena: more than half, so the arena is too small to stand for an unbounded one", w.k.frames_in_use());
        }
        out.steps += 1;
        let verdict = match alpha(&w) {
            Err(why) => Err(why),
            Ok(s2) => match simulate(&s, &s2) {
                Err(why) => Err(why),
                Ok(_) if !invariant_holds(&s2) => Err(format!("INVARIANT: the abstract state breaks separation: {}", show(&s2))),
                Ok(_) => Ok(()),
            },
        };
        if let Err(why) = verdict {
            out.found.push(Found::Witness(RefineWitness { trace: trace.to_vec(), op, result: format!("{r:?}"), why }));
            continue; // a non-refining state is never expanded
        }
        let k2 = key(&w);
        if k2 == base_key {
            spare = Some(w);
            continue;
        }
        if !visited.contains(&k2) {
            out.found.push(Found::New { op, key: k2 });
        }
    }
    out
}

/// The sweep to `d.depth` on `threads` threads, stopping at the first witness; the proof and the whole visited set. `threads == 1` runs on the calling thread in the original order.
pub fn explore_refinement(d: SepDomain, sp: Spawners, stop_at_first: bool, threads: usize) -> (RefineProof, BTreeSet<Key>) {
    let (proof, _found, visited) = explore_refinement_survey(d, sp, stop_at_first, threads);
    (proof, visited)
}

/// [`explore_refinement`] with the survey's witness list. Each breadth-first level's frontier is cut into contiguous chunks, checked on lean worlds in std::thread::scope, and MERGED IN
/// FRONTIER ORDER on the calling thread, so the visited set, the step count, the frontier order, the first witness and the survey's list (deduplicated by kind in that order) are those
/// of the one-thread sweep ([`explore_refinement_reference`], the sweep as it was).
pub fn explore_refinement_survey(d: SepDomain, sp: Spawners, stop_at_first: bool, threads: usize) -> (RefineProof, Vec<RefineWitness>, BTreeSet<Key>) {
    let threads = threads.max(1);
    let arena = Some(LEAN_ARENA_FRAMES);
    let w0 = build_in(d, sp, arena);
    let homes = w0.home.clone();
    let s0 = match alpha(&w0) {
        Ok(s) => s,
        Err(why) => return (RefineProof::Incomplete { why: format!("the initial state has no abstraction: {why}") }, vec![], BTreeSet::new()),
    };
    if !invariant_holds(&s0) {
        return (RefineProof::Incomplete { why: format!("the initial abstract state breaks the invariant: {}", show(&s0)) }, vec![], BTreeSet::new());
    }
    let mut visited: BTreeSet<Key> = BTreeSet::new();
    visited.insert(key(&w0));
    let mut frontier: Vec<Vec<Op>> = vec![vec![]];
    let mut steps = 0usize;
    let mut found: Vec<RefineWitness> = Vec::new();
    let mut kinds: BTreeSet<String> = BTreeSet::new();
    for _ in 0..d.depth {
        let chunk = frontier.len().div_ceil(threads).max(1);
        let outcomes: Vec<EntryOutcome> = if threads == 1 || frontier.len() < 2 {
            frontier.iter().map(|t| check_entry(d, sp, arena, &visited, t)).collect()
        } else {
            let visited_ref = &visited;
            std::thread::scope(|sc| {
                let handles: Vec<_> = frontier
                    .chunks(chunk)
                    .map(|part| sc.spawn(move || part.iter().map(|t| check_entry(d, sp, arena, visited_ref, t)).collect::<Vec<_>>()))
                    .collect();
                handles.into_iter().flat_map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))).collect()
            })
        };
        // the merge: sequential, in frontier order, exactly the order of the one-thread sweep
        let mut next: Vec<Vec<Op>> = Vec::new();
        for (trace, outcome) in frontier.iter().zip(outcomes) {
            steps += outcome.steps;
            for f in outcome.found {
                match f {
                    Found::Incomplete(why) => return (RefineProof::Incomplete { why }, found, visited),
                    Found::Witness(wit) => {
                        if stop_at_first {
                            return (RefineProof::NonRefining(Box::new(wit)), vec![], visited);
                        }
                        if kinds.insert(kind(&wit, &homes)) {
                            found.push(wit);
                        }
                    }
                    Found::New { op, key } => {
                        if visited.insert(key) {
                            if visited.len() > STATE_CAP {
                                return (RefineProof::Incomplete { why: format!("more than {STATE_CAP} concrete states") }, found, visited);
                            }
                            let mut t = trace.clone();
                            t.push(op);
                            next.push(t);
                        }
                    }
                }
            }
        }
        frontier = next;
    }
    match found.first() {
        Some(w) => (RefineProof::NonRefining(Box::new(w.clone())), found, visited),
        None => (RefineProof::Refines { states: visited.len(), steps, depth: d.depth }, found, visited),
    }
}

/// **THE REFERENCE**: the sweep exactly as it was before SUITE-SPEED-5 (one thread, default-arena worlds), kept as the oracle `explore_refinement_survey` is pinned against. Slow by
/// design; do not call it at full depth.
pub fn explore_refinement_reference(d: SepDomain, sp: Spawners, stop_at_first: bool) -> (RefineProof, Vec<RefineWitness>, BTreeSet<Key>) {
    let w0 = build(d, sp);
    let homes = w0.home.clone();
    let s0 = match alpha(&w0) {
        Ok(s) => s,
        Err(why) => return (RefineProof::Incomplete { why: format!("the initial state has no abstraction: {why}") }, vec![], BTreeSet::new()),
    };
    if !invariant_holds(&s0) {
        return (RefineProof::Incomplete { why: format!("the initial abstract state breaks the invariant: {}", show(&s0)) }, vec![], BTreeSet::new());
    }
    let mut visited: BTreeSet<Key> = BTreeSet::new();
    visited.insert(key(&w0));
    let mut frontier: Vec<Vec<Op>> = vec![vec![]];
    let mut steps = 0usize;
    let mut found: Vec<RefineWitness> = Vec::new();
    let mut kinds: BTreeSet<String> = BTreeSet::new();
    for _ in 0..d.depth {
        let mut next: Vec<Vec<Op>> = Vec::new();
        for trace in &frontier {
            let base = replay(trace, d, sp);
            let s = match alpha(&base) {
                Ok(s) => s,
                Err(e) => return (RefineProof::Incomplete { why: format!("a visited state lost its abstraction: {e}") }, found, visited),
            };
            let base_key = key(&base);
            let ops = menu(&base, d);
            // REUSE: a step that left the full observation unchanged (most refusals) left a world the
            // dedup key already treats as this state, so the next operation runs on it without a replay.
            let mut spare = Some(base);
            for op in ops {
                let mut w = match spare.take() {
                    Some(w) => w,
                    None => replay(trace, d, sp),
                };
                let Some(r) = apply(&mut w, op) else {
                    spare = Some(w);
                    continue;
                };
                steps += 1;
                let verdict = match alpha(&w) {
                    Err(why) => Err(why),
                    Ok(s2) => match simulate(&s, &s2) {
                        Err(why) => Err(why),
                        Ok(_) if !invariant_holds(&s2) => {
                            Err(format!("INVARIANT: the abstract state breaks separation: {}", show(&s2)))
                        }
                        Ok(_) => Ok(()),
                    },
                };
                if let Err(why) = verdict {
                    let wit = RefineWitness { trace: trace.clone(), op, result: format!("{r:?}"), why };
                    if stop_at_first {
                        return (RefineProof::NonRefining(Box::new(wit)), vec![], visited);
                    }
                    if kinds.insert(kind(&wit, &homes)) {
                        found.push(wit);
                    }
                    continue; // a non-refining state is never expanded
                }
                let k2 = key(&w);
                if k2 == base_key {
                    spare = Some(w);
                    continue;
                }
                if visited.insert(k2) {
                    if visited.len() > STATE_CAP {
                        return (RefineProof::Incomplete { why: format!("more than {STATE_CAP} concrete states") }, found, visited);
                    }
                    let mut t = trace.clone();
                    t.push(op);
                    next.push(t);
                }
            }
        }
        frontier = next;
    }
    match found.first() {
        Some(w) => (RefineProof::NonRefining(Box::new(w.clone())), found, visited),
        None => (RefineProof::Refines { states: visited.len(), steps, depth: d.depth }, found, visited),
    }
}

/// V-543's own proof, run here over the SAME model source, so a caller can state the composed result
/// (model disjoint over its whole reachable space AND the kernel refines the model) from one crate.
/// `Ok(states)` when the model's reachable space was swept and proven; `Err` otherwise.
pub fn abstract_model_proven() -> Result<usize, String> {
    match prove_separation() {
        SepProof::Proven { states } => Ok(states),
        other => Err(format!("{other:?}")),
    }
}

#[cfg(test)]
#[path = "sep_tests.rs"]
mod sep_tests;
