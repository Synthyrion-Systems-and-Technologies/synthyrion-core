// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! THE ABSTRACT SEPARATION MODEL of `microkernel::space` -- the executable model V-543 (`sepkernel`) proves
//! disjoint over its whole reachable space, split out of `sepkernel.rs` on 2026-10-09 by lane KERNEL-MATH-2.
//!
//! # Why this file stands alone, and why it is compiled twice
//!
//! ONE model, two consumers, zero copies. `sepkernel.rs` (this package) includes it to run the reachability
//! proof (row V-543); `synthyrion_kmath::sep` includes the SAME FILE by `#[path]` to run the C6 REFINEMENT check,
//! which drives the REAL `microkernel::Kernel` through its syscalls, maps every concrete state to a model
//! [`State`] (the abstraction function) and requires every concrete step to be a sequence of this file's own
//! [`step`]s. A second copy of the model in `synthyrion_kmath` could drift from the one V-543 proves; an include
//! cannot. So this file names nothing outside `std` -- no `crate::` -- and must stay that way.
//!
//! The model, its four transitions and the invariant are documented in `sepkernel.rs`'s header.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// The kernel's own address-space root — `space.rs`:73 `KERNEL_ASPACE_ROOT`. Unconfined tasks map
/// here; it is NEVER a share owner or peer, because sharing is a `SessionBox`-to-`SessionBox` syscall
/// and the kernel aspace is not a box.
pub(crate) const KERNEL_ROOT: u64 = 0x1000;
/// Two box roots — `synthyrion_sandbox::fresh_root` mints `>= 0x1_0000` and only bumps (`space.rs`:63-72).
/// Two distinct boxes is the minimum that can exhibit BOTH a legal share and an illegal cross-box reach.
pub(crate) const BOX_A: u64 = 0x1_0000;
pub(crate) const BOX_B: u64 = 0x2_0000;
/// A THIRD box (KERNEL-MATH-3, 2026-10-09): re-sharing -- an owner's page travelling on from its named peer
/// to a box the owner never named -- cannot even be expressed with two boxes, so a model with two could not
/// rule it out. With three it is a reachable question, and the consent rule ([`State::origin`]) answers it.
pub(crate) const BOX_C: u64 = 0x3_0000;

/// **THE FILE'S OWNER MARK** (lane KERNEL-NEXT, 2026-10-09): the [`State::origin`] of a frame paged in for the
/// modelled file. A file page belongs to no root -- its data is the volume's -- so its owner is this mark, never a
/// root (every root is `KERNEL_ROOT` or a box root `>= BOX_A`; `0` is neither). The authority for a file frame is
/// the FILE GRANT ([`State::granted`]), not a share handshake.
pub(crate) const FILE_OWNER: u64 = 0;

/// The roots granted the modelled file in [`prove_separation`]'s sweep: the kernel and boxes A and B. Box C is
/// deliberately UNGRANTED, so "a root without a grant never holds a file frame" is a reachable question.
pub(crate) const GRANTED: [u64; 3] = [KERNEL_ROOT, BOX_A, BOX_B];

/// The abstract arena. The invariant is about the holder RELATION, not the arena size: three frames is
/// enough to reach every distinct holder-set shape (unheld, one holder, a shared pair) independently.
pub(crate) const FRAMES: u64 = 3;

/// Safety cap on the reachability frontier so the sweep always terminates. The real reachable space of
/// this model is far smaller (holder sets are subsets of three roots over three frames); the cap exists
/// so that a future edit that made the space blow up reports [`SepProof::Incomplete`] instead of hanging.
pub(crate) const STATE_CAP: usize = 2_000_000;

/// One reachable configuration of the model.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct State {
    /// `frame -> the set of roots whose page-table tree currently has a PTE for it`. The size of a
    /// frame's set is exactly its `frame_refs` reference count. An unheld frame carries no entry (it is
    /// free — its bitmap bit is clear), which is why [`Transition::MapAnon`] may allocate it.
    pub(crate) holders: BTreeMap<u64, BTreeSet<u64>>,
    /// Consumed share authorizations: `(owner, peer)` pairs for which a `share_publish` named `peer`.
    /// An [`Transition::Attach`] is legal only for a pair in this set.
    pub(crate) published: BTreeSet<(u64, u64)>,
    /// **THE CONSENT FACT** (KERNEL-MATH-3, 2026-10-09): `frame -> the root that allocated it` (its OWNER,
    /// whose data it holds) for every held frame. A share is the owner's consent to one named peer and
    /// carries no right to pass the memory on, so only the owner may authorize a new holder
    /// ([`Transition::Attach`]'s consent guard) and every other holder must be a peer the owner named
    /// ([`invariant_holds`]). Set by [`Transition::MapAnon`], dropped when the frame is freed.
    pub(crate) origin: BTreeMap<u64, u64>,
    /// **THE FILE GRANTS** (lane KERNEL-NEXT, 2026-10-09; owner ruling RECOMMENDATIONS-ACCEPTED-1 FILE-DOOR):
    /// the roots holding a grant for the one modelled file. A file frame (origin [`FILE_OWNER`]) may be held by
    /// any number of GRANTED roots on ONE side of the kernel/sandbox line -- the grant is the authorization -- and
    /// never by the kernel's root together with a box. Fixed for a sweep: granting is the volume's act, not a
    /// mapping call.
    pub(crate) granted: BTreeSet<u64>,
}

impl State {
    pub(crate) fn empty() -> State {
        State { holders: BTreeMap::new(), published: BTreeSet::new(), origin: BTreeMap::new(), granted: BTreeSet::new() }
    }
    /// The roots holding `frame` right now (empty = free).
    pub(crate) fn held_by(&self, frame: u64) -> BTreeSet<u64> {
        self.holders.get(&frame).cloned().unwrap_or_default()
    }
}

/// The three box roots / kernel root the model ranges over, and the box-root predicate.
pub(crate) fn is_box(root: u64) -> bool {
    root >= BOX_A
}
fn all_roots() -> [u64; 4] {
    [KERNEL_ROOT, BOX_A, BOX_B, BOX_C]
}

/// **THE DISJOINTNESS INVARIANT — the honest checker.** `true` iff `s` is a legal separation state.
///
/// This is the predicate the whole proof is about. It is deliberately total over every frame and every
/// holder-set size, with no wildcard "assume fine" arm: an unconsidered size is `false`, never a silent
/// pass (the silently-narrowed-denominator hazard, memory rule 14).
pub(crate) fn invariant_holds(s: &State) -> bool {
    for (frame, holders) in &s.holders {
        // A FILE FRAME (lane KERNEL-NEXT): every holder granted, and never the kernel's root with a box. Any
        // number of holders -- a file page mapped by every granted box is ONE frame by design (the page cache).
        if !holders.is_empty() && s.origin.get(frame) == Some(&FILE_OWNER) {
            if holders.iter().any(|h| !s.granted.contains(h)) {
                return false;
            }
            if holders.contains(&KERNEL_ROOT) && holders.iter().any(|&h| is_box(h)) {
                return false;
            }
            continue;
        }
        // CONSENT (KERNEL-MATH-3): a held frame has an owner, and every OTHER holder is a peer the owner
        // itself named. Checked for every holder-set size, so a re-shared frame is illegal even after its
        // owner has let go of it (one holder, not the owner, never named by the owner).
        if !holders.is_empty() {
            let Some(&owner) = s.origin.get(frame) else { return false };
            if holders.iter().any(|&h| h != owner && !s.published.contains(&(owner, h))) {
                return false;
            }
        }
        match holders.len() {
            // Free (no entry is the usual free; an explicit empty set is also fine) or exactly one
            // holder: always disjoint.
            0 | 1 => {}
            2 => {
                let v: Vec<u64> = holders.iter().copied().collect();
                let (x, y) = (v[0], v[1]);
                // Kernel/user disjointness: the kernel root never co-holds a frame with a box.
                if x == KERNEL_ROOT || y == KERNEL_ROOT {
                    return false;
                }
                // A two-holder frame is legal ONLY through a consumed share handshake between exactly
                // these two roots (either publish direction authorizes the pair).
                if !(s.published.contains(&(x, y)) || s.published.contains(&(y, x))) {
                    return false;
                }
            }
            // Three or more holders can never be legal: sharing is one owner and one named peer.
            _ => return false,
        }
    }
    true
}

/// The five transitions, each the holder-effect of one `space.rs` mapping call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Transition {
    /// `map_anonymous`: allocate a currently-free frame into `root`.
    MapAnon { root: u64, frame: u64 },
    /// `share_publish`: `owner` authorizes `peer` (box roots only).
    Publish { owner: u64, peer: u64 },
    /// `share_attach`: the named `peer` joins `frame`, which `owner` currently holds alone.
    Attach { owner: u64, peer: u64, frame: u64 },
    /// `Unmap`/`dispose`: `root` drops its mapping of `frame`.
    Unmap { root: u64, frame: u64 },
    /// `map_file` (lane KERNEL-NEXT): a GRANTED `root` maps the modelled file's page -- paging it into a free
    /// `frame`, or joining the `frame` that already holds it, on the same side of the kernel/sandbox line.
    MapFile { root: u64, frame: u64 },
}

/// Every transition the model could attempt from any state — the fixed menu BFS tries at each node.
fn candidate_transitions() -> Vec<Transition> {
    let mut v = Vec::new();
    for root in all_roots() {
        for frame in 0..FRAMES {
            v.push(Transition::MapAnon { root, frame });
            v.push(Transition::Unmap { root, frame });
            v.push(Transition::MapFile { root, frame });
        }
    }
    // Sharing is box-to-box only, never involving the kernel root.
    for owner in [BOX_A, BOX_B, BOX_C] {
        for peer in [BOX_A, BOX_B, BOX_C] {
            if owner == peer {
                continue;
            }
            v.push(Transition::Publish { owner, peer });
            for frame in 0..FRAMES {
                v.push(Transition::Attach { owner, peer, frame });
            }
        }
    }
    v
}

/// Apply `t` to `s` if it is ENABLED, returning the successor; `None` if the guard refuses it. The
/// guards are the real preconditions of the mapping calls, reduced to holder facts.
pub(crate) fn step(s: &State, t: Transition) -> Option<State> {
    match t {
        Transition::MapAnon { root, frame } => {
            // `alloc_frame` only returns a frame whose bit is CLEAR: an already-held frame is not free.
            if !s.held_by(frame).is_empty() {
                return None;
            }
            let mut n = s.clone();
            n.holders.entry(frame).or_default().insert(root);
            n.origin.insert(frame, root);
            Some(n)
        }
        Transition::Publish { owner, peer } => {
            if !is_box(owner) || !is_box(peer) || owner == peer {
                return None;
            }
            let mut n = s.clone();
            n.published.insert((owner, peer));
            Some(n)
        }
        Transition::Attach { owner, peer, frame } => {
            if !is_box(owner) || !is_box(peer) || owner == peer {
                return None;
            }
            // THE HANDSHAKE GUARD. `share_attach` installs the peer's PTE over the owner's frame ONLY
            // because a `share_publish` named this peer. This is the one fact separating a legal shared
            // frame from a cross-box reach, so it is the line a planted fault flips to convict this gate.
            let authorized = s.published.contains(&(owner, peer));
            if !authorized {
                return None;
            }
            // The peer joins a frame the owner holds ALONE (the published region is the owner's own).
            let held = s.held_by(frame);
            if held.len() != 1 || !held.contains(&owner) {
                return None;
            }
            // THE CONSENT GUARD (KERNEL-MATH-3): only the frame's OWNER may authorize a new holder. A peer
            // that attached the frame holds it without any right to pass it on, even once it holds it alone.
            if s.origin.get(&frame) != Some(&owner) {
                return None;
            }
            let mut n = s.clone();
            n.holders.entry(frame).or_default().insert(peer);
            Some(n)
        }
        Transition::MapFile { root, frame } => {
            // THE GRANT GUARD: `map_file` refuses a caller with no grant for the file before any frame question.
            if !s.granted.contains(&root) {
                return None;
            }
            let held = s.held_by(frame);
            let mut n = s.clone();
            if held.is_empty() {
                // PAGE-IN: a free frame becomes the file's page, owned by the file.
                n.holders.entry(frame).or_default().insert(root);
                n.origin.insert(frame, FILE_OWNER);
                return Some(n);
            }
            // JOIN: only a FILE frame, only once per tree, and THE KERNEL/SANDBOX LINE (owner ruling FILE-DOOR):
            // the kernel's root never joins a frame a box holds, and a box never joins one the kernel holds.
            if s.origin.get(&frame) != Some(&FILE_OWNER) || held.contains(&root) {
                return None;
            }
            if (root == KERNEL_ROOT && held.iter().any(|&h| is_box(h))) || (is_box(root) && held.contains(&KERNEL_ROOT)) {
                return None;
            }
            n.holders.entry(frame).or_default().insert(root);
            Some(n)
        }
        Transition::Unmap { root, frame } => {
            let held = s.held_by(frame);
            if !held.contains(&root) {
                return None;
            }
            let mut n = s.clone();
            let set = n.holders.entry(frame).or_default();
            set.remove(&root);
            // A frame frees when the last PTE is torn down (`release_frame` frees only at refcount 0).
            if set.is_empty() {
                n.holders.remove(&frame);
                n.origin.remove(&frame);
            }
            Some(n)
        }
    }
}

/// The outcome of the sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SepProof {
    /// Every reachable state satisfied [`invariant_holds`]; `states` reachable states were checked.
    Proven { states: usize },
    /// A reachable state broke the invariant. The witness is the holder map that failed, rendered.
    Refuted { witness: String },
    /// The frontier exceeded [`STATE_CAP`] before reaching fixpoint — nothing proven, not a pass.
    Incomplete { explored: usize },
}

/// **THE PROOF.** A complete breadth-first reachability sweep from the empty state, checking
/// [`invariant_holds`] at every reachable state. Returns [`SepProof::Proven`] only when the ENTIRE
/// reachable space was visited and every state was disjoint.
pub(crate) fn prove_separation() -> SepProof {
    let mut start = State::empty();
    start.granted = GRANTED.into_iter().collect();
    if !invariant_holds(&start) {
        return SepProof::Refuted { witness: render(&start) };
    }
    let mut visited: BTreeSet<State> = BTreeSet::new();
    let mut frontier: VecDeque<State> = VecDeque::new();
    visited.insert(start.clone());
    frontier.push_back(start);
    let menu = candidate_transitions();
    while let Some(cur) = frontier.pop_front() {
        for &t in &menu {
            if let Some(next) = step(&cur, t) {
                if !invariant_holds(&next) {
                    return SepProof::Refuted { witness: render(&next) };
                }
                if !visited.contains(&next) {
                    if visited.len() >= STATE_CAP {
                        return SepProof::Incomplete { explored: visited.len() };
                    }
                    visited.insert(next.clone());
                    frontier.push_back(next);
                }
            }
        }
    }
    SepProof::Proven { states: visited.len() }
}

/// A one-line rendering of a state's holder map, for a refutation witness.
pub(crate) fn render(s: &State) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (frame, holders) in &s.holders {
        let roots: Vec<String> = holders.iter().map(|r| format!("{r:#x}")).collect();
        parts.push(format!("frame {frame} -> {{{}}}", roots.join(", ")));
    }
    if parts.is_empty() {
        parts.push("<no frames held>".to_string());
    }
    parts.join("; ")
}
