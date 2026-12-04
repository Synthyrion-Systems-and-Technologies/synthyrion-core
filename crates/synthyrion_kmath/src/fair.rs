// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TEMPORAL / FAIRNESS LAYER** (KERNEL-MATH-3, VAL-CAP-C13, 2026-10-09): "eventually", "always
//! eventually" and weak / strong fairness, checked over the bounded state graphs this crate's checkers build.
//!
//! # Why it exists
//!
//! Everything else in `synthyrion_kmath` checks SAFETY: nothing bad happens in any reachable state. V-545's wait
//! bound is liveness turned into safety by hand (a counter and a number). A design-level checker also needs
//! LIVENESS -- something good eventually happens -- and liveness only means anything under a FAIRNESS
//! assumption (a scheduler that never ticks starves everyone, and no kernel can be blamed for that). This is
//! what TLA+'s `WF`/`SF` and `<>`, `[]<>`, `~>` express and TLC checks by searching for fair cycles; the C13
//! options note (`docs/kmath/C13_SPEC_LANGUAGE_OPTIONS.md`, recommendation (a)) names exactly this library as
//! the missing piece, written in Rust over the same explicit-state graphs, instead of a new language.
//!
//! # The method (the published one, implemented from the facts)
//!
//! A liveness property fails on a finite graph exactly when some reachable LASSO -- a path to a cycle that
//! repeats forever -- avoids the good thing and is FAIR. So the check is a search for a fair cycle:
//!
//! 1. explore the graph from the initial states ([`TemporalGraph::explore_temporal`], breadth first, deduplicated,
//!    capped -- past the cap the answer is `Incomplete`, never a pass);
//! 2. restrict it to the "bad" part: the states where the obligation is still open and the edges that do not
//!    discharge it;
//! 3. split the restriction into strongly connected components (Tarjan, iterative);
//! 4. a non-trivial component is FAIR when every fairness constraint is met by a cycle through ALL of it:
//!    * **weak fairness** of action `a` (`WF`: continuously enabled => eventually taken) -- `a` is taken on an
//!      edge inside the component, or some state of the component does not enable `a` at all;
//!    * **strong fairness** (`SF`: enabled infinitely often => taken infinitely often) -- `a` is taken inside,
//!      or no state of the component enables it. Otherwise the states that enable `a` cannot be on a fair
//!      cycle: they are removed and the remainder is split again (Emerson-Lei refinement);
//! 5. any fair component reachable from an initial state (through allowed states, for [`eventually`]) is a
//!    counterexample, returned as a concrete lasso: a prefix from an initial state and a closed walk inside
//!    the component that takes every fairness-required edge.
//!
//! "Enabled" always means enabled in the FULL graph: an action whose only edges leave the bad part (the edge
//! that WOULD discharge the obligation) is still enabled there, so a weakly fair dispatcher that keeps being
//! able to run a waiting task cannot be fairly cycled around without running it. That is the whole point.
//!
//! First-party, std, no unsafe, no third-party code. Kani / TLC stay outside as second opinions (rule 6b).

use std::collections::{BTreeMap, VecDeque};

/// A fairness assumption on a SET of actions, given as a bitmask over action labels `0..64` (use
/// [`action_set`]). A set, because the thing assumed fair is often "the dispatcher ticks" whichever task it
/// then picks -- several labels, one fairness obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FairnessConstraint {
    /// `WF(A)`: if some action of `A` is enabled continuously from some point on, one is eventually taken.
    Weak(u64),
    /// `SF(A)`: if some action of `A` is enabled infinitely often, one is taken infinitely often.
    Strong(u64),
}

/// The bitmask of a set of action labels (each `< 64`).
pub const fn action_set(labels: &[u32]) -> u64 {
    let mut m = 0u64;
    let mut i = 0;
    while i < labels.len() {
        m |= 1u64 << labels[i];
        i += 1;
    }
    m
}

fn in_set(set: u64, a: u32) -> bool {
    a < 64 && set & (1u64 << a) != 0
}

/// An explored, finite state graph. Node `i` is `states[i]`; `edges[i]` are `(action, successor)`.
#[derive(Clone, Debug)]
pub struct TemporalGraph<S> {
    pub states: Vec<S>,
    pub edges: Vec<Vec<(u32, usize)>>,
    pub initial: Vec<usize>,
}

/// A counterexample: a path from an initial state into a fair cycle that avoids the good thing forever.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LassoTrace {
    /// `(from node, action)` steps from an initial node to the first node of the cycle.
    pub prefix: Vec<(usize, u32)>,
    /// `(from node, action)` steps of a closed walk that starts and ends at `prefix`'s end.
    pub cycle: Vec<(usize, u32)>,
    /// The node the cycle starts and ends at.
    pub entry: usize,
    /// How many nodes the fair component holds.
    pub component_size: usize,
}

/// The outcome of a liveness check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LivenessOutcome {
    /// No fair lasso avoids the good thing: the property holds on every fair infinite run of the graph.
    Holds { states: usize, edges: usize },
    /// A fair lasso that never does the good thing.
    Violated(Box<LassoTrace>),
}

impl<S: Ord + Clone> TemporalGraph<S> {
    /// **EXPLORE.** Breadth first from `initial`, `succ` giving every `(action, successor)` of a state.
    /// `Err(explored)` past `cap` distinct states -- nothing is proven over a graph that was not finished.
    pub fn explore_temporal<F>(initial: Vec<S>, succ: F, cap: usize) -> Result<TemporalGraph<S>, usize>
    where
        F: Fn(&S) -> Vec<(u32, S)>,
    {
        let mut index: BTreeMap<S, usize> = BTreeMap::new();
        let mut states: Vec<S> = Vec::new();
        let mut edges: Vec<Vec<(u32, usize)>> = Vec::new();
        let mut init = Vec::new();
        let mut queue = VecDeque::new();
        for s in initial {
            let id = match index.get(&s) {
                Some(&id) => id,
                None => {
                    let id = states.len();
                    index.insert(s.clone(), id);
                    states.push(s);
                    edges.push(Vec::new());
                    queue.push_back(id);
                    id
                }
            };
            if !init.contains(&id) {
                init.push(id);
            }
        }
        while let Some(id) = queue.pop_front() {
            let succs = succ(&states[id]);
            let mut out = Vec::with_capacity(succs.len());
            for (a, t) in succs {
                let tid = match index.get(&t) {
                    Some(&tid) => tid,
                    None => {
                        if states.len() >= cap {
                            return Err(states.len());
                        }
                        let tid = states.len();
                        index.insert(t.clone(), tid);
                        states.push(t);
                        edges.push(Vec::new());
                        queue.push_back(tid);
                        tid
                    }
                };
                if !out.contains(&(a, tid)) {
                    out.push((a, tid));
                }
            }
            edges[id] = out;
        }
        Ok(TemporalGraph { states, edges, initial: init })
    }
}

impl<S> TemporalGraph<S> {
    /// Total edge count.
    pub fn temporal_edge_count(&self) -> usize {
        self.edges.iter().map(Vec::len).sum()
    }

    fn enables(&self, node: usize, set: u64) -> bool {
        self.edges[node].iter().any(|&(a, _)| in_set(set, a))
    }
}

/// Strongly connected components of the subgraph on `alive` nodes using edges `keep(from, action, to)`.
/// Iterative Tarjan (no recursion: a deep graph cannot overflow the stack). Returns only NON-TRIVIAL
/// components -- more than one node, or one node with a kept self-loop -- the ones a cycle can live in.
fn components<S>(g: &TemporalGraph<S>, alive: &[bool], keep: &dyn Fn(usize, u32, usize) -> bool) -> Vec<Vec<usize>> {
    let n = g.states.len();
    let unvisited = usize::MAX;
    let mut idx = vec![unvisited; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0usize;
    let mut out = Vec::new();
    for root in 0..n {
        if !alive[root] || idx[root] != unvisited {
            continue;
        }
        // (node, next edge position)
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        idx[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&(v, pos)) = call.last() {
            if pos < g.edges[v].len() {
                let (a, w) = g.edges[v][pos];
                if let Some(top) = call.last_mut() {
                    top.1 += 1;
                }
                if !alive[w] || !keep(v, a, w) {
                    continue;
                }
                if idx[w] == unvisited {
                    idx[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    call.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(idx[w]);
                }
            } else {
                call.pop();
                if let Some(&(parent, _)) = call.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == idx[v] {
                    let mut comp = Vec::new();
                    while let Some(x) = stack.pop() {
                        on[x] = false;
                        comp.push(x);
                        if x == v {
                            break;
                        }
                    }
                    let self_loop = comp.len() == 1 && g.edges[v].iter().any(|&(a, w)| w == v && keep(v, a, v));
                    if comp.len() > 1 || self_loop {
                        out.push(comp);
                    }
                }
            }
        }
    }
    out
}

/// Find a fair component inside `comp` (Emerson-Lei for strong fairness). `None` if no fair cycle lives here.
fn fair_part<S>(
    g: &TemporalGraph<S>,
    comp: Vec<usize>,
    keep: &dyn Fn(usize, u32, usize) -> bool,
    fairness: &[FairnessConstraint],
) -> Option<Vec<usize>> {
    let mut work = vec![comp];
    while let Some(c) = work.pop() {
        let mut member = vec![false; g.states.len()];
        for &v in &c {
            member[v] = true;
        }
        let taken = |set: u64| c.iter().any(|&v| g.edges[v].iter().any(|&(a, w)| in_set(set, a) && member[w] && keep(v, a, w)));
        let mut fair = true;
        let mut strip: Option<u64> = None;
        for f in fairness {
            match *f {
                FairnessConstraint::Weak(a) => {
                    if !taken(a) && c.iter().all(|&v| g.enables(v, a)) {
                        fair = false; // continuously enabled, never taken: no fair cycle in this component
                        break;
                    }
                }
                FairnessConstraint::Strong(a) => {
                    if !taken(a) && c.iter().any(|&v| g.enables(v, a)) {
                        strip = Some(a);
                        break;
                    }
                }
            }
        }
        if !fair {
            continue;
        }
        match strip {
            None => return Some(c),
            Some(a) => {
                // Emerson-Lei: states enabling `a` cannot lie on a fair cycle of this component.
                let mut alive = vec![false; g.states.len()];
                for &v in &c {
                    alive[v] = !g.enables(v, a);
                }
                work.extend(components(g, &alive, keep));
            }
        }
    }
    None
}

/// Breadth-first path inside `allowed` from any of `from` to `target`, as `(node, action)` steps.
fn path<S>(
    g: &TemporalGraph<S>,
    from: &[usize],
    target: &dyn Fn(usize) -> bool,
    allowed: &dyn Fn(usize, u32, usize) -> bool,
) -> Option<(Vec<(usize, u32)>, usize)> {
    let n = g.states.len();
    let mut prev: Vec<Option<(usize, u32)>> = vec![None; n];
    let mut seen = vec![false; n];
    let mut q = VecDeque::new();
    for &s in from {
        if !seen[s] {
            seen[s] = true;
            q.push_back(s);
        }
    }
    while let Some(v) = q.pop_front() {
        if target(v) {
            let mut steps = Vec::new();
            let mut cur = v;
            while let Some((p, a)) = prev[cur] {
                steps.push((p, a));
                cur = p;
            }
            steps.reverse();
            return Some((steps, v));
        }
        for &(a, w) in &g.edges[v] {
            if !seen[w] && allowed(v, a, w) {
                seen[w] = true;
                prev[w] = Some((v, a));
                q.push_back(w);
            }
        }
    }
    None
}

/// A closed walk from `entry` inside `comp` that takes, for every fairness constraint, an edge with its
/// action if the component has one -- so the cycle reported is itself fair, not merely its component.
fn fair_walk<S>(
    g: &TemporalGraph<S>,
    comp: &[usize],
    entry: usize,
    keep: &dyn Fn(usize, u32, usize) -> bool,
    fairness: &[FairnessConstraint],
) -> Vec<(usize, u32)> {
    let mut member = vec![false; g.states.len()];
    for &v in comp {
        member[v] = true;
    }
    let inside = |v: usize, a: u32, w: usize| member[v] && member[w] && keep(v, a, w);
    let mut walk = Vec::new();
    let mut at = entry;
    for f in fairness {
        let set = match *f {
            FairnessConstraint::Weak(m) | FairnessConstraint::Strong(m) => m,
        };
        let src = comp.iter().copied().find(|&v| g.edges[v].iter().any(|&(a, w)| in_set(set, a) && inside(v, a, w)));
        if let Some(src) = src {
            if let Some((steps, end)) = path(g, &[at], &|v| v == src, &inside) {
                walk.extend(steps);
                at = end;
            }
            if let Some(&(a, w)) = g.edges[src].iter().find(|&&(a, w)| in_set(set, a) && inside(src, a, w)) {
                walk.push((src, a));
                at = w;
            }
        }
    }
    // close the walk; if it is still empty, take one step inside first (the component is non-trivial)
    if walk.is_empty() {
        if let Some(&(a, w)) = g.edges[entry].iter().find(|&&(a, w)| inside(entry, a, w)) {
            walk.push((entry, a));
            at = w;
        }
    }
    if at != entry {
        if let Some((steps, _)) = path(g, &[at], &|v| v == entry, &inside) {
            walk.extend(steps);
        }
    }
    walk
}

/// The shared search: a fair cycle among `bad` nodes using `keep` edges, reachable from an initial node
/// (through `prefix_ok` edges).
fn search<S>(
    g: &TemporalGraph<S>,
    bad: &dyn Fn(usize) -> bool,
    keep: &dyn Fn(usize, u32, usize) -> bool,
    prefix_ok: &dyn Fn(usize, u32, usize) -> bool,
    fairness: &[FairnessConstraint],
) -> LivenessOutcome {
    let alive: Vec<bool> = (0..g.states.len()).map(bad).collect();
    for comp in components(g, &alive, keep) {
        let Some(fair) = fair_part(g, comp, keep, fairness) else { continue };
        let mut member = vec![false; g.states.len()];
        for &v in &fair {
            member[v] = true;
        }
        let Some((prefix, entry)) = path(g, &g.initial, &|v| member[v], prefix_ok) else { continue };
        let cycle = fair_walk(g, &fair, entry, keep, fairness);
        return LivenessOutcome::Violated(Box::new(LassoTrace { prefix, cycle, entry, component_size: fair.len() }));
    }
    LivenessOutcome::Holds { states: g.states.len(), edges: g.temporal_edge_count() }
}

/// **LEADS-TO, as persistence** (`[](stuck => <>(released))`, the "every runnable task eventually runs"
/// shape): no fair run stays forever in `stuck` states without ever taking an edge `release(from, action,
/// to)` says discharges the obligation. A run that LEAVES `stuck` (the task blocks, exits) discharges it too
/// -- it stops being an obligation, which is what "eventually runs or stops being runnable" means.
pub fn never_stuck_forever<S: Ord + Clone>(
    g: &TemporalGraph<S>,
    stuck: &dyn Fn(&S) -> bool,
    release: &dyn Fn(&S, u32, &S) -> bool,
    fairness: &[FairnessConstraint],
) -> LivenessOutcome {
    let keep = |v: usize, a: u32, w: usize| !release(&g.states[v], a, &g.states[w]);
    search(g, &|v| stuck(&g.states[v]), &keep, &|_, _, _| true, fairness)
}

/// **ALWAYS EVENTUALLY** (`[]<> good`): every fair run takes a `good` edge infinitely often.
pub fn always_eventually<S: Ord + Clone>(
    g: &TemporalGraph<S>,
    good: &dyn Fn(&S, u32, &S) -> bool,
    fairness: &[FairnessConstraint],
) -> LivenessOutcome {
    let keep = |v: usize, a: u32, w: usize| !good(&g.states[v], a, &g.states[w]);
    search(g, &|_| true, &keep, &|_, _, _| true, fairness)
}

/// **EVENTUALLY** (`<> goal`): every fair run from an initial state reaches a `goal` state. A violation is a
/// fair lasso that never touches `goal` -- prefix included.
pub fn eventually<S: Ord + Clone>(
    g: &TemporalGraph<S>,
    goal: &dyn Fn(&S) -> bool,
    fairness: &[FairnessConstraint],
) -> LivenessOutcome {
    let not_goal = |v: usize| !goal(&g.states[v]);
    let keep = |v: usize, _a: u32, w: usize| not_goal(v) && not_goal(w);
    search(g, &not_goal, &keep, &keep, fairness)
}

#[cfg(test)]
#[path = "fair_tests.rs"]
mod fair_tests;
