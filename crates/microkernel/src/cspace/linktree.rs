// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE DERIVATION TREE AS INTRUSIVE LINKS** (HEAP-1 arena 2b+2d). A capability used to keep a `Vec` of its children's ids; a record in a frame has a fixed size, so the tree is kept the way
//! seL4 keeps its mapping database: each record holds `parent`, `first_child` and its place in a CIRCULAR doubly linked ring of its siblings (`next`, `prev`). The children of `p` are the ring that
//! starts at `p.first_child`; the LAST child is `first_child.prev` (so "delete the youngest first", which the destruction walk does, is O(1) with no `last_child` word). An id is never 0 (0 is
//! "none"). The order is the creation order, oldest first, exactly the order of the `Vec` this replaces.
//!
//! Everything here is written against [`LinkAccess`] (read and write the four link words of a record by id), so the same code runs over the heap store used in the differential test below and
//! over the frame store that replaces it. Nothing allocates; every walk is a COUNTED loop of at most [`WALK_MAX`] steps (a ring cannot be longer than the table of records).
use crate::limits::MAX_CAP_NODES;

/// The most steps any walk of a ring takes: the number of records the kernel can hold.
pub(crate) const WALK_MAX: usize = MAX_CAP_NODES;

/// The four link words of a record. 0 is "none"; for a record with no parent `next` and `prev` are 0.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Links {
    pub(crate) parent: u64,
    pub(crate) first: u64,
    pub(crate) next: u64,
    pub(crate) prev: u64,
}

/// Read and write the link words of a record by id. `set` is `false` when the record does not exist (nothing was written).
pub(crate) trait LinkAccess {
    fn links(&self, id: u64) -> Option<Links>;
    fn set_links(&mut self, id: u64, l: Links) -> bool;
}

/// Which of a record's four link words an edit writes (F29-CNODE: a selector, not a `fn(&mut Links, u64)` pointer, whose indirect call the WCET analyser cannot cost).
#[derive(Clone, Copy)]
enum Word {
    Parent,
    First,
    Next,
    Prev,
}

fn upd<A: LinkAccess>(a: &mut A, id: u64, w: Word, v: u64) -> bool {
    let Some(mut l) = a.links(id) else { return false };
    match w {
        Word::Parent => l.parent = v,
        Word::First => l.first = v,
        Word::Next => l.next = v,
        Word::Prev => l.prev = v,
    }
    a.set_links(id, l)
}

/// Whether every record in `ids` reads (0 is "none" and is skipped). An edit reads EVERY record it will write before it writes the first, so an edit that cannot read one (a record whose
/// check words fail before the scrubber has reached it reads as absent) changes NOTHING and says so; it used to stop part-way (review of sched_2b2d, findings 4, 5 and 7).
/// PLANT (feature `plant_link_edit_no_preflight`): every pre-flight passes, as before the review.
fn all_read<A: LinkAccess>(a: &A, ids: [u64; ALL_READ_IDS]) -> bool {
    if cfg!(feature = "plant_link_edit_no_preflight") {
        return true;
    }
    // F29-CAP: a COUNTED loop over a fixed array (the callers pad with 0, which is "none" and skipped), not an iterator over a slice of any length.
    #[allow(clippy::needless_range_loop)] // the range is the point: a constant-bound counted loop the WCET binder proves
    for i in 0..ALL_READ_IDS {
        // PLANT (feature `plant_f29_allread_skips_last`): the last id is never looked at
        if cfg!(feature = "plant_f29_allread_skips_last") && i + 1 == ALL_READ_IDS {
            continue;
        }
        // `get`, not an index: the census proves a function panic-free and refuses a bounds-check assert (R2: all_read PROVEN-INDUCTION -> BLOCKED at `ids[i]`); 0 is "none" and is skipped
        let id = ids.get(i).copied().unwrap_or(0);
        if id != 0 && a.links(id).is_none() {
            return false;
        }
    }
    true
}

/// The most records one pre-flight read covers (`all_read`): the widest edit reads three (a ring edit's parent and its two neighbours).
const ALL_READ_IDS: usize = 3;

/// Whether every record of the ring from `first` to `last` (`last` = `first.prev`) reads: a counted walk.
fn ring_read<A: LinkAccess>(a: &A, first: u64, last: u64) -> bool {
    if cfg!(feature = "plant_link_edit_no_preflight") {
        return true;
    }
    let mut cur = first;
    for _ in 0..WALK_MAX {
        let Some(cl) = a.links(cur) else { return false };
        if cur == last {
            return true;
        }
        cur = cl.next;
    }
    false
}

/// The oldest child of `parent`.
pub(crate) fn first_child<A: LinkAccess>(a: &A, parent: u64) -> Option<u64> {
    let f = a.links(parent)?.first;
    if f == 0 {
        None
    } else {
        Some(f)
    }
}

/// The youngest child of `parent`: the one before the oldest in the ring.
pub(crate) fn last_child<A: LinkAccess>(a: &A, parent: u64) -> Option<u64> {
    let f = first_child(a, parent)?;
    let p = a.links(f)?.prev;
    if p == 0 {
        None
    } else {
        Some(p)
    }
}

/// The sibling after `child` under `parent`, or `None` when `child` is the youngest (the ring is closed: the next of the youngest is the oldest, which ends the walk).
pub(crate) fn next_child<A: LinkAccess>(a: &A, parent: u64, child: u64) -> Option<u64> {
    let first = a.links(parent)?.first;
    let n = a.links(child)?.next;
    if n == 0 || n == first {
        None
    } else {
        Some(n)
    }
}

/// Whether `parent` has no child.
pub(crate) fn is_childless<A: LinkAccess>(a: &A, parent: u64) -> bool {
    first_child(a, parent).is_none()
}

/// Whether `append_child(parent, ..)` can be made: the parent reads and, if it has children, the oldest and the youngest read too (a record whose check words fail reads as absent until the
/// scrubber reaches it). A caller that creates objects BEFORE it links them asks this first, so a refusal changes nothing.
pub(crate) fn append_ready<A: LinkAccess>(a: &A, parent: u64) -> bool {
    let Some(p) = a.links(parent) else { return false };
    if p.first == 0 {
        return true;
    }
    let Some(f) = a.links(p.first) else { return false };
    a.links(f.prev).is_some()
}

/// Append `child` (a record with no parent and no siblings) as the youngest child of `parent`. `false`, nothing changed, when either is missing or `child` is already linked.
pub(crate) fn append_child<A: LinkAccess>(a: &mut A, parent: u64, child: u64) -> bool {
    let (Some(p), Some(c)) = (a.links(parent), a.links(child)) else { return false };
    if parent == child || c.parent != 0 || c.next != 0 || c.prev != 0 {
        return false;
    }
    if p.first == 0 {
        // the first child: a ring of one
        return upd(a, child, Word::Parent, parent) && upd(a, child, Word::Next, child) && upd(a, child, Word::Prev, child) && upd(a, parent, Word::First, child);
    }
    let first = p.first;
    let Some(f) = a.links(first) else { return false };
    let last = f.prev;
    if !all_read(a, [last, 0, 0]) {
        return false;
    }
    // child goes between `last` and `first`
    upd(a, child, Word::Parent, parent)
        && upd(a, child, Word::Prev, last)
        && upd(a, child, Word::Next, first)
        && upd(a, last, Word::Next, child)
        && upd(a, first, Word::Prev, child)
}

/// Take `child` out of its parent's ring (its own children stay with it). `false`, nothing changed, when it has no parent or a record is missing.
pub(crate) fn unlink<A: LinkAccess>(a: &mut A, child: u64) -> bool {
    let Some(c) = a.links(child) else { return false };
    if c.parent == 0 {
        return false;
    }
    let Some(p) = a.links(c.parent) else { return false };
    if c.next != child && !all_read(a, [c.prev, c.next, 0]) {
        return false;
    }
    if c.next == child {
        // the only child
        if p.first != child {
            return false;
        }
        return upd(a, c.parent, Word::First, 0) && upd(a, child, Word::Parent, 0) && upd(a, child, Word::Next, 0) && upd(a, child, Word::Prev, 0);
    }
    if !(upd(a, c.prev, Word::Next, c.next) && upd(a, c.next, Word::Prev, c.prev)) {
        return false;
    }
    if p.first == child && !upd(a, c.parent, Word::First, c.next) {
        return false;
    }
    upd(a, child, Word::Parent, 0) && upd(a, child, Word::Next, 0) && upd(a, child, Word::Prev, 0)
}

/// **Delete `node` from the tree and put its children in its place**, oldest first, under its parent (what `delete_node` does with the `Vec`). The children's `parent` words are rewritten one
/// at a time (the fan-out walk the destruction budget pays for in pieces); `node` ends with no parent, no siblings and no children. `false`, with the tree possibly part-way (the caller
/// treats a missing record as a corrupted tree), when a record is missing. `node` with no parent: its children become parentless roots (an empty ring cannot be closed).
pub(crate) fn replace_with_children<A: LinkAccess>(a: &mut A, node: u64) -> bool {
    let Some(n) = a.links(node) else { return false };
    let parent = n.parent;
    let first = n.first;
    if first == 0 {
        // nothing to put in its place
        return if parent == 0 { true } else { unlink(a, node) };
    }
    // the children's ring: first .. last (last = first.prev)
    let Some(f) = a.links(first) else { return false };
    let last = f.prev;
    // every record the edit will write reads BEFORE the first write: the children, the parent and the node's own neighbours
    if !ring_read(a, first, last) || !all_read(a, [parent, n.prev, n.next]) {
        return false;
    }
    if parent == 0 {
        // the children become roots: detach each from the ring
        let mut cur = first;
        for _ in 0..WALK_MAX {
            let Some(cl) = a.links(cur) else { return false };
            let nxt = cl.next;
            let done = cur == last;
            if !(upd(a, cur, Word::Parent, 0) && upd(a, cur, Word::Next, 0) && upd(a, cur, Word::Prev, 0)) {
                return false;
            }
            if done {
                break;
            }
            cur = nxt;
        }
        return upd(a, node, Word::First, 0);
    }
    // re-parent every child
    let mut cur = first;
    for _ in 0..WALK_MAX {
        if !upd(a, cur, Word::Parent, parent) {
            return false;
        }
        if cur == last {
            break;
        }
        let Some(cl) = a.links(cur) else { return false };
        cur = cl.next;
    }
    let (Some(pl), Some(nn)) = (a.links(parent), a.links(node)) else { return false };
    if nn.next == node {
        // `node` was the only child of its parent: the children's ring becomes the parent's ring
        return upd(a, parent, Word::First, first) && clear(a, node);
    }
    // splice the ring of children between node.prev and node.next
    let (before, after) = (nn.prev, nn.next);
    if !(upd(a, before, Word::Next, first) && upd(a, first, Word::Prev, before) && upd(a, last, Word::Next, after) && upd(a, after, Word::Prev, last)) {
        return false;
    }
    if pl.first == node && !upd(a, parent, Word::First, first) {
        return false;
    }
    clear(a, node)
}

/// **Give a capability a NEW id** (a Move: the id carries the slot, so a capability that changes slot changes id). The caller has already written the record `new` as a COPY of `old` (same
/// four link words, `old` still in place); this makes the tree refer to `new`: `new`'s own ring words, the neighbours' `next`/`prev`, the parent's `first`, and every child's `parent`
/// (the fan-out walk). `old` is left for the caller to remove. `false`, with the tree possibly part-way, when a record is missing.
pub(crate) fn rekey<A: LinkAccess>(a: &mut A, old: u64, new: u64) -> bool {
    let Some(l) = a.links(old) else { return false };
    let fix = |x: u64| if x == old { new } else { x };
    // every record the rekey will write reads BEFORE the first write: the neighbours, the parent and all the children
    if !all_read(a, [l.next, l.prev, l.parent]) {
        return false;
    }
    if l.first != 0 {
        let Some(f) = a.links(l.first) else { return false };
        if !ring_read(a, l.first, f.prev) {
            return false;
        }
    }
    if !a.set_links(new, Links { parent: l.parent, first: l.first, next: fix(l.next), prev: fix(l.prev) }) {
        return false;
    }
    if l.parent != 0 {
        if l.next != 0 && l.next != old && !upd(a, l.next, Word::Prev, new) {
            return false;
        }
        if l.prev != 0 && l.prev != old && !upd(a, l.prev, Word::Next, new) {
            return false;
        }
        let Some(p) = a.links(l.parent) else { return false };
        if p.first == old && !upd(a, l.parent, Word::First, new) {
            return false;
        }
    }
    // the children name `old` as their parent: rewrite each (the ring starts at `first`, whose `prev` is the youngest)
    if l.first != 0 {
        let Some(f) = a.links(l.first) else { return false };
        let last = f.prev;
        let mut cur = l.first;
        for _ in 0..WALK_MAX {
            let Some(cl) = a.links(cur) else { return false };
            let nxt = cl.next;
            // PLANT (feature `plant_cap_move_keeps_old_ref`): the oldest child keeps naming the OLD id as its parent
            let np = if cfg!(feature = "plant_cap_move_keeps_old_ref") && cur == l.first { old } else { new };
            if !upd(a, cur, Word::Parent, np) {
                return false;
            }
            if cur == last {
                break;
            }
            cur = nxt;
        }
    }
    true
}

fn clear<A: LinkAccess>(a: &mut A, node: u64) -> bool {
    a.set_links(node, Links::default())
}

/// The children of `parent`, oldest first, written into `out` (at most `out.len()`): the count. A walk bounded by [`WALK_MAX`] and by the buffer.
pub(crate) fn children_into<A: LinkAccess>(a: &A, parent: u64, out: &mut [u64]) -> usize {
    let mut n = 0usize;
    let mut cur = first_child(a, parent);
    for _ in 0..WALK_MAX {
        let Some(c) = cur else { break };
        if let Some(slot) = out.get_mut(n) {
            *slot = c;
        } else {
            break;
        }
        n = n.saturating_add(1);
        cur = next_child(a, parent, c);
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct Heap(BTreeMap<u64, Links>);

    impl LinkAccess for Heap {
        fn links(&self, id: u64) -> Option<Links> {
            self.0.get(&id).copied()
        }
        fn set_links(&mut self, id: u64, l: Links) -> bool {
            match self.0.get_mut(&id) {
                Some(s) => {
                    *s = l;
                    true
                }
                None => false,
            }
        }
    }

    /// The `Vec` model the links replace: `children[p]` oldest first, `parent[c]`.
    #[derive(Default, Clone)]
    struct Model {
        children: BTreeMap<u64, Vec<u64>>,
        parent: BTreeMap<u64, u64>,
    }

    impl Model {
        fn append(&mut self, p: u64, c: u64) {
            self.children.entry(p).or_default().push(c);
            self.parent.insert(c, p);
        }
        fn unlink(&mut self, c: u64) {
            if let Some(p) = self.parent.remove(&c) {
                if let Some(v) = self.children.get_mut(&p) {
                    v.retain(|x| *x != c);
                }
            }
        }
        fn replace(&mut self, n: u64) {
            let kids = self.children.remove(&n).unwrap_or_default();
            match self.parent.remove(&n) {
                Some(p) => {
                    let v = self.children.entry(p).or_default();
                    let at = v.iter().position(|x| *x == n).unwrap_or(v.len());
                    v.remove(at);
                    for (k, c) in kids.iter().enumerate() {
                        v.insert(at + k, *c);
                        self.parent.insert(*c, p);
                    }
                }
                None => {
                    for c in kids {
                        self.parent.remove(&c);
                    }
                }
            }
        }
    }

    /// **The links answer exactly as the `Vec` they replace**, over 20,000 random sequences of append, unlink and replace-with-children on a forest of up to 24 records: after EVERY operation
    /// every record's children (oldest first), parent, youngest child and childlessness equal the model's, and the ring is closed (walking `next` from the oldest returns to it).
    /// Planted faults (the plants script): the youngest child taken as the oldest; an unlink that forgets to move `first`; a replace that does not re-parent the children; an append at the front.
    #[test]
    fn the_links_answer_exactly_as_the_children_vec_does() {
        let mut seed = 0x1234_5678_9ABC_DEF1u64;
        let mut rnd = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut checked = 0u64;
        for _ in 0..2_000 {
            let mut h = Heap::default();
            let mut m = Model::default();
            let n_ids = 24u64;
            for id in 1..=n_ids {
                h.0.insert(id, Links::default());
            }
            for _step in 0..10 {
                let a = rnd() % n_ids + 1;
                let b = rnd() % n_ids + 1;
                match rnd() % 3 {
                    0 => {
                        // append b under a: only a record with no parent that is not an ancestor of a (the kernel's tree is a forest)
                        let mut anc = a;
                        let mut cyc = false;
                        for _ in 0..40 {
                            if anc == b {
                                cyc = true;
                                break;
                            }
                            match m.parent.get(&anc) {
                                Some(p) => anc = *p,
                                None => break,
                            }
                        }
                        if !cyc && a != b && !m.parent.contains_key(&b) {
                            assert!(append_child(&mut h, a, b));
                            m.append(a, b);
                        }
                    }
                    1 => {
                        if m.parent.contains_key(&b) {
                            assert!(unlink(&mut h, b));
                            m.unlink(b);
                        }
                    }
                    _ => {
                        assert!(replace_with_children(&mut h, b));
                        m.replace(b);
                    }
                }
                for id in 1..=n_ids {
                    let want = m.children.get(&id).cloned().unwrap_or_default();
                    let mut buf = [0u64; 32];
                    let got = children_into(&h, id, &mut buf);
                    assert_eq!(&buf[..got], &want[..], "children of {id}");
                    assert_eq!(h.0[&id].parent, m.parent.get(&id).copied().unwrap_or(0), "parent of {id}");
                    assert_eq!(last_child(&h, id), want.last().copied(), "youngest child of {id}");
                    assert_eq!(is_childless(&h, id), want.is_empty());
                    if let Some(&f) = want.first() {
                        // the ring is closed: walking `next` from the oldest returns to it after exactly `len` steps
                        let (mut c, mut k) = (f, 0);
                        loop {
                            c = h.0[&c].next;
                            k += 1;
                            if c == f || k > 40 {
                                break;
                            }
                        }
                        assert_eq!((c, k), (f, want.len()), "the ring of {id} is closed");
                    }
                    checked += 1;
                }
            }
        }
        assert!(checked > 400_000, "the enumeration ran ({checked} record checks)");
    }

    /// **A rekey keeps the tree the same tree**: after copying a record to a new id and calling `rekey`, then removing the old record, every record's children (oldest first), parent and the
    /// ring equal the model's with the id renamed, over 1,000 random forests of 12 records and every record as the moved one.
    /// Planted fault: the rekey forgets the children's `parent` words -> RED.
    #[test]
    fn a_rekeyed_record_keeps_the_tree_the_same_tree() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut rnd = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut moves = 0u32;
        for _ in 0..1_000 {
            let mut h = Heap::default();
            let mut m = Model::default();
            for id in 1..=12u64 {
                h.0.insert(id, Links::default());
            }
            for _ in 0..14 {
                let (a, b) = (rnd() % 12 + 1, rnd() % 12 + 1);
                if a != b && !m.parent.contains_key(&b) {
                    // no cycle: b must not be an ancestor of a
                    let (mut x, mut ok) = (a, true);
                    for _ in 0..16 {
                        if x == b {
                            ok = false;
                            break;
                        }
                        match m.parent.get(&x) {
                            Some(p) => x = *p,
                            None => break,
                        }
                    }
                    if ok {
                        assert!(append_child(&mut h, a, b));
                        m.append(a, b);
                    }
                }
            }
            for old in 1..=12u64 {
                let new = 100 + old;
                let mut h2 = Heap(h.0.clone());
                let old_links = h2.0[&old];
                h2.0.insert(new, old_links);
                assert!(rekey(&mut h2, old, new));
                h2.0.remove(&old);
                moves += 1;
                let ren = |x: u64| if x == old { new } else { x };
                for id in 1..=12u64 {
                    let nid = ren(id);
                    let want: Vec<u64> = m.children.get(&id).cloned().unwrap_or_default().into_iter().map(ren).collect();
                    let mut buf = [0u64; 32];
                    let got = children_into(&h2, nid, &mut buf);
                    assert_eq!(&buf[..got], &want[..], "children of {id} (as {nid}) after moving {old}");
                    assert_eq!(h2.0[&nid].parent, m.parent.get(&id).copied().map(ren).unwrap_or(0), "parent of {id} after moving {old}");
                }
            }
        }
        assert!(moves >= 12_000);
    }

    /// **A refused operation changes nothing:** an append of a record that already has a parent, of a missing record, or under itself; an unlink of a parentless record.
    #[test]
    fn a_refused_link_operation_changes_nothing() {
        let mut h = Heap::default();
        for id in 1..=4u64 {
            h.0.insert(id, Links::default());
        }
        assert!(append_child(&mut h, 1, 2));
        let before: Vec<_> = h.0.iter().map(|(k, v)| (*k, *v)).collect();
        assert!(!append_child(&mut h, 3, 2), "2 already has a parent");
        assert!(!append_child(&mut h, 1, 9), "9 does not exist");
        assert!(!append_child(&mut h, 9, 3), "9 does not exist");
        assert!(!append_child(&mut h, 3, 3), "a record under itself");
        assert!(!unlink(&mut h, 3), "3 has no parent");
        assert_eq!(h.0.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), before);
    }

    /// A heap in which ONE record reads as absent (a record whose check words fail before the scrubber has reached it): `links` is `None` and `set_links` refuses for it.
    struct Faulty<'a> {
        h: &'a mut Heap,
        bad: u64,
    }

    impl LinkAccess for Faulty<'_> {
        fn links(&self, id: u64) -> Option<Links> {
            if id == self.bad {
                None
            } else {
                self.h.links(id)
            }
        }
        fn set_links(&mut self, id: u64, l: Links) -> bool {
            id != self.bad && self.h.set_links(id, l)
        }
    }

    /// The forest of the failure scenarios: 1 has the children 2, 3, 4 (3 has the children 5, 6, 7), 8 has the child 9, 10 is a childless root, 11 and 12 are fresh records.
    fn forest() -> Heap {
        let mut h = Heap::default();
        for id in 1..=12u64 {
            h.0.insert(id, Links::default());
        }
        for (p, c) in [(1, 2), (1, 3), (1, 4), (3, 5), (3, 6), (3, 7), (8, 9)] {
            assert!(append_child(&mut h, p, c));
        }
        h
    }

    /// **A tree edit that cannot read a record it needs CHANGES NOTHING and says so** (review of sched_2b2d, findings 4, 5 and 7: a flipped record that reads as absent used to stop an edit
    /// part-way, after its first writes, leaving a half-edited tree that the caller then deleted the record from). For every operation (append, unlink, replace-with-children, rekey) and EVERY
    /// record as the unreadable one: either the operation succeeds (the record was not one it needs) or it returns `false` and no record other than the rekey's new one has changed.
    /// Planted fault: the pre-flight read of the records an edit will write is dropped -> RED.
    #[test]
    fn an_edit_that_cannot_read_a_record_it_needs_changes_nothing() {
        let mut refused = 0u32;
        let mut ran = 0u32;
        for bad in 1..=12u64 {
            for op in 0..6u32 {
                let mut h = forest();
                if op == 3 {
                    // a rekey: the caller has written `new` (12) as a copy of `old` (3)
                    let l = h.0[&3];
                    h.0.insert(12, l);
                }
                let before = h.0.clone();
                let ok = {
                    let mut f = Faulty { h: &mut h, bad };
                    match op {
                        0 => append_child(&mut f, 1, 11),  // youngest of 1 is 4
                        1 => append_child(&mut f, 10, 11), // the first child of a childless parent
                        2 => unlink(&mut f, 3),            // a middle child with children of its own
                        3 => rekey(&mut f, 3, 12),
                        4 => replace_with_children(&mut f, 3), // a middle child with three children
                        _ => replace_with_children(&mut f, 2), // the oldest child, childless
                    }
                };
                ran += 1;
                if !ok {
                    refused += 1;
                    let mut after = h.0.clone();
                    let mut was = before.clone();
                    if op == 3 {
                        after.remove(&12);
                        was.remove(&12);
                    }
                    assert_eq!(after, was, "operation {op} with record {bad} unreadable returned false but changed the tree");
                }
            }
        }
        assert!(ran == 72 && refused >= 25, "the matrix ran {ran} cases and {refused} were refused");
    }
}

#[cfg(test)]
mod all_read_tests {
    use super::*;
    use std::collections::BTreeSet;

    struct Present(BTreeSet<u64>);
    impl LinkAccess for Present {
        fn links(&self, id: u64) -> Option<Links> {
            self.0.contains(&id).then(Links::default)
        }
        fn set_links(&mut self, _id: u64, _l: Links) -> bool {
            false
        }
    }

    /// The slice form `all_read` had before F29-CAP: the oracle the counted loop is held to.
    fn all_read_oracle<A: LinkAccess>(a: &A, ids: &[u64]) -> bool {
        for &id in ids {
            if id != 0 && a.links(id).is_none() {
                return false;
            }
        }
        true
    }

    /// **The counted loop over the padded array answers exactly as the slice form did**, for every call shape the code makes (one, two and three ids, 0 = none) and every subset of present
    /// records. PLANT (`plant_f29_allread_skips_last`): the last id is never read: a three-id call whose only missing record is the third reads as all present, and this turns RED.
    #[test]
    #[cfg(not(feature = "plant_link_edit_no_preflight"))]
    fn the_counted_pre_flight_equals_the_slice_form() {
        let universe = [1u64, 2, 3];
        for mask in 0u32..8 {
            let h = Present(universe.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0).map(|(_, v)| *v).collect());
            for ids in [[1u64, 0, 0], [3, 0, 0], [0, 0, 0], [1, 2, 0], [2, 3, 0], [9, 0, 0], [1, 2, 3], [3, 2, 1], [1, 2, 9], [0, 2, 3], [9, 9, 9]] {
                let want = all_read_oracle(&h, &ids);
                let used = ids.iter().filter(|x| **x != 0).count().max(1);
                assert_eq!(all_read(&h, ids), want, "mask {mask:03b}, ids {ids:?} (a call of {used} ids)");
            }
        }
    }
}
