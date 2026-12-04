// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE DESTRUCTION QUEUE** (F29 U-B2b, PENDSTACK-INTRUSIVE-1): the work `PendingStack` held as a `Vec` of guarded items, as an INTRUSIVE LIFO list. A destruction ROOT (an object whose last capability went, or a dying
//! CNode) is chained through its OWN header (`dq`, header word 2, bits 40..63, a validated [`DqPlace`]); the head, the tail and the length, the dying CNode's slot cursor and the subtree walk's cursor live in ONE guarded
//! scalar table. Zero reservation: no array, no `Vec`. The roots keep today's LIFO order; membership is the header link (or being the head or the tail).
//!
//! A table word that does not verify reads as 0 here (a checked read); the scrub (`heal`) repairs one bad word, and a list it cannot trust is dropped and COUNTED (`lost`): a leak, never a use of a wrong object id.
use super::*;
use crate::objstore::DqPlace;
use synthyrion_kheal::Guarded;

/// The domain of the table's guard ("DQUE").
const DOM_DQ: u64 = 0x4451_5545;
const W_HEAD: usize = 0;
#[cfg(test)]
const W_TAIL: usize = 1;
const W_LEN: usize = 2;
/// Words 3 and 4 (`DqW::cn`, `DqW::cn_next`): the dying CNode whose slots are being deleted (its object id) and the slot to look at next; 0 = none. Named by field since the census-clean rewrite (no array index).
/// The subtree walk's cursor: the root being expanded and the node it stopped at (validated on resume).
#[cfg(test)]
pub(crate) const W_WALK_NODE: usize = 6;
/// Roots CUT from the list (their predecessor's link could not be read) that the incremental rebuild has not re-linked yet: still pending work (PENDING-COUNT-1), never forgotten.
pub(crate) const W_UNLINKED: usize = 7;
/// The rebuild's position in the object-header chain (a header locator as `ObjMap::scrub_next` keeps it; 0 = start).
/// The dying CNodes (DQ-CNODE-LIST-1): the head (table index + 1, 0 = none), how many, how many were CUT from the chain by an unreadable link and wait to be found again, and the rebuild's position in the CNode table
/// (a CNode id; 0 = start). The links are in `cnfree`'s table.
#[cfg(test)]
pub(crate) const W_DHEAD: usize = 9;
#[cfg(test)]
pub(crate) const W_DLEN: usize = 10;
#[cfg(test)]
pub(crate) const W_DUNL: usize = 11;
/// The GENERATION of the root queue and the cuts since its rebuild began: bits 0..=3 the generation (`GEN_COUNT` values), bits 8.. how many cuts happened while one rebuild was still running. A cut moves the
/// generation on; a root whose header generation differs from it is not in the queue whatever its stale link says (`dq_member`).
#[cfg(test)]
pub(crate) const W_EPOCH: usize = 13;
/// How many generations exist (the header holds 4 bits).
pub(crate) const GEN_COUNT: u64 = 1 << crate::objstore::GEN_BITS;
const GEN_MASK: u64 = GEN_COUNT - 1;
/// The most cuts one running rebuild takes: with every cut a new generation, the generations in use (the stale roots of the oldest cut up to the current one) stay distinct while the cuts stay below `GEN_COUNT`; a
/// cut past this number gives up the roots not yet found (counted LOST, never aliased with a live member): the ABA of a generation that wrapped is impossible.
pub(crate) const MAX_CUTS_IN_REBUILD: u64 = GEN_COUNT - 2;
const _: () = assert!(MAX_CUTS_IN_REBUILD + 1 < GEN_COUNT, "the generations in use during one rebuild are all distinct");
const DQ_WORDS: usize = 14;
/// The most object headers one rebuild step examines: one header frame's slots (`FRAME_SLOTS` = 16, 15 of them headers). A step of the destruction work, or of the capability scrub, is this and no more: the rebuild
/// is INCREMENTAL, never a scan of all the headers in one call.
pub(crate) const DQ_REBUILD_HEADERS: usize = 16;
/// The header flag bit "was queued as a destruction root" (`objtab::flags_of`: bit 5).
const HDR_DESTROY_QUEUED: u64 = 1 << 5;

#[derive(Clone, Debug)]
pub(crate) struct DestroyQueue {
    g: Guarded<DQ_WORDS>,
    /// Roots dropped because the list could not be trusted (an unreadable head header, an unrepairable table).
    pub(crate) lost: u64,
}

impl Default for DestroyQueue {
    fn default() -> Self {
        DestroyQueue { g: Guarded::from_words(DOM_DQ, 0, [0; DQ_WORDS]), lost: 0 }
    }
}

/// The table's words by NAME (a plain struct, so no code indexes an array: an indexed read is a bounds assertion, which the census reports BLOCKED). `parts`/`set_parts` convert with an array pattern, which
/// has no bounds check and fails to compile if the table's width changes.
#[derive(Clone, Copy)]
pub(crate) struct DqW {
    pub(crate) head: u64,
    pub(crate) tail: u64,
    pub(crate) len: u64,
    pub(crate) cn: u64,
    pub(crate) cn_next: u64,
    pub(crate) walk_root: u64,
    pub(crate) walk_node: u64,
    pub(crate) unlinked: u64,
    pub(crate) reb_cur: u64,
    pub(crate) dhead: u64,
    pub(crate) dlen: u64,
    pub(crate) dunl: u64,
    pub(crate) dreb: u64,
    pub(crate) epoch: u64,
}

impl DestroyQueue {
    /// Word `i`, a CHECKED read (0 when it does not verify).
    pub(crate) fn word(&self, i: usize) -> u64 {
        self.g.get(i).unwrap_or(0)
    }

    pub(crate) fn words(&self) -> [u64; DQ_WORDS] {
        let mut w = [0u64; DQ_WORDS];
        for i in 0..DQ_WORDS {
            if let Some(s) = w.get_mut(i) {
                *s = self.word(i);
            }
        }
        w
    }

    /// The words by name (see [`DqW`]).
    pub(crate) fn parts(&self) -> DqW {
        let [head, tail, len, cn, cn_next, walk_root, walk_node, unlinked, reb_cur, dhead, dlen, dunl, dreb, epoch] = self.words();
        DqW { head, tail, len, cn, cn_next, walk_root, walk_node, unlinked, reb_cur, dhead, dlen, dunl, dreb, epoch }
    }

    pub(crate) fn set_parts(&mut self, w: DqW) {
        self.set_words([w.head, w.tail, w.len, w.cn, w.cn_next, w.walk_root, w.walk_node, w.unlinked, w.reb_cur, w.dhead, w.dlen, w.dunl, w.dreb, w.epoch]);
    }

    pub(crate) fn set_words(&mut self, w: [u64; DQ_WORDS]) {
        self.g = Guarded::from_words(DOM_DQ, 0, w);
    }


    /// The number of roots queued (a lower bound on the destruction units still to do: PENDING-COUNT-1).
    pub(crate) fn len(&self) -> u64 {
        self.word(W_LEN)
    }

    /// TEST HOOK: flip bit `bit` of the STORED word `word` of the table (its check words are not touched), so the next checked read of it fails.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_word(&mut self, word: usize, bit: u32) -> bool {
        word < DQ_WORDS && self.g.inject(synthyrion_kheal::Target::Word(word), bit)
    }

    /// Whether any word of the table fails its check (a counted loop over the seven words).
    pub(crate) fn bad(&self) -> bool {
        for i in 0..DQ_WORDS {
            if !self.g.word_ok(i) {
                return true;
            }
        }
        false
    }

    /// Repair the table in place (one bad word is rebuilt from the parity of the others); `true` when it verifies afterwards.
    pub(crate) fn heal(&mut self) -> bool {
        let st = self.g.scrub_all();
        st.unrepairable == 0
    }
}

impl Kernel {
    /// Whether the root `o` (whose header place is `p`) is already in the queue: it is the head or the tail, or its header links a next root.
    fn dq_member(&self, o: u64, p: DqPlace) -> bool {
        let w = self.c.dq.parts();
        let gen = (w.epoch & GEN_MASK) as u8;
        w.head == p.raw() || w.tail == p.raw() || self.o.objs.get(&self.spaces, &o).is_some_and(|x| x.dq_link() != 0 && x.dq_gen() == gen)
    }

    /// Queue `o` as a destruction root, at the head (LIFO, as the work stack was). `true` when `o` is in the queue afterwards (a root already queued is not queued twice); `false` when its header does not
    /// read, so no link can be written: counted in `lost` (the old stack kept such an item and dropped it when it ran: the same leak).
    pub(crate) fn dq_push_root_raw(&mut self, o: u64) -> bool {
        let Some(p) = self.o.objs.dq_place_of(&self.spaces, o) else {
            self.c.dq.lost = self.c.dq.lost.saturating_add(1);
            return false;
        };
        if self.dq_member(o, p) {
            return true;
        }
        let mut w = self.c.dq.parts();
        let head = w.head;
        match self.o.objs.get_mut(&mut self.spaces, &o) {
            Some(mut m) => {
                m.set_dq_link(head);
                m.set_dq_gen((w.epoch & GEN_MASK) as u8);
                m.mark_destroy_queued();
            }
            None => {
                self.c.dq.lost = self.c.dq.lost.saturating_add(1);
                return false;
            }
        }
        w.head = p.raw();
        if w.len == 0 {
            w.tail = p.raw();
        }
        w.len = w.len.saturating_add(1);
        self.c.dq.set_parts(w);
        true
    }

    pub(crate) fn dq_push_root(&mut self, o: u64) -> bool {
        let r = self.dq_push_root_raw(o);
        #[cfg(test)]
        self.dq_check("dq_push_root");
        r
    }

    /// The root at the head of the queue (its object id), if any.
    pub(crate) fn dq_head(&self) -> Option<u64> {
        let w = self.c.dq.parts();
        let p = DqPlace::from_raw(w.head)?;
        self.o.objs.dq_id_at(&self.spaces, p)
    }

    /// Take the head root out of the queue (its work is done, or it cannot be done). The next root is the one its header links; a head whose header does not read cannot name its successor, so the rest of
    /// the list is dropped and COUNTED (`lost`). `false` when the queue is empty.
    pub(crate) fn dq_pop_root_raw(&mut self) -> bool {
        let mut w = self.c.dq.parts();
        if w.len == 0 {
            return false;
        }
        let head = DqPlace::from_raw(w.head);
        let id = head.and_then(|p| self.o.objs.dq_id_at(&self.spaces, p));
        let next = match id.and_then(|i| self.o.objs.get(&self.spaces, &i)) {
            Some(o) => o.dq_link(),
            None => {
                self.dq_drop_head();
                return true;
            }
        };
        if let Some(i) = id {
            if let Some(mut m) = self.o.objs.get_mut(&mut self.spaces, &i) {
                m.set_dq_link(0);
            }
        }
        w.head = next;
        w.len = w.len.saturating_sub(1);
        if w.len == 0 {
            w.head = 0;
            w.tail = 0;
        }
        self.c.dq.set_parts(w);
        true
    }

    pub(crate) fn dq_pop_root(&mut self) -> bool {
        let r = self.dq_pop_root_raw();
        #[cfg(test)]
        self.dq_check("dq_pop_root");
        r
    }

    /// Keep (root, node) as the walk cursor.
    fn dq_walk_set(&mut self, root: u64, node: u64) {
        let mut w = self.c.dq.parts();
        w.walk_root = root;
        w.walk_node = node;
        self.c.dq.set_parts(w);
    }

    fn dq_walk_clear(&mut self) {
        self.dq_walk_set(0, 0);
    }

    /// The node the walk stopped at for `root`, VALIDATED: the cursor is for this root, and the node still exists (its id carries the object's sequence, so a header slot reused by another object is another id and does
    /// not read) and is not the root. Anything else is `None` and the walk restarts from the root (safe: the tree is the cursor). PLANT (feature `plant_dq_cursor_unvalidated`, tests only, never shipped): the
    /// stored node is trusted as it stands, so a cursor another root's walk left is applied to this one.
    pub(crate) fn dq_walk_resume(&self, root: u64) -> Option<u64> {
        let w = self.c.dq.parts();
        let node = w.walk_node;
        if node == 0 {
            return None;
        }
        if cfg!(feature = "plant_dq_cursor_unvalidated") {
            return Some(node);
        }
        if w.walk_root != root || node == root || self.o.objs.get(&self.spaces, &node).is_none() {
            return None;
        }
        Some(node)
    }

    /// **One unit of destruction work on the head root** (`false` never: the queue is not empty). The head is either a DYING CNODE (its object is dead and its slots are still registered: delete the next occupied slot's
    /// capability) or an object to EXPAND (destroy what was made from it, deepest youngest first, then it).
    ///
    /// R13 (ONE-DESTROY-PER-CALL-1): the destroy this unit may decide on is NOT run here: the cheap actions (walk, pop a tail, enter a CNode, drop a lost head) are done, and a DESTROY is returned for the caller (`step_work`, `drain`, `revoke_ids_in`) to run ONCE, outside its counted loop (`dq_run_destroy`).
    pub(crate) fn dq_unit_split(&mut self) -> (bool, Option<DqDestroy>) {
        self.c.work_done = self.c.work_done.saturating_add(1);
        let mut head = self.dq_head();
        if head.is_none() {
            // POP-TIME CHECK: a head whose header does not read is healed BY PLACE first (one flipped bit or one bad word is rebuilt from the parity of the others); only an unrepairable one is dropped
            if let Some(p) = DqPlace::from_raw(self.c.dq.word(W_HEAD)) {
                if self.o.objs.dq_heal_at(&mut self.spaces, p).is_some() {
                    head = self.dq_head();
                }
            }
        }
        let Some(o) = head else {
            // the head's header does not read and could not be healed: it is dropped and counted LOST, the rest of the list is kept (`dq_drop_head`); this unit was spent on it (the old stack did the same for an item it could not trust)
            self.dq_drop_head();
            return (true, None);
        };
        (true, self.dq_expand_unit(o))
    }

    /// **THE DYING PREDICATE** for table index `idx`: a CNode is registered under it, its OBJECT is gone (dead, or its header removed), and the index is marked dying in the link table (not free, not live). Every link and the
    /// head are checked against it BEFORE they are followed, so a corrupted 16-bit link can never lead the worker to tear down a LIVE CNode (whose capabilities a running program holds) or a free index. PLANT
    /// (feature `plant_dq_link_unvalidated`, tests only, never shipped): only "registered" is checked.
    fn dq_is_dying(&self, idx: u16) -> bool {
        let cn = self.c.cn_by_idx.get(usize::from(idx)).copied().unwrap_or(0);
        if cn == 0 {
            return false;
        }
        if cfg!(feature = "plant_dq_link_unvalidated") {
            return self.cn_live(cn);
        }
        self.cn_live(cn) && !self.object_alive(cn) && self.c.cn_free.dying_below(idx).is_some()
    }

    /// A CNode is DYING (its object lost its last capability, or its region was revoked): chain its table index at the head of the dying list. The links are `cnfree`'s, the head and the length the queue's scalar table; an
    /// index that is free or already dying is refused (one lifetime). PLANT (feature `plant_dq_dying_not_scanned`, tests only, never shipped): the CNode is never entered, so its slots are never torn down (a leak).
    pub(crate) fn dq_cnode_enter_raw(&mut self, cn: u64) {
        if cfg!(feature = "plant_dq_dying_not_scanned") || !self.cn_live(cn) {
            return;
        }
        let idx = Self::cn_idx_of(cn);
        let mut w = self.c.dq.parts();
        let below = if w.dhead == 0 { crate::cspace::cnfree::DYING_NIL } else { (w.dhead.saturating_sub(1)) as u16 };
        if self.c.cn_free.dying_enter(idx, below) {
            w.dhead = u64::from(idx).saturating_add(1);
            w.dlen = w.dlen.saturating_add(1);
            self.c.dq.set_parts(w);
        }
    }

    pub(crate) fn dq_cnode_enter(&mut self, cn: u64) {
        self.dq_cnode_enter_raw(cn);
        #[cfg(test)]
        self.dq_check("dq_cnode_enter");
    }

    /// The dying CNode at the head of the dying list leaves it (its link is `OUT` again, so its index may be freed). The next head is the index below; a link that does not name a dying CNode cuts the chain: the
    /// rest is counted (`W_DUNL`, still pending work) and found again a few CNodes at a time (`dq_dying_rebuild_step`) from the CNode table: a registered CNode whose object is gone IS a dying CNode.
    fn dq_dying_leave_raw(&mut self, idx: u16) {
        let mut w = self.c.dq.parts();
        let below = self.c.cn_free.dying_below(idx);
        let _ = self.c.cn_free.dying_leave(idx);
        w.dlen = w.dlen.saturating_sub(1);
        // the next head: the index below when it really is a dying CNode (registered, its link in use); the bottom of the chain when nothing is below
        let next = match below {
            Some(crate::cspace::cnfree::DYING_NIL) => Some(0u64),
            Some(j) if j != idx && self.dq_is_dying(j) => Some(u64::from(j).saturating_add(1)),
            _ => None,
        };
        match next {
            // consistent: a next head with CNodes counted behind it, or the end of the chain with none left
            Some(head) if (head != 0 && w.dlen > 0) || (head == 0 && w.dlen == 0) => w.dhead = head,
            _ => {
                // an unreadable link (or a chain that ended before the count did): the CNodes behind it are CUT, counted (`W_DUNL`) and found again from the CNode table
                w.dhead = 0;
                w.dunl = w.dunl.saturating_add(w.dlen);
                w.dlen = 0;
                w.dreb = 0;
            }
        }
        self.c.dq.set_parts(w);
    }

    fn dq_dying_leave(&mut self, idx: u16) {
        self.dq_dying_leave_raw(idx);
        #[cfg(test)]
        self.dq_check("dq_dying_leave");
    }

    /// **One unit on the dying CNode at the head of the dying list** (`false` when there is none): delete the capability in its next occupied slot at or after the cursor (slot 0 when the cursor is another CNode's: a CNode
    /// pre-empted by a newer dying CNode rescans from the start, at most `1 << CNODE_MAX_BITS` = 256 slots, because the slots already deleted are empty), or, with none left, finish it: it leaves the list FIRST (so its index
    /// may be freed), then the CNode is unregistered and its index given back (as the old `Work::CnodeSlots` did). Dying CNodes are served BEFORE object roots (the old stack buried a CNode under the roots its own slot
    /// deletions queued; the final state is the same, the order of the destruction units differs and is pinned by a test).
    pub(crate) fn dq_dying_unit(&mut self) -> bool {
        let w = self.c.dq.parts();
        if w.dhead == 0 {
            return false;
        }
        self.c.work_done = self.c.work_done.saturating_add(1);
        let idx = (w.dhead.saturating_sub(1)) as u16;
        let cn = self.c.cn_by_idx.get(usize::from(idx)).copied().unwrap_or(0);
        if cn == 0 || !self.cn_live(cn) {
            // nothing is registered under this index any more: it only leaves the list
            self.dq_dying_leave(idx);
            return true;
        }
        if !self.dq_is_dying(idx) {
            // the head fails the dying predicate (its object is alive, or it is not marked dying): a corrupted head or link. It is NEVER torn down; the chain is cut here and everything counted for the bounded rebuild
            let mut w = self.c.dq.parts();
            w.dunl = w.dunl.saturating_add(w.dlen);
            w.dlen = 0;
            w.dhead = 0;
            w.dreb = 0;
            self.c.dq.set_parts(w);
            return true;
        }
        // PLANT (feature `plant_dq_index_freed_early`, tests only, never shipped): the index is given back as soon as the teardown STARTS (one lifetime broken: it can be reused while its slots are still being torn down)
        if cfg!(feature = "plant_dq_index_freed_early") {
            self.dq_dying_leave(idx);
            let _ = self.c.cn_free.push(idx);
            return true;
        }
        // PLANT (feature `plant_dq_cnode_resume_past_zero`, tests only, never shipped): a resume after a pre-emption starts at the stored slot of ANOTHER CNode's teardown instead of slot 0
        let start = if w.cn == cn || cfg!(feature = "plant_dq_cnode_resume_past_zero") { usize::try_from(w.cn_next).unwrap_or(0) } else { 0 };
        match self.next_occupied_slot(cn, start) {
            Some((i, nid)) => {
                let mut w = self.c.dq.parts();
                w.cn = cn;
                w.cn_next = (i as u64).saturating_add(1);
                self.c.dq.set_parts(w);
                self.delete_node_dying(nid);
            }
            None => {
                let mut w = self.c.dq.parts();
                if w.cn == cn {
                    w.cn = 0;
                    // (PLANT `plant_dq_cnode_resume_past_zero`: the finished CNode leaves its cursor behind, so the CNode it pre-empted resumes there)
                    if !cfg!(feature = "plant_dq_cnode_resume_past_zero") {
                        w.cn_next = 0;
                    }
                    self.c.dq.set_parts(w);
                }
                self.dq_dying_leave(idx);
                if self.cn_live(cn) {
                    if let Some(e) = self.c.cn_by_idx.get_mut(usize::from(idx)) {
                        *e = 0;
                    }
                    self.c.nodes.unregister_cnode(&mut self.spaces.obj_ram, idx);
                    if cfg!(feature = "plant_cnode_hdr_idx_early") || !self.cn_header_filed(idx) {
                        let _ = self.c.cn_free.push(idx);
                    }
                }
                if let Some(p) = self.object_parent(cn) {
                    self.reclaim_dead_tail(p);
                }
            }
        }
        true
    }

    /// **One bounded step of the dying list's REBUILD**: examine at most [`DQ_REBUILD_HEADERS`] registered CNodes from the cursor (the CNode table in index order, `next_cnode_id`) and chain again every one whose object is
    /// gone and that is not on the dying chain. A complete pass ends the rebuild: what is still missing is counted lost. Runs from the destruction worker when no dying CNode is chained and from the capability scrub.
    pub(crate) fn dq_dying_rebuild_step_raw(&mut self) {
        let w = self.c.dq.parts();
        if w.dunl == 0 {
            return;
        }
        let mut cur = w.dreb;
        let mut unl = w.dunl;
        let mut passed = false;
        for _ in 0..DQ_REBUILD_HEADERS {
            let Some(cn) = self.next_cnode_id(cur) else {
                passed = true;
                break;
            };
            cur = cn;
            let idx = Self::cn_idx_of(cn);
            if self.cn_live(cn) && !self.object_alive(cn) {
                // a registered CNode whose object is gone IS a dying CNode: chain it again above the head (its old link belonged to the chain that was cut)
                let mut w = self.c.dq.parts();
                let below = if w.dhead == 0 { crate::cspace::cnfree::DYING_NIL } else { (w.dhead.saturating_sub(1)) as u16 };
                if below != idx && self.c.cn_free.dying_relink(idx, below) {
                    w.dhead = u64::from(idx).saturating_add(1);
                    w.dlen = w.dlen.saturating_add(1);
                    self.c.dq.set_parts(w);
                    unl = unl.saturating_sub(1);
                }
            }
        }
        let mut w = self.c.dq.parts();
        if passed {
            self.c.dq.lost = self.c.dq.lost.saturating_add(unl);
            unl = 0;
            cur = 0;
        }
        w.dunl = unl;
        w.dreb = cur;
        self.c.dq.set_parts(w);
    }

    pub(crate) fn dq_dying_rebuild_step(&mut self) {
        self.dq_dying_rebuild_step_raw();
        #[cfg(test)]
        self.dq_check("dq_dying_rebuild_step");
    }

    /// Dying CNodes chained, and cut and not yet found again (still pending work).
    pub(crate) fn dq_dying_pending(&self) -> usize {
        let w = self.c.dq.parts();
        usize::try_from(w.dlen.saturating_add(w.dunl)).unwrap_or(usize::MAX)
    }

    /// An object `o` to expand (the head): follow the youngest live child down from the cursor (or from `o`), each step counted against SUBTREE_STEP_NODES; at a leaf, destroy it; a tombstone at the end of a region
    /// is reclaimed (a dying CNode's tombstone first has its slots torn down: it becomes the head). The walk's node is kept in the scalar table, so the next unit resumes where this one stopped (validated).
    fn dq_expand_unit(&mut self, o: u64) -> Option<DqDestroy> {
        let budget = crate::objects::objtab::SUBTREE_STEP_NODES;
        let mut node = self.dq_walk_resume(o).unwrap_or(o);
        let mut steps = 0usize;
        #[cfg(test)]
        {
            self.c.dq_units_started = self.c.dq_units_started.saturating_add(1);
        }
        // R13 (DQ-ACT-AFTER-WALK-1): the counted loop only WALKS (it reads, never destroys): it ends with the ONE action this unit takes, and the action runs once, after the loop. Before, the destroy of a leaf (`kill_object`) sat in the loop body behind a `return`, so the WCET arithmetic charged SUBTREE_STEP_NODES destroys for a unit that can make one.
        let mut act = DqAct::Budget;
        while steps < budget {
            if !self.object_alive(node) {
                if node == o {
                    // nothing left to do for this root
                    act = DqAct::RootGone;
                    break;
                }
                // a node that is gone: go on from its parent (the old stack dropped its item and went on with the parent's)
                node = self.object_parent(node).unwrap_or(o);
                steps = steps.saturating_add(1);
                continue;
            }
            match self.last_child(node) {
                Some((c, true)) => {
                    // a destroyed CNode whose slots are still queued: its frames are not reclaimed yet; its teardown goes first (it becomes the head), then this looks again
                    act = if self.cnode_teardown_pending(c) && !cfg!(feature = "plant_cnode_frames_reclaimed_early") { DqAct::EnterCnode(c) } else { DqAct::PopTail };
                    break;
                }
                Some((c, false)) => {
                    node = c;
                    steps = steps.saturating_add(1);
                }
                None => {
                    // a leaf (or the root with nothing made from it): destroy it
                    act = DqAct::Destroy;
                    break;
                }
            }
        }
        match act {
            DqAct::RootGone => {
                self.dq_walk_clear();
                self.dq_pop_root();
                None
            }
            DqAct::EnterCnode(c) => {
                self.dq_walk_set(o, node);
                self.dq_cnode_enter(c);
                None
            }
            DqAct::PopTail => {
                let _ = self.pop_dead_tail_one(node, budget.saturating_sub(steps).max(1));
                self.dq_walk_set(o, node);
                None
            }
            // R13 (ONE-DESTROY-PER-CALL-1): the destroy is not run here: it is handed back (`dq_run_destroy`) so that a counted loop of units never carries it
            DqAct::Destroy => Some(DqDestroy { o, node }),
            DqAct::Budget => {
                // the descent used its whole budget: the cursor holds the node, the next unit goes on
                self.dq_walk_set(o, node);
                #[cfg(test)]
                {
                    self.c.dq_steps_max = self.c.dq_steps_max.max(steps);
                }
                None
            }
        }
    }

    /// R13 (ONE-DESTROY-PER-CALL-1): the destroy of a leaf (or of the root with nothing under it) a unit decided on. Run ONCE per call by every caller (`step_work`, `drain`, `revoke_ids_in`), after its counted loop.
    pub(crate) fn dq_run_destroy(&mut self, d: DqDestroy) {
        let (o, node) = (d.o, d.node);
        // R14 (BORN-STEP-1): the capability drop is a bounded unit (`DROP_BORN_PER_UNIT`). An object that keeps more capabilities than the unit deletes stays as it is, queued and alive, and the next unit goes on (it finds the same leaf again: the cursor was not moved).
        if !self.drop_born_nodes(node) {
            return;
        }
        if node == o {
            // The root leaves the queue BEFORE it is destroyed, as the old item was popped before it ran (destroying it may queue it again, a CNode). The drop above may have queued a root in front of it (a capability whose
            // deletion ended another object's last hold): then it is not the head, stays in the queue dead, and is dropped when it reaches the head (`RootGone`).
            if self.dq_head() == Some(o) {
                self.dq_walk_clear();
                self.dq_pop_root();
            }
            self.kill_object(node);
        } else {
            let parent = self.object_parent(node).unwrap_or(o);
            self.kill_object(node);
            self.dq_walk_set(o, parent);
        }
    }

    /// SCRUB the queue's scalar table (called with the capability scrub step; the REBUILDS are driven by the destruction worker alone, so this entry stays a constant-work check): one bad word is repaired from the parity of the others (counted), a table that cannot be repaired is dropped with its roots counted LOST
    /// (a leak, never a use of a wrong id). `true` when something was repaired.
    pub(crate) fn dq_scrub(&mut self) -> bool {
        if !self.c.dq.bad() {
            return false;
        }
        if self.c.dq.heal() {
            return true;
        }
        let lost = self.c.dq.len();
        self.c.dq.lost = self.c.dq.lost.saturating_add(lost.max(1));
        self.c.dq.set_words([0; DQ_WORDS]);
        false
    }

    /// The head root cannot be read (not even after a heal by place): drop IT and count it LOST (it is never used; the object scrub contains it), and keep every root after it. The head's link is read from header word 2
    /// alone when that word verifies (the order of the rest is kept exactly); when it does not, the rest is rebuilt from the headers marked destroy-queued (`dq_rebuild`, in place order).
    fn dq_drop_head_raw(&mut self) {
        let mut w = self.c.dq.parts();
        self.c.dq.lost = self.c.dq.lost.saturating_add(1);
        let next = DqPlace::from_raw(w.head).and_then(|p| self.o.objs.dq_link_at(&self.spaces, p));
        match next {
            Some(n) => {
                w.head = n;
                w.len = w.len.saturating_sub(1);
                if w.len == 0 || n == 0 {
                    w.head = 0;
                    w.tail = 0;
                    w.len = 0;
                }
                self.c.dq.set_parts(w);
            }
            None => {
                // word 2 cannot be trusted either: the roots behind the head are CUT. They are counted (`W_UNLINKED`, so `pending_destruction` stays nonzero) and re-linked a few headers at a time (`dq_rebuild_step`)
                let behind = w.len.saturating_sub(1);
                let mut nw = w;
                nw.head = 0;
                nw.tail = 0;
                nw.len = 0;
                nw.walk_root = 0;
                nw.walk_node = 0;
                nw.unlinked = w.unlinked.saturating_add(behind);
                nw.reb_cur = 0;
                // every root's old link is stale: none of them is in the (empty) queue any more. The generation moves on; a cut while a rebuild is still running counts against MAX_CUTS_IN_REBUILD, and one past it gives
                // up the roots not yet found (LOST, counted) instead of letting a wrapped generation make a stale root look queued.
                let running = w.unlinked > 0;
                let cuts = if running { (w.epoch >> 8).saturating_add(1) } else { 0 };
                let gen = w.epoch & GEN_MASK;
                // PLANT (feature `plant_dq_epoch_one_bit`, tests only, never shipped): the generation is ONE bit and a cut during a rebuild just flips it back (the ABA a wider counter and the cut count exist to prevent)
                let next_gen = if cfg!(feature = "plant_dq_epoch_one_bit") { gen ^ 1 } else { gen.wrapping_add(1) & GEN_MASK };
                if cuts > MAX_CUTS_IN_REBUILD && !cfg!(feature = "plant_dq_epoch_one_bit") {
                    self.c.dq.lost = self.c.dq.lost.saturating_add(w.unlinked).saturating_add(behind);
                    nw.unlinked = 0;
                    nw.epoch = next_gen;
                } else {
                    nw.epoch = next_gen | (cuts << 8);
                }
                self.c.dq.set_parts(nw);
            }
        }
    }

    fn dq_drop_head(&mut self) {
        self.dq_drop_head_raw();
        #[cfg(test)]
        self.dq_check("dq_drop_head");
    }

    /// **One bounded step of the REBUILD**: examine at most [`DQ_REBUILD_HEADERS`] object headers from the rebuild cursor (the same chain walk the object scrub uses, `ObjMap::scrub_next`), and chain again every header that
    /// reads, is marked destroy-queued, has work left (alive, or a dying CNode) and is not in the queue; each one found is one fewer cut root. When the cursor completes a pass of the chain, the roots still missing are
    /// dead already or unreadable (the object scrub contains them): they are counted LOST and the rebuild ends. Runs from the destruction worker when the queue is empty and from the capability scrub, so progress never waits
    /// for one of them. Nothing here is a scan of all the headers: the position is kept in the scalar table.
    pub(crate) fn dq_rebuild_step_raw(&mut self) {
        let w = self.c.dq.parts();
        if w.unlinked == 0 {
            return;
        }
        let mut cur = w.reb_cur;
        let mut unlinked = w.unlinked;
        let mut passed = false;
        for _ in 0..DQ_REBUILD_HEADERS {
            match self.o.objs.scrub_next(&self.spaces, &mut cur) {
                crate::objects::objtab::Scan::Slot(loc) => {
                    let Some(v) = self.o.objs.view_at(&self.spaces, loc) else { continue };
                    if v.flags & HDR_DESTROY_QUEUED == 0 {
                        continue;
                    }
                    let id = v.id;
                    if !(self.object_alive(id) || self.cnode_teardown_pending(id)) {
                        continue;
                    }
                    let before = self.dq_len();
                    let _ = self.dq_push_root(id);
                    if self.dq_len() > before {
                        unlinked = unlinked.saturating_sub(1);
                    }
                }
                crate::objects::objtab::Scan::Idle => {}
                crate::objects::objtab::Scan::End => {
                    passed = true;
                    break;
                }
            }
        }
        #[cfg(test)]
        {
            self.c.dq_rebuild_steps = self.c.dq_rebuild_steps.saturating_add(1);
        }
        let mut w = self.c.dq.parts();
        if passed {
            // a whole pass of the chain: what is still missing cannot be found (destroyed already, or unreadable and contained by the object scrub)
            self.c.dq.lost = self.c.dq.lost.saturating_add(unlinked);
            unlinked = 0;
            cur = 0;
        }
        w.unlinked = unlinked;
        w.reb_cur = cur;
        if unlinked == 0 {
            w.epoch &= GEN_MASK; // the rebuild is over: the next cut starts a fresh count
        }
        self.c.dq.set_parts(w);
    }

    pub(crate) fn dq_rebuild_step(&mut self) {
        self.dq_rebuild_step_raw();
        #[cfg(test)]
        self.dq_check("dq_rebuild_step");
    }

    /// Roots cut from the queue and not yet re-linked (still pending work).
    pub(crate) fn dq_unlinked(&self) -> usize {
        usize::try_from(self.c.dq.word(W_UNLINKED)).unwrap_or(usize::MAX)
    }

    /// The queued root at position `at` from the head (0 = the head), following the header links. `None` past the end or at a header that does not read.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn dq_root_at(&self, at: usize) -> Option<u64> {
        let mut id = self.dq_head()?;
        for _ in 0..at {
            let next = DqPlace::from_raw(self.o.objs.get(&self.spaces, &id)?.dq_link())?;
            id = self.o.objs.dq_id_at(&self.spaces, next)?;
        }
        Some(id)
    }

    /// Roots dropped because their header could not be trusted (each is a leak, never a use).
    pub(crate) fn dq_lost(&self) -> u64 {
        self.c.dq.lost
    }

    /// The number of roots in the queue.
    pub(crate) fn dq_len(&self) -> usize {
        usize::try_from(self.c.dq.len()).unwrap_or(usize::MAX)
    }
}

#[cfg(test)]
impl Kernel {
    /// **PENDING-COUNT-1 / QUEUE INVARIANT, checked at EVERY queue mutation in test builds** (a divergence fails at the exact step that caused it, not later when a count reads 0 with work left):
    ///  1. the queue walked from its head (each link followed, at most `len + 1` steps) has exactly `W_LEN` roots and ends at the tail, whenever every header on the way reads (an injected unreadable one ends the walk: skipped);
    ///  2. NO root that is not in the walked queue looks like a member (`dq_member`'s answer is the walk's): a stale link with the table's generation would make the rebuild refuse the root and lose it (the ABA);
    ///  3. every ALIVE destroy-queued root that reads is in the queue or counted `W_UNLINKED` (checked after a rebuild step, a unit of its own: at that point no root is in flight);
    ///  4. the dying CNode chain walked from `W_DHEAD` has `W_DLEN` CNodes when it reads to its end;
    ///  5. `pending_total()` is exactly the actual roots + unlinked + dying + cut dying + legacy + deferred (0 <=> no work).
    pub(crate) fn dq_check(&self, at: &str) {
        use alloc::collections::BTreeSet;
        let w = self.c.dq.words();
        let mut seen: BTreeSet<u64> = BTreeSet::new();
        let (mut n, mut last, mut p, mut complete) = (0u64, 0u64, w[W_HEAD], true);
        while let Some(pl) = DqPlace::from_raw(p) {
            let Some(id) = self.o.objs.dq_id_at(&self.spaces, pl) else {
                complete = false;
                break;
            };
            let Some(o) = self.o.objs.get(&self.spaces, &id) else {
                complete = false;
                break;
            };
            if !seen.insert(id) || n > w[W_LEN] {
                complete = false; // a cycle or a list longer than its count: reported below when the headers all read
                n += 1;
                break;
            }
            n += 1;
            last = pl.raw();
            p = o.dq_link();
        }
        if complete {
            assert_eq!(n, w[W_LEN], "dq_check [{at}]: the queue walked from its head has {n} roots but the count says {}", w[W_LEN]);
            if n > 0 {
                assert_eq!(last, w[W_TAIL], "dq_check [{at}]: the last root walked is not the tail");
            }
        }
        // 2 and 3: every readable destroy-queued header
        let gen = (w[W_EPOCH] & GEN_MASK) as u8;
        let mut outside = 0u64;
        for id in self.o.objs.ids(&self.spaces) {
            let Some(o) = self.o.objs.get(&self.spaces, &id) else { continue };
            let Some(pl) = self.o.objs.dq_place_of(&self.spaces, id) else { continue };
            let looks_member = w[W_HEAD] == pl.raw() || w[W_TAIL] == pl.raw() || (o.dq_link() != 0 && o.dq_gen() == gen);
            if complete && !seen.contains(&id) {
                assert!(!looks_member, "dq_check [{at}]: root {id:#x} is not in the queue but looks queued (link {:#x}, generation {} = the table's {gen}): it would be refused and lost", o.dq_link(), o.dq_gen());
                if o.is_destroy_queued() && self.object_alive(id) {
                    outside += 1;
                }
            }
        }
        // (3 is asserted where no root is in flight: after a rebuild step, which is a unit of its own; a pop in a unit test leaves the popped root alive and outside by design)
        if complete && at == "dq_rebuild_step" {
            assert!(outside <= w[W_UNLINKED], "dq_check [{at}]: {outside} alive destroy-queued roots are outside the queue but only {} are counted unlinked", w[W_UNLINKED]);
        }
        // 4: the dying chain
        let (mut dn, mut dc, mut dok) = (0u64, w[W_DHEAD], true);
        while dc != 0 && dn <= w[W_DLEN] {
            let idx = (dc - 1) as u16;
            match self.c.cn_free.dying_below(idx) {
                Some(below) => {
                    dn += 1;
                    dc = if below == crate::cspace::cnfree::DYING_NIL { 0 } else { u64::from(below) + 1 };
                }
                None => {
                    dok = false;
                    break;
                }
            }
        }
        if dok && w[W_DUNL] == 0 {
            assert_eq!(dn, w[W_DLEN], "dq_check [{at}]: the dying chain has {dn} CNodes but the count says {}", w[W_DLEN]);
        }
        // 5
        let actual = if complete { n as usize } else { self.dq_len() };
        assert_eq!(self.pending_total(), actual + self.dq_unlinked() + self.dq_dying_pending() + self.legacy_len() + self.c.defer.len(), "dq_check [{at}]: pending_total disagrees with the actual pieces");
        assert_eq!(self.pending_total() == 0, w[W_LEN] == 0 && w[W_UNLINKED] == 0 && w[W_DLEN] == 0 && w[W_DUNL] == 0 && self.legacy_len() == 0 && self.c.defer.len() == 0, "dq_check [{at}]: 0 <=> no work");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RetypeKind;

    const SECRET: [u8; 64] = *b"synt.microkernel.destroy.queue.1synt.microkernel.destroy.queue.1";

    fn objects(k: &mut Kernel, n: usize) -> Vec<u64> {
        let root = k.create_root_untyped(100).expect("region");
        k.retype(&root, RetypeKind::Frame, n).expect("frames");
        let mut v: Vec<u64> = k.o.objs.ids(&k.spaces).into_iter().filter(|id| k.object_parent(*id).is_some()).collect();
        v.sort_unstable();
        v
    }

    #[test]
    fn roots_come_out_last_in_first_out_and_a_root_is_never_queued_twice() {
        let mut k = Kernel::with_secret(SECRET);
        let ids = objects(&mut k, 6);
        assert_eq!(k.dq_len(), 0);
        for &id in &ids {
            assert!(k.dq_push_root(id));
            assert!(k.dq_push_root(id), "pushing a queued root again changes nothing");
        }
        assert_eq!(k.dq_len(), ids.len(), "each root once");
        let mut out = Vec::new();
        while let Some(h) = k.dq_head() {
            out.push(h);
            assert!(k.dq_pop_root());
        }
        let mut want = ids.clone();
        want.reverse();
        assert_eq!(out, want, "last in, first out: the order of the old work stack");
        assert_eq!((k.dq_len(), k.dq_pop_root(), k.dq_head()), (0, false, None));
    }

    #[test]
    fn a_popped_root_can_be_queued_again() {
        let mut k = Kernel::with_secret(SECRET);
        let ids = objects(&mut k, 3);
        assert!(k.dq_push_root(ids[0]));
        assert!(k.dq_pop_root());
        assert!(k.dq_push_root(ids[0]));
        assert_eq!((k.dq_len(), k.dq_head()), (1, Some(ids[0])));
    }

    #[test]
    fn a_root_whose_header_does_not_read_is_counted_lost_never_queued() {
        let mut k = Kernel::with_secret(SECRET);
        assert!(!k.dq_push_root(0xFFFF_0000_0000_0001));
        assert_eq!((k.dq_len(), k.c.dq.lost), (0, 1));
    }
}

/// R13: the one action of an expand unit (`dq_expand_unit`), chosen by its counted walk and taken once after it.
enum DqAct {
    /// The root is gone: clear the walk and pop the root.
    RootGone,
    /// A destroyed CNode whose slots are still queued: enter its teardown.
    EnterCnode(u64),
    /// A tombstone at the end of a region: reclaim it.
    PopTail,
    /// A leaf: destroy it.
    Destroy,
    /// The walk used its whole budget: the cursor is kept.
    Budget,
}

/// R13 (ONE-DESTROY-PER-CALL-1): the destroy an expand unit decided on: the queue root `o` and the leaf `node` under it (`node == o` for the root itself).
pub(crate) struct DqDestroy {
    o: u64,
    node: u64,
}
