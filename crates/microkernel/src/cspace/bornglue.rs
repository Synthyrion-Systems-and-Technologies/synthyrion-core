// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The ring of `bornring.rs` over the kernel's memory** (HEAP-C unit 2b). [`KRing`] is one object's ring: the sidecar cells of the CNode slots (`framenodes.rs`) and the `born` word of the
//! object's header (`objects.rs`). The `Kernel` methods here are the whole interface the capability code uses; each of them is O(1) (a drain is a counted loop of them) and none allocates.
use super::bornring::{ring_algorithms, BornCellState};
use super::framenodes::FrameNodes;
use super::nodeid::NodeId;
use crate::objects::objtab::ObjMap;
use crate::space::Spaces;
use crate::Kernel;

/// A place (`cn_idx << 8 | slot`) of a capability's id. 22 bits: the const assert in `bornring.rs` ties it to the cell field.
pub(crate) fn place_of(id: u64) -> Option<u32> {
    let n = NodeId::from_raw(id)?;
    Some((u32::from(n.cn_idx()) << 8) | u32::from(n.slot_no()))
}

fn split(place: u32) -> (u16, usize) {
    ((place >> 8) as u16, (place & 0xFF) as usize)
}

/// One object's ring over the frames.
pub(crate) struct KRing<'a> {
    pub(crate) nodes: &'a mut FrameNodes,
    pub(crate) objs: &'a ObjMap,
    pub(crate) sp: &'a mut Spaces,
    pub(crate) o: u64,
}

impl KRing<'_> {
    pub(crate) fn ring_cell(&self, place: u32) -> BornCellState {
        let (cn, slot) = split(place);
        self.nodes.born_cell(&self.sp.obj_ram, cn, slot)
    }

    pub(crate) fn ring_set_cell(&mut self, place: u32, c: Option<(u32, u32)>) -> bool {
        let (cn, slot) = split(place);
        self.nodes.born_set(&mut self.sp.obj_ram, cn, slot, c)
    }

    pub(crate) fn ring_head(&self) -> Option<Option<u32>> {
        self.objs.get(&*self.sp, &self.o).map(|x| x.born_place())
    }

    pub(crate) fn ring_set_head(&mut self, h: Option<u32>) -> bool {
        match self.objs.get_mut(&mut *self.sp, &self.o) {
            Some(mut x) => {
                x.set_born_place(h);
                true
            }
            None => false,
        }
    }
}

/// The same ring, read only (the audit and the scrubber's checks run on `&self`): every write is refused.
pub(crate) struct RingRead<'a> {
    pub(crate) nodes: &'a FrameNodes,
    pub(crate) objs: &'a ObjMap,
    pub(crate) sp: &'a Spaces,
    pub(crate) o: u64,
}

impl RingRead<'_> {
    pub(crate) fn ring_cell(&self, place: u32) -> BornCellState {
        let (cn, slot) = split(place);
        self.nodes.born_cell(&self.sp.obj_ram, cn, slot)
    }
    pub(crate) fn ring_set_cell(&mut self, _place: u32, _c: Option<(u32, u32)>) -> bool {
        false
    }
    pub(crate) fn ring_head(&self) -> Option<Option<u32>> {
        self.objs.get(self.sp, &self.o).map(|x| x.born_place())
    }
    pub(crate) fn ring_set_head(&mut self, _h: Option<u32>) -> bool {
        false
    }
}

#[allow(dead_code)]
impl KRing<'_> {
    ring_algorithms!();
}
#[allow(dead_code)]
impl RingRead<'_> {
    ring_algorithms!();
}

impl Kernel {
    fn born_ring(&mut self, o: u64) -> KRing<'_> {
        KRing { nodes: &mut self.c.nodes, objs: &self.o.objs, sp: &mut self.spaces, o }
    }

    /// Whether the capability in slot `nid` can join the ring of object `o` (nothing is written).
    pub(crate) fn born_insert_ready(&mut self, o: u64, nid: u64) -> bool {
        let Some(p) = place_of(nid) else { return false };
        self.born_ring(o).ring_insert_ready(p)
    }

    /// The capability in slot `nid` keeps `o` alive: it joins the ring as its last member. `false`, nothing changed, when a cell or the header does not read.
    pub(crate) fn born_insert(&mut self, o: u64, nid: u64) -> bool {
        let Some(p) = place_of(nid) else { return false };
        self.born_ring(o).ring_insert(p)
    }

    /// Whether `born_remove(o, nid)` can be made. `Some(true)`: the capability is the only one that keeps `o` alive.
    pub(crate) fn born_remove_ready(&mut self, o: u64, nid: u64) -> Option<bool> {
        let p = place_of(nid)?;
        let r = self.born_ring(o);
        if r.ring_head().is_none() {
            // the object's header does not read (it is being condemned): the slot leaves through its cells alone
            return if r.ring_unlink_ready(p) { Some(false) } else { None };
        }
        r.ring_remove_ready(p)
    }

    /// The capability in slot `nid` no longer keeps `o` alive. `Some(true)`: the ring is now empty (the last capability went); `None`, nothing changed, when the slot is in no ring or a cell does not read.
    pub(crate) fn born_remove(&mut self, o: u64, nid: u64) -> Option<bool> {
        let p = place_of(nid)?;
        let mut r = self.born_ring(o);
        if r.ring_head().is_none() {
            return if r.ring_unlink(p) { Some(false) } else { None };
        }
        r.ring_remove(p)
    }

    /// Whether the object's header reads (its `born` word can be used).
    pub(crate) fn born_header_reads(&mut self, o: u64) -> bool {
        self.born_ring(o).ring_head().is_some()
    }

    /// Whether `born_replace(o, from, to)` can be made.
    pub(crate) fn born_replace_ready(&mut self, o: u64, from: u64, to: u64) -> bool {
        let (Some(f), Some(t)) = (place_of(from), place_of(to)) else { return false };
        self.born_ring(o).ring_replace_ready(f, t)
    }

    /// A Move: the slot `to` takes the place of slot `from` in the ring of `o`, in one edit.
    pub(crate) fn born_replace(&mut self, o: u64, from: u64, to: u64) -> bool {
        let (Some(f), Some(t)) = (place_of(from), place_of(to)) else { return false };
        self.born_ring(o).ring_replace(f, t)
    }

    /// Whether the capability in slot `nid` is the only one that keeps `o` alive (`None`: it is in no ring, or its cell does not read).
    pub(crate) fn born_is_sole(&mut self, o: u64, nid: u64) -> Option<bool> {
        self.born_ring(o).ring_is_sole(place_of(nid)?)
    }

    /// The id of the capability at the ring's first place, read by place (`None` when the ring is empty, the header does not read, or the record there does not verify).
    pub(crate) fn born_first(&mut self, o: u64) -> Option<u64> {
        let p = self.born_ring(o).ring_head()??;
        let (cn, slot) = split(p);
        self.c.nodes.get_at(&self.spaces.obj_ram, cn, slot).map(|(id, _)| id)
    }

    /// Empty the header's ring pointer WITHOUT touching the cells (the object is going; each member's own removal frees its cell).
    pub(crate) fn born_clear_head(&mut self, o: u64) -> bool {
        self.born_ring(o).ring_set_head(None)
    }
}

impl Kernel {
    /// Whether the sidecar cells of the `count` slots from `first` in CNode `cn` are all FREE (a retype installs into them). A cell that is not free, or does not read, is a refusal.
    pub(crate) fn born_cells_free(&self, cn: u64, first: usize, count: usize) -> bool {
        let idx = Self::cn_idx_of(cn);
        for i in 0..count {
            if self.c.nodes.born_cell(&self.spaces.obj_ram, idx, first.saturating_add(i)) != BornCellState::Free {
                return false;
            }
        }
        true
    }

    /// Free the cell of slot `nid`'s place WITHOUT looking at it (a half-written or damaged cell must be removable).
    pub(crate) fn born_wipe_cell(&mut self, nid: u64) -> bool {
        let Some(p) = place_of(nid) else { return false };
        let (cn, slot) = split(p);
        self.c.nodes.born_set(&mut self.spaces.obj_ram, cn, slot, None)
    }

    /// **The audit of the rings against the capability records** (the mirror: `expect` maps every object to the ids of the capabilities whose `obj` word names it). Each object's ring must close,
    /// every link agree with its neighbour, hold exactly those capabilities' places, and no cell of any CNode may be in a ring that no record explains. An `Err` names the first disagreement.
    pub(crate) fn born_audit(&self, expect: &alloc::collections::BTreeMap<u64, alloc::collections::BTreeSet<u64>>) -> Result<(), alloc::string::String> {
        use alloc::collections::{BTreeMap, BTreeSet};
        use alloc::format;
        use alloc::vec::Vec;
        let mut by_place: BTreeMap<u32, u64> = BTreeMap::new();
        for (o, ids) in expect {
            for id in ids {
                if let Some(p) = place_of(*id) {
                    by_place.insert(p, *o);
                }
            }
        }
        for (o, ids) in expect {
            let mut seen: Vec<u32> = Vec::new();
            let w = {
                let r = RingRead { nodes: &self.c.nodes, objs: &self.o.objs, sp: &self.spaces, o: *o };
                r.ring_walk(&mut |p| {
                    seen.push(p);
                    by_place.get(&p) == Some(o)
                })
            };
            let want: BTreeSet<u32> = ids.iter().filter_map(|i| place_of(*i)).collect();
            let got: BTreeSet<u32> = seen.iter().copied().collect();
            if !matches!(w, super::bornring::Walk::Closed(n) if n == seen.len() && n == want.len()) || want != got {
                return Err(format!("the ring of object {o:#x} ({w:?}, places {got:?}) disagrees with the capabilities that name it (places {want:?})"));
            }
        }
        let mut cn = None;
        for _ in 0..crate::limits::MAX_CNODES {
            let Some(i) = self.c.nodes.next_cn(cn) else { break };
            cn = Some(i);
            let slots = self.c.nodes.cn_slots(&self.spaces.obj_ram, i).unwrap_or(0);
            for slot in 0..slots {
                let place = (u32::from(i) << 8) | slot as u32;
                match self.c.nodes.born_cell(&self.spaces.obj_ram, i, slot) {
                    BornCellState::Free => {
                        if by_place.contains_key(&place) {
                            return Err(format!("the capability at place {place:#x} keeps an object alive but its cell is in no ring"));
                        }
                    }
                    BornCellState::Member { .. } => {
                        if !by_place.contains_key(&place) {
                            return Err(format!("the cell at place {place:#x} is in a ring but no capability there keeps an object alive"));
                        }
                    }
                    BornCellState::Bad => return Err(format!("the cell at place {place:#x} fails its check words")),
                }
            }
        }
        Ok(())
    }
}

/// What [`Kernel::born_withdraw_one`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BornW {
    Nothing,
    Expand(u64),
    Rebuild(u64),
}

impl Kernel {
    /// Free the cell of the slot `(cn_idx, slot)` WITHOUT looking at it.
    pub(crate) fn born_wipe_cell_at(&mut self, cn_idx: u16, slot: usize) -> bool {
        self.c.nodes.born_set(&mut self.spaces.obj_ram, cn_idx, slot, None)
    }

    /// CONTAINMENT: the capability `m` leaves the ring of the object its record names (read from the record, or from its `obj` word alone when the rest is beyond repair). An object whose ring becomes
    /// empty is destroyed by the queued work. A ring edit that cannot be made frees the cell and puts the object on `rebuild` (its ring is rebuilt from the records after the members' records are
    /// gone); an object that cannot be told leaves the cell freed and is NOT destroyed (a leak, never a wrong object).
    /// F29-HEAL (SELFHEAL-LISTFREE): the same edit as [`Self::born_withdraw`], reporting what it found instead of pushing to a queue or a list, so the containment job that calls it
    /// allocates nothing: `Expand(o)` when the object's ring became empty (the caller defers its destruction), `Rebuild(o)` when the ring edit could not be made (the caller rebuilds the
    /// ring once the member's record is gone), `Nothing` otherwise.
    pub(crate) fn born_withdraw_one(&mut self, m: u64) -> BornW {
        let Some(p) = place_of(m) else { return BornW::Nothing };
        let (cn, slot) = split(p);
        let o = match self.c.nodes.get(&self.spaces.obj_ram, m) {
            Some(r) => r.obj,
            None => self.c.nodes.obj_word_at(&self.spaces.obj_ram, cn, slot),
        };
        if self.c.nodes.born_cell(&self.spaces.obj_ram, cn, slot) == BornCellState::Free {
            return BornW::Nothing;
        }
        match o {
            Some(o) => match self.born_remove(o, m) {
                Some(true) => BornW::Expand(o),
                Some(false) => BornW::Nothing,
                None => {
                    self.born_wipe_cell_at(cn, slot);
                    BornW::Rebuild(o)
                }
            },
            None => {
                self.born_wipe_cell_at(cn, slot);
                BornW::Nothing
            }
        }
    }

    /// The pre-rewrite withdrawal (queue push and list), kept for the differential oracle only.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn born_withdraw(&mut self, m: u64, rebuild: &mut alloc::vec::Vec<u64>) {
        let Some(p) = place_of(m) else { return };
        let (cn, slot) = split(p);
        let o = match self.c.nodes.get(&self.spaces.obj_ram, m) {
            Some(r) => r.obj,
            None => self.c.nodes.obj_word_at(&self.spaces.obj_ram, cn, slot),
        };
        if self.c.nodes.born_cell(&self.spaces.obj_ram, cn, slot) == BornCellState::Free {
            return;
        }
        match o {
            Some(o) => match self.born_remove(o, m) {
                Some(true) => self.queue_expand(o),
                Some(false) => {}
                None => {
                    self.born_wipe_cell_at(cn, slot);
                    rebuild.push(o);
                }
            },
            None => {
                self.born_wipe_cell_at(cn, slot);
            }
        }
    }
}
