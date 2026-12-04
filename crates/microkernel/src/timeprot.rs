// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TIME PROTECTION IN THE KERNEL (TIME-PROT-1: colouring, core pinning, SMT confinement).** The pure decisions are `synthyrion_smp::{colour, timeprot}`; this file is the kernel state they act on and the three
//! places the kernel asks them:
//!
//! * **colouring** -- [`Kernel::set_domain_colours`] gives a partition (domain) cache colours; [`Kernel::map_frame`] / [`Kernel::cs_map_frame`] REFUSE ([`crate::MapError::WrongColour`]) to map a frame whose
//!   colour the target's domain does not own. A kernel with no colour assigned behaves exactly as before.
//! * **core pinning** -- [`Kernel::pin_domain_to_cores`]: tasks of a domain are dispatched only on the cores in its mask (the others idle for that window instead of running it).
//! * **SMT confinement** -- [`Kernel::set_core_apic_ids`] + [`Kernel::set_smt_topology`] tell the kernel which cores are siblings of one physical core; [`Kernel::dispatch_core`] then never starts a task of
//!   a different domain on a core while its sibling runs one (siblings share L1/L2 and ports CONCURRENTLY, so the flush on a switch cannot protect them).
//!
//! All of it is configuration read by the dispatcher/mapper; the proofs of the scheduler and of retype are untouched (a refused dispatch is the core idling, which the partition schedule already allows).
//!
//! Plants (cargo features, never shipped): `plant_timeprot_colour_off` (synthyrion_smp: every frame is allowed), `plant_timeprot_nopin` (a domain's core mask is ignored), `plant_timeprot_nosmt_check`
//! (siblings are not consulted).
use crate::*;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use synthyrion_smp::colour::{ColourError, ColourPolicy};
use synthyrion_smp::timeprot::SmtTopology;

/// Kernel state of the time-protection layer.
#[derive(Default)]
pub(crate) struct KernelTp {
    colours: Option<ColourPolicy>,
    /// Domain (sched partition) -> bit mask of the cores it may run on.
    pins: BTreeMap<u64, u64>,
    /// x2APIC id of each core (index = kernel core number); empty until the boot code reports it.
    apic: Vec<u32>,
    topo: Option<SmtTopology>,
    /// How many dispatches were refused, by reason (reported by the boot code; a refusal that never shows would be a silent loss).
    refused_pin: u64,
    refused_smt: u64,
}

/// F29: the most page-table frames one reservation (`Kernel::reserve_tables`) may take from a domain's pool. A map call covers at most `MAX_MAP_PAGES` (1024) pages: at most 3 page tables, 2 page directories
/// and 2 upper tables, 7 frames; 16 leaves room. A request that needs more is refused and counted (`Limit::TableReserve`).
pub const MAX_TABLE_RESERVE: usize = 16;

impl Kernel {
    /// Choose the number of colour bits (see `synthyrion_smp::colour`). Refused -- `false` -- once any domain has colours (changing it would invalidate them).
    pub fn set_colour_bits(&mut self, bits: u32) -> bool {
        if self.tp.colours.as_ref().is_some_and(|c| c.active()) {
            return false;
        }
        self.tp.colours = Some(ColourPolicy::new(bits));
        true
    }

    /// Give domain `partition` the colours in `mask`. Refused (nothing changes) for an empty mask, an out-of-range colour, or a colour another domain owns; also refused until [`Kernel::set_colour_bits`].
    pub fn set_domain_colours(&mut self, partition: u64, mask: u64) -> Result<(), ColourError> {
        match self.tp.colours.as_mut() {
            Some(c) => c.assign(partition, mask),
            None => Err(ColourError::OutOfRange),
        }
    }

    /// May the frame at (model) physical address `phys` be mapped into `task`'s domain? `true` when no colour is assigned anywhere.
    pub(crate) fn colour_allows(&self, task: u64, phys: u64) -> bool {
        let Some(domain) = self.partition_of(task) else { return true };
        self.colour_allows_domain(domain, phys)
    }

    /// [`Kernel::colour_allows`] for a domain (partition) rather than a task.
    pub(crate) fn colour_allows_domain(&self, domain: u64, phys: u64) -> bool {
        let Some(c) = self.tp.colours.as_ref() else { return true };
        c.allows(domain, self.spaces.real_phys(phys))
    }

    /// Is any domain coloured?
    pub(crate) fn colours_active(&self) -> bool {
        self.tp.colours.as_ref().is_some_and(|c| c.active())
    }

    /// **THE ANONYMOUS-FRAME SOURCE (u2a).** With no colour assigned anywhere: the shared allocator, as before. Once ANY domain is coloured the rule is closed-world: `domain` draws only from its OWN
    /// pool (frames the root donated with [`Kernel::donate_colour_frames`]); no pool or an empty pool is `None` (the map fails closed, unwinding like arena exhaustion).
    /// PLANT (`plant_colour_anon_shared`): the shared allocator is used, so a coloured domain's anonymous frames can have any colour.
    pub(crate) fn alloc_domain_frame(&mut self, domain: u64) -> Option<u64> {
        let active = self.tp.colours.as_ref().is_some_and(|c| c.active());
        if !active || cfg!(feature = "plant_colour_anon_shared") {
            return self.spaces.alloc_frame();
        }
        self.spaces.links.pool_pop(domain)
    }

    /// F28d unit A: the domain whose colour pool a legacy tree's window frames (root pair, table pairs) are drawn from: `Some(root)` once ANY domain is coloured (closed world, as the anonymous frames), `None` otherwise.
    /// PLANT `plant_colour_pt_shared`: nothing is drawn from the pool (the tables carry any colour).
    pub(crate) fn window_pool_domain(&self, root: u64) -> Option<u64> {
        if self.colours_active() && !cfg!(feature = "plant_colour_pt_shared") {
            Some(root)
        } else {
            None
        }
    }

    /// **LLC-2: A COLOURED DOMAIN'S PAGE-TABLE FRAMES COME FROM ITS OWN COLOURS.** Before this, only a domain's DATA frames were coloured: the intermediate tables of its address space (PDPT, PD, PT) were
    /// allocated from a private bump source whose frames cycle through EVERY colour, so a table line could sit in another domain's colours and be evicted by it (or evict its lines): an LLC path colouring did
    /// not cover. Now, once any domain is coloured, [`Kernel::reserve_tables`] runs BEFORE a map installs anything: the space is put in SUPPLIED mode and the tables the map will allocate are drawn from the
    /// domain's own pool (the frames the root donated). `pages` consecutive 4 KiB pages from `virt` (`leaf_level` 1), or one leaf at `leaf_level` 2 (2 MiB) / 3 (1 GiB). Returns `false`, with NOTHING taken,
    /// when the pool cannot cover the new tables (closed world, like the anonymous frames: the map is refused). With no colour assigned anywhere: `true` and nothing changes. The domain key is `root`, as in
    /// `alloc_domain_frame`. LIMIT: the PML4 root frame is chosen by whoever creates the space (an address-space number outside the arena in this model), so its colour is the creator's duty and is not enforced here.
    /// PLANT (`plant_colour_pt_shared`): nothing is reserved, so the tables come from the bump source and carry any colour.
    /// HEAP-UC 2a: every map path now asks for its records too (`reserve_tables_with`), so the records-free form is the unit tests' own entry point and exists only in a test build.
    #[cfg(test)]
    pub(crate) fn reserve_tables(&mut self, root: u64, virt: u64, pages: u64, leaf_level: u8) -> bool {
        self.reserve_tables_with(root, virt, pages, leaf_level, 0)
    }

    // PLANT-BEGIN plant_unbounded_table_count_caller
    /// PLANT (never shipped, `plant_unbounded_table_count_caller`): a kernel caller of the table count with a RUNTIME page count and no `check_free_range` / literal guard. The F29-MAP caller scan
    /// (`microkernel/tests/f29_map_loop_rows.rs`) must convict it by file:line.
    #[cfg(feature = "plant_unbounded_table_count_caller")]
    #[allow(dead_code)]
    pub(crate) fn plant_unbounded_table_count_caller(&mut self, root: u64, virt: u64, pages: u64) -> bool {
        self.reserve_tables_with(root, virt, pages, 1, 0)
    }
    // PLANT-END

    /// [`Kernel::reserve_tables`], and when `records` is not 0 (the map will take that many mapping records: 2 for a frame-object mapping, `map_frame_inner`, the frame-chain record and the task's region record;
    /// 1 for a legacy map, the region record) one more frame of the mapper's pool when the mapper cannot take that many without drawing a record frame (U-C, HEAP-UC 2a).
    pub(crate) fn reserve_tables_with(&mut self, root: u64, virt: u64, pages: u64, leaf_level: u8, records: u64) -> bool {
        if !self.colours_active() || cfg!(feature = "plant_colour_pt_shared") {
            return true;
        }
        // The space is only READ here: its need is a question about the tables it has, and a space that does not exist yet has none (answered by arithmetic: no placeholder tree exists). It is created and put into
        // supplied mode only once the reservation is certain, so a refusal leaves everything exactly as it was: no tree born, no space switched to supplied mode with an empty supply.
        let (need, have) = match self.spaces.space(root) {
            Some(space) => (if leaf_level == 1 { space.tables_needed_range(virt, pages) } else { space.tables_needed(virt, leaf_level) }, space.table_supply_len().unwrap_or(0)),
            None => (if leaf_level == 1 { synthyrion_vmm::tables_needed_range_in_empty_tree(virt, pages) } else { synthyrion_vmm::tables_needed_in_empty_tree(virt, leaf_level) }, 0),
        };
        // U-C: a mapping also needs a mapping record; when the mapper's record frames have no free record, one more frame of the mapper's pool is reserved for the next record frame
        // case (a): `need` is at most the table levels (7 for a MAX_MAP_PAGES call) and the added term is 0 or 1, so the sum cannot overflow; were it ever to saturate, `missing > MAX_TABLE_RESERVE` below REFUSES (counted, nothing taken)
        let need = need.saturating_add(usize::from(records != 0 && !self.map_rec_room_for(root, records)));
        if need <= have {
            self.spaces.edit(root, |sp| sp.use_table_supply());
            return true;
        }
        let missing = need.saturating_sub(have);
        // F29: ONE reservation takes at most MAX_TABLE_RESERVE page-table frames. A map call covers at most MAX_MAP_PAGES = 1024 pages, which span at most 3 page tables, 2 directories and 2 upper tables (7), so the
        // cap is never reached by a real call; a request that needs more is REFUSED and COUNTED (`Limit::TableReserve`), nothing is taken from the pool and nothing is written.
        if missing > MAX_TABLE_RESERVE {
            // PLANT (`plant_f29_table_reserve_takes_then_refuses`): the refusal first cuts the cap's worth of frames off the domain's pool
            if cfg!(feature = "plant_f29_table_reserve_takes_then_refuses") {
                for _ in 0..MAX_TABLE_RESERVE {
                    let _ = self.spaces.links.pool_pop(root);
                }
            }
            self.lim.refused(Limit::TableReserve);
            return false;
        }
        let mut taken = [0u64; MAX_TABLE_RESERVE];
        // ALL-OR-NOTHING BY CONSTRUCTION: `pool_take` checks the pool's length BEFORE it takes anything and then pops `missing` frames off the top of the stack (last pushed first, the order popping gave).
        // There is no step that can fail half way, so there is nothing to give back. A short pool, or none, is refused with not one frame taken.
        if !self.spaces.links.pool_take(root, missing, &mut taken) {
            // PLANT `plant_pool_drops_a_frame_on_refusal`: a refused (short) pool loses its top frame -- the property "a short pool loses no frames" breaks
            if cfg!(feature = "plant_pool_drops_a_frame_on_refusal") {
                let _ = self.spaces.links.pool_pop(root);
            }
            return false;
        }
        // PLANT `plant_pool_takes_one_extra`: a sufficient pool gives one frame more than the reservation needs (it is dropped): "a full one gives exactly the tail" breaks
        if cfg!(feature = "plant_pool_takes_one_extra") {
            let _ = self.spaces.links.pool_pop(root);
        }
        {
            self.spaces.edit(root, |space| {
                space.use_table_supply();
                space.add_table_frames(taken.get(..missing).unwrap_or(&[]));
            });
        }
        self.spaces.note_table_frames(root, taken.get(..missing).unwrap_or(&[]));
        true
    }


    /// The page-table frames of the space `root` that were drawn from its domain's colours (ascending; empty for a space that builds its tables from the bump source). Test and report surface.
    pub fn space_table_frames(&self, root: u64) -> Vec<u64> {
        self.spaces.space(root).map(|s| s.supplied_table_frames()).unwrap_or_default()
    }

    /// **Root donates frames to a coloured domain** (needs the schedule authority). Every frame must be a free, page-aligned arena frame whose real-physical colour is one of `domain`'s colours, with no
    /// duplicates; ALL-OR-NOTHING: any refusal changes nothing. `Denied` without authority, `Invalid` for a wrong-coloured / unavailable / duplicate frame or a domain with no colours, `Ok(n)` otherwise.
    pub fn donate_colour_frames(&mut self, cap: &synthyrion_capauth::SealedCap, domain: u64, frames: &[u64]) -> synthyrion_abi::SysResult {
        use synthyrion_abi::SysResult;
        if !self.schedule_authority(cap) {
            return SysResult::Denied;
        }
        let Some(policy) = self.tp.colours.as_ref() else { return SysResult::Invalid };
        if frames.is_empty() || policy.mask_of(domain) == 0 {
            return SysResult::Invalid;
        }
        // F29B: the pool never holds more than MAX_COLOUR_POOL frames, so every walk of it (`contains`, `retain`) and the duplicate check below are bounded by a source constant. Refused whole.
        #[cfg(not(feature = "plant_f29b_pool_cap_unchecked"))]
        if frames.len() > crate::MAX_COLOUR_POOL || self.colour_pool_free(domain).saturating_add(frames.len()) > crate::MAX_COLOUR_POOL {
            return SysResult::Invalid;
        }
        // R7c: the pool store must be able to serve this domain (it has a record, or the table has room to make one) BEFORE any frame is taken: a refused record after `take_specific` would leak the frames. A policy
        // domain is at most MAX_COLOUR_DOMAINS, which the table's capacity includes, so this never refuses a real domain; it is the fail-closed answer if it ever did. ALL-OR-NOTHING: nothing is taken.
        if !self.spaces.links.pool_has_room(domain) {
            return SysResult::Invalid;
        }
        let mut taken: Vec<u64> = Vec::with_capacity(frames.len());
        for &f in frames {
            let ok = !taken.contains(&f) && policy.allows(domain, self.spaces.real_phys(f)) && self.spaces.take_specific(f);
            if !ok {
                for t in taken {
                    self.spaces.untake(t);
                }
                return SysResult::Invalid;
            }
            taken.push(f);
        }
        for f in taken {
            // `take_specific` took `f` from the allocator, so it is an arena frame on no list: neither call can be refused
            let _ = self.spaces.links.set_owner(f, domain);
            let _ = self.spaces.links.pool_push(domain, f);
        }
        SysResult::Ok(frames.len() as u64)
    }

    /// Frames waiting in `domain`'s colour pool.
    pub fn colour_pool_free(&self, domain: u64) -> usize {
        self.spaces.links.pool_len(domain)
    }

    /// Restrict `partition`'s tasks to the cores in `cores` (bit `n` = core `n`). `false` for an empty mask.
    pub fn pin_domain_to_cores(&mut self, partition: u64, cores: u64) -> bool {
        if cores == 0 {
            return false;
        }
        self.tp.pins.insert(partition, cores);
        true
    }

    /// Report each core's x2APIC id (index = core number) so the kernel can tell which cores are SMT siblings.
    pub fn set_core_apic_ids(&mut self, ids: Vec<u32>) {
        self.tp.apic = ids;
    }

    /// Report the CPU's SMT topology (decoded from CPUID by the boot code).
    pub fn set_smt_topology(&mut self, topo: SmtTopology) {
        self.tp.topo = Some(topo);
    }

    /// The x2APIC ids the boot reported for each core (empty until [`Kernel::set_core_apic_ids`]).
    pub fn core_apic_ids(&self) -> &[u32] {
        &self.tp.apic
    }

    /// The SMT topology the boot reported (`None` until [`Kernel::set_smt_topology`]).
    pub fn smt_topology(&self) -> Option<SmtTopology> {
        self.tp.topo
    }

    /// Dispatches refused so far: `(by core pinning, by SMT confinement)`.
    pub fn timeprot_refusals(&self) -> (u64, u64) {
        (self.tp.refused_pin, self.tp.refused_smt)
    }

    /// Is `core` a sibling hardware thread of `other` (same physical core)? `false` when the topology or APIC ids were never reported.
    fn smt_siblings(&self, core: usize, other: usize) -> bool {
        match (self.tp.topo, self.tp.apic.get(core), self.tp.apic.get(other)) {
            (Some(t), Some(&a), Some(&b)) => core != other && t.core_of(a) == t.core_of(b),
            _ => false,
        }
    }

    /// **The placement check of `dispatch_core`**: may `task` start on `core` now? No when the task's domain is pinned away from this core, or when a sibling hardware thread of this core is running a task of a
    /// DIFFERENT domain. A refusal makes the core idle for this tick (its partition window is not lent to anyone).
    pub(crate) fn placement_refused(&mut self, core: usize, task: u64) -> bool {
        let Some(dom) = self.sched_partition_of(task) else { return false };
        if !cfg!(feature = "plant_timeprot_nopin") {
            if let Some(&mask) = self.tp.pins.get(&dom) {
                if core >= 64 || mask >> core & 1 == 0 {
                    self.tp.refused_pin += 1;
                    return true;
                }
            }
        }
        if !cfg!(feature = "plant_timeprot_nosmt_check") {
            for other in 0..self.core_count() {
                if !self.smt_siblings(core, other) {
                    continue;
                }
                if let Some(running) = self.core_current(other) {
                    if self.sched_partition_of(running).is_some_and(|d| d != dom) {
                        self.tp.refused_smt += 1;
                        return true;
                    }
                }
            }
        }
        false
    }
}

#[cfg(test)]
mod table_reserve_tests {
    use super::*;

    /// **A reservation past MAX_TABLE_RESERVE is refused, counted, and takes nothing.** A coloured domain with a full pool asks for a range that needs far more tables than the cap: `false`, one `Limit::TableReserve`
    /// refusal, the pool untouched. A request within the cap still succeeds and takes exactly what it needs. Planted fault `plant_f29_table_reserve_uncounted` (the refusal is not counted) -> RED.
    #[test]
    fn a_table_reservation_past_the_cap_is_refused_counted_and_takes_nothing() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.tablereserve.01synt.microkernel.tablereserve.01");
        assert!(k.set_colour_bits(2));
        assert_eq!(k.set_domain_colours(7, 0b0011), Ok(()));
        assert!(k.colours_active());
        // a request for 1 << 24 pages from the bottom of the space needs thousands of page tables: past the cap
        assert!(!k.reserve_tables(7, 0x4000_0000, 1 << 24, 1), "past the cap: refused");
        assert_eq!(k.limit_refusals(Limit::TableReserve), 1, "and counted");
        // a small request within the cap with an EMPTY pool is still refused (the pool cannot cover it) but is NOT a cap refusal
        assert!(!k.reserve_tables(7, 0x4000_0000, 1, 1), "within the cap but the pool is empty: refused");
        assert_eq!(k.limit_refusals(Limit::TableReserve), 1, "that one is not a cap refusal");
    }

    /// **A refusal leaves the address space as it found it.** `reserve_tables` used to create the space and switch it to supplied mode (an empty supply) BEFORE it checked the cap, the pool length and the pool's
    /// existence, so a refused reservation left a tree that did not exist before and made every later charged-path map through it answer EXHAUSTED. Three refusals, on a space that does not exist (it must still not
    /// exist) and on one that does (it must stay out of supplied mode). Review finding A1 of 6ab1627f6.
    #[test]
    fn a_refused_reservation_creates_no_space_and_leaves_no_supply_mode() {
        const D8: u64 = 0x8000; // a page-aligned domain number: it is also the frame of its root table when the tree is staged
        let mut k = Kernel::with_secret(*b"synt.microkernel.tablereserve.03synt.microkernel.tablereserve.03");
        assert!(k.set_colour_bits(2));
        assert_eq!(k.set_domain_colours(7, 0b0011), Ok(()));
        assert_eq!(k.set_domain_colours(D8, 0b1100), Ok(()));
        // the space of domain 7 does not exist: a cap refusal, a missing pool and a short pool must each leave it that way
        assert!(!k.reserve_tables(7, 0x4000_0000, 1 << 24, 1), "past the cap: refused");
        assert!(!k.spaces.has_space(7), "a cap refusal created the space");
        assert!(!k.reserve_tables(7, 0x4000_0000, 1, 1), "no pool: refused");
        assert!(!k.spaces.has_space(7), "a missing-pool refusal created the space");
        k.spaces.links.pool_set_for_test(7, alloc::vec![0x10_0000]);
        assert!(!k.reserve_tables(7, 0x4000_0000, 1, 1), "a short pool: refused");
        assert!(!k.spaces.has_space(7), "a short-pool refusal created the space");
        // the space of domain 8 exists (and is not in supplied mode): the same refusals must not switch it
        // F28d unit A: a tree exists only if a window handle holding its root table was staged: the domain-8 tree is born charged, NOT in supplied mode (the state the refusals must leave alone)
        assert!(k.spaces.stage_root(D8, D8 + 0x1000), "the root table is staged");
        assert!(k.spaces.ensure_tree(D8).is_ok());
        assert_eq!(k.spaces.space(D8).and_then(|s| s.table_supply_len()), None);
        assert!(!k.reserve_tables(D8, 0x4000_0000, 1 << 24, 1), "past the cap: refused");
        assert_eq!(k.spaces.space(D8).and_then(|s| s.table_supply_len()), None, "a cap refusal switched the space to supplied mode");
        assert!(!k.reserve_tables(D8, 0x4000_0000, 1, 1), "no pool: refused");
        assert_eq!(k.spaces.space(D8).and_then(|s| s.table_supply_len()), None, "a missing-pool refusal switched the space to supplied mode");
        k.spaces.links.pool_set_for_test(D8, alloc::vec![0x30_0000]);
        assert!(!k.reserve_tables(D8, 0x4000_0000, 1, 1), "a short pool: refused");
        assert_eq!(k.spaces.space(D8).and_then(|s| s.table_supply_len()), None, "a short-pool refusal switched the space to supplied mode");
        assert_eq!(k.spaces.links.pools_view().get(&D8).cloned(), Some(alloc::vec![0x30_0000]), "and the short pool still holds its frame");
    }

    /// **A cap refusal with a REAL pool takes nothing from it.** The first test never gave the domain a pool, so a version that took frames and then refused would have passed. Here the pool holds 40 frames
    /// (more than the cap): after the cap refusal it holds the same 40, in the same order. Planted fault `plant_f29_table_reserve_takes_then_refuses` (the cap branch cuts the cap's worth of frames off the pool
    /// and then refuses) -> RED. Review finding A2 of 6ab1627f6.
    #[test]
    fn a_cap_refusal_with_a_real_pool_leaves_the_pool_unchanged() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.tablereserve.04synt.microkernel.tablereserve.04");
        assert!(k.set_colour_bits(2));
        assert_eq!(k.set_domain_colours(7, 0b0011), Ok(()));
        let pool: alloc::vec::Vec<u64> = (0..40u64).map(|i| 0x100_0000 + i * 0x1000).collect();
        k.spaces.links.pool_set_for_test(7, pool.clone());
        assert!(!k.reserve_tables(7, 0x4000_0000, 1 << 24, 1), "past the cap: refused");
        assert_eq!(k.limit_refusals(Limit::TableReserve), 1);
        assert_eq!(k.spaces.links.pools_view().get(&7).cloned(), Some(pool), "the cap refusal took frames from the pool");
    }

    /// **A short pool loses no frames; a sufficient one hands over exactly what is needed, in the order popping gave.** A first mapping in an empty space needs 3 tables (PDPT, PD, PT). With 2 frames in the pool
    /// the reservation is refused and the pool still holds BOTH; with 5 it takes the last 3 (the order a `pop` loop took them: last first) and leaves the first 2.
    #[test]
    fn a_short_pool_loses_no_frames_and_a_full_one_gives_the_tail() {
        const D7: u64 = 0x7000; // a page-aligned domain number: it is also the frame of its root table when the tree is staged (the other tests of this module use domain 7 only as a key)
        let mut k = Kernel::with_secret(*b"synt.microkernel.tablereserve.02synt.microkernel.tablereserve.02");
        assert!(k.set_colour_bits(2));
        assert_eq!(k.set_domain_colours(D7, 0b0011), Ok(()));
        k.spaces.links.pool_set_for_test(D7, alloc::vec![0x10_0000, 0x10_1000]);
        assert!(!k.reserve_tables(D7, 0x4000_0000, 1, 1), "2 frames cannot cover 3 tables");
        assert_eq!(k.spaces.links.pools_view().get(&D7).cloned(), Some(alloc::vec![0x10_0000, 0x10_1000]), "the short pool lost nothing");
        assert_eq!(k.limit_refusals(Limit::TableReserve), 0, "a short pool is not a cap refusal");
        k.spaces.links.pool_set_for_test(D7, alloc::vec![0x20_0000, 0x20_1000, 0x20_2000, 0x20_3000, 0x20_4000]);
        // BYROOT-1 (setup only, no assertion changed): a frame in a tree's supply is linked through its own sidecar, so the pool's frames must be PROVIDED to the tree's window (as a real donation does) before
        // they can join the supply, and the tree must exist whole (its root table staged) to be asked at all
        assert!(k.spaces.stage_root(D7, D7 + 0x1000), "the window holds the domain tree's root table");
        assert!(k.spaces.ensure_tree(D7).is_ok());
        for o in [0x20_0000u64, 0x20_1000, 0x20_2000, 0x20_3000, 0x20_4000] {
            let f = crate::space::FRAME_ARENA_BASE + o;
            assert_eq!(k.spaces.edit(D7, |sp| sp.provide_table_frame(f, f)), Some(true), "the window takes the pool frame {o:#x}");
        }
        assert!(k.reserve_tables(D7, 0x4000_0000, 1, 1), "5 frames cover 3 tables");
        assert_eq!(k.spaces.links.pools_view().get(&D7).cloned(), Some(alloc::vec![0x20_0000, 0x20_1000]), "exactly the last three were taken");
        assert_eq!(k.spaces.space(D7).and_then(|s| s.table_supply_len()), Some(3), "and they are now the table supply of the space (three frames)");
    }
}
