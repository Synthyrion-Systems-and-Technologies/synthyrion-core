// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21 U3: the ASID / VSpace calls BY POINTER.** The gate presents capabilities as slot pointers in the CALLER'S OWN CSpace (ABI 2.0, `r9` = depth); these methods resolve them there and hand the
//! OBJECT to the same bodies the sealed forms use (`asid_assign_id`, `flush_range_id`, `frame_unmap_obj`, `retype` through `cs_retype`), so a rule of the sealed form applies unchanged. Authority is
//! decided HERE, from what the slot holds: the kind, the rights, and for the ASID control that it is THE live control. Nothing a user passes is believed: a pointer that resolves to nothing is the lookup's
//! status; a slot of the wrong kind or too few rights is `Denied`; an object of the wrong sort is `Invalid`.
//!
//! * `cs_asid_pool_make` (row 106): WRITE on the ASID control; the pool is a retype out of the named untyped (WRITE) installed in the named CNode's slot, so revoking the untyped deletes it.
//! * `cs_asid_assign` (row 89): WRITE on the pool AND WRITE on a Task capability naming whose address space is bound (two authorities, as seL4 needs a VSpace capability), never the kernel's own space.
//! * `cs_frame_flush` / `cs_frame_unify` (rows 90, 91): READ on the frame; the answer is the NUMBER of lines, never an address.
//! * `cs_frame_unmap` (row 92): MAP on the frame and WRITE on the Task capability naming the address space.
use super::*;
use crate::cspace::SlotRetypeError;

/// Why a by-pointer VSpace call was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VsError {
    /// The pointer resolved to nothing usable (the CSpace lookup's own status).
    Cs(CsError),
    Obj(ObjError),
    Flush(FlushError),
    Map(MapError),
}

/// The most cache lines one `frame_flush` / `frame_unify` call covers (4096 lines = 256 KiB): the arch executor loops over them, so the cap is the call's worst case.
pub const MAX_FLUSH_LINES: u64 = 4096;

/// What the arch layer runs for a validated cache-maintenance plan: `(first line address, line count, unify)`; returns the lines it flushed. Installed by `Kernel::set_cache_executor`.
pub type CacheExec = fn(u64, u64, bool) -> u64;

/// What the arch layer runs when a dispatch hands a core a task: the REAL address of the task's root table (the value for CR3), or `None` for a task that runs in the kernel's own space. Installed by
/// `Kernel::set_space_executor`.
pub type SpaceExec = fn(Option<u64>);

/// The arch layer's read of one entry of a hardware table page: `(real address of the page, index) -> raw entry`. The kernel uses it at dispatch to check the hardware tables against its own image (L1).
pub type TableRead = fn(u64, usize) -> u64;

/// The arch layer's executors, behind ONE pointer in the kernel's state (a stack-budget decision: the kernel-init frame does not grow for them).
#[derive(Default)]
pub struct ArchHooks {
    pub(crate) cache: Option<CacheExec>,
    pub(crate) space: Option<SpaceExec>,
    pub(crate) read: Option<TableRead>,
    /// L1: the SUPERVISOR half every new root table gets: `(PML4 slot, entry)`, frozen once at boot, no entry user-accessible.
    pub(crate) kernel_half: Vec<(usize, u64)>,
    /// L1: the boot image half of one space (the ring-3 root task runs on the boot image): `(root, slot, entry)`, frozen when the space is given; overrides the kernel half for that root.
    pub(crate) image_half: Vec<(u64, usize, u64)>,
    /// L1: dispatches refused because the hardware tables did not match the kernel's image.
    pub(crate) refusals: u64,
    pub(crate) frozen: bool,
    /// PLANT `plant_charged_forever` only: a sticky 64-bit hash mask of every root ever charged (bit `(root >> 12) & 63`), the old "charged stays true after the space died" answer without a heap list.
    #[cfg(feature = "plant_charged_forever")]
    pub(crate) charged_forever: u64,
    /// L1b: snapshots of the boot-image table pages under a space's boot-image half, frozen by `seal_image_pages`: `(root, page address, 512 entries)`.
    pub(crate) image_snap: Vec<(u64, u64, Vec<u64>)>,
}

/// **F29 map_frame D2: the most entries the frozen supervisor half holds.** One entry per PML4 slot and a slot is below 512, so a half has at most 512 entries (`freeze_kernel_half` refuses a longer list
/// and a repeated slot). A named capacity (`wcet_constants.tsv`): the loop rows of the half scans are stated at it.
pub(crate) const KERNEL_HALF_MAX: usize = 512;
/// **The most boot-image-half entries the kernel records in all.** The boot image half belongs to the root task's ONE space (`boot_give_space`, one boot call), and a half has at most one entry per
/// PML4 slot (512): `boot_give_space` refuses a call that would take the total past it, before anything changes. A named capacity (`wcet_constants.tsv`).
pub(crate) const IMAGE_HALF_MAX: usize = 512;

impl ArchHooks {
    /// Whether the frozen kernel half holds PML4 slot `slot`: ONE counted pass over at most [`KERNEL_HALF_MAX`] entries (an explicit loop, not a closure `any`, so the WCET analysis can bound it).
    pub(crate) fn kernel_half_has(&self, slot: usize) -> bool {
        for &(s, _) in self.kernel_half.iter() {
            if s == slot {
                return true;
            }
        }
        false
    }

    /// Whether `root`'s own boot image half holds PML4 slot `slot`: ONE counted pass over at most [`IMAGE_HALF_MAX`] entries.
    pub(crate) fn image_half_has(&self, root: u64, slot: usize) -> bool {
        for &(r, s, _) in self.image_half.iter() {
            if r == root && s == slot {
                return true;
            }
        }
        false
    }

    /// Write the frozen supervisor half's entries the boot image does not replace into `sp`: ONE counted pass over at most [`KERNEL_HALF_MAX`] entries (a plain function, not a closure body, so the WCET analyser reads its loop).
    pub(crate) fn write_kernel_half(&self, sp: &mut crate::space::Space<'_>, root: u64, user: u64) {
        for &(slot, e) in self.kernel_half.iter() {
            if !self.image_half_has(root, slot) {
                let _ = sp.set_hardware_entry(root, slot, e | user);
            }
        }
    }

    /// Write `root`'s own boot image half entries into `sp`: ONE counted pass over at most [`IMAGE_HALF_MAX`] entries.
    pub(crate) fn write_image_half(&self, sp: &mut crate::space::Space<'_>, root: u64, user: u64) {
        for &(r, slot, e) in self.image_half.iter() {
            if r == root {
                let _ = sp.set_hardware_entry(root, slot, e | user);
            }
        }
    }
}


/// **POLISH-1: the arch layer's cache executor is called through ONE NAMED method, not a positional MIR key.** `CacheExec` is a function pointer the arch layer installs (`set_cache_executor`); a call through a pointer
/// has no callee name, so its WCET row used to be keyed by the MIR local it happened to sit in (`copy _22`), which any edit of `run_flush` could silently move. The pointer is now wrapped in [`HookLines`] and called as
/// `<dyn CacheLines as CacheLines>::flush_lines`, a NAMED callee with its own typed row in `wcet_callee_costs.tsv` (the executor is arch-layer code outside the analysed crates, so the row is typed in under
/// TYPED-ROW-PINNED-1; `tests/r15_flush_hook_pin.rs` pins the cap before the call, the per-line work, the row and that this wrapper holds the only call).
trait CacheLines {
    /// Flush or unify `count` cache lines from the real address `first`; the number of lines the executor handled.
    fn flush_lines(&self, first: u64, count: u64, unify: bool) -> u64;
}

/// The installed function pointer as a [`CacheLines`] executor.
struct HookLines(CacheExec);

impl CacheLines for HookLines {
    fn flush_lines(&self, first: u64, count: u64, unify: bool) -> u64 {
        (self.0)(first, count, unify)
    }
}

/// Run the installed executor on a plan the caller has ALREADY capped at `MAX_FLUSH_LINES` (`run_flush` is the only caller, after its cap).
fn run_arch_flush(f: CacheExec, first: u64, count: u64, unify: bool) -> u64 {
    let hook = HookLines(f);
    let lines: &dyn CacheLines = &hook;
    lines.flush_lines(first, count, unify)
}

impl Kernel {
    /// **Install the arch layer's table hook** (the schedule authority only): `read` lets the kernel check the hardware tables at dispatch. (F28d unit B: the image-`sync` hook is gone with the heap store --
    /// every tree is charged, its table frames ARE the hardware tables, and the kernel writes the supervisor half into them itself.) `Denied` without the authority.
    pub fn set_table_hooks(&mut self, auth: &synthyrion_capauth::SealedCap, read: TableRead) -> Result<(), ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        let a = self.o.arch.get_or_insert_with(Default::default);
        a.read = Some(read);
        Ok(())
    }

    /// **L1: freeze the supervisor half** (the schedule authority; ONCE). `entries` are `(PML4 slot, entry)`: present, below slot 512, the entry NOT user-accessible and without the page-size bit. From now
    /// on the KERNEL puts exactly these entries into the root table of every space it builds, and refuses any map into one of those slots; the arch layer no longer builds the supervisor half. `Denied` without
    /// the authority; `Invalid` for a bad entry, an empty list or a second call (the half never changes after boot).
    pub fn freeze_kernel_half(&mut self, auth: &synthyrion_capauth::SealedCap, entries: &[(usize, u64)]) -> Result<(), ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        // PLANT `plant_half_uncapped`: the length cap is skipped (the slot < 512 and no-repeat tests still bound the list, but nothing says so at the entry)
        #[cfg(not(feature = "plant_half_uncapped"))]
        if entries.len() > KERNEL_HALF_MAX {
            return Err(ObjError::Invalid);
        }
        let bad = entries.is_empty() || entries.iter().any(|&(slot, e)| slot >= 512 || e & 1 == 0 || (e & 4 != 0 && !cfg!(feature = "plant_kernel_half_user_ok")) || e & (1 << 7) != 0);
        let dup = entries.iter().enumerate().any(|(i, a)| entries.get(..i).is_some_and(|before| before.iter().any(|b| a.0 == b.0)));
        let a = self.o.arch.get_or_insert_with(Default::default);
        if bad || dup || a.frozen {
            return Err(ObjError::Invalid);
        }
        a.kernel_half.extend_from_slice(entries); // the half is empty until this one call (`frozen` is false): nothing is replaced, nothing dropped
        a.frozen = true;
        Ok(())
    }

    /// The supervisor half of `root`'s root table: the frozen kernel half, with the space's own boot image entries (if it has any) in place of the kernel's for the same slot. Ascending by slot.
    pub(crate) fn half_entries(&self, root: u64) -> Vec<(usize, u64)> {
        let Some(a) = self.o.arch.as_ref() else { return Vec::new() };
        let mut v: Vec<(usize, u64)> = a.kernel_half.iter().copied().filter(|(s, _)| !a.image_half.iter().any(|(r, is, _)| *r == root && is == s)).collect();
        v.extend(a.image_half.iter().filter(|(r, _, _)| *r == root).map(|&(_, s, e)| (s, e)));
        v.sort_unstable_by_key(|x| x.0);
        v
    }

    /// Whether the PML4 slot of `virt` is one the kernel fills itself in `root`'s table (a user map there is refused).
    pub(crate) fn virt_in_half(&self, root: u64, virt: u64) -> bool {
        let slot = ((virt >> 39) & 511) as usize;
        // F28d M1: no Vec, no sort. A slot is the kernel's when the frozen half holds it OR the space's own boot image does (an image entry replaces the frozen one for the same slot, so the union is the
        // same set `half_entries` builds). Two scans of the two tables, nothing allocated.
        #[cfg(feature = "plant_f28d_half_check_heap")]
        return self.half_entries(root).iter().any(|(s, _)| *s == slot);
        #[cfg(not(feature = "plant_f28d_half_check_heap"))]
        {
            let Some(a) = self.o.arch.as_ref() else { return false };
            a.kernel_half_has(slot) || a.image_half_has(root, slot)
        }
    }

    /// Whether a USER map at `virt` in `root`'s tree would land in a PML4 slot the kernel fills itself (the same answer `map_frame` refuses on).
    pub fn user_va_in_supervisor_half(&self, root: u64, virt: u64) -> bool {
        self.virt_in_half(root, virt)
    }

    /// **The kernel's tree for `root` changed**: with the arch layer attached (its `read` hook installed), the SUPERVISOR half is written into the root table's frame through the checked store (idempotent). Every tree
    /// is charged: its table frames ARE the hardware tables, so there is no image to hand over (F28d unit B retired the non-charged branch and the `sync` hook with the heap store). With no arch layer: nothing.
    /// PLANT `plant_charged_half_missing`: the half is never written, so the dispatch check refuses (it also convicts the property of the retired `plant_table_sync_skipped`: a changed tree is reflected in the hardware tables).
    pub(crate) fn table_changed(&mut self, root: u64) {
        if !matches!(self.o.arch.as_deref(), Some(ArchHooks { read: Some(_), .. })) || !self.spaces.has_space(root) {
            return;
        }
        #[cfg(not(feature = "plant_charged_half_missing"))]
        self.write_half_through_store(root);
    }

    /// Write the supervisor half of `root` into the root table's frame, through the store (hardware words, untranslated, check words and parity covering them). Idempotent.
    fn write_half_through_store(&mut self, root: u64) {
        // F28d M2: no Vec. The frozen entries the space's own boot image does not replace, then the image's entries for `root`: the set `half_entries` builds, as two counted passes over the two tables.
        // `self.o` and `self.spaces` are disjoint fields, so the tables are read while the space is written.
        #[cfg(feature = "plant_f28d_half_write_heap")]
        {
            let half = self.half_entries(root);
            self.spaces.edit(root, |sp| {
                for (slot, e) in half {
                    let _ = sp.set_hardware_entry(root, slot, e);
                }
            });
            return;
        }
        #[cfg(not(feature = "plant_f28d_half_write_heap"))]
        {
            let Some(a) = self.o.arch.as_ref() else { return };
            // PLANT `plant_charged_half_user_accessible` (replaces the loader-side `rootas_plant_userleaf`, whose writer is never called for a charged tree): the supervisor half is written USER-ACCESSIBLE into the hardware table
            let user = if cfg!(feature = "plant_charged_half_user_accessible") { synthyrion_vmm::USER } else { 0 };
            self.spaces.edit(root, |sp| {
                a.write_kernel_half(sp, root, user);
                a.write_image_half(sp, root, user);
            });
        }
    }

    /// Test hook (fault_injection): the owner of the model frame `phys` as a page-table page (what `table_owner` answers).
    #[cfg(feature = "fault_injection")]
    pub fn table_owner_of(&self, phys: u64) -> Option<u64> {
        self.table_owner(phys)
    }

    /// Test hook (fault_injection): the owner of `phys` found the OLD way, by asking every space (the reference answer the index must equal).
    #[cfg(feature = "fault_injection")]
    pub fn table_owner_by_scan(&self, phys: u64) -> Option<u64> {
        self.spaces.roots.born_roots().find(|r| self.spaces.space(*r).is_some_and(|sp| sp.holds_table_frame(phys)))
    }

    /// Test hook (fault_injection): write the supervisor half of `root` through the store again, as every map of a charged tree does.
    #[cfg(feature = "fault_injection")]
    pub fn rewrite_supervisor_half(&mut self, root: u64) {
        self.write_half_through_store(root);
    }

    /// **L1: check the hardware tables of `root` against the kernel's own image before a core is handed a task in it.** Every entry of the image must read back exactly; every other slot of every table page must
    /// read zero (an extra, a user-accessible or a missing supervisor entry all convict). With no `read` hook (the host model) the check has nothing to read and passes.
    /// PLANT (`plant_dispatch_unverified`): the hardware tables are trusted.
    pub(crate) fn dispatch_tables_ok(&mut self, id: u64) -> bool {
        if cfg!(feature = "plant_dispatch_unverified") {
            return true;
        }
        let Some(root) = self.own_space_root(id) else { return true };
        let Some(read) = self.o.arch.as_ref().and_then(|a| a.read) else { return true };
        let (image, health) = self.real_table_image(root);
        // the dispatch check reads the tree entry by entry: what it observed is applied to the tree (this caller holds `&mut`)
        let _ = self.spaces.edit(root, |sp| sp.apply_health(health));
        let mut ok = image.iter().all(|(pa, entries)| (0..512usize).all(|i| read(*pa, i) == entries.iter().find(|(j, _)| *j == i).map(|(_, e)| *e).unwrap_or(0)));
        // L1b: the boot-image pages under the space's boot-image half must still equal the snapshot frozen at boot
        // PLANT (`plant_image_pages_unchecked`): they are trusted.
        if !cfg!(feature = "plant_image_pages_unchecked") {
            ok = ok && self.o.arch.as_ref().is_some_and(|a| a.image_snap.iter().filter(|(r, _, _)| *r == root).all(|(_, pa, snap)| snap.iter().enumerate().all(|(i, e)| read(*pa, i) == *e)));
        }
        if !ok {
            if let Some(a) = self.o.arch.as_mut() {
                a.refusals = a.refusals.saturating_add(1);
            }
        }
        ok
    }

    /// Whether `root` is a charged space (placed by `task_set_vspace` or given by the boot): the legacy map and unmap syscalls refuse it.
    /// Whether `root` is a charged space right now (a read-only probe for the tests of the charge, destroy and legacy-syscall paths).
    #[doc(hidden)]
    pub fn root_is_charged(&self, root: u64) -> bool {
        self.is_charged(root)
    }

    pub(crate) fn is_charged(&self, root: u64) -> bool {
        // DESTROY-HEAP-1 kind B (asid unit): a root is charged exactly when the ROOT TABLE records it born Charged (`charge_root` sits immediately before every place the old `charged` list was pushed);
        // the root table is fixed-capacity and drops a destroyed root, the old list was an unbounded Vec that never shrank and was scanned with `contains`
        // PLANT `plant_charged_forever`: the answer sticks after the space died (the root's bit stays set), as the removed unbounded list did
        #[cfg(feature = "plant_charged_forever")]
        if self.o.arch.as_ref().is_some_and(|a| (a.charged_forever >> ((root >> 12) & 63)) & 1 == 1) {
            return true;
        }
        self.spaces.roots.birth_of(root) == Some(crate::space::SpaceBirth::Charged)
    }

    /// **L1b: freeze a snapshot of the boot-image table pages under `root`'s boot-image half** (the schedule authority; needs the `read` hook and a space with a boot-image half). `pages` are the real
    /// addresses of the pages the half's entries point at and the tables below them (the firmware's PDPT and PDs); each is read now, through the hook, and a dispatch of a task in `root` compares them
    /// with the snapshot (exact). A second call replaces the snapshot. `Denied` without the authority; `Invalid` without a read hook, a boot-image half or any page.
    pub fn seal_image_pages(&mut self, auth: &synthyrion_capauth::SealedCap, root: u64, pages: &[u64]) -> Result<(), ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        let Some(a) = self.o.arch.as_mut() else { return Err(ObjError::Invalid) };
        let Some(read) = a.read else { return Err(ObjError::Invalid) };
        if pages.is_empty() || !a.image_half.iter().any(|(r, _, _)| *r == root) {
            return Err(ObjError::Invalid);
        }
        a.image_snap.retain(|(r, _, _)| *r != root);
        for &pa in pages {
            let snap: Vec<u64> = (0..512usize).map(|i| read(pa, i)).collect();
            a.image_snap.push((root, pa, snap));
        }
        Ok(())
    }

    /// How many dispatches were refused because the hardware tables did not match the kernel's image.
    pub fn dispatch_refusals(&self) -> u64 {
        self.o.arch.as_ref().map(|a| a.refusals).unwrap_or(0)
    }

    /// **Install the arch layer's address-space executor** (the schedule authority only). `dispatch_core` calls it, with the kernel's decision, every time it hands a core a task: the KERNEL switches the
    /// address space, the loader does not. `Denied` without the authority.
    pub fn set_space_executor(&mut self, auth: &synthyrion_capauth::SealedCap, f: SpaceExec) -> Result<(), ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        self.o.arch.get_or_insert_with(Default::default).space = Some(f);
        Ok(())
    }

    /// Install the arch layer's cache-maintenance executor (the schedule authority only: it decides what code runs inside a capability-checked call). The boot image installs one ONLY when the kernel owns real,
    /// identity-mapped memory; the model arena's addresses are not real and never get an executor. `Denied` without the authority.
    pub fn set_cache_executor(&mut self, auth: &synthyrion_capauth::SealedCap, f: CacheExec) -> Result<(), ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        self.o.arch.get_or_insert_with(Default::default).cache = Some(f);
        Ok(())
    }

    /// The object a `Memory` capability in the caller's CSpace names, if the slot grants `need`.
    fn vs_mem(&self, task: u64, p: (u64, u8), need: Rights) -> Result<u64, VsError> {
        match self.cs_cap(task, p.0, p.1) {
            Ok((ObjKind::Memory, object, rights, _)) if rights.contains(need) => Ok(object),
            Ok(_) => Err(VsError::Obj(ObjError::Denied)),
            Err(e) => Err(VsError::Cs(e)),
        }
    }

    /// The task a `Task` capability in the caller's CSpace names, if the slot grants `need`, and the root of its address space (`Invalid` for a task that is not placed).
    fn vs_task_space(&self, task: u64, p: (u64, u8), need: Rights) -> Result<(u64, u64), VsError> {
        let target = match self.cs_cap(task, p.0, p.1) {
            Ok((ObjKind::Task, object, rights, _)) if rights.contains(need) => object,
            Ok(_) => return Err(VsError::Obj(ObjError::Denied)),
            Err(e) => return Err(VsError::Cs(e)),
        };
        match self.tasks.get(&target) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => Ok((target, if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root })),
            _ => Err(VsError::Obj(ObjError::Invalid)),
        }
    }

    /// **Mint an ASID pool by pointer** (row 106). `control` needs WRITE and must be THE live ASID control; `ut` (WRITE) and `dest` (a CNode, WRITE) are as for `retype`. The pool gets a PCID range
    /// no other live pool shares and is installed at `dest_index`. Atomic: any refusal makes nothing and takes no range.
    pub fn cs_asid_pool_make(&mut self, task: u64, control: (u64, u8), ut: (u64, u8), pcids: u16, dest: (u64, u8), dest_index: usize) -> Result<(), VsError> {
        let cid = self.vs_mem(task, control, Rights::WRITE)?;
        // Planted fault `plant_vs_pool_make_nocontrol`: any Memory capability with WRITE mints.
        if !self.is_live_asid_control(cid) && !cfg!(feature = "plant_vs_pool_make_nocontrol") {
            return Err(VsError::Obj(ObjError::Invalid));
        }
        if !(1..synthyrion_vmm::asid::PCID_COUNT as u16).contains(&pcids) {
            return Err(VsError::Obj(ObjError::Invalid));
        }
        let Some(base) = self.o.asid.alloc_range(&self.spaces.obj_ram, pcids) else { return Err(VsError::Obj(ObjError::Exhausted)) };
        self.o.asid.make_next = Some(base);
        let r = self.cs_retype(task, ut, RetypeKind::AsidPool { pcids }, 1, dest, dest_index);
        self.o.asid.make_next = None;
        match r {
            Ok(()) => Ok(()),
            Err(SlotRetypeError::Cs(e)) => Err(VsError::Cs(e)),
            Err(SlotRetypeError::Obj(e)) => Err(VsError::Obj(e)),
        }
    }

    /// **Bind a task's address space to an ASID pool by pointer** (row 89). Needs WRITE on the pool and WRITE on the Task capability; the kernel's own address space is never assigned.
    /// Planted fault `plant_vs_assign_kernel_root`: the kernel's own space may be assigned.
    pub fn cs_asid_assign(&mut self, task: u64, pool: (u64, u8), target: (u64, u8)) -> Result<(), VsError> {
        let pid = self.vs_mem(task, pool, Rights::WRITE)?;
        let (_, root) = self.vs_task_space(task, target, Rights::WRITE)?;
        if root == KERNEL_ASPACE_ROOT && !cfg!(feature = "plant_vs_assign_kernel_root") {
            return Err(VsError::Obj(ObjError::Invalid));
        }
        self.asid_assign_id(pid, root).map_err(VsError::Obj)
    }

    /// **The number of cache lines a flush of `[off, off + len)` of the frame covers, by pointer** (rows 90 and 91; READ on the frame). The caller learns a COUNT, never an address.
    pub fn cs_frame_flush(&self, task: u64, frame: (u64, u8), off: u64, len: u64, unify: bool) -> Result<u64, VsError> {
        let id = self.vs_mem(task, frame, Rights::READ)?;
        self.run_flush(id, off, len, unify)
    }

    /// The same call by SEALED capability (READ on the frame), for a boot image that holds the capability rather than a CSpace slot: validate, cap, execute. Shares `run_flush` with rows 90 and 91.
    pub fn frame_flush_exec(&self, frame: &synthyrion_capauth::SealedCap, off: u64, len: u64, unify: bool) -> Result<u64, VsError> {
        let id = self.obj_cap(frame, Rights::READ, false).map_err(|_| VsError::Flush(crate::FlushError::Denied))?;
        self.run_flush(id, off, len, unify)
    }

    /// The REAL physical base of a frame object (the address the arch layer's page tables and cache lines use; the model address of `frame_base` for a model-arena kernel, the region's address for a
    /// kernel built over real memory). Needs READ.
    pub fn frame_real_base(&self, frame: &synthyrion_capauth::SealedCap) -> Option<u64> {
        let b = self.frame_base(frame)?;
        Some(self.spaces.real_phys_dev(b))
    }

    fn run_flush(&self, id: u64, off: u64, len: u64, unify: bool) -> Result<u64, VsError> {
        // Planted fault `plant_cache_exec_before_check`: the executor runs on the RAW range before the plan validated it (a flush of lines outside the frame).
        #[cfg(feature = "plant_cache_exec_before_check")]
        if let Some(f) = self.o.arch.as_ref().and_then(|a| a.cache) {
            f(off, len / 64, unify);
        }
        let plan = self.flush_range_id(id, off, len).map_err(VsError::Flush)?;
        // A call is BOUNDED: more than `MAX_FLUSH_LINES` lines is refused (`Exhausted`: split the range), so no flush holds the kernel for the length of a 1 GiB frame. Planted fault
        // `plant_cache_cap_missing`: no cap.
        #[cfg(not(feature = "plant_cache_cap_missing"))]
        if plan.count > MAX_FLUSH_LINES {
            return Err(VsError::Obj(ObjError::Exhausted));
        }
        // The arch layer's executor runs the VALIDATED plan (a unify is a serialising sequence, not a flush). Planted fault `plant_cache_unify_flushes`: a unify is executed as a flush.
        // F29 R15: a plain match (no `and_then` closure: the WCET table cannot cost it)
        let cache = match self.o.arch.as_ref() {
            Some(a) => a.cache,
            None => None,
        };
        if let Some(f) = cache {
            // the plan counts in MODEL addresses; the executor needs the REAL ones (identical for a model-arena kernel)
            let _ = run_arch_flush(f, self.spaces.real_phys(plan.first), plan.count, unify && !cfg!(feature = "plant_cache_unify_flushes"));
        }
        Ok(plan.count)
    }

    /// **Map one frame into an address space by pointer** (row 87; MAP on the frame, WRITE on the Task capability naming the address space, WRITE on the frame for a writable mapping). An EXECUTABLE
    /// mapping needs the frozen frame and the map-exec authority (`exec_auth`, which the gate resolves from a capability address with `exec_auth_at`); write + execute is refused. Every rule of
    /// [`Kernel::cs_map_frame`] applies: W^X by the frame's own state, a frozen frame is never writable, an occupied address is refused, a frame the caller does not hold is not found.
    #[allow(clippy::too_many_arguments)] // arguments mirror the seL4 operation's own parameter list; a parameter struct would only rename them
    pub fn cs_frame_map(&mut self, task: u64, frame: (u64, u8), target: (u64, u8), virt: u64, write: bool, exec: bool, exec_auth: Option<&synthyrion_capauth::SealedCap>) -> Result<(), VsError> {
        let _ = self.vs_mem(task, frame, Rights::MAP)?;
        let (tid, _) = self.vs_task_space(task, target, Rights::WRITE)?;
        self.cs_map_frame(task, frame.0, frame.1, tid, virt, write, exec, exec_auth).map_err(VsError::Map)
    }

    /// **Remove one mapping of a frame by pointer** (row 92; MAP on the frame, WRITE on the Task capability). The TLB invalidation is queued for the arch layer.
    pub fn cs_frame_unmap(&mut self, task: u64, frame: (u64, u8), target: (u64, u8), virt: u64) -> Result<(), VsError> {
        let id = self.vs_mem(task, frame, Rights::MAP)?;
        let (tid, _) = self.vs_task_space(task, target, Rights::WRITE)?;
        let (id, phys, size) = self.frame_obj_by_id(id).map_err(VsError::Map)?;
        self.frame_unmap_obj(id, phys, size, tid, virt).map(|_| ()).map_err(VsError::Map)
    }
}
