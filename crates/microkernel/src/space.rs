// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! ADDRESS SPACES, THE FRAME ARENA, AND EVERY MAPPING CALL.
//!
//! Split out of `lib.rs` on 2026-08-15 for the reason `regress` rule R2-file-size gates on: the
//! microkernel was 2,158 lines, over the 1,200 ceiling — and it is the last file in this tree that
//! should be at risk of a silent whole-file clobber.
//!
//! # The seam
//!
//! Everything here is about WHERE MEMORY LIVES and who may reach it: the per-root address spaces,
//! the physical frame arena and its reference counts, the free-range check that must run before a
//! mapping is made, and the four mapping modes (anonymous, share-publish, share-attach,
//! file-backed). `lib.rs` keeps TASKS AND AUTHORITY — the task table, the stride scheduler,
//! capability minting, and the syscall dispatch that calls into here.
//!
//! It is a real seam and an unusually load-bearing one. Frame accounting is refcounted, and the one
//! way to corrupt it is an edit that changes an allocation path without the matching release path —
//! `alloc_frame` / `free_frame` / `note_ref` / `release_frame` are four halves of two pairs and
//! they belong in one file, in view of each other. [`regions_overlap`] sat here for the same
//! reason: it is the containment check every mapping call depends on, and its symmetry is the thing
//! that turns a hole into a refusal.

use alloc::collections::BTreeMap;

use crate::{Kernel, SysResult};
#[cfg(any(test, feature = "file-host"))]
use crate::Rights;
use crate::bindings::Share;
#[cfg(any(test, feature = "file-host"))]
use crate::filedoor::{BackingError, FilePage};


/// Bytes of physical frame handed out per mapped page.
///
/// **DISJOINTNESS, RESTATED FOR A REUSING ALLOCATOR (item 2, 2026-08-06).** This used to read "the
/// allocator is a bump source, so no two `MapMemory` calls anywhere in the system share a physical
/// frame" — true, but true for the cheapest possible reason, and it stopped being true the moment
/// frames started coming back. The property that makes "box A cannot reach box B's memory" a statement
/// about *physical* pages still holds, and now holds for the right reason: `synthyrion_pmm::FrameAllocator`
/// is a bitmap in which an allocated frame's bit is SET, and `alloc` only ever returns a frame whose
/// bit is CLEAR. So a frame is issued to at most one holder **at a time**, and a frame is only issued
/// again after it has been freed — at which point no PTE anywhere points at it, because the only two
/// paths that free are `Unmap` and `dispose`, both tear the PTEs down first, and both release through
/// the reference count so a frame with a PTE remaining is not freed at all. Disjointness is
/// therefore no longer a by-product of never reusing anything; it is the allocator's invariant, and
/// `F-3`/`F-7` prove it over live and dead boxes rather than assuming it.
///
/// **THE ONE EXCEPTION IS BY REQUEST** (shared mappings): a frame reached through a consumed
/// [`Share`] handshake — owner publishes naming a peer, that peer attaches — is deliberately present
/// in TWO trees. `S-7` proves that without the handshake cross-box disjointness is exactly as before,
/// and `S-2` that nobody but the named peer can create the exception.
pub(crate) const FRAME_SIZE: u64 = synthyrion_vmm::PAGE_SIZE;

/// The root of the kernel's OWN address space — where an unconfined first-party task's mappings land.
///
/// A task that was never confined carries `aspace_root == 0`, and `0` is deliberately *not* a usable
/// root: it is the "nowhere" a parked task is held in, and mapping into "nowhere" is the laundering step
/// R-2 forbids. Unconfined tasks therefore map into this one distinct tree, which no `SessionBox` can
/// ever be handed: `synthyrion_sandbox::Sandboxer::new` starts `next_root` at **`0x1_0000`** and only ever
/// bumps upward (`fresh_root`, `synthyrion_sandbox/src/lib.rs:171,182`), so every box root is `>= 0x1_0000`
/// and `0x1000` is below that floor. A box's pages and the kernel's pages are therefore in different
/// trees by construction, not by an inequality someone remembered to write. `X-A` pins the floor so a
/// future change to `next_root` fails a test rather than silently merging the two.
pub const KERNEL_ASPACE_ROOT: u64 = 0x1000;

/// **F7 HEAP census of the address-space MODEL**: what the kernel keeps on its own heap for address spaces, and how much of it is charged to nobody.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpaceHeapCensus {
    /// Trees in `by_root`.
    pub spaces: usize,
    /// Trees whose birth is `Charged` (root table = a retyped frame).
    pub charged_spaces: usize,
    /// Table pages held on the HEAP across ALL trees (each a boxed `PageTable`): a CHARGED tree whose pages live in the table window contributes none.
    pub table_pages: usize,
    /// Table frames held in the table window across all trees (the pages a charged tree keeps OFF the heap).
    pub window_table_pages: usize,
    /// Heap bytes of those table pages (`table_pages * per-table bytes`): the model state a full move into charged memory would have to relocate.
    pub table_bytes: usize,
    /// Intermediate table pages of CHARGED trees whose frame is not a donated one (bump-sourced): charged to no untyped. The goal is 0.
    pub uncharged_in_charged: usize,
    /// Intermediate table pages of every tree EXCEPT the kernel's own that are bump-sourced (the legacy box path before the seal makes these). The goal after the seal is 0.
    pub uncharged_user_tables: usize,
}

/// How an address-space tree was born (F7): the census of address spaces that are not accounted for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpaceBirth {
    /// The kernel's own space ([`KERNEL_ASPACE_ROOT`]): created by the kernel for the tasks it never confined.
    Kernel,
    /// Charged: the tree's root table is a frame a task retyped out of an untyped, and its table pages are frames donated from untyped memory (rows 142 / 143 / 148, `boot_give_space`).
    Charged,
    /// LEGACY-BORN: created on first use for a root number nobody charged (the legacy sandbox path). Allowed only BEFORE the object-creation seal; the census reports every one. Since F28d unit A its tables are in the
    /// table window (a root table and sidecar drawn from the arena, every further table supplied), NOT on the heap: the name says how it was made (by a legacy map), not where it lives.
    Legacy,
}

/// **THE ADDRESS-SPACE SEAM** (item 2, 2026-08-06). `MapMemory`/`Unmap` used to push `(virt, len)` onto a
/// per-task `Vec` and never touch a page table, so `Task::aspace_root` was written by [`Kernel::place`]
/// and **read by nothing that decided anything**. The confinement was a label: a subject "placed" in box
/// A ran against whatever page tables the caller already had, because there were no page tables at all.
///
/// The kernel now owns one real [`synthyrion_vmm::AddressSpace`] per distinct root, and the persisting syscalls
/// act **in the space named by the caller's `aspace_root`**. Three consequences, each of which the probe
/// at pristine HEAD showed to be false beforehand:
///
/// * Two tasks sharing a box share **one** page-table tree, so the second task mapping an address the
///   first already mapped is refused — previously both returned `Ok`, because each consulted only its
///   own private list.
/// * Two tasks in different boxes get **different** trees, so a translation in one resolves to nothing
///   in the other. That is the cross-box property, and it is a query against real PTEs.
/// * Changing `aspace_root` **changes behaviour**. Previously an identical call in a differently-rooted
///   task produced a bit-identical result and a bit-identical persisted state.
///
/// `synthyrion_vmm` is **paging arithmetic** — PTE encoding, the four 9-bit indices, canonicality — not a
/// virtual machine monitor. The real `mov cr3` and the writes into physical table frames stay in
/// `synthyrion_hal`; what lands here is the *logic* those writes implement, which is the part a test can reach.
/// The one type a tree has in this kernel: an address space over the store its birth chose (heap tables, or tables in the table window).
pub(crate) type Space<'a> = synthyrion_vmm::AddressSpace<synthyrion_vmm::TableBackend<crate::spaceview::KView<'a>>>;

/// A tree for a READER: a view that derefs ONLY immutably (a writing call is a compile error, see `synthyrion_vmm::RoView`); [`synthyrion_vmm::RoView::health`] is what the reads observed (BYROOT-OBSERVERS-1): the `&self`
/// caller returns it beside its result, a `&mut` caller applies it. The SAME inner address-space type as [`SpaceGuard`]: the heavy code is instantiated once.
pub(crate) type SpaceRoGuard<'a> = synthyrion_vmm::RoView<crate::spaceview::KView<'a>>;

/// The table-window state of the kernel's spaces (see [`Spaces::win`]).
#[derive(Default)]
pub(crate) struct TableWin {
    /// The arch layer's factory for the one table-window handle (`None`: the host emulation).
    pub(crate) factory: Option<crate::tablemem::TableWindowFactory>,
    /// **THE ONE WINDOW every tree's tables live in** (BYROOT-1 unit 3), with the ONE entry map: a tree is a record in its root table's sidecar, never a handle of its own.
    pub(crate) window: crate::tablemem::KWindow,
    /// Accesses the table window refused (a pair it does not cover): counted, never silent.
    pub(crate) refusals: u64,
    /// F28d step 4: legacy maps refused because the arena or the window had no room (counted, never a heap table).
    pub(crate) legacy_refusals: u64,
}


/// The root table has no room for another root (see [`Spaces::ensure_tree`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RootsFull;

pub(crate) struct Spaces {
    /// **EVERY ROOT THE KERNEL KNOWS, ONE RECORD EACH** (BYROOT-1 unit 3/3): how it was or will be born (`charge_root` declares a charged root before its tree exists), its root table frame once the root pair is staged into the
    /// window and waiting for the tree (the old `win.pending`), and root -> the frame of its root table once the tree exists (the old `by_root`: the INDEX to a page-table tree that lives in the shared table window with its state
    /// in the root table's sidecar record). Keyed by root, NOT by task: tasks in one box must share a tree or the sharing is not modeled at all. A bounded, non-allocating sorted table (see `crate::rootidx`): a birth past
    /// its capacity is refused where it is made.
    pub(crate) roots: crate::rootidx::RootTable,
    /// F7 step 3b-3a: a table window (the host emulation, until the arch layer's own in 3b-3b) is attached: a tree born CHARGED then keeps its page tables in it, not on the heap.
    pub(crate) table_window: bool,
    /// F7 step 3b-3a: this kernel REQUIRES a table window (set for a kernel over real memory by the arch layer): creating a charged table without one is refused, never put on the heap.
    pub(crate) table_window_required: bool,
    /// Table frames provided to the emulation across all trees (bounded by `TABLE_EMU_FRAMES`, enforced where a frame is provided).
    pub(crate) table_emu_frames: usize,
    /// F28d unit A (LLC-2 kept): when set, the frames a legacy tree's window takes (its root pair, every supplied table's pair) are drawn from the colour pool of THIS domain, not from the shared arena, so a coloured
    /// domain's tables and their sidecars carry its own colours. The Kernel sets it before each legacy map (`Some(root)` once any colour is assigned, `None` otherwise).
    pub(crate) pool_domain: Option<u64>,
    /// The window memory of a tree whose root table was just made, waiting for the tree to be born (`space_mut` takes it).
    /// F7 3b-3b-3: the table-window state, behind ONE pointer so the kernel's inline size (and `init_in`'s stack frame, budget 16 KiB) grows by 8 bytes instead of 48: staged window memory, the arch factory, the probe, the refusal count.
    pub(crate) win: alloc::boxed::Box<TableWin>,
    /// **THE REAL PHYSICAL FRAME ALLOCATOR** (item 2, 2026-08-06). This was a bump source — a bare
    /// `next_frame: u64` that only ever went up — so every frame the kernel handed out was gone for
    /// the rest of the boot. See [`Kernel::dispose`] for the probe that measured it.
    pub(crate) pmm: synthyrion_pmm::FrameAllocator,
    pub(crate) obj_ram: crate::objmem::ObjRam,
    /// **HOW MANY PTEs POINT AT EACH ISSUED FRAME — the record shared mappings made mandatory.**
    ///
    /// Until sharing existed this map could not have a purpose: every frame had exactly one PTE, so
    /// "tear the PTE down" and "free the frame" were the same event. A shared frame breaks that
    /// identity — the owner's `Unmap` (or its box's disposal) tears down ONE of the PTEs while the
    /// peer's still points at the frame, and freeing it then would put a live mapping's memory back
    /// in the pool for a stranger to be handed. That is the exact over-collection shape neuter N2
    /// caught in the frame-reclamation pass, arriving here as a *semantic requirement* rather than a
    /// bug: with sharing, a free MUST be refused while references remain.
    ///
    /// Every PTE install over an arena frame passes through [`Spaces::note_ref`]; every PTE teardown
    /// releases through [`Spaces::release_frame`], which frees only when the last reference goes.
    /// The map holds arena frames only (the only frames this kernel issues), and an entry exists for
    /// every issued-and-installed frame, so a missing entry means "never installed" — the unwind path
    /// of an exhausted multi-page map, which frees directly because no PTE was ever written.
    pub(crate) frame_tab: crate::frametab::FrameTab,
    /// F24 part 2: when the arena was built from REAL physical regions (`Kernel::with_secret_and_memory`), one entry per region:
    /// `(first model frame, real physical start, frames)`. Empty for the default model arena, where model and physical addresses are the same number.
    pub(crate) mem_map: alloc::vec::Vec<(u64, u64, u64)>,
    /// DEVICE-FRAME-1: the DEVICE regions marked at boot, `(first model frame, real physical start, frames)`. The model frames lie ABOVE the RAM arena (`DEVICE_FIRST_FRAME` on), so the allocator never
    /// holds, charges, frees or scrubs one; the real address is a device's registers, never RAM.
    pub(crate) dev_map: alloc::vec::Vec<(u64, u64, u64)>,
    /// The lowest real address and one past the highest real address any device region covers (`dev_lo >= dev_hi` when there is none): a real address outside `[dev_lo, dev_hi)` is not a device
    /// address, decided by two comparisons, so a leaf of RAM never pays for the region list.
    pub(crate) dev_lo: u64,
    pub(crate) dev_hi: u64,
    /// The RESERVED real ranges the boot named (the kernel image, the loader): `(start, length in bytes)`. A device region may not overlap one.
    pub(crate) reserved: alloc::vec::Vec<(u64, u64)>,
    /// TIME-PROT-1 (u2a) + F23 U5, HEAP-UC unit 1: per-domain colour pools (a donated frame is taken out of `pmm` and lives on its domain's pool; its owner says which pool a freed frame goes back
    /// to) and the frames freed while SMP is on (not reusable until the shootdown of their epoch completes). Dense per-frame columns and intrusive lists, sized once with the arena (`framelink.rs`).
    pub(crate) links: crate::framelink::FrameLinks,
    /// DESTROY-HEAP-1 kind B (U-B3): the four frame lists of a disposal, reserved ONCE here (capacity `frame_list_capacity(frames)`, every entry a distinct arena frame). `dispose_inner` TAKES them for the duration of
    /// one disposal and puts them back; a disposal that finds them taken (it cannot: the sidecars it kills own no table) does nothing and answers `false`.
    pub(crate) dispose: Option<alloc::boxed::Box<crate::framelist::DisposeScratch>>,
    /// F23 U5: the open epoch while SMP is on (`tlbcores.rs`).
    pub(crate) hold: crate::tlbcores::FrameHold,
    /// F6/F7: the physical address of the share table's first frame (`sharetab.rs`): [`crate::SHARE_TABLE_FRAMES`] frames reserved from this arena when it is built.
    pub(crate) share_base: u64,
    /// HEAPROW-INBOX-1c: the physical address of the first boot-task slot and how many slots the reserve holds (`task_frames()` frames each).
    pub(crate) boot_base: u64,
    pub(crate) boot_cap: usize,
}

/// Physical base of the kernel's mappable frame arena, in bytes. Frame `n` of [`Spaces::pmm`] is the
/// physical address `FRAME_ARENA_BASE + n * FRAME_SIZE`.
///
/// The offset is not cosmetic. `synthyrion_pmm::Frame` numbers start at 0, whose address is `0` — and `0` is
/// the "no address space" sentinel a parked task carries, as well as a plausible-looking null. Seating
/// the arena at `0x1000_0000` keeps every frame this kernel hands out strictly above every page-table
/// root the sandbox mints (`fresh_root` starts at `0x1_0000` and only bumps), so a frame address can
/// never be mistaken for a root — the same separation the old bump source got by starting there, kept
/// deliberately rather than by accident.
pub const FRAME_ARENA_BASE: u64 = 0x1000_0000;

/// DEVICE-FRAME-1: the first model frame index of the DEVICE range. A RAM frame's model index is below `MEM_MAX_FRAMES` (a kernel over real memory, 1 << 20 frames = 4 GiB, counting the
/// guard frames) and below the 65,536 frames of the default model arena; the device range starts at TWICE the largest arena a boot may build, so no RAM frame ever has a device index
/// and no device frame an allocator slot, whatever memory the machine has (the review's finding: 0x70000, 1.75 GiB, was below what `check_memory` accepts). The asserts below pin it.
pub const DEVICE_FIRST_FRAME: u64 = 1 << 21;
const _: () = assert!(DEVICE_FIRST_FRAME > crate::MEM_MAX_FRAMES + crate::MAX_MEM_REGIONS as u64);
const _: () = assert!(DEVICE_FIRST_FRAME > FRAME_ARENA_FRAMES as u64);

/// Frames in the kernel's arena. 4 KiB each, so this is a 256 MiB modeled arena — large enough that
/// exhaustion is not reached by ordinary use, and small enough that a test *can* reach it, which is
/// the point: an allocator whose failure path cannot be provoked is a failure path nobody has checked.
pub(crate) const FRAME_ARENA_FRAMES: usize = 65536;
/// The most pages one `MapMemory` / `map_anonymous_from` request may cover (4 MiB): the work is O(pages) and `len` comes from ring 3.
pub const MAX_MAP_PAGES: u64 = 1024;

impl Spaces {
    #[cfg(test)]
    pub(crate) fn new() -> Self {
        Self::with_frames(FRAME_ARENA_FRAMES)
    }

    /// B13: a kernel whose modelled arena holds `frames` 4 KiB frames (a configuration of the MODEL, for a test that needs a 1 GiB frame to exist; a hardware port takes the
    /// real memory map instead).
    #[allow(dead_code)] // the model default: constructors name their reserve now
    pub(crate) fn with_frames(frames: usize) -> Self {
        Self::with_frames_reserve(frames, crate::MODEL_BOOT_TASKS)
    }

    /// [`Spaces::with_frames`] with the BOOT-TASK RESERVE named (HEAPROW-INBOX-1c): `tasks` task objects' frames, taken from the arena just below the share table.
    pub(crate) fn with_frames_reserve(frames: usize, tasks: usize) -> Self {
        let mut s = Spaces {
            roots: crate::rootidx::RootTable::with_capacity(crate::rootidx::root_capacity(frames)),
            pmm: synthyrion_pmm::FrameAllocator::new(frames),
            frame_tab: crate::frametab::FrameTab::new(frames),
            table_window: !cfg!(feature = "plant_f28d_model_heap_default"),
            table_window_required: false,
            table_emu_frames: 0,
            pool_domain: None,
            win: alloc::boxed::Box::new(TableWin::default()),
            mem_map: alloc::vec::Vec::new(),
            dev_map: alloc::vec::Vec::new(),
            dev_lo: u64::MAX,
            reserved: alloc::vec::Vec::new(),
            dev_hi: 0,
            links: crate::framelink::FrameLinks::new(frames),
            dispose: Some(alloc::boxed::Box::new(crate::framelist::DisposeScratch::for_frames(frames))),
            // the MODEL arena keeps object words in the host emulation; the machine build has none (HOST-EMU-SPLIT-1): a model kernel there has no object memory until a window is attached
            #[cfg(any(test, feature = "host-emu"))]
            obj_ram: crate::objmem::ObjRam::with_dense(FRAME_ARENA_BASE, frames),
            #[cfg(not(any(test, feature = "host-emu")))]
            obj_ram: crate::objmem::ObjRam::without_emulation(),
            hold: Default::default(),
            share_base: 0,
            boot_base: 0,
            boot_cap: 0,
        };
        let share_first = frames.saturating_sub(crate::SHARE_TABLE_FRAMES);
        s.reserve_share_table(share_first);
        // `LEGACY_BOOT_TASKS` asks for no reserve at all: nothing is reserved and every pre-seal spawn is refused (there is no heap boot row)
        let tasks = if tasks == crate::LEGACY_BOOT_TASKS { 0 } else { tasks };
        // the reserve that fits below the share table (a request larger than the arena holds is clamped here and REPORTED by `boot_task_capacity`, so a refusal at spawn is never a surprise)
        // checked_div, not `/`: the census (R1) cannot see that `task_frames()` is not zero, and a division by it carries an assert (and, with it, the unwinding drop of the half-built arena)
        let fit = share_first.saturating_sub(1).checked_div(crate::taskframe::task_frames()).unwrap_or(0);
        let n = if tasks < fit { tasks } else { fit };
        s.reserve_boot_tasks(share_first.saturating_sub(n.saturating_mul(crate::taskframe::task_frames())), n);
        s
    }

    /// HEAPROW-INBOX-1c: reserve `n` task objects' frames starting at model frame `first`, and record where they are. Every task made before the hand-off is BORN in one of these.
    fn reserve_boot_tasks(&mut self, first: usize, n: usize) {
        let _ = self.pmm.reserve(synthyrion_pmm::Frame(first), n.saturating_mul(crate::taskframe::task_frames()));
        self.boot_base = self.real_phys(FRAME_ARENA_BASE.saturating_add((first as u64).saturating_mul(FRAME_SIZE)));
        self.boot_cap = n;
    }

    /// The tasks the boot reserve holds.
    pub(crate) fn boot_task_capacity(&self) -> usize {
        self.boot_cap
    }

    /// The physical address of boot slot `slot`'s first frame, `None` once the reserve is spent (a spawn is then refused, counted as `Limit::Tasks`).
    #[cfg_attr(not(feature = "boot_reserve"), allow(dead_code))]
    pub(crate) fn boot_task_pa(&self, slot: usize) -> Option<u64> {
        if slot >= self.boot_cap {
            return None;
        }
        let step = (crate::taskframe::task_frames() as u64).saturating_mul(FRAME_SIZE);
        Some(self.boot_base.saturating_add((slot as u64).saturating_mul(step)))
    }

    /// F24 part 2: an arena that holds exactly the given REAL regions `(physical start, frames)` (already validated by the caller): the regions are laid end to end in the
    /// model arena with ONE reserved guard frame after each, so no contiguous run (and so no untyped region) can straddle two real regions that are not adjacent in memory.
    pub(crate) fn with_memory(regions: &[(u64, u64)], reserved: &[(u64, u64)], boot_tasks: usize) -> Self {
        // the reserved list goes INTO the struct as it is built (an assignment would drop the old, empty Vec: a destructor that may panic, which the kernel-math census refuses)
        let mut s = Self::new_empty_arena(regions.iter().map(|r| r.1.saturating_add(1)).sum::<u64>() as usize, reserved.to_vec());
        let mut first = 0u64;
        for &(phys, frames) in regions {
            s.mem_map.push((first, phys, frames));
            first = first.saturating_add(frames);
            #[cfg(not(feature = "plant_mem_no_guard"))]
            {
                let _ = s.pmm.reserve(synthyrion_pmm::Frame(first as usize), 1);
            }
            first = first.saturating_add(1);
        }
        // the share table goes at the END of the first region that holds enough contiguous frames (`check_memory` refuses a layout with none), so every address at the start of the arena is unchanged
        // HEAPROW-INBOX-1c: and the boot-task reserve goes just below it, in the same region (`check_memory` refuses a layout whose region cannot hold both)
        let start = crate::table_region(regions, boot_tasks).and_then(|i| s.mem_map.get(i)).map(|m| m.0.saturating_add(m.2.saturating_sub(crate::SHARE_TABLE_FRAMES as u64))).unwrap_or(0);
        s.reserve_share_table(start as usize);
        let n = if boot_tasks == crate::LEGACY_BOOT_TASKS { 0 } else { boot_tasks };
        s.reserve_boot_tasks((start as usize).saturating_sub(n.saturating_mul(crate::taskframe::task_frames())), n);
        // F28d 3b-3b-4: EVERY kernel over real memory requires a table window from the moment it is built, whoever builds it (a constructor that forgets to attach refuses a charged tree instead of keeping its
        // tables on the heap). PLANT `plant_f28d_require_not_at_build`: only the arch factory sets it, as in 3b-3b-3.
        #[cfg(not(feature = "plant_f28d_require_not_at_build"))]
        {
            s.table_window_required = true;
        }
        s
    }

    fn new_empty_arena(frames: usize, reserved: alloc::vec::Vec<(u64, u64)>) -> Self {
        Spaces {
            roots: crate::rootidx::RootTable::with_capacity(crate::rootidx::root_capacity(frames)),
            pmm: synthyrion_pmm::FrameAllocator::new(frames),
            frame_tab: crate::frametab::FrameTab::new(frames),
            table_window: false,
            table_window_required: false,
            table_emu_frames: 0,
            pool_domain: None,
            win: alloc::boxed::Box::new(TableWin::default()),
            mem_map: alloc::vec::Vec::new(),
            dev_map: alloc::vec::Vec::new(),
            dev_lo: u64::MAX,
            reserved,
            dev_hi: 0,
            links: crate::framelink::FrameLinks::new(frames),
            dispose: Some(alloc::boxed::Box::new(crate::framelist::DisposeScratch::for_frames(frames))),
            obj_ram: crate::objmem::ObjRam::without_emulation(),
            hold: Default::default(),
            share_base: 0,
            boot_base: 0,
            boot_cap: 0,
        }
    }

    /// F6/F7: reserve the share table's frames, [`crate::SHARE_TABLE_FRAMES`] of them starting at model frame `first` (the END of the arena, or of the region that holds it), and record the physical address they stand for. Once, at construction.
    fn reserve_share_table(&mut self, first: usize) {
        let _ = self.pmm.reserve(synthyrion_pmm::Frame(first), crate::SHARE_TABLE_FRAMES);
        self.share_base = self.real_phys(FRAME_ARENA_BASE.saturating_add((first as u64).saturating_mul(FRAME_SIZE)));
    }

    /// EPOCHS-WIRE-1: the physical address of the epoch table's first frame: the reserved block's start plus the share table's frames (`sharetab.rs`: the share table first, the epoch table after it).
    pub(crate) fn epoch_base(&self) -> u64 {
        self.share_base.saturating_add((crate::sharetab::SHARE_ENTRY_FRAMES as u64).saturating_mul(FRAME_SIZE))
    }

    /// DEVICE-FRAME-1: the real address of a model address inside a device region, `None` for anything else (RAM).
    pub(crate) fn device_real(&self, model: u64) -> Option<u64> {
        let idx = model.checked_sub(FRAME_ARENA_BASE)? / FRAME_SIZE;
        // a RAM frame's index is below the device range: one comparison, no walk
        if idx < DEVICE_FIRST_FRAME {
            return None;
        }
        for &(first, real, frames) in &self.dev_map {
            if idx >= first && idx < first.saturating_add(frames) {
                return Some(real.saturating_add((idx - first).saturating_mul(FRAME_SIZE)).saturating_add(model % FRAME_SIZE));
            }
        }
        None
    }

    /// DEVICE-FRAME-1: the real address a model address stands for when it MAY be a device frame (the leaf encoder, the frame-address calls): the device range first, RAM otherwise. The object-memory
    /// path (`real_phys`, hit on every object word) never takes this: no object lives in a device frame, so it has no device walk at all.
    pub(crate) fn real_phys_dev(&self, model: u64) -> u64 {
        match self.device_real(model) {
            Some(real) => real,
            None => self.real_phys(model),
        }
    }

    /// DEVICE-FRAME-1: the model address a real address stands for when it MAY be a device address (the leaf readers): outside `[dev_lo, dev_hi)` it is RAM and the region list is not looked at.
    pub(crate) fn model_of_real_dev(&self, real: u64) -> u64 {
        if real >= self.dev_lo && real < self.dev_hi {
            for &(first, base, frames) in &self.dev_map {
                let end = base.saturating_add(frames.saturating_mul(FRAME_SIZE));
                if real >= base && real < end {
                    let idx = first.saturating_add((real - base) / FRAME_SIZE);
                    return FRAME_ARENA_BASE.saturating_add(idx.saturating_mul(FRAME_SIZE)).saturating_add(real % FRAME_SIZE);
                }
            }
        }
        self.model_of_real(real)
    }

    /// DEVICE-FRAME-1: is the model address a frame of a DEVICE region?
    pub(crate) fn is_device(&self, model: u64) -> bool {
        self.device_real(model).is_some()
    }

    /// The physical address a model address stands for: itself for the default arena, the real region's address for an arena built from real regions.
    pub(crate) fn real_phys(&self, model: u64) -> u64 {
        #[cfg(feature = "plant_mem_identity")]
        return model; // the plant: the model address is reported as if it were physical
        #[cfg(not(feature = "plant_mem_identity"))]
        {
            if self.mem_map.is_empty() {
                return model;
            }
            let off = model.saturating_sub(FRAME_ARENA_BASE);
            let idx = off / FRAME_SIZE;
            for &(first, real, frames) in &self.mem_map {
                if idx >= first && idx < first.saturating_add(frames) {
                    // PLANT (`plant_kheap_backing`): the frame is reported at an address inside the kernel's HEAP (the allocation behind `mem_map`), one page apart per frame, not in the region it
                    // was retyped from. The shipped line is the region's address.
                    #[cfg(feature = "plant_kheap_backing")]
                    return (self.mem_map.as_ptr() as u64 & !(FRAME_SIZE - 1)).saturating_add(idx.saturating_mul(FRAME_SIZE)).saturating_add(off % FRAME_SIZE);
                    #[cfg(not(feature = "plant_kheap_backing"))]
                    return real.saturating_add((idx - first).saturating_mul(FRAME_SIZE)).saturating_add(off % FRAME_SIZE);
                }
            }
            model
        }
    }

    /// The MODEL address a real physical address stands for (the inverse of [`Spaces::real_phys`]): itself for the default arena, else found in the real regions; an address in none of them
    /// is returned unchanged.
    pub(crate) fn model_of_real(&self, real: u64) -> u64 {
        if self.mem_map.is_empty() {
            return real;
        }
        for &(first, base, frames) in &self.mem_map {
            let end = base.saturating_add(frames.saturating_mul(FRAME_SIZE));
            if real >= base && real < end {
                let idx = first.saturating_add((real - base) / FRAME_SIZE);
                return FRAME_ARENA_BASE.saturating_add(idx.saturating_mul(FRAME_SIZE)).saturating_add(real % FRAME_SIZE);
            }
        }
        real
    }

    /// **Make the tree for `root` if it has none** (BYROOT-1 unit 3/3: the ONE place a tree is born from a caller's side). A root of `0` is never passed here. `Err(RootsFull)` when the root table has no room for another root:
    /// NOTHING changed and nothing ran, and the caller REFUSES with the refusal its own path already has (a typed refusal reaches the caller; there is no silent fallback). The kernel's own root and every charged or staged
    /// root are declared and born through here or `stage_root` first, so a refusal here is a root the table could not take, never a tree quietly left unmade.
    pub(crate) fn ensure_tree(&mut self, root: u64) -> Result<(), RootsFull> {
        if self.roots.has_born(root) || self.birth(root) {
            return Ok(());
        }
        self.win.refusals = self.win.refusals.saturating_add(1);
        Err(RootsFull)
    }

    /// **Run `f` on the tree for `root`, then COMMIT what changed** (BYROOT-1 unit 3). The tree is attached from the root table's sidecar record over the ONE shared window for the length of `f` and nothing but the index
    /// stays behind. A closure rather than a guard with a destructor: a destructor is a `drop (a destructor may panic)` the census refuses in every function that holds one, and the commit must not be forgotten.
    /// `None` when the tree does not exist: `f` did not run and nothing was stored, so the caller refuses.
    pub(crate) fn edit<R>(&mut self, root: u64, f: impl FnOnce(&mut Space<'_>) -> R) -> Option<R> {
        let Some(rf) = self.roots.born_rf(root) else {
            // `f` is consumed on every path (a closure value left to drop is a `drop (a destructor may panic)` the census refuses)
            core::mem::forget(f);
            return None;
        };
        let mut sp = Space::attach(rf, crate::spaceview::KView::new(&mut self.win.window, &mut self.frame_tab));
        let r = f(&mut sp);
        let _ = sp.commit();
        Some(r)
    }

    /// Whether the tree for `root` exists (an index lookup: nothing is attached).
    pub(crate) fn has_space(&self, root: u64) -> bool {
        self.roots.has_born(root)
    }

    /// Make the entry window's maps current: the ONE entry map is the arena's region list, translated (see [`Spaces::map_of`]). Built when the arena's regions changed since it was.
    fn sync_window_map(&mut self) {
        if self.win.window.emap.len() != self.mem_map.len() && !self.win.window.emap.load(&self.mem_map) {
            // F29-MAP: the map is rewritten IN PLACE (a RegionMap preallocated with the window, no allocation, at most MAX_MEM_REGIONS steps); a region list past its room is refused and counted
            self.win.refusals = self.win.refusals.saturating_add(1);
        }
    }

    /// A tree is being born: the kernel's own, one a charged path declared first (`charge_root`), or -- nobody declared it -- a LEGACY-BORN one. Its root table frame was provided to the window first (staged); a root
    /// nobody staged is INERT: the window holds no root table for it, so every read of it is refused (it is still an entry, so its existence is unchanged from before the window was shared).
    fn birth(&mut self, root: u64) -> bool {
        if !self.roots.declare_if_absent(root, if root == KERNEL_ASPACE_ROOT { SpaceBirth::Kernel } else { SpaceBirth::Legacy }) {
            return false;
        }
        // F28d M3: the root table of a tree is a table page of that tree: the owner column learns it when the tree is born (a legacy tree's root table frame is its recorded arena frame)
        let rf = self.roots.take_pending(root).unwrap_or(root);
        self.frame_tab.set_table_owner(rf, root);
        self.sync_window_map();
        let _ = self.roots.set_born(root, rf);
        // the record is made in the root table's sidecar (a tree whose window holds no root table attaches POISONED and writes nothing)
        let mut sp = Space::attach_new(rf, crate::spaceview::KView::new(&mut self.win.window, &mut self.frame_tab));
        let _ = sp.commit();
        true
    }

    /// F28d M3: the frames `frames` were handed to the space `root` as page-table pages (its supply): the owner column learns it.
    pub(crate) fn note_table_frames(&mut self, root: u64, frames: &[u64]) {
        for &f in frames {
            self.frame_tab.set_table_owner(f, root);
        }
    }

    /// The model-to-real address map a charged tree's frames are stored through: `(model base address, real base address, bytes)` per real region (EMPTY for the model arena, where the two are the same
    /// number). The arena is laid end to end from `FRAME_ARENA_BASE`; this is the inverse of [`Spaces::real_phys`].
    fn map_of(mem_map: &[(u64, u64, u64)]) -> alloc::vec::Vec<(u64, u64, u64)> {
        mem_map.iter().map(|&(first, real, frames)| (FRAME_ARENA_BASE.saturating_add(first.saturating_mul(FRAME_SIZE)), real, frames.saturating_mul(FRAME_SIZE))).collect()
    }

    /// **Stage the root table of a tree whose root table is the frame `root`** (the tree is born by the next `space_mut(root)`). `false` when the emulation's bound is reached or the window does not cover
    /// the pair: nothing was staged. The window is asked FIRST, so a refused pair changes nothing.
    pub(crate) fn stage_root(&mut self, root: u64, sidecar: u64) -> bool {
        if self.table_emu_frames >= crate::tablemem::TABLE_EMU_FRAMES {
            return false;
        }
        let side = if crate::tablemem::BUG_SIDECAR_DROPPED { root } else { sidecar };
        if !self.probe_covers(root, side) {
            self.win.refusals = self.win.refusals.saturating_add(1);
            return false;
        }
        // a root is staged once, before its tree exists: a second staging is refused BEFORE anything is provided
        if self.roots.has_pending(root) || self.roots.has_born(root) || !self.roots.has_room_for(root) {
            return false;
        }
        if !synthyrion_vmm::TableMem::provide(&mut crate::spaceview::KView::new(&mut self.win.window, &mut self.frame_tab), root, side) {
            // UNREACHABLE after `probe_covers` said yes for the same pair: `provide` and `can_provide` are the same predicate in every implementation (tests/gate_vspace_tables.rs
            // `a_pair_the_probe_accepts_is_always_staged`, over the pair set and the plants). Nothing was provided, nothing is held: the refusal is counted.
            self.win.refusals = self.win.refusals.saturating_add(1);
            return false;
        }
        let _ = self.roots.stage(root, root, false);
        self.table_emu_frames = self.table_emu_frames.saturating_add(1);
        true
    }

    /// Whether the window can take the pair `(table, sidecar)`. With no factory attached (the host emulation) the answer is yes: its only bound is `table_emu_frames`.
    fn probe_covers(&self, table: u64, sidecar: u64) -> bool {
        match self.win.factory {
            Some(_) => synthyrion_vmm::TableMem::can_provide(&self.win.window, table, sidecar),
            None => true,
        }
    }


    /// One frame for a legacy tree's window: the colour pool of `pool_domain` when a colour is assigned (LLC-2), otherwise the shared arena.
    fn alloc_window_frame(&mut self) -> Option<u64> {
        match self.pool_domain {
            Some(d) => self.links.pool_pop(d),
            None => self.alloc_frame(),
        }
    }

    /// Two arena frames at once, or none: a first frame taken before a refusal of the second goes back at once.
    fn alloc_pair(&mut self) -> Option<(u64, u64)> {
        let a = self.alloc_window_frame()?;
        match self.alloc_window_frame() {
            Some(b) => Some((a, b)),
            None => {
                let _ = self.free_frame_now(a);
                None
            }
        }
    }

    /// **LEGACY TREES ON REAL MEMORY LIVE IN THE TABLE WINDOW** (F28d step 4, decision F28D-STEP4-GATE-1 REVISED). A kernel built over REAL memory keeps no address-space table page on its heap, whatever
    /// path made the tree: the legacy sandbox path (a map into a box root nobody charged, or the kernel's own tree, first use) is allowed to make its tree, but the tree is BORN IN THE WINDOW, its root table
    /// frame and sidecar frame drawn from the arena's spare real frames, in SUPPLIED mode: before every map the supply is topped up (a pair per table the map needs, plus one spare for its mapping record),
    /// each pair provided to the window first. Arena frames and window pairs that run out REFUSE (`Err`, counted in `win.legacy_refusals`), never fall back to a heap table. A charged tree (donated
    /// frames) and a model-arena kernel are untouched. The frames are freed with the tree (`dispose_inner`). PLANT `plant_f28d_heap_tree_on_real`: the legacy tree stays legacy-born, as before.
    pub(crate) fn legacy_window_prepare(&mut self, root: u64, virt: u64, pages: u64, spare: usize, data: usize) -> Result<(), ()> {
        if cfg!(feature = "plant_f28d_heap_tree_on_real") || self.roots.birth_of(root) == Some(SpaceBirth::Charged) {
            return Ok(());
        }
        if !self.table_window {
            self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1); // a real-memory kernel with no window never makes a heap table
            return Err(());
        }
        // ALL OR NOTHING: whether the source (the domain's colour pool, or the shared arena) holds every pair this map needs -- the root pair of a tree not made yet, a pair per missing table, the spare for a
        // record -- is asked BEFORE anything is taken, so a refused map leaves the pool, the arena and the tree exactly as they were (a refusal names itself in `legacy_refusals`).
        {
            let birth = !self.roots.has_born(root) && !self.roots.has_pending(root);
            let (tables, have) = match self.edit(root, |sp| (sp.tables_needed_range(virt, pages), sp.table_supply_len().unwrap_or(0))) {
                Some(th) => th,
                None => (synthyrion_vmm::tables_needed_range_in_empty_tree(virt, pages), 0),
            };
            let pairs = tables.saturating_add(spare).saturating_sub(have).saturating_add(usize::from(birth));
            let avail = match self.pool_domain {
                Some(d) => self.links.pool_len(d),
                None => self.pmm.free_count(),
            };
            // `data` frames of the SAME source the map itself is about to take (an anonymous map's pages): counted here too, so a map the source cannot finish is refused before a table pair is taken for it
            if avail < pairs.saturating_mul(2).saturating_add(data) {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                return Err(());
            }
        }
        if !self.roots.has_born(root) && !self.roots.has_pending(root) {
            if !self.roots.has_room_for(root) {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                return Err(());
            }
            let Some((rf, sf)) = self.alloc_pair() else {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                return Err(());
            };
            if !self.probe_covers(rf, sf) || self.table_emu_frames >= crate::tablemem::TABLE_EMU_FRAMES {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                let _ = self.free_frame_now(rf);
                let _ = self.free_frame_now(sf);
                return Err(());
            }
            if !synthyrion_vmm::TableMem::provide(&mut crate::spaceview::KView::new(&mut self.win.window, &mut self.frame_tab), rf, sf) {
                // as `stage_root`: nothing was provided, nothing is held
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                let _ = self.free_frame_now(rf);
                let _ = self.free_frame_now(sf);
                return Err(());
            }
            // BYROOT-1: the root pair is recorded in the root table frame's own link record (no kernel list of sidecar frames): the tree's teardown reads it from there
            let _ = synthyrion_vmm::record_table_side(&mut crate::spaceview::KView::new(&mut self.win.window, &mut self.frame_tab), rf, sf);
            // the tree is born by `space_mut`, the ONE birth site: the root table frame is `rf` (not the root number)
            let _ = self.roots.stage(root, rf, true);
            self.table_emu_frames = self.table_emu_frames.saturating_add(1);
            // the tree is born now (room for the root was checked above and the root is staged: a refusal here is a root the table could not take, refused like every other step of this prepare)
            if self.ensure_tree(root).is_err() {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                return Err(());
            }
        }
        // SUPPLIED mode, topped up: a table pair for every table this map needs, plus `spare` frames for the records the map would otherwise draw a record frame for (0 when the tree already has room)
        let need = match self.edit(root, |sp| {
            sp.use_table_supply();
            sp.tables_needed_range(virt, pages).saturating_add(spare)
        }) {
            Some(n) => n,
            None => return Err(()),
        };
        while self.edit(root, |s| s.table_supply_len()).flatten().unwrap_or(0) < need {
            let Some((t, s)) = self.alloc_pair() else {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                return Err(());
            };
            let ok = self.table_emu_frames < crate::tablemem::TABLE_EMU_FRAMES && self.probe_covers(t, s) && self.edit(root, |sp| sp.provide_table_frame(t, s)).unwrap_or(false);
            if !ok {
                self.win.legacy_refusals = self.win.legacy_refusals.saturating_add(1);
                let _ = self.free_frame_now(t);
                let _ = self.free_frame_now(s);
                return Err(());
            }
            let _ = self.edit(root, |sp| sp.add_table_frames(&[t]));
            // PLANT `plant_legacy_table_owner_dropped`: the owner column is not told of the legacy tree's table frame (the chain says it is a table, the column says nobody holds it)
            #[cfg(not(feature = "plant_legacy_table_owner_dropped"))]
            self.note_table_frames(root, &[t]);
            self.table_emu_frames = self.table_emu_frames.saturating_add(1);
        }
        Ok(())
    }
    /// Test hook (fault_injection): what the probe says about the pair, and what staging the pair (as a fresh root) then does. They must agree.
    #[cfg(feature = "fault_injection")]
    pub fn probe_and_stage(&mut self, root: u64, sidecar: u64) -> (bool, bool) {
        let probe = self.probe_covers(root, sidecar);
        (probe, self.stage_root(root, sidecar))
    }

    /// Make the ONE window when the factory is attached: a handle the factory makes once, over the arena's regions (a window already made is left as it is).
    pub(crate) fn make_window(&mut self) {
        if let Some(f) = self.win.factory {
            // the window made at construction (an empty host emulation) is leaked, never dropped (a destructor may panic: the census refuses it); it holds no frame and is replaced once, when the factory is attached
            let old = core::mem::replace(&mut self.win.window, crate::tablemem::KWindow::new(f(0), Self::map_of(&self.mem_map)));
            core::mem::forget(old);
        }
        self.sync_window_map();
    }

    /// Whether the window can take the pair `(table, sidecar)` (asked BEFORE anything is carved); a refusal is counted.
    pub(crate) fn window_covers(&mut self, table: u64, sidecar: u64) -> bool {
        if crate::tablemem::BUG_NO_COVERS {
            return true;
        }
        let ok = self.probe_covers(table, sidecar);
        if !ok {
            self.win.refusals = self.win.refusals.saturating_add(1);
        }
        ok
    }

    /// Whether the emulation can take `n` more table frames.
    pub(crate) fn table_emu_room(&self, n: usize) -> bool {
        self.table_emu_frames.saturating_add(n) <= crate::tablemem::TABLE_EMU_FRAMES
    }

    /// **Declare that the tree for `root` is charged**: its root table is a frame the caller retyped out of an untyped (rows 142 / `boot_give_space`). Called BEFORE the tree is created.
    /// PLANT (`plant_space_heap_born`): the declaration is dropped, so the tree is recorded as legacy-born and the census convicts it.
    /// `false` when the root table has no room for another root (nothing declared): the caller refuses; both callers ask `roots.has_room_for` BEFORE they change anything, so this is the same answer asked again.
    pub(crate) fn charge_root(&mut self, root: u64) -> bool {
        #[cfg(not(feature = "plant_space_heap_born"))]
        return self.roots.declare(root, SpaceBirth::Charged);
        #[cfg(feature = "plant_space_heap_born")]
        {
            let _ = root;
            true
        }
    }

    /// The tree for `root` for a READER (`&self`): attached without writing; the caller returns [`SpaceRoGuard::health`] beside its result.
    pub(crate) fn space(&self, root: u64) -> Option<SpaceRoGuard<'_>> {
        let rf = self.roots.born_rf(root)?;
        Some(synthyrion_vmm::RoView::attach(rf, crate::spaceview::KView::ro(&self.win.window, &self.frame_tab)))
    }

    /// Take one physical frame, or `None` when the arena is exhausted. **`None` is a real outcome that
    /// callers must handle** — the bump source this replaced could not fail, which is exactly why no
    /// test ever exercised an out-of-memory `MapMemory`.
    pub(crate) fn alloc_frame(&mut self) -> Option<u64> {
        self.pmm.alloc().map(|f| FRAME_ARENA_BASE.saturating_add(f.addr()))
    }

    /// TIME-PROT-1 (u2c): a dead domain's pool goes back to the shared allocator (frames scrubbed, ownership forgotten, so they may be donated or allocated afresh). Returns how many.
    /// PLANT (`plant_colour_teardown_leak`): the pool stays reserved forever.
    pub(crate) fn return_pool(&mut self, domain: u64) -> usize {
        if cfg!(feature = "plant_colour_teardown_leak") {
            return 0;
        }
        let mut n = 0usize;
        // a counted drain: the pool holds at most the frames the arena has, and each pop takes one off (MAX_COLOUR_POOL donated plus the table frames a space returned)
        while let Some(f) = self.links.pool_pop(domain) {
            self.return_frame(f);
            n = n.saturating_add(1);
        }
        self.links.pool_forget(domain);
        n
    }

    /// Give a frame that left (or never entered) a pool back to the shared allocator: its owner forgotten, its words scrubbed, the allocator told (the three steps `return_pool` does for every frame it pops).
    fn return_frame(&mut self, f: u64) {
        self.links.clear_owner(f);
        self.frame_tab.word_clear(f);
        self.untake(f);
    }

    /// Push `f` on `domain`'s pool when the pool store can serve it, else FAIL CLOSED (R7c): the frame goes straight back to the allocator, so a refused record never leaks the frame. A frame the pool refuses for
    /// being on a list already (a double push) is left where it is, as before: it is not ours to free again.
    pub(crate) fn pool_push_or_return(&mut self, domain: u64, f: u64) {
        if self.links.pool_has_room(domain) {
            let _ = self.links.pool_push(domain, f);
        } else if !cfg!(feature = "plant_pool_refusal_leaks") {
            // PLANT `plant_pool_refusal_leaks`: a refused record loses the frame (neither pooled nor returned): the fail-closed test is then RED
            self.return_frame(f);
        }
    }

    /// TIME-PROT-1 (u2a): take the specific frame `phys` out of the shared allocator (`false` if it is not a free arena frame).
    pub(crate) fn take_specific(&mut self, phys: u64) -> bool {
        let Some(off) = phys.checked_sub(FRAME_ARENA_BASE) else { return false };
        if phys % FRAME_SIZE != 0 {
            return false;
        }
        self.pmm.reserve(synthyrion_pmm::Frame((off / FRAME_SIZE) as usize), 1) == 1
    }

    /// Give a frame taken by [`Spaces::take_specific`] back to the shared allocator (undo of a refused donation).
    pub(crate) fn untake(&mut self, phys: u64) {
        if let Some(off) = phys.checked_sub(FRAME_ARENA_BASE) {
            let _ = self.pmm.free(synthyrion_pmm::Frame((off / FRAME_SIZE) as usize));
        }
    }

    /// Return a physical address to the allocator, **scrubbing its contents**. Returns whether a frame
    /// was actually reclaimed.
    ///
    /// An address outside the arena reclaims nothing and says so, rather than wrapping into a valid
    /// frame number: `checked_sub` refuses a below-base address instead of underflowing, and
    /// `synthyrion_pmm::FrameAllocator::free` already refuses an out-of-range or already-free frame. A "free"
    /// that reported success for an address it did not own would make the reclaim count meaningless —
    /// the same shape as the `Ok(0)` stub this crate has already been caught by twice.
    ///
    /// # Why the scrub is on FREE and not on ALLOC
    ///
    /// Both would make a fresh holder read zeroes, and scrubbing on alloc is the cheaper of the two.
    /// The scrub is here anyway, because the two differ in what is true **while the frame sits in the
    /// free pool**: scrub-on-alloc leaves the dead box's bytes resident in reclaimed memory until
    /// something happens to take that frame, and a frame that is never reissued keeps them for the rest
    /// of the boot. R-3 says the sandbox is disposable, and "disposed" cannot mean "its contents are
    /// still there, and will be cleared later if anyone happens to want the frame". Scrubbing on free
    /// makes the teardown the moment the data stops existing, which is what the claim says.
    ///
    /// The scrub happens **only when the frame is genuinely reclaimed** — `pmm.free` is the `if`
    /// condition, so it runs first and the scrub is reached only on its `true` branch. Clearing the
    /// contents of a frame this kernel does not own would be reaching into somebody else's memory to
    /// prove a point about our own.
    ///
    /// F23 U5: with SMP on, a genuinely freed frame is HELD (taken back out of the pool it went to) until the shootdown of the open epoch completes; freeing a held frame again is a
    /// refused double free. Planted fault `plant_shoot_hold_off` (no hold).
    pub(crate) fn free_frame(&mut self, phys: u64) -> bool {
        if let Some(epoch) = self.hold.epoch {
            let base = phys - (phys % FRAME_SIZE);
            if self.links.is_held(base) {
                return false;
            }
            // HEAP-UC unit 1: the freed frame goes straight to the hold queue; it is never put on a pool or in the allocator first and taken back out (that took a scan of the pool)
            return self.free_frame_to(phys, Some(epoch));
        }
        self.free_frame_now(phys)
    }

    fn free_frame_now(&mut self, phys: u64) -> bool {
        self.free_frame_to(phys, None)
    }

    /// Free the frame at `phys` into the pool of its colour domain or the allocator (`hold` is `None`), or into the hold queue under `epoch` (`hold` is `Some`): validated and scrubbed either way.
    fn free_frame_to(&mut self, phys: u64, hold: Option<u64>) -> bool {
        let Some(off) = phys.checked_sub(FRAME_ARENA_BASE) else { return false };
        let base = phys - (phys % FRAME_SIZE);
        // TIME-PROT-1 (u2a): a donated frame goes back to ITS domain's pool (scrubbed), never to the shared pool, so it cannot change colour owner without a new donation.
        // PLANT (`plant_colour_free_shared`): it is freed to the shared pool and can be reissued to any domain.
        if !cfg!(feature = "plant_colour_free_shared") {
            // an owner whose pool record is gone (its domain was torn down) hands the frame back to the allocator: the hold and release paths never create a record, which would allocate
            if let Some(dom) = self.links.owner(base).filter(|d| self.links.has_pool(*d)) {
                // a frame already on the pool is refused, as the allocator refuses a double free (one state read: it was a scan of the pool). PLANT `plant_uc2_pool_double_free`: not asked
                if !cfg!(feature = "plant_uc2_pool_double_free") && self.links.in_pool(base) {
                    return false;
                }
                self.frame_tab.word_clear(base);
                return match hold {
                    Some(epoch) => self.links.hold_push(base, epoch, true),
                    None => self.links.pool_push_existing(dom, base),
                };
            }
            self.links.clear_owner(base);
        }
        if self.pmm.free(synthyrion_pmm::Frame((off / FRAME_SIZE) as usize)) {
            self.frame_tab.word_clear(base);
            if let Some(epoch) = hold {
                // kept back out of the allocator until the shootdown completes (the allocator validated the free above)
                let _ = self.pmm.reserve(synthyrion_pmm::Frame((off / FRAME_SIZE) as usize), 1);
                return self.links.hold_push(base, epoch, true);
            }
            true
        } else {
            false
        }
    }

    /// Record one more PTE pointing at `phys`. Called at every PTE install over an arena frame —
    /// both the anonymous path (which takes the frame from the allocator) and the share-attach path
    /// (which points a second tree at a frame the owner's tree already holds).
    pub(crate) fn note_ref(&mut self, phys: u64) {
        self.frame_tab.inc_ref(phys);
    }

    /// **A PTE pointing at `phys` was torn down — free the frame ONLY if it was the last one.**
    ///
    /// Returns whether the frame was genuinely reclaimed. `false` therefore means one of two honest
    /// things: references remain (the shared case — the frame lives on under another tree), or the
    /// address was never an issued arena frame. The distinction the callers need — "did the arena
    /// get a frame back" — is exactly what the return value carries, and [`Kernel::frames_in_use`]
    /// is the observable that lets a test hold this to account.
    ///
    /// A `phys` with no entry falls through to [`Spaces::free_frame`] directly, which is the
    /// pre-sharing behaviour: `free_frame` itself refuses anything the allocator did not issue, so
    /// this cannot be used to free foreign memory — the fallback exists so the release path's
    /// correctness rests on the allocator's own range/double-free checks, not on this map alone.
    pub(crate) fn release_frame(&mut self, phys: u64) -> bool {
        match self.frame_tab.refs(phys) {
            n if n > 1 => {
                // plant_f29_frame_ref_not_dropped: the count is not lowered, so the last holder never sees "last"
                if !cfg!(feature = "plant_f29_frame_ref_not_dropped") {
                    self.frame_tab.dec_ref(phys);
                }
                false
            }
            1 => {
                self.frame_tab.clear_refs(phys);
                self.free_frame(phys)
            }
            _ => self.free_frame(phys),
        }
    }
}


// The mapping half of the syscall surface. A second `impl Kernel` block: same type, different
// question, and the question is what the file boundary is drawn on.
impl Kernel {
    /// **REAP EVERY TASK BOUND TO `root`** — the box is dead, so the subjects it hosted are too.
    /// Returns how many task rows were removed.
    ///
    /// # Why this is `microkernel`'s job and not `synthyrion_proc`'s
    ///
    /// The previous pass logged this as belonging to `synthyrion_proc`/`synthyrion_task` "to avoid two owners on
    /// the task table", and left `D-8` recording the consequence: a placed task outlived its box, still
    /// carried the dead root, and could map again to re-materialise an empty tree. Re-read before
    /// acting on that note, and **the table in question is this kernel's own** (`Kernel::tasks`), not
    /// `synthyrion_task::TaskTable` and not `synthyrion_proc::ProcTable`. Those two have their own lifecycles which
    /// this does not touch. There is exactly one owner of `Kernel::tasks`, and it is `Kernel`, so the
    /// concern that deferred the work does not apply to the rows actually left behind.
    ///
    /// # Why keying on the root is sound
    ///
    /// `aspace_root` is written only by [`place`](Self::place) from a `Placement`, and a `Placement`
    /// carries the root of the box that minted it. So "this task's root equals the dead box's root"
    /// means "this task was placed in that box". Roots are never recycled — `Sandboxer::fresh_root`
    /// only bumps upward, which `D-6` proves — so a root cannot name a *later* box and sweep a live
    /// subject away with a dead one.
    ///
    /// Root `0` is excluded explicitly. `0` is the "no address space" state a parked task is held in,
    /// and it is also what an unconfined task carries; a disposal can never name it (`Disposal` comes
    /// from a real box, whose root is `>= 0x1_0000`), but a guard that depends on a value being
    /// unreachable is a guard that stops working when the value becomes reachable. `F-13` proves a
    /// parked task survives every disposal.
    pub(crate) fn reap_tasks_of(&mut self, root: u64) -> usize {
        if root == 0 || root == KERNEL_ASPACE_ROOT {
            return 0;
        }
        // TASKSIDE-INDEX-1 unit B: an ORDERED PASS by cursor (no `Vec` of the doomed ids): one bounded search per row (`first_from`), the cursor is the last id plus one, so a row that
        // `retire_task` removes is never visited again. At most `MAX_TASKS` rows exist, so at most `MAX_TASKS` steps.
        let mut reaped = 0usize;
        let mut cur = 0u64;
        for _ in 0..crate::MAX_TASKS {
            let Some((id, row)) = self.tasks.first_from(cur) else { break };
            if row.core(&self.spaces.obj_ram).aspace_root == root {
                // BOUNCE, NEVER DROP (lane KERNEL-NEXT): a disposed box's tasks return their undelivered messages; and
                // (KERNEL-IPC) their calls, reply rights and fault registrations are settled -- all in `retire_task`.
                // R13 (REAP-DRAIN-ONCE-1): the fixed-cost retire of this one task; the callers its death strands are queued and drained ONCE after the loop
                self.retire_one(id);
                reaped = reaped.saturating_add(1);
            }
            let Some(next) = id.checked_add(1) else { break };
            cur = next;
        }
        // PLANT `plant_reap_skips_drain`: the one drain after the loop is skipped (the callers the box stranded outside it stay queued)
        if !cfg!(feature = "plant_reap_skips_drain") {
            self.drain_doomed();
        }
        reaped
    }

    /// Validate `(virt, len)` as a mappable, currently-free range in `root`'s tree. Returns the page
    /// count, or the refusal the caller must return. Shared by the anonymous and attach paths so the
    /// two cannot drift: an attach that skipped the overlap query would let a share overwrite pages
    /// the recipient's box already holds, and a divergent copy of these checks is how that happens.
    ///
    /// Verification only — writes nothing, allocates nothing. `Denied` for an overlap (the page is
    /// someone's), `Invalid` for a malformed range (the page is nobody's).
    pub(crate) fn check_free_range(&mut self, root: u64, virt: u64, len: u64, data_from_source: bool) -> Result<u64, SysResult> {
        if len == 0 || !len.is_multiple_of(synthyrion_vmm::PAGE_SIZE) {
            return Err(SysResult::Invalid);
        }
        let pages = len / synthyrion_vmm::PAGE_SIZE;
        // A request is at most MAX_MAP_PAGES pages: the loop below and the frame reservation are O(pages), and `len` comes from ring 3 (a 2^40-page request would otherwise
        // be a ring-0 denial of service and an allocation the kernel cannot satisfy).
        if pages > MAX_MAP_PAGES {
            return Err(SysResult::Invalid);
        }
        // The end must not wrap: a wrapped end is precisely what would let an overlapping
        // region test as disjoint (the `regions_overlap` argument, one level down).
        let Some(end) = virt.checked_add(len) else { return Err(SysResult::Invalid) };
        if !synthyrion_vmm::is_canonical(virt) || (end != 0 && !synthyrion_vmm::is_canonical(end - 1)) {
            return Err(SysResult::Invalid);
        }
        if virt & (synthyrion_vmm::PAGE_SIZE - 1) != 0 {
            return Err(SysResult::Invalid);
        }
        // **OVERLAP IS A QUERY AGAINST THE REAL PAGE TABLE, NOT A PER-TASK LIST.** The tree is
        // per-ROOT, so any page already present in this space refuses the request, whichever task
        // installed it.
        // F28d step 4: on a real-memory kernel the tree this range needs is born / topped up IN THE TABLE WINDOW first (arena frames); a refusal is named (`WouldBlock`, counted), never a heap table
        let spare = usize::from(!self.map_rec_room_for(root, 1)); // a spare supply frame only when the map would otherwise draw a record frame (1 record)
        self.spaces.pool_domain = self.window_pool_domain(root);
        if self.spaces.legacy_window_prepare(root, virt, pages, spare, if data_from_source { usize::try_from(pages).unwrap_or(usize::MAX) } else { 0 }).is_err() {
            // a coloured domain's pool that cannot cover the tree is the closed-world refusal the anonymous frames already give (`Invalid`); the shared arena running out is `WouldBlock`
            return Err(if self.spaces.pool_domain.is_some() { SysResult::Invalid } else { SysResult::WouldBlock });
        }
        let Some(taken) = self.spaces.edit(root, |space| {
            for p in 0..pages {
                let v = virt.saturating_add(p.saturating_mul(synthyrion_vmm::PAGE_SIZE));
                if space.translate(v).is_some() {
                    return true;
                }
            }
            false
        }) else {
            return Err(SysResult::WouldBlock); // no tree to map into (the prepare above made it): refused, nothing stored
        };
        if taken {
            return Err(SysResult::Denied);
        }
        Ok(pages)
    }

    /// `MapMemory` mode [`MAP_MODE_ANON`] — fresh private frames. The pre-sharing behaviour, unchanged
    /// except that every installed frame is now reference-counted (at 1) so the release paths treat
    /// private and shared frames identically.
    pub(crate) fn map_anonymous(&mut self, caller: u64, root: u64, virt: u64, len: u64) -> SysResult {
        // Sealed (F6/F7-d): every frame comes from a region the caller names (`map_anonymous_from`); this path takes frames from the allocator with nothing charged, so it is closed.
        if self.creation_sealed() {
            return SysResult::Denied;
        }
        // **MAPANON-SCRATCH-1 (R9): the frames of the call live in a list the kernel reserved ONCE, not in a per-call `Vec`.** The scratch is the disposal's first list (`Spaces.dispose`: four `FrameList`s of capacity
        // `frame_list_capacity(frames)`, `min(MEM_MAX_FRAMES, arena frames)`, so no new capacity and no new bytes), TAKEN here and put back HERE, once, after the one call, whatever it returns, exactly as `dispose_inner`
        // does (both are `&mut self` calls of ONE kernel; ACROSS CORES they are serialised by the node's BIG KERNEL LOCK, `synthyrion_smp::lock::TicketLock`, under which the k cores of a node run the one kernel (`boot_uefi/src/mk.rs`; plant `mk_plant_node_nolock` removes it), and within the lock the `Option` is `None` while a call holds it, so a nested use is REFUSED, not shared). It carries nothing between calls:
        // it is emptied before the put-back on every exit, and a disposal clears it on entry and at its own put-back. A scratch found TAKEN or not empty is a fault, refused before any state change.
        let mut taken = core::mem::ManuallyDrop::new(self.spaces.dispose.take());
        let Some(sc) = taken.as_mut() else {
            self.obj_fault();
            return SysResult::Invalid;
        };
        if !sc.leaves.as_slice().is_empty() {
            sc.leaves.clear();
            self.obj_fault();
        }
        let r = match self.check_free_range(root, virt, len, true) {
            Ok(pages) => self.map_anonymous_with(caller, root, virt, pages, len, &mut sc.leaves),
            Err(refusal) => refusal,
        };
        sc.leaves.clear();
        // PLANT `plant_map_putback_skipped`: the scratch is not put back (the next disposal or map finds it TAKEN and refuses, fail closed)
        #[cfg(not(feature = "plant_map_putback_skipped"))]
        core::mem::forget(core::mem::replace(&mut self.spaces.dispose, core::mem::ManuallyDrop::into_inner(taken)));
        r
    }

    /// Hand every frame of `frames` back to the allocator (no PTE was written, so no reference exists) and empty the list: a counted pass over at most `MAX_MAP_PAGES` entries (a map call lists at most that many).
    fn map_anon_release(&mut self, frames: &mut crate::framelist::FrameList) {
        // PLANT `plant_map_unwind_one_short`: the pass stops one frame early (the last frame of an unwound call is leaked)
        let stop = if cfg!(feature = "plant_map_unwind_one_short") { frames.as_slice().len().saturating_sub(1) } else { frames.as_slice().len() };
        for i in 0..MAX_MAP_PAGES {
            let at = usize::try_from(i).unwrap_or(usize::MAX);
            if at >= stop {
                break;
            }
            let Some(&f) = frames.as_slice().get(at) else { break };
            self.spaces.free_frame(f);
        }
        frames.clear();
    }

    /// The body of [`Kernel::map_anonymous`] over the borrowed list: all-or-nothing as before (frames reserved BEFORE any PTE is written, every frame goes back on any refusal). `pages` is at most `MAX_MAP_PAGES`
    /// (`check_free_range` refused more); a count above the list's capacity cannot be served by the arena either, so it is refused here, before anything is taken.
    fn map_anonymous_with(&mut self, caller: u64, root: u64, virt: u64, pages: u64, len: u64, frames: &mut crate::framelist::FrameList) -> SysResult {
        if usize::try_from(pages).map_or(true, |p| p > frames.cap()) || pages > MAX_MAP_PAGES {
            return SysResult::Invalid; // `pages > MAX_MAP_PAGES`: the table-count row (3 regions) covers a span of at most MAX_MAP_PAGES pages (check_free_range refuses more before this; the guard is kept here so the row does not depend on the caller)
        }
        for i in 0..MAX_MAP_PAGES {
            if i >= pages {
                break;
            }
            match self.alloc_domain_frame(root) {
                Some(f) if frames.push(f) => {}
                Some(f) => {
                    // the list is full (cannot be: pages <= its capacity): this frame goes back with the others
                    self.spaces.free_frame(f);
                    self.map_anon_release(frames);
                    return SysResult::Invalid;
                }
                None => {
                    // Unwind: return what was taken (direct `free_frame`, not `release_frame`: no PTE was written, so no ref exists).
                    self.map_anon_release(frames);
                    return SysResult::Invalid;
                }
            }
        }
        // LLC-2: a coloured domain's page tables come from its own colours: reserved AFTER the data frames and BEFORE any PTE is written; when the pool cannot cover them the data frames go straight back (all or nothing)
        if !self.reserve_tables_with(root, virt, pages, 1, 1) {
            self.map_anon_release(frames);
            return SysResult::Invalid;
        }
        // HEAP-UC 2a: the task's region record (a record in the mapper's frames, no heap Vec); refused here, with the data frames still unplaced, the frames go straight back and no PTE was written
        if !self.region_add(caller, root, virt, len) {
            self.map_anon_release(frames);
            return SysResult::Invalid;
        }
        for p in 0..MAX_MAP_PAGES {
            let at = usize::try_from(p).unwrap_or(usize::MAX);
            let Some(&frame) = frames.as_slice().get(at) else { break };
            let v = virt.saturating_add(p.saturating_mul(synthyrion_vmm::PAGE_SIZE));
            // W^X: a mapped data page is writable and NEVER executable. `synthyrion_vmm::is_executable` is the paired query a caller uses to assert it.
            let flags = synthyrion_vmm::PRESENT | synthyrion_vmm::WRITABLE | synthyrion_vmm::USER | synthyrion_vmm::NO_EXECUTE;
            if !matches!(self.spaces.edit(root, |sp| sp.map(v, frame, flags)), Some(Ok(_))) {
                let _ = self.region_remove(caller, virt); // HEAP-UC 2a: the region record goes with the failed install
                // Unreachable given the canonicality/alignment checks above, but a silent discard of a `Result` here is exactly the shape that hid the old stub.
                return SysResult::Invalid;
            }
            self.spaces.note_ref(frame);
        }
        SysResult::Ok(virt)
    }

    /// `MapMemory` mode [`MAP_MODE_SHARE_PUBLISH`] — lodge a [`Share`] over the caller's existing
    /// mapping `(virt, len)`, addressed to exactly `peer`. Returns `Ok(share_id)`.
    ///
    /// The caller must hold PRECISELY this mapping — the same exact-entry lookup `Unmap` uses, so
    /// "publish half of a mapping" and "publish a region you never mapped" are both `Invalid`. The
    /// peer must exist now (a share addressed to nobody is junk the table would carry forever), and
    /// `peer == caller` is refused: a task sharing with itself is the tree it already has.
    pub(crate) fn share_publish(&mut self, caller: u64, root: u64, virt: u64, len: u64, peer: u64) -> SysResult {
        if !self.region_has_exact(caller, virt, len) {
            return SysResult::Invalid;
        }
        if peer == caller || !self.tasks.contains_key(&peer) {
            return SysResult::Invalid;
        }
        // a task id is never 0, so this cannot refuse a real peer; it is what the `NonZeroU64` field needs
        let Some(peer_nz) = core::num::NonZeroU64::new(peer) else { return SysResult::Invalid };
        // **NO RE-SHARE WITHOUT THE OWNER'S CONSENT** (KM6-D1). A region this tree holds through the share
        // door is someone else's memory; the share that brought it here carried no right to pass it on.
        // `Denied`: the mapping is real, the authority to publish it is not.
        if self.region_is_imported(caller, virt) {
            return SysResult::Denied;
        }
        if self.shares.len() >= crate::MAX_SHARES {
            self.lim.refused(crate::Limit::Shares);
            return SysResult::WouldBlock;
        }
        let id = self.next_share;
        self.next_share = self.next_share.saturating_add(1);
        // Cannot be Full (the length check above refused first), but the refusal is named, not unwrapped.
        if self.shares.insert(&mut self.spaces.obj_ram, id, Share { owner_root: root, owner_virt: virt, len, peer: peer_nz }).is_err() {
            self.lim.refused(crate::Limit::Shares);
            return SysResult::WouldBlock;
        }
        SysResult::Ok(id)
    }

    /// `MapMemory` mode [`MAP_MODE_SHARE_ATTACH`] — the named peer maps the published region into its
    /// OWN tree at `virt`, page for page onto the owner's physical frames. Consumes the share.
    ///
    /// # The claim check is walked LIVE, never replayed from a record
    ///
    /// The share stores where the region is; the frames come from translating the owner's tree AT
    /// ATTACH TIME. If the owner unmapped the region (or its box died) between publish and attach,
    /// the walk finds an absent page and the attach is `Invalid` — **and the share is removed**, so a
    /// dead claim check cannot sit in the table and later be replayed against whatever different
    /// frames the owner happens to map at that address next. A recorded frame list would have exactly
    /// that replay defect, plus the shadow-list drift `leaf_frames` exists to avoid.
    ///
    /// # Why a same-root attach is refused
    ///
    /// Tasks in one box share one tree — within a root, sharing already exists and needs no syscall.
    /// Allowing it would also alias one frame at two virtual addresses *inside one tree*, and
    /// teardown accounting is one release per `leaf_frames` entry, which is deduplicated — the alias
    /// would leak its frame on disposal. Refusing the call keeps "one PTE per (tree, frame) pair" an
    /// invariant instead of a hope.
    pub(crate) fn share_attach(&mut self, caller: u64, root: u64, virt: u64, len: u64, share_id: u64) -> SysResult {
        // F29-SYSCALL: the frame lists of the attach are the disposal's reserved scratch lists (a kernel call runs alone: an attach and a disposal never overlap), so the attach allocates nothing: `drained` holds the
        // owner's frames, `leaves` the frames this tree already holds. Taken out and put back on EVERY path (the wrapper), emptied before and after.
        // the lists are held in a ManuallyDrop and put back with `forget(replace(..))`: this function never DROPS them (a destructor on any path is census rule R2, as `dispose_inner`)
        let mut taken = core::mem::ManuallyDrop::new(self.spaces.dispose.take());
        let Some(sc) = taken.as_mut() else { return SysResult::WouldBlock };
        sc.clear();
        let r = self.share_attach_with(caller, root, virt, len, share_id, sc);
        sc.clear();
        core::mem::forget(core::mem::replace(&mut self.spaces.dispose, core::mem::ManuallyDrop::into_inner(taken)));
        r
    }

    fn share_attach_with(&mut self, caller: u64, root: u64, virt: u64, len: u64, share_id: u64, sc: &mut crate::framelist::DisposeScratch) -> SysResult {
        let Some(share) = self.shares.get(&self.spaces.obj_ram, share_id) else { return SysResult::Invalid };
        // **THE CONSENT GATE.** Only the task the publisher NAMED may attach. `Denied`, not
        // `Invalid`: the share exists, the caller's authority over it does not.
        if caller != share.peer.get() {
            return SysResult::Denied;
        }
        if root == share.owner_root || len != share.len {
            return SysResult::Invalid;
        }
        // **KERNEL/USER DISJOINTNESS AT THE SHARE DOOR** (KERNEL-MATH-2, C6 refinement, 2026-10-09).
        // Sharing is box-to-box: the kernel's own tree (`KERNEL_ASPACE_ROOT`, where unconfined tasks map)
        // never co-holds a frame with a box. MEASURED before this line existed, by the refinement sweep
        // `synthyrion_kmath::sep` against the model V-543 proves: an unconfined task mapped, published naming a
        // boxed task, and the boxed task's attach returned `Ok` -- one frame in the kernel's tree AND the
        // box's, so the box could read and write kernel memory; the mirror case (a box publishes naming an
        // unconfined task, which attaches) put a box's frame in the kernel's tree. A share may still be
        // ADDRESSED to anyone (S-9, S-10: the offer is lodged, enforcement is here, at the one call that
        // installs a PTE); `Denied`, because the share is real and the authority to cross is not.
        if root == KERNEL_ASPACE_ROOT || share.owner_root == KERNEL_ASPACE_ROOT {
            return SysResult::Denied;
        }
        let pages = match self.check_free_range(root, virt, len, false) {
            Ok(p) => p,
            Err(refusal) => return refusal,
        };
        // Walk the owner's LIVE tree. Every page must still be present; the frames used are the
        // frames this walk produced.
        let mut full = false;
        let mut stale = false;
        match self.spaces.space(share.owner_root) {
            None => stale = true,
            Some(owner_space) => {
                for p in 0..pages {
                    let v = share.owner_virt.saturating_add(p.saturating_mul(synthyrion_vmm::PAGE_SIZE));
                    match owner_space.translate(v) {
                        Some((phys, _)) => {
                            if !sc.drained.push(phys) {
                                full = true; // a list shorter than the pages (a kernel smaller than the request): refused, nothing installed
                                break;
                            }
                        }
                        None => {
                            stale = true;
                            break;
                        }
                    }
                }
            }
        }
        if full {
            return SysResult::Invalid;
        }
        if stale {
            self.shares.remove(&mut self.spaces.obj_ram, share_id);
            return SysResult::Invalid;
        }
        // **ONE WINDOW PER TREE THROUGH THE SHARE DOOR TOO** (KERNEL-MATH-2, C6 refinement, 2026-10-09).
        // `map_file` already refuses a frame this tree holds (F-9: "the share door and the file door must
        // agree about the invariant"); the share door did not. MEASURED by `synthyrion_kmath::sep`: an owner
        // published one region twice naming the same peer, the peer attached both, and one frame sat at two
        // addresses in one tree with reference count 3 over 2 trees -- `dispose` releases once per
        // DEDUPLICATED `leaf_frames` entry, so that frame could never return to the arena (a leak, and the
        // premise `dispose` states -- "attach never aliases a frame within one tree" -- false). Refused
        // before anything is installed; the share is not consumed, exactly as the other refusals above.
        // F29-SYSCALL: the frames this tree holds, ascending, into the scratch list (a walk that does not fit is refused: nothing is installed)
        if let Some(tree) = self.spaces.space(root) {
            if !tree.leaf_frames_into(&mut sc.leaves.sink()) {
                return SysResult::Invalid;
            }
        }
        let n = sc.drained.as_slice().len();
        for i in 0..n {
            let Some(&f) = sc.drained.as_slice().get(i) else { continue };
            if sc.leaves.contains_sorted(f) {
                return SysResult::Invalid;
            }
        }
        // **A FILE PAGE NEVER TRAVELS THROUGH THE SHARE DOOR** (lane KERNEL-NEXT, 2026-10-09). A file page's
        // authority is the FILE GRANT, checked by `map_file` for every tree that maps it; publishing a
        // file-backed region and attaching it would hand the page to a task the volume never granted --
        // a re-share with no grant behind it (owner ruling: no re-share grant mode). Refused before anything
        // is installed; the share is not consumed.
        for i in 0..n {
            let Some(&f) = sc.drained.as_slice().get(i) else { continue };
            if self.is_file_frame(f) {
                return SysResult::Denied;
            }
        }
        // **AT MOST TWO TREES PER FRAME** (KERNEL-MATH-3, KM6-D3, 2026-10-09). The stated design (this
        // file's `FRAME_SIZE` note: "deliberately present in TWO trees"; V-543's model: one owner and one
        // named peer) is a frame the owner holds ALONE gaining one peer. MEASURED: an owner published one
        // region to B and again to C, both attached, and one frame sat in three trees. Refused while any
        // frame is held by another tree too; the share is NOT consumed, so it attaches once the first peer
        // lets go. `Denied`: the offer is real, the frame is not free to cross again.
        for i in 0..n {
            let Some(&f) = sc.drained.as_slice().get(i) else { continue };
            if self.spaces.frame_tab.refs(f) != 1 {
                return SysResult::Denied;
            }
        }
        // LLC-2: the tables this attach needs come from the attaching domain's colours; nothing is installed or consumed when they cannot be had.
        if !self.reserve_tables_with(root, virt, pages, 1, 1) {
            return SysResult::Invalid;
        }
        // HEAP-UC 2a: the region record first; refused, nothing is installed and the share is not consumed
        if !self.region_add_with(caller, root, virt, len, true) {
            return SysResult::Invalid;
        }
        for p in 0..n {
            let Some(&frame) = sc.drained.as_slice().get(p) else { continue };
            let v = virt.saturating_add((p as u64).saturating_mul(synthyrion_vmm::PAGE_SIZE));
            // Same W^X flags as the anonymous path: shared data pages are writable, never executable.
            let flags = synthyrion_vmm::PRESENT | synthyrion_vmm::WRITABLE | synthyrion_vmm::USER | synthyrion_vmm::NO_EXECUTE;
            if !matches!(self.spaces.edit(root, |sp| sp.map(v, frame, flags)), Some(Ok(_))) {
                let _ = self.region_remove(caller, virt); // HEAP-UC 2a: the region record goes with the failed install
                return SysResult::Invalid;
            }
            self.spaces.note_ref(frame);
        }
        // Consumed: one publish, one attach. A second window onto the same region is a second
        // publish — cheap, and it keeps every share single-use so a granted attach cannot be
        // replayed by the same peer at a growing set of addresses.
        self.shares.remove(&mut self.spaces.obj_ram, share_id);
        // Held through the share door: no re-share right (KM6-D1): the region's record was born marked (`region_add_with`).
        SysResult::Ok(virt)
    }

    /// **A REGION'S SHARE STATE DIES WITH THE REGION** (KERNEL-MATH-3, KM6-D2, 2026-10-09). Called by
    /// `Unmap` for the region `(root, virt)` it tears down: every open share published over it is removed,
    /// and its imported mark (KM6-D1) is cleared. `share_attach` walks the owner's tree LIVE and drops a
    /// share whose pages are ABSENT -- but a region unmapped and then re-mapped at the same address is
    /// PRESENT again with different frames, so an old offer would hand the peer memory the owner never
    /// published. MEASURED: B published its page to C, unmapped it, attached A's page at the same address,
    /// and C's attach of the old offer returned A's frame -- a re-share laundered through a stale offer.
    pub(crate) fn forget_region(&mut self, root: u64, virt: u64) {
        self.shares.retain_by(&mut self.spaces.obj_ram, &crate::sharetab::ShareKeep::Mapping { root, virt });
    }

    /// `MapMemory` mode [`MAP_MODE_FILE`] — map the file named in `args[3]` into the caller's tree
    /// at `virt`, page for page onto the frames of the kernel's file page cache. See [`FsBinding`].
    ///
    /// # The order of refusals, and what each one means
    ///
    /// No volume → `Invalid` (nowhere to send it); no grant for `(caller, file)` → `Denied` (the
    /// authority failure); then the grant is presented to the VOLUME, whose own gate verifies the
    /// capability before trusting any field of it — `Denied` for a rightless cap, `Invalid` for a
    /// file that does not exist (a grant can be minted for any id; existence is the volume's fact).
    /// The destination range goes through the SAME [`check_free_range`](Self::check_free_range) the
    /// anonymous and attach paths use, so the three cannot drift. A mapping longer than the file
    /// (rounded up to page granularity) is `Invalid` — beyond-EOF pages are refused, not invented —
    /// which also refuses every mapping of an empty file.
    ///
    /// # One PTE per (tree, frame) pair — the same invariant the same-root attach refusal keeps
    ///
    /// A file page already present in the DESTINATION tree (a previous mapping of this file in this
    /// root, or a share-attach that imported its frame) would alias one frame at two virts inside one
    /// tree, and disposal releases once per deduplicated `leaf_frames` entry — the alias would leak
    /// its frame. The check is against the tree's actual leaf frames, so it holds whichever door the
    /// frame arrived through.
    ///
    /// # All-or-nothing, like the anonymous path
    ///
    /// Every missing page's frame is taken (and paged in) before any PTE is written; on exhaustion
    /// the frames taken BY THIS CALL are returned and their cache entries removed — pages that were
    /// already resident for other mappers are not touched, because they were never this call's to
    /// unwind.
    /// The file binding, or the refusal "no volume" (`Invalid`): the one place a missing binding is turned into an answer, so no path of `map_file` can panic on it.
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn fs_ref(&self) -> Result<&crate::filedoor::FsBinding, SysResult> {
        self.fs.as_ref().ok_or(SysResult::Invalid)
    }

    /// [`fs_ref`](Self::fs_ref), mutably.
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn fs_mut(&mut self) -> Result<&mut crate::filedoor::FsBinding, SysResult> {
        self.fs.as_mut().ok_or(SysResult::Invalid)
    }

    /// **The SHIPPED file map (FILE-BACKING-SHIPPED-NONE-1): not served.** No shipped image attaches a `FileBacking`, so a file map answers what it always answered there: `Denied` once creation is sealed (the page cache takes frames from
    /// the allocator with nothing charged), else `Invalid` ("there was nowhere to send it", never `Ok`). No page cache, no `dyn FileBacking` call. The door is compiled in only with `file-host`.
    #[cfg(not(any(test, feature = "file-host")))]
    pub(crate) fn map_file(&mut self, _caller: u64, _root: u64, _virt: u64, _len: u64, _file: crate::FileId) -> SysResult {
        if self.creation_sealed() {
            return SysResult::Denied;
        }
        SysResult::Invalid
    }

    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn map_file(&mut self, caller: u64, root: u64, virt: u64, len: u64, file: crate::FileId) -> SysResult {
        // Sealed (F6/F7-d): the page cache takes frames from the allocator with nothing charged; a file mapping becomes a user-level pager over frame capabilities.
        if self.creation_sealed() {
            return SysResult::Denied;
        }
        // NO VOLUME => the operation did not happen, and says so. Never `Ok`. (The VaultOp shape.)
        if self.fs.is_none() {
            return SysResult::Invalid;
        }
        // NO GRANT => this task was never given authority over the file. `SealedCap` is `Copy`.
        let Some(cap) = self.file_grant_of(caller, file) else {
            return SysResult::Denied;
        };
        // A GRANT NAMES ONE FILE. The capability's own object id must be the file asked for: `install_file_grant` is handed a
        // capability, and one minted for file A installed under file B would otherwise page A's bytes in as B's pages (a confused deputy
        // the old `grant_file` could not produce, because it minted the capability itself). Refused before the backing is asked.
        if cap.object() != file {
            return SysResult::Denied;
        }
        // THE VOLUME'S OWN GATE. `read` verifies the cap under the volume's authority before any
        // field is trusted, checks READ, and knows whether the file exists. The bytes read here are
        // the page-in source for whichever pages are not yet resident.
        let read = match self.fs_ref() {
            Ok(b) => b.backing.read(&cap),
            Err(refusal) => return refusal,
        };
        let bytes = match read {
            Ok(b) => b,
            Err(BackingError::Denied) => return SysResult::Denied,
            Err(BackingError::NotFound) => return SysResult::Invalid,
        };
        let writable = cap.allows(Rights::WRITE);
        let pages = match self.check_free_range(root, virt, len, false) {
            Ok(p) => p,
            Err(refusal) => return refusal,
        };
        // BEYOND-EOF IS REFUSED, NOT INVENTED. `div_ceil` rounds the file up to page granularity;
        // an empty file has zero mappable pages, so every mapping of it is refused here too.
        if pages > (bytes.len() as u64).div_ceil(synthyrion_vmm::PAGE_SIZE) {
            return SysResult::Invalid;
        }
        // The destination tree's CURRENT leaf frames — the aliasing check's ground truth. Read after
        // `check_free_range` materialised the tree, so the query cannot miss it.
        let tree_frames = self.spaces.space(root).map(|s| s.leaf_frames()).unwrap_or_default();
        // LLC-2: the tables this mapping needs come from the mapping domain's colours, reserved before any page is resolved or taken.
        if !self.reserve_tables_with(root, virt, pages, 1, 1) {
            return SysResult::Invalid;
        }
        // **THE FILE DOOR NEVER CROSSES THE KERNEL/SANDBOX LINE** (owner ruling RECOMMENDATIONS-ACCEPTED-1,
        // 2026-10-09; lane KERNEL-NEXT). The share door already refuses kernel-tree <-> box sharing (KM5-D1/D2);
        // the file door did not: a page of a file granted to both an unconfined task and a boxed one was ONE
        // frame in the kernel's tree and the box's (measured by `synthyrion_kmath::sep`'s file domain). A resident
        // page is refused when it would join the two sides -- the kernel's tree joining a frame a box holds, or
        // a box joining a frame the kernel's tree holds. Box-to-box file sharing stays:
        // the grant IS the authorization, and the separation model now carries it as such.
        let kernel_frames = if root == KERNEL_ASPACE_ROOT {
            tree_frames.clone()
        } else {
            self.spaces.space(KERNEL_ASPACE_ROOT).map(|s| s.leaf_frames()).unwrap_or_default()
        };
        // Phase 1 — resolve every page to a frame: resident pages SHARE their frame, missing pages
        // are paged in from the bytes read above. Nothing is installed yet.
        let mut installs: alloc::vec::Vec<u64> = alloc::vec::Vec::with_capacity(pages as usize);
        let mut fresh: alloc::vec::Vec<(u64, u64)> = alloc::vec::Vec::new(); // (page index, phys)
        for p in 0..pages {
            let resident = match self.fs_ref() {
                Ok(b) => b.pages.get(&(file, p)).map(|fp| fp.phys),
                Err(refusal) => return refusal,
            };
            match resident {
                Some(phys) => {
                    // **THE SHARING, AND ITS ONE REFUSAL.** This frame already backs the page for
                    // some mapper; this tree gets the SAME frame — unless this tree already holds
                    // it, which would be the intra-tree alias the same-root attach refusal exists
                    // to prevent. Nothing has been allocated yet, so the refusal unwinds nothing.
                    if tree_frames.contains(&phys) {
                        return SysResult::Invalid;
                    }
                    // The kernel/sandbox line (above). From the kernel's tree, a resident page it does not
                    // hold is held by some box; from a box, the question is the kernel tree's own frames.
                    // `Denied`, like the share door's refusal: the grant is real, the frame may not cross.
                    if root == KERNEL_ASPACE_ROOT || kernel_frames.contains(&phys) {
                        return SysResult::Denied;
                    }
                    installs.push(phys);
                }
                None => match self.alloc_domain_frame(root) {
                    Some(phys) => {
                        // PAGE-IN: the frame's modeled word is the file's word at this page's
                        // offset, little-endian, zero-padded past EOF within the final page.
                        let off = p.saturating_mul(synthyrion_vmm::PAGE_SIZE) as usize;
                        let mut w = [0u8; 8];
                        for (i, slot) in w.iter_mut().enumerate() {
                            if let Some(&b) = bytes.get(off + i) {
                                *slot = b;
                            }
                        }
                        let word = u64::from_le_bytes(w);
                        if word != 0 {
                            let _ = self.spaces.frame_tab.word_set(phys, word);
                        }
                        match self.fs_mut() {
                            Ok(b) => {
                                b.pages.insert((file, p), FilePage { phys, dirty: false });
                            }
                            Err(refusal) => {
                                // The binding went away mid-call: return this call's frames (nothing of ours is cached) and refuse.
                                self.spaces.free_frame(phys);
                                for (_, ph) in fresh {
                                    self.spaces.free_frame(ph);
                                }
                                return refusal;
                            }
                        }
                        installs.push(phys);
                        fresh.push((p, phys));
                    }
                    None => {
                        // Unwind ONLY what this call took: evict this call's cache entries and
                        // return this call's frames. Pages resident for other mappers are theirs.
                        for (fp, phys) in fresh {
                            if let Ok(b) = self.fs_mut() {
                                b.pages.remove(&(file, fp));
                            }
                            self.spaces.free_frame(phys);
                        }
                        return SysResult::Invalid;
                    }
                },
            }
        }
        // HEAP-UC 2a: the region record before anything is installed; refused, this call's page-ins are unwound exactly as a failed page-in does
        if !self.region_add(caller, root, virt, len) {
            for (fp, phys) in fresh {
                if let Ok(b) = self.fs_mut() {
                    b.pages.remove(&(file, fp));
                }
                self.spaces.free_frame(phys);
            }
            return SysResult::Invalid;
        }
        // Phase 2 — install. A read-only grant yields pages WITHOUT `WRITABLE`, and
        // `write_frame_word` honours the flag, so "mapped read-only" is enforced, not recorded.
        for (p, frame) in installs.into_iter().enumerate() {
            let v = virt.saturating_add((p as u64).saturating_mul(synthyrion_vmm::PAGE_SIZE));
            let mut flags = synthyrion_vmm::PRESENT | synthyrion_vmm::USER | synthyrion_vmm::NO_EXECUTE;
            if writable {
                flags |= synthyrion_vmm::WRITABLE;
            }
            if !matches!(self.spaces.edit(root, |sp| sp.map(v, frame, flags)), Some(Ok(_))) {
                let _ = self.region_remove(caller, virt); // HEAP-UC 2a: the region record goes with the failed install
                // Unreachable given the checks above — same note as the anonymous path.
                return SysResult::Invalid;
            }
            self.spaces.note_ref(frame);
        }
        SysResult::Ok(virt)
    }

    /// **THE FILE-AWARE RELEASE — every PTE teardown in this kernel funnels through here.**
    ///
    /// Wraps [`Spaces::release_frame`] (which frees only at the last reference, unchanged) with the
    /// one thing the frame pool cannot know: whether the frame was backing a file page. When the
    /// frame is GENUINELY freed and it was resident for a file, the page leaves the cache — and if a
    /// write landed in it since page-in, its final word is written back to the volume FIRST, before
    /// the scrub inside `free_frame` destroys it (the word is read out ahead of the release for
    /// exactly that ordering). A clean page is evicted without touching the volume, which is what
    /// lets a read-only mapping's teardown leave the file byte-for-byte alone.
    ///
    /// While references remain — the shared case — nothing here runs: the page stays resident, the
    /// cache entry stays, and a later mapper still attaches to the same live frame. Writing back or
    /// evicting on a non-final release would split the page's identity in two, which is the
    /// over-collection shape (N2's, both times) arriving at the cache instead of the allocator.
    ///
    /// The writeback capability is minted by the volume for its own kernel at this moment, with
    /// exactly `WRITE`; a dirty page can only exist because `write_frame_word` accepted a write
    /// through a WRITABLE mapping, whose grant the volume verified at map time. `expect` rather than
    /// a discarded `Result`: a resident page's file exists (entries are created only after the
    /// volume answered a read for that file, and the volume has no delete), so a refusal here is an
    /// invariant violation, not a path to handle quietly.
    pub(crate) fn release_frame_kernel(&mut self, phys: u64) -> bool {
        #[cfg(any(test, feature = "file-host"))]
        let base = phys - (phys % FRAME_SIZE);
        #[cfg(any(test, feature = "file-host"))]
        let word = self.spaces.frame_tab.word_get(base);
        let freed = self.spaces.release_frame(phys);
        #[cfg(any(test, feature = "file-host"))]
        if freed {
            if let Some(b) = self.fs.as_mut() {
                let key = b.pages.iter().find(|(_, fp)| fp.phys == base).map(|(&k, fp)| (k, fp.dirty));
                if let Some(((file, page), dirty)) = key {
                    b.pages.remove(&(file, page));
                    if dirty {
                        let wcap = b.backing.cap_for(file, Rights::WRITE);
                        // The volume has no delete, so the file exists; if it ever did not, COUNT the lost write-back instead of panicking in ring 0.
                        if b.backing.write(&wcap, (page * FRAME_SIZE) as usize, &word.to_le_bytes()).is_err() {
                            b.lost_writebacks = b.lost_writebacks.saturating_add(1);
                        }
                    }
                }
            }
        }
        freed
    }

    /// Whether `phys` currently backs a resident page of some file (the page cache's own record).
    #[cfg(any(test, feature = "file-host"))]
    pub fn is_file_frame(&self, phys: u64) -> bool {
        let base = phys - (phys % FRAME_SIZE);
        self.fs.as_ref().is_some_and(|b| b.pages.values().any(|fp| fp.phys == base))
    }

    /// SHIPPED build: no file backing is ever attached, so no frame is a file frame (FILE-BACKING-SHIPPED-NONE-1).
    #[cfg(not(any(test, feature = "file-host")))]
    pub fn is_file_frame(&self, _phys: u64) -> bool {
        false
    }

    /// **THE CONCRETE STATE THE C6 REFINEMENT READS** (KERNEL-MATH-2, 2026-10-09): for every arena frame
    /// that some page-table tree maps, the set of roots whose tree has a PTE for it, and the frame's
    /// reference count (`frame_tab`, `0` if it carries none).
    ///
    /// Read OUT OF THE PAGE TABLES (`leaf_frames` of every tree in `by_root`), never out of the per-task
    /// `maps` lists: a tree keeps a PTE after the task that installed it exits, and an abstraction built
    /// from the task lists would not see it. `synthyrion_kmath::sep` maps this relation onto the abstract model
    /// V-543 proves (`frame -> {roots}`), and checks the model's stated coupling -- a frame's holder count
    /// IS its reference count -- at every state. Read-only; changes nothing.
    ///
    /// **BYROOT-OBSERVERS-1:** returns the relation with the [`synthyrion_vmm::ReadHealth`] every tree's walk observed, merged.
    pub fn frame_holders(&self) -> (BTreeMap<u64, (alloc::collections::BTreeSet<u64>, u64)>, synthyrion_vmm::ReadHealth) {
        let mut out: BTreeMap<u64, (alloc::collections::BTreeSet<u64>, u64)> = BTreeMap::new();
        let mut health = synthyrion_vmm::ReadHealth::NONE;
        for root in self.spaces.roots.born_roots() {
            let Some(space) = self.spaces.space(root) else { continue };
            for phys in space.leaf_frames() {
                out.entry(phys).or_default().0.insert(root);
            }
            health = health.merge(space.health());
        }
        for (phys, n) in self.spaces.frame_tab.referenced() {
            out.entry(phys).or_default().1 = n;
        }
        (out, health)
    }

    /// The open shares as `(id, owner_root, owner_virt, len, peer)`, in id order -- the share table the
    /// C6 refinement needs to enumerate every attach the kernel would accept. Read-only.
    pub fn open_shares(&self) -> alloc::vec::Vec<(u64, u64, u64, u64, u64)> {
        (0..self.shares.len()).filter_map(|i| self.shares.nth(&self.spaces.obj_ram, i)).map(|(id, s)| (id, s.owner_root, s.owner_virt, s.len, s.peer.get())).collect()
    }

    /// Open (published, not yet attached) shares — observable so a proof can assert that an attach
    /// CONSUMED its share and that `dispose` pruned a dead box's offers, rather than trusting either.
    pub fn share_count(&self) -> usize {
        self.shares.len()
    }

    /// **Frames currently handed out** of this kernel's physical arena — the measurement that makes a
    /// leak visible. A count that only ever rises is how the retention in item 3 hid, and a frame
    /// source that could not fall is how the leak this closes hid: with a bump allocator there was no
    /// such number to ask for.
    ///
    /// Public for the same reason `address_space_count` and `has_address_space` are: a reclaim nobody
    /// can observe is a reclaim no test can measure.
    pub fn frames_in_use(&self) -> usize {
        self.spaces.pmm.used()
    }

    /// Frames still available in this kernel's physical arena. The complement of
    /// [`frames_in_use`](Self::frames_in_use) against a fixed total, so the two together disclose the
    /// denominator instead of reporting a bare figure.
    pub fn frames_free(&self) -> usize {
        self.spaces.pmm.free_count()
    }

    /// TEST HOOK (feature `fault_injection`; model-arena kernels): the MODEL ADDRESS of every free frame, ascending. Taken by allocating the free frames one by one and giving every one back, so the allocator is exactly
    /// as it was (first-fit, the same bits). It lets a test snapshot the free pool and prove WHICH frames a disposal returned and a later map took, with no reliance on allocation order (F28d unit A, F-2).
    #[cfg(feature = "fault_injection")]
    pub fn free_frame_set(&mut self) -> alloc::vec::Vec<u64> {
        let mut taken = alloc::vec::Vec::new();
        while let Some(f) = self.spaces.pmm.alloc() {
            taken.push(f);
        }
        let mut out = alloc::vec::Vec::new();
        for f in taken {
            out.push(FRAME_ARENA_BASE.saturating_add(f.addr()));
            let _ = self.spaces.pmm.free(f);
        }
        out.sort_unstable();
        out
    }

    /// Total frames under this kernel's management — **the denominator**, stated so
    /// [`frames_in_use`](Self::frames_in_use) is read as a fraction of something known and not as a
    /// score.
    pub fn frames_total(&self) -> usize {
        self.spaces.pmm.total()
    }

    /// **Write a word into the physical frame `id`'s virtual address `virt` resolves to.** The modeled
    /// stand-in for a task storing a secret in its own memory.
    ///
    /// Goes through [`translate`](Self::translate), so it writes to the frame the task's page tables
    /// actually name — a task cannot write into a frame it has not mapped, and a task whose space has
    /// been collected writes nowhere. Returns false when nothing is mapped there.
    ///
    /// This exists so the residue question has an answer a test can *read* rather than reason about.
    /// Before frames were reused, "no data crosses a teardown" was true because the frame was never
    /// handed out again; that is no longer the reason, so the property needs its own measurement.
    ///
    /// **The WRITABLE flag is honoured** (file-backed mappings, 2026-08-06): a write through a page
    /// mapped without `WRITABLE` — a read-only file grant's mapping — returns false and writes
    /// nothing, which is the fault the MMU would raise. Until read-only mappings existed the flag
    /// was set on every page this kernel installed, so nothing changes for any prior caller; but a
    /// permission bit read by nothing that decides anything is this tree's named defect shape, and
    /// this is where it would have lived.
    pub fn write_frame_word(&mut self, id: u64, virt: u64, word: u64) -> bool {
        let (t, health) = self.translate(id, virt);
        // this caller holds `&mut`: what the translation observed is applied to the tree it walked
        self.apply_read_health(id, health);
        let Some((phys, flags)) = t else { return false };
        if flags & synthyrion_vmm::WRITABLE == 0 {
            return false;
        }
        let base = phys - (phys % FRAME_SIZE);
        if !self.spaces.frame_tab.word_set(base, word) {
            return false; // not an arena frame: nothing to store the word in
        }
        // A write into a resident file page makes it DIRTY — the one fact writeback runs on. The
        // reverse lookup is a scan of the single cache map, so it cannot disagree with residency.
        #[cfg(any(test, feature = "file-host"))]
        if let Some(b) = self.fs.as_mut() {
            if let Some(fp) = b.pages.values_mut().find(|fp| fp.phys == base) {
                fp.dirty = true;
            }
        }
        true
    }

    /// Read the word held by the frame `id`'s `virt` resolves to. `None` when `virt` is unmapped.
    ///
    /// **`Some(0)` for a frame that was scrubbed and reissued** — a reclaimed frame holds nothing, and
    /// that is the whole point: it is distinguishable from the value the previous holder wrote.
    ///
    /// **BYROOT-OBSERVERS-1:** returns the word with the [`synthyrion_vmm::ReadHealth`] of the translation it went through.
    pub fn frame_word(&self, id: u64, virt: u64) -> (Option<u64>, synthyrion_vmm::ReadHealth) {
        let (t, h) = self.translate(id, virt);
        let Some((phys, _)) = t else { return (None, h) };
        let base = phys - (phys % FRAME_SIZE);
        (Some(self.spaces.frame_tab.word_get(base)), h)
    }

    /// Read the word held by a **physical** frame directly, bypassing every page table — the query a
    /// task could never make, present so a test can look at reclaimed memory that no longer belongs to
    /// anybody. `Some(0)` means scrubbed or never written; the two are the same state.
    ///
    /// Without this, "the frame was scrubbed on free" would only be checkable once the frame had been
    /// reissued and mapped again, which is a strictly weaker statement: it would leave "the bytes sat in
    /// the free pool until somebody took the frame" indistinguishable from "the bytes were destroyed at
    /// teardown". Those differ, and R-3 asks for the second.
    ///
    /// # `synthyrion_reach` PRIME CANDIDATE — triaged, not waved through (2026-08-06)
    ///
    /// The sweep flags this as *"`base` derived via `<expr>` from `["phys"]`, then used as a map key"* —
    /// a public fn indexing a map under a key computed from caller input, which is the Defect-4 shape.
    /// It is **not** a finding here, for reasons that are properties of this function and not of its
    /// author's intent:
    ///
    /// * **It is `&self`.** No caller-supplied `phys` can create, remove or alter an entry, so a hostile
    ///   key cannot grow the map or evict anything — the denial-of-service half of the shape is absent.
    /// * **It is TOTAL and cannot panic.** `phys % FRAME_SIZE <= phys`, so the subtraction cannot
    ///   underflow for any `u64`, and `BTreeMap::get` on an absent key returns `None`. `F-14` enumerates
    ///   the boundary values rather than asserting this from the code's shape.
    /// * **Its range is `0` or a word this kernel itself wrote.** A caller learns nothing it could not
    ///   learn by mapping the frame, and `0` is returned for every frame outside the arena — so it
    ///   cannot be used to probe memory this kernel does not own.
    ///
    /// The other two candidates the sweep raises in this change are `Kernel::dispose` (`root` from
    /// `disposal.aspace_root()` — but a `Disposal` is unforgeable and minted only by a scrubbed box, so
    /// the "caller input" is a token the type system already constrains) and `synthyrion_pmm::FrameAllocator::free`
    /// (range-checked against `total` before any indexing, and it refuses a double free).
    pub fn physical_frame_word(&self, phys: u64) -> u64 {
        let base = phys - (phys % FRAME_SIZE);
        self.spaces.frame_tab.word_get(base)
    }
}


/// **THE REFUSALS IN THIS FILE THAT NOTHING COULD FALSIFY.**
///
/// `alloc_frame` / `free_frame` / `note_ref` / `release_frame` are `pub(crate)`, so every test that
/// exists for them is an INTEGRATION test reaching them through a syscall -- which means the paths a
/// syscall cannot construct have never been executed. A mutation sweep on 2026-09-08 found the gap
/// from the other end: it removed `phys.checked_sub(FRAME_ARENA_BASE)`'s refusal from `free_frame`
/// and the whole crate stayed green, while the doc comment 25 lines above says in as many words
/// that "`free_frame` itself refuses anything the allocator did not issue".
#[cfg(test)]
mod space_tests {
    use super::*;

    /// **R7c (fail closed): a pool record the store cannot make never leaks the frame.** `dispose_inner` pushes a dying tree's table frames on its root's pool with `pool_push_or_return`; when the table is full
    /// the frame goes straight back to the allocator (not lost, not on a pool), and the existing pool is untouched. Plant `plant_f29_pool_cap_unchecked` (a full table aliases the newcomer onto the last record)
    /// loses the first pool: this test is then RED.
    #[test]
    fn a_refused_pool_record_returns_the_frame_to_the_allocator_instead_of_leaking_it() {
        let mut sp = Spaces::new();
        let f = |n: u64| FRAME_ARENA_BASE + n * FRAME_SIZE;
        assert!(sp.take_specific(f(500)) && sp.take_specific(f(501)), "two frames the allocator issued");
        sp.links.set_pool_capacity_for_test(1);
        sp.pool_push_or_return(10, f(500));
        assert_eq!((sp.links.pool_records(), sp.links.pool_len(10)), (1, 1), "the first root's record holds its frame");
        sp.pool_push_or_return(11, f(501));
        assert!(!sp.links.has_pool(11) && !sp.links.in_pool(f(501)), "the second root got no record and its frame is on no pool");
        assert_eq!((sp.links.pool_records(), sp.links.pool_len(10)), (1, 1), "the existing pool is untouched");
        assert!(sp.take_specific(f(501)), "the refused frame is back in the allocator: it can be issued again");
        assert!(!sp.take_specific(f(500)), "the pooled frame is still held by its pool, not leaked to the allocator");
        assert_eq!(sp.return_pool(10), 1);
        assert_eq!(sp.links.pool_records(), 0);
        assert!(sp.take_specific(f(500)), "and the pool's frame went back to the allocator");
    }

    /// A physical address BELOW the arena is not a frame this kernel issued, and turning it into an
    /// arena index would be arithmetic on somebody else's memory. `checked_sub` is the refusal; this
    /// is the first test that puts it in front of a violation.
    ///
    /// ⚠ WHAT THIS DOES **NOT** CONVICT, stated rather than implied. The sweep's mutation for a
    /// `checked_*` site is `defuse` -- it appends `.or_else(|| Some(FRAME_ARENA_BASE))` rather than
    /// deleting the call -- and that substituted value happens to divide to frame index
    /// `FRAME_ARENA_FRAMES`, one past the arena, which the allocator rejects on its own. So this
    /// test kills an EXCISION of the guard (a plain `phys - FRAME_ARENA_BASE` underflows and
    /// panics here) but the `defuse` mutant remains a survivor for a reason that is a property of
    /// the operator's substituted value, not of this code. Both facts belong on the record.
    #[test]
    fn free_frame_refuses_a_physical_address_below_the_arena() {
        let mut s = Spaces::new();
        assert!(!s.free_frame(0), "the null address was never issued by this allocator");
        assert!(
            !s.free_frame(FRAME_ARENA_BASE - 1),
            "one byte below the arena is still outside it"
        );
        assert!(!s.free_frame(FRAME_ARENA_BASE / 2), "and so is anything else below it");
    }

    /// THE POSITIVE CONTROL. Without it the test above is satisfied by a `free_frame` that refuses
    /// everything, which is the shape of a measurement that cannot fail.
    #[test]
    fn a_frame_the_allocator_issued_is_reclaimed_and_only_once() {
        let mut s = Spaces::new();
        let p = s.alloc_frame().expect("a fresh arena has frames");
        assert!(p >= FRAME_ARENA_BASE, "issued addresses live in the arena");
        assert!(s.free_frame(p), "a frame this allocator issued must be reclaimable");
        assert!(!s.free_frame(p), "and freeing it twice must be refused, not counted again");
    }
}

#[cfg(test)]
mod space_fs_tests {
    use super::*;
    use crate::{FileBacking, FileId};

    /// An `synthyrion_fs::Volume` as a backing, local to these unit tests: the kernel no longer depends on `synthyrion_fs`, and a unit test cannot use the
    /// out-of-crate adapter `synthyrion_kfile` (it links a second copy of this crate), so the three-method port is implemented here.
    struct TestVol(synthyrion_fs::Volume);

    impl FileBacking for TestVol {
        fn cap_for(&self, file: FileId, rights: Rights) -> synthyrion_capauth::SealedCap {
            self.0.cap_for(file, rights)
        }
        fn read(&self, cap: &synthyrion_capauth::SealedCap) -> Result<alloc::vec::Vec<u8>, BackingError> {
            self.0.read(cap).map_err(|e| match e {
                synthyrion_fs::FsError::Denied => BackingError::Denied,
                synthyrion_fs::FsError::NotFound => BackingError::NotFound,
            })
        }
        fn write(&mut self, cap: &synthyrion_capauth::SealedCap, offset: usize, data: &[u8]) -> Result<(), BackingError> {
            self.0.write(cap, offset, data).map_err(|e| match e {
                synthyrion_fs::FsError::Denied => BackingError::Denied,
                synthyrion_fs::FsError::NotFound => BackingError::NotFound,
            })
        }
        fn as_any(&self) -> &dyn core::any::Any {
            self
        }
        fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
            self
        }
    }

    /// **A missing volume is an ANSWER, never a panic.** The two accessors every `map_file` step goes through turn "no binding" into `Invalid`; with a volume
    /// attached they hand it over.
    /// Planted fault: an accessor goes back to `.expect(` -> this goes RED (panics).
    #[test]
    fn the_file_binding_accessors_refuse_a_missing_volume_instead_of_panicking() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.nopanic.fs.0001synt.microkernel.nopanic.fs.0001");
        assert!(matches!(k.fs_ref(), Err(SysResult::Invalid)));
        assert!(matches!(k.fs_mut(), Err(SysResult::Invalid)));
        k.attach_file_backing(alloc::boxed::Box::new(TestVol(synthyrion_fs::Volume::new([0x5A; 64]))));
        assert!(k.fs_ref().is_ok() && k.fs_mut().is_ok());
    }

    /// **A write-back with no file to write to is COUNTED, not a panic in ring 0.** A dirty resident page of a file the volume does not hold (the volume has no
    /// delete, so this cannot happen through the API; it is constructed here) is released: the frame is still freed, the page entry removed, and
    /// `lost_writebacks` says one write-back was lost.
    /// Planted fault: the write-back failure goes back to `.expect(` -> this goes RED (panics).
    #[test]
    fn a_dirty_page_whose_file_is_gone_is_counted_and_the_release_still_completes() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.nopanic.fs.0002synt.microkernel.nopanic.fs.0002");
        k.attach_file_backing(alloc::boxed::Box::new(TestVol(synthyrion_fs::Volume::new([0x5B; 64]))));
        let phys = k.spaces.alloc_frame().expect("a frame");
        if let Ok(b) = k.fs_mut() {
            b.pages.insert((0xDEAD_BEEF, 0), crate::filedoor::FilePage { phys, dirty: true });
        }
        assert_eq!(k.lost_writebacks(), 0);
        assert!(k.release_frame_kernel(phys), "the frame is freed");
        assert_eq!(k.lost_writebacks(), 1, "and the lost write-back is visible");
        assert!(k.fs_ref().is_ok_and(|b| b.pages.is_empty()), "the page entry is gone");
    }
}

/// **R9 oracle and tests**: the pre-R9 `map_anonymous` (a per-call `Vec` of the frames), kept VERBATIM under `cfg(test)` so the borrowed-scratch version is checked against it, not against a description of it.
#[cfg(test)]
impl Kernel {
    pub(crate) fn map_anonymous_vec_oracle(&mut self, caller: u64, root: u64, virt: u64, len: u64) -> SysResult {
        // Sealed (F6/F7-d): every frame comes from a region the caller names (`map_anonymous_from`); this path takes frames from the allocator with nothing charged, so it is closed.
        if self.creation_sealed() {
            return SysResult::Denied;
        }
        let pages = match self.check_free_range(root, virt, len, true) {
            Ok(p) => p,
            Err(refusal) => return refusal,
        };
        // Two phases, and the verification phase above wrote nothing — the same all-or-nothing
        // shape `kernel::place_subject` uses, for the same reason: a partial mapping unwound on
        // a rare path is a rare path standing between a subject and a half-installed space.
        //
        // **FRAMES ARE RESERVED BEFORE ANY PTE IS WRITTEN** (item 2). `alloc_frame` can FAIL — the
        // bump source it replaced could not — so a multi-page map could run out of frames halfway
        // and leave a half-installed space behind. Taking every frame up front turns that into an
        // all-or-nothing act: if the arena cannot satisfy the whole request, every frame taken so
        // far goes straight back and not one PTE was written.
        let mut frames = alloc::vec::Vec::with_capacity(pages as usize);
        for _ in 0..pages {
            match self.alloc_domain_frame(root) {
                Some(f) => frames.push(f),
                None => {
                    // Unwind: return what was taken. Reporting `Ok` on an exhausted arena, or
                    // keeping the frames, are the two ways this path fails silently. Direct
                    // `free_frame`, not `release_frame`: no PTE was written, so no ref exists.
                    for f in frames {
                        self.spaces.free_frame(f);
                    }
                    return SysResult::Invalid;
                }
            }
        }
        // LLC-2: a coloured domain's page tables come from its own colours: reserved AFTER the data frames and BEFORE any PTE is written; when the pool cannot cover them the data frames go straight back (all or nothing).
        if !self.reserve_tables_with(root, virt, pages, 1, 1) {
            for f in frames {
                self.spaces.free_frame(f);
            }
            return SysResult::Invalid;
        }
        // HEAP-UC 2a: the task's region record (a record in the mapper's frames, no heap Vec); refused here, with the data frames still unplaced, the frames go straight back and no PTE was written
        if !self.region_add(caller, root, virt, len) {
            for f in frames {
                self.spaces.free_frame(f);
            }
            return SysResult::Invalid;
        }
        for (p, frame) in frames.into_iter().enumerate() {
            let v = virt.saturating_add((p as u64).saturating_mul(synthyrion_vmm::PAGE_SIZE));
            // W^X: a mapped data page is writable and NEVER executable. `synthyrion_vmm::is_executable`
            // is the paired query a caller uses to assert it.
            let flags = synthyrion_vmm::PRESENT | synthyrion_vmm::WRITABLE | synthyrion_vmm::USER | synthyrion_vmm::NO_EXECUTE;
            if !matches!(self.spaces.edit(root, |sp| sp.map(v, frame, flags)), Some(Ok(_))) {
                let _ = self.region_remove(caller, virt); // HEAP-UC 2a: the region record goes with the failed install
                // Unreachable given the canonicality/alignment checks above, but a silent
                // discard of a `Result` here is exactly the shape that hid the old stub.
                return SysResult::Invalid;
            }
            self.spaces.note_ref(frame);
        }
        SysResult::Ok(virt)
    }
}

#[cfg(test)]
mod map_anon_tests {
    use super::*;

    const SECRET: [u8; 64] = *b"synt.mapanon.scratch.secret.0000synt.mapanon.scratch.secret.0000";
    const VA: u64 = 0x4000_0000;

    fn kernel_over(arena: usize) -> (Kernel, u64) {
        let mut k = Kernel::with_secret_and_arena(SECRET, arena);
        // SPAWN-DEPRECATED-TESTS-1: the authorised spawn (an unconfined task), not the deprecated `spawn`
        let spawn_auth = k.sealed_spawn_cap(synthyrion_caps::Rights::WRITE);
        let t = k.spawn_authorized(&spawn_auth, false, 1).expect("a task");
        (k, t)
    }

    /// The scratch is back in place and empty (nothing is carried between calls).
    fn scratch_is_back_and_empty(k: &Kernel) -> bool {
        k.spaces.dispose.as_ref().is_some_and(|d| d.leaves.as_slice().is_empty())
    }

    /// **MAPANON-SCRATCH-1 (3): the borrowed-scratch `map_anonymous` answers exactly as the pre-R9 `Vec` version did**, with the same allocator state, for pages in {1, cap-1, cap, cap+1, MAX_MAP_PAGES, MAX_MAP_PAGES + 1}
    /// on a small arena (where the arena, not the check, runs out) and on the default one (where MAX_MAP_PAGES is served), and for 0 pages (a zero length). Both kernels are built the same way; the result, the free
    /// frames and the pool records must match after the call, and the scratch must be back and empty.
    #[test]
    fn the_borrowed_scratch_answers_exactly_as_the_vec_version_did() {
        let small = 128usize;
        let cap = crate::framelist::frame_list_capacity(small) as u64;
        let mut cases: alloc::vec::Vec<(usize, u64)> = alloc::vec::Vec::new();
        for p in [0u64, 1, cap - 1, cap, cap + 1, MAX_MAP_PAGES, MAX_MAP_PAGES + 1] {
            cases.push((small, p));
        }
        for p in [1u64, 2, MAX_MAP_PAGES, MAX_MAP_PAGES + 1] {
            cases.push((crate::space::FRAME_ARENA_FRAMES, p));
        }
        for (arena, pages) in cases {
            let (mut a, ta) = kernel_over(arena);
            let (mut b, tb) = kernel_over(arena);
            let len = pages * synthyrion_vmm::PAGE_SIZE;
            let want = a.map_anonymous_vec_oracle(ta, KERNEL_ASPACE_ROOT, VA, len);
            let got = b.map_anonymous(tb, KERNEL_ASPACE_ROOT, VA, len);
            assert_eq!(got, want, "arena {arena}, {pages} pages: the same answer");
            assert_eq!(b.frames_free(), a.frames_free(), "arena {arena}, {pages} pages: the same free frames");
            assert!(scratch_is_back_and_empty(&b), "arena {arena}, {pages} pages: the scratch is back and empty");
        }
    }

    /// Two maps in a row both succeed (the put-back happened). Plant `plant_map_putback_skipped`: the second finds the scratch TAKEN and is refused: RED.
    #[test]
    fn a_second_map_succeeds_because_the_scratch_was_put_back() {
        let (mut k, t) = kernel_over(crate::space::FRAME_ARENA_FRAMES);
        assert!(matches!(k.map_anonymous(t, KERNEL_ASPACE_ROOT, VA, 4 * synthyrion_vmm::PAGE_SIZE), SysResult::Ok(_)));
        assert!(scratch_is_back_and_empty(&k), "the scratch is back and empty after a success");
        assert!(matches!(k.map_anonymous(t, KERNEL_ASPACE_ROOT, VA + 0x10_0000, 2 * synthyrion_vmm::PAGE_SIZE), SysResult::Ok(_)), "and the next map has it");
    }

    /// A map that runs out of frames returns every frame it took (nothing leaks): on a small arena, EVERY page count from 1 to one past the free frames gives the oracle's answer and the oracle's free frames.
    #[test]
    fn an_exhausted_map_returns_every_frame_it_took() {
        let (probe, _) = kernel_over(128);
        let free = probe.frames_free();
        for pages in 1..=(free as u64 + 1) {
            let (mut a, ta) = kernel_over(128);
            let (mut b, tb) = kernel_over(128);
            let len = pages * synthyrion_vmm::PAGE_SIZE;
            let want = a.map_anonymous_vec_oracle(ta, KERNEL_ASPACE_ROOT, VA, len);
            let got = b.map_anonymous(tb, KERNEL_ASPACE_ROOT, VA, len);
            assert_eq!(got, want, "{pages} pages: the same answer");
            assert_eq!(b.frames_free(), a.frames_free(), "{pages} pages: every frame taken went back, as the oracle's did");
            assert!(scratch_is_back_and_empty(&b));
        }
    }

    /// **The unwind returns EVERY listed frame** (the three refusal paths after the frames are taken all go through `map_anon_release`): frames taken from the allocator and listed come back, the list is emptied.
    /// Plant `plant_map_unwind_one_short`: the pass stops one frame early and the last frame is leaked: the free frames are one short: RED.
    #[test]
    fn the_unwind_returns_every_listed_frame_and_empties_the_list() {
        let (mut k, _t) = kernel_over(crate::space::FRAME_ARENA_FRAMES);
        let before = k.frames_free();
        let mut list = crate::framelist::FrameList::with_capacity(8);
        for _ in 0..5 {
            let f = k.spaces.alloc_frame().expect("the arena has frames");
            assert!(list.push(f));
        }
        assert_eq!(k.frames_free(), before - 5, "five frames are out");
        k.map_anon_release(&mut list);
        assert_eq!(k.frames_free(), before, "every listed frame is back with the allocator");
        assert!(list.as_slice().is_empty(), "and the list is empty");
    }

    /// A map that finds the scratch TAKEN (a disposal in progress cannot be nested) is refused before anything is taken, and a disposal that finds it taken is refused too: fail closed, never shared.
    #[test]
    fn a_map_that_finds_the_scratch_taken_is_refused_and_takes_nothing() {
        let (mut k, t) = kernel_over(crate::space::FRAME_ARENA_FRAMES);
        let held = k.spaces.dispose.take();
        let before = k.frames_free();
        assert_eq!(k.map_anonymous(t, KERNEL_ASPACE_ROOT, VA, synthyrion_vmm::PAGE_SIZE), SysResult::Invalid, "refused");
        assert_eq!(k.frames_free(), before, "nothing was taken");
        k.spaces.dispose = held;
        assert!(matches!(k.map_anonymous(t, KERNEL_ASPACE_ROOT, VA, synthyrion_vmm::PAGE_SIZE), SysResult::Ok(_)), "and with the scratch back the map works");
    }
}
